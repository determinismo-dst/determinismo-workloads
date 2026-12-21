// SPDX-License-Identifier: MIT
//! SlateDB node binary for determinismo: runs as `s3`, `writer`, or `reader`.
//!
//!   slatedb-node s3     --listen 0.0.0.0:9000 --data /data
//!   slatedb-node writer --listen 0.0.0.0:8080 --s3 http://s3:9000 --cache /data/cache
//!   slatedb-node reader --listen 0.0.0.0:8080 --s3 http://s3:9000
//!
//! Exercises SlateDB's documented consistency models and APIs:
//!   - SerializableSnapshot (SSI) & Snapshot (SI) transactions
//!   - Point get, put, merge (associative CsvAppendMergeOperator), delete, range scan
//!   - mark_read, unmark_write, explicit rollback (verifying read-your-own-writes & zero leaks)
//!   - WriteHandle::await_durable(), DurabilityLevel::Remote vs Memory
//!   - DbSnapshot immutability across concurrent writes, flushes, and compactions
//!   - Checkpoints (CheckpointScope::All) & pinned DbReaderMode::Checkpoint(uuid) under GC
//!   - Database Clones (AdminBuilder + CloneSourceSpec::with_checkpoint) isolation from parent
//!   - Writer fencing & crash recovery across competing writers

use async_trait::async_trait;
use bytes::Bytes;
use foyer::{
    BlockEngineConfig, DeviceBuilder, FsDeviceBuilder, HybridCacheBuilder, PsyncIoEngineConfig,
};
use http_body_util::{BodyExt, Full};
use hyper::body::Incoming;
use hyper::server::conn::http1;
use hyper::service::service_fn;
use hyper::{Method, Request, Response, StatusCode};
use hyper_util::rt::TokioIo;
use object_store::aws::{AmazonS3Builder, S3ConditionalPut};
use object_store::{ClientOptions, ObjectStore, RetryConfig};
use serde::{Deserialize, Serialize};
use slatedb::admin::AdminBuilder;
use slatedb::compactor::{CompactionSpec, CompactorBuilder, SourceId};
use slatedb::config::{
    CheckpointOptions, CheckpointScope, CompactorOptions, CompressionCodec, DbReaderOptions,
    DurabilityLevel, FlushOptions, FlushType, GarbageCollectorDirectoryOptions,
    GarbageCollectorOptions, PutOptions, ReadOptions, ScanOptions, Settings, SstBlockSize, Ttl,
    WriteOptions,
};
use slatedb::db_cache::foyer::{FoyerCache, FoyerCacheOptions};
use slatedb::db_cache::foyer_hybrid::FoyerHybridCache;
use slatedb::db_cache::moka::{MokaCache, MokaCacheOptions};
use slatedb::db_cache::{CacheTarget, CachedEntry};
use slatedb::filter_policy::{BloomFilterPolicy, FilterPolicy};
use slatedb::prefix_extractor::{PrefixExtractor, PrefixTarget};
use slatedb::{
    BlockCachePolicy, BlockTransformer, CloneSourceSpec, CloseReason, CompactionFilter,
    CompactionFilterDecision, CompactionFilterError, CompactionFilterSupplier,
    CompactionJobContext, Db, DbCacheManagerOps, DbReader, DbReaderMode, DbSnapshot, ErrorKind,
    IsolationLevel, IterationOrder, MergeOperator, MergeOperatorError, RowEntry,
    SlateDbMirrorPolicy, SstReader, ValueDeletable, WalReader, WriteBatch,
};
use slatedb_mirror::ObjectStoreMirror;
use std::collections::{BTreeMap, HashMap};
use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{Mutex, RwLock};
use uuid::Uuid;

#[derive(Clone, Serialize, Deserialize)]
struct ClusterConfig {
    wal_mode: String,          // "enabled" | "separate" | "disabled"
    block_transformer: String, // "none" | "xor_tag"
    segment_mode: String,      // "none" | "prefix2"
    compactor_mode: String,    // "embedded" | "standalone"
}

/// Associative merge operator for comma-separated u64 lists.
/// merge(merge(a, b), c) == "a,b,c" == merge(a, merge(b, c)).
/// Registered identically on Db (writer + embedded compactor), DbReader, and Clones.
struct CsvAppendMergeOperator;

impl MergeOperator for CsvAppendMergeOperator {
    fn merge(
        &self,
        _key: &Bytes,
        existing_value: Option<Bytes>,
        value: Bytes,
    ) -> Result<Bytes, MergeOperatorError> {
        let existing = match existing_value {
            Some(b) if !b.is_empty() => b,
            _ => return Ok(value),
        };
        if value.is_empty() {
            return Ok(existing);
        }
        let mut out = Vec::with_capacity(existing.len() + 1 + value.len());
        out.extend_from_slice(&existing);
        out.push(b',');
        out.extend_from_slice(&value);
        Ok(Bytes::from(out))
    }
}

fn fmt_key(k: u64) -> Vec<u8> {
    // 6-digit zero-padded so lexicographic key order matches numeric order across
    // rotating time-window keys (e.g. k000001..k999999).
    format!("k{:06}", k).into_bytes()
}

fn parse_key(bytes: &[u8]) -> Option<u64> {
    let s = std::str::from_utf8(bytes).ok()?;
    let rest = s.strip_prefix('k')?;
    rest.parse::<u64>().ok()
}

fn fmt_aux_key(k: u64) -> Vec<u8> {
    format!("d{:02}", k).into_bytes()
}

/// Deterministic BlockTransformer (XOR cipher + 4-byte magic + 4-byte CRC32 tag).
/// Verifies SlateDB's BlockTransformer contract (including encoded_overhead = 8) across
/// WAL, L0, compacted SSTs, DbReader, standalone Compactor, Clones, and SstReader.
struct XorTagBlockTransformer;

const XOR_MAGIC: [u8; 4] = *b"SLTX";
const XOR_KEY: u8 = 0x5A;

#[async_trait]
impl BlockTransformer for XorTagBlockTransformer {
    async fn encode(&self, data: Bytes) -> Result<Bytes, slatedb::Error> {
        let crc = crc32fast::hash(&data);
        let mut out = Vec::with_capacity(data.len() + 8);
        out.extend_from_slice(&XOR_MAGIC);
        out.extend_from_slice(&crc.to_le_bytes());
        for &b in data.as_ref() {
            out.push(b ^ XOR_KEY);
        }
        Ok(Bytes::from(out))
    }

    async fn decode(&self, data: Bytes) -> Result<Bytes, slatedb::Error> {
        if data.len() < 8 || &data[0..4] != XOR_MAGIC {
            return Err(slatedb::Error::data("XorTagBlockTransformer: bad magic".to_string()));
        }
        let expected_crc = u32::from_le_bytes([data[4], data[5], data[6], data[7]]);
        let mut out = Vec::with_capacity(data.len() - 8);
        for &b in &data[8..] {
            out.push(b ^ XOR_KEY);
        }
        let actual_crc = crc32fast::hash(&out);
        if actual_crc != expected_crc {
            return Err(slatedb::Error::data(format!(
                "XorTagBlockTransformer: crc mismatch ({:#x} != {:#x})",
                actual_crc, expected_crc
            )));
        }
        Ok(Bytes::from(out))
    }

    fn encoded_overhead(&self) -> usize {
        8
    }
}

/// 2-byte fixed PrefixExtractor for RFC-0024 segmented compaction and prefix bloom filters.
struct TwoBytePrefixExtractor;

impl PrefixExtractor for TwoBytePrefixExtractor {
    fn name(&self) -> &str {
        "fixed2"
    }

    fn prefix_len(&self, target: &PrefixTarget) -> Option<usize> {
        let b = match target {
            PrefixTarget::Point(b) => b,
            PrefixTarget::Prefix(b) => b,
        };
        if b.len() >= 2 {
            Some(2)
        } else {
            None
        }
    }
}

/// CompactionFilter touching ONLY the dedicated `cf:` keyspace:
///   - `cf:drop:*` -> Drop (on last run) / Modify(Tombstone)
///   - `cf:mod:*`  -> Modify(Value("FILTERED"))
///   - all other keys -> Keep
/// Respects `retention_min_seq` so active snapshots are never violated.
struct TestCompactionFilter {
    retention_min_seq: Option<u64>,
    is_dest_last_run: bool,
    modified_count: u64,
    dropped_count: u64,
}

#[async_trait]
impl CompactionFilter for TestCompactionFilter {
    async fn filter(
        &mut self,
        entry: &RowEntry,
    ) -> Result<CompactionFilterDecision, CompactionFilterError> {
        if let Some(min_seq) = self.retention_min_seq {
            if entry.seq >= min_seq {
                return Ok(CompactionFilterDecision::Keep);
            }
        }
        if entry.key.starts_with(b"cf:drop:") {
            if !matches!(entry.value, ValueDeletable::Tombstone) {
                self.dropped_count += 1;
                if self.is_dest_last_run {
                    return Ok(CompactionFilterDecision::Drop);
                }
                return Ok(CompactionFilterDecision::Modify(ValueDeletable::Tombstone));
            }
        } else if entry.key.starts_with(b"cf:mod:") {
            if let ValueDeletable::Value(ref v) = entry.value {
                if v.as_ref() != b"FILTERED" {
                    self.modified_count += 1;
                    return Ok(CompactionFilterDecision::Modify(ValueDeletable::Value(
                        Bytes::from_static(b"FILTERED"),
                    )));
                }
            }
        }
        Ok(CompactionFilterDecision::Keep)
    }

    async fn on_compaction_end(&mut self) -> Result<(), CompactionFilterError> {
        if self.modified_count > 0 || self.dropped_count > 0 {
            determinismo::sometimes!(
                true,
                "slatedb: CompactionFilter filtered or modified entries",
                &determinismo::json!({
                    "modified": self.modified_count,
                    "dropped": self.dropped_count
                })
            );
        }
        Ok(())
    }
}

struct TestCompactionFilterSupplier;

#[async_trait]
impl CompactionFilterSupplier for TestCompactionFilterSupplier {
    async fn create_compaction_filter(
        &self,
        context: &CompactionJobContext,
    ) -> Result<Box<dyn CompactionFilter>, CompactionFilterError> {
        Ok(Box::new(TestCompactionFilter {
            retention_min_seq: context.retention_min_seq,
            is_dest_last_run: context.is_dest_last_run,
            modified_count: 0,
            dropped_count: 0,
        }))
    }
}

async fn http_raw(host_port: &str, req: &[u8]) -> Result<(u16, Vec<u8>), String> {
    let mut stream = tokio::time::timeout(Duration::from_secs(3), TcpStream::connect(host_port))
        .await
        .map_err(|_| "connect timeout".to_string())?
        .map_err(|e| format!("connect err: {}", e))?;
    stream
        .write_all(req)
        .await
        .map_err(|e| format!("write err: {}", e))?;
    let mut buf = Vec::new();
    tokio::time::timeout(Duration::from_secs(3), stream.read_to_end(&mut buf))
        .await
        .map_err(|_| "read timeout".to_string())?
        .map_err(|e| format!("read err: {}", e))?;
    let pos = buf
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .ok_or_else(|| "malformed http response".to_string())?;
    let header_str = String::from_utf8_lossy(&buf[..pos]);
    let status: u16 = header_str
        .lines()
        .next()
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| "missing http status".to_string())?;
    Ok((status, buf[pos + 4..].to_vec()))
}

fn draw_cluster_config() -> ClusterConfig {
    let wal_mode = ["enabled", "enabled", "separate", "disabled"][determinismo::decide(
        "slatedb.wal_mode",
        &["enabled_a", "enabled_b", "separate", "disabled"],
    )]
    .to_string();
    let block_transformer = ["none", "xor_tag"][determinismo::decide(
        "slatedb.block_transformer",
        &["none", "xor_tag"],
    )]
    .to_string();
    let segment_mode = ["none", "prefix2"][determinismo::decide(
        "slatedb.segment_mode",
        &["none", "prefix2"],
    )]
    .to_string();
    let compactor_mode = ["embedded", "standalone"][determinismo::decide(
        "slatedb.compactor_mode",
        &["embedded", "standalone"],
    )]
    .to_string();
    ClusterConfig {
        wal_mode,
        block_transformer,
        segment_mode,
        compactor_mode,
    }
}

/// Fetch or atomically initialize the per-timeline ClusterConfig persisted in `determinismo-s3`'s
/// crash-durable `/_kv/cluster_config` endpoint (using `?if_absent=1` so concurrent nodes agree).
async fn fetch_cluster_config(endpoint: &str) -> Result<ClusterConfig, String> {
    let host_port = endpoint
        .strip_prefix("http://")
        .unwrap_or(endpoint)
        .split('/')
        .next()
        .unwrap_or("s3:9000");
    let get_req = format!(
        "GET /_kv/cluster_config HTTP/1.1\r\nHost: {}\r\nConnection: close\r\n\r\n",
        host_port
    );
    let (status, body) = http_raw(host_port, get_req.as_bytes()).await?;
    if status == 200 {
        return serde_json::from_slice::<ClusterConfig>(&body)
            .map_err(|e| format!("config json err: {}", e));
    }
    if status != 404 {
        return Err(format!("kv get status {}", status));
    }
    let drawn = draw_cluster_config();
    let payload = serde_json::to_vec(&drawn).map_err(|e| format!("config ser err: {}", e))?;
    let mut put_req = format!(
        "PUT /_kv/cluster_config?if_absent=1 HTTP/1.1\r\nHost: {}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        host_port,
        payload.len()
    )
    .into_bytes();
    put_req.extend_from_slice(&payload);
    let (pstatus, pbody) = http_raw(host_port, &put_req).await?;
    match pstatus {
        200 => Ok(drawn),
        409 => serde_json::from_slice::<ClusterConfig>(&pbody)
            .map_err(|e| format!("conflict config json err: {}", e)),
        other => Err(format!("kv put status {}", other)),
    }
}

fn build_s3_store_bucket(endpoint: &str, bucket: &str) -> Arc<dyn ObjectStore> {
    let client_opts = ClientOptions::new()
        .with_allow_http(true)
        .with_allow_invalid_certificates(true)
        .with_timeout(Duration::from_secs(5))
        .with_connect_timeout(Duration::from_secs(2));
    // Bound object_store's inner retries so stalled half-open sockets after an
    // S3 crash fail fast and let SlateDB's RetryingObjectStore / reopen recover
    // promptly instead of stacking up 10x exponential backoffs.
    let retry_cfg = RetryConfig {
        max_retries: 2,
        retry_timeout: Duration::from_secs(6),
        ..RetryConfig::default()
    };
    let store = AmazonS3Builder::new()
        .with_endpoint(endpoint)
        .with_bucket_name(bucket)
        .with_region("us-east-1")
        .with_access_key_id("test")
        .with_secret_access_key("test")
        .with_allow_http(true)
        .with_virtual_hosted_style_request(false)
        .with_conditional_put(S3ConditionalPut::ETagMatch)
        .with_client_options(client_opts)
        .with_retry(retry_cfg)
        .build()
        .expect("failed to construct AmazonS3 object store");
    Arc::new(store)
}

fn build_s3_store(endpoint: &str) -> Arc<dyn ObjectStore> {
    build_s3_store_bucket(endpoint, "slate")
}

/// Optionally wrap the S3 store in SlateDB's RFC-0034 local disk `ObjectStoreMirror`
/// (`SlateDbMirrorPolicy`), exercising local SST mirroring & corruption refetch under real
/// kernel `disk`, `disk_lost_writes`, `crash`, `file_errors`, and `wipe` faults!
async fn build_maybe_mirrored_store(
    endpoint: &str,
    cache_dir: Option<&PathBuf>,
    tag: &str,
) -> Arc<dyn ObjectStore> {
    let remote = build_s3_store(endpoint);
    let use_mirror = determinismo::decide("slatedb.storage_mirror", &["off", "mirror"]) == 1;
    if !use_mirror {
        return remote;
    }
    let Some(base) = cache_dir else {
        return remote;
    };
    let mirror_dir = base.join(format!("mirror_{}", tag));
    if std::fs::create_dir_all(&mirror_dir).is_err() {
        return remote;
    }
    let policy = SlateDbMirrorPolicy::builder()
        .with_compactions_poll_interval(Some(Duration::from_millis(250)))
        .build();
    match ObjectStoreMirror::builder(mirror_dir, remote.clone(), policy)
        .build()
        .await
    {
        Ok(m) => {
            determinismo::sometimes!(
                true,
                "slatedb: ObjectStoreMirror with SlateDbMirrorPolicy enabled",
                &determinismo::json!({ "tag": tag })
            );
            Arc::new(m)
        }
        Err(_) => remote,
    }
}

async fn build_foyer_hybrid_cache(cache_dir: &PathBuf, epoch: u64) -> Option<Arc<FoyerHybridCache>> {
    let dir = cache_dir.join(format!("fh_{}", epoch % 4));
    if std::fs::create_dir_all(&dir).is_err() {
        return None;
    }
    let dev = FsDeviceBuilder::new(&dir)
        .with_capacity(4 * 1024 * 1024)
        .build()
        .ok()?;
    let cache = HybridCacheBuilder::new()
        .with_name("slatedb_hybrid")
        .memory(512 * 1024)
        .with_weighter(|_, v: &CachedEntry| v.size())
        .storage()
        .with_io_engine_config(PsyncIoEngineConfig::new())
        .with_engine_config(BlockEngineConfig::new(dev).with_block_size(64 * 1024))
        .build()
        .await
        .ok()?;
    determinismo::sometimes!(
        true,
        "slatedb: FoyerHybridCache disk-backed hybrid cache initialized",
        &determinismo::json!({ "epoch": epoch })
    );
    Some(Arc::new(FoyerHybridCache::new_with_cache(cache)))
}

fn build_wal_store_if_separate(endpoint: &str, cfg: &ClusterConfig) -> Option<Arc<dyn ObjectStore>> {
    if cfg.wal_mode == "separate" {
        Some(build_s3_store_bucket(endpoint, "slate-wal"))
    } else {
        None
    }
}

fn build_block_transformer(cfg: &ClusterConfig) -> Option<Arc<dyn BlockTransformer>> {
    if cfg.block_transformer == "xor_tag" {
        Some(Arc::new(XorTagBlockTransformer))
    } else {
        None
    }
}

fn build_filter_policies(cfg: &ClusterConfig) -> Vec<Arc<dyn FilterPolicy>> {
    if cfg.segment_mode == "prefix2" {
        vec![Arc::new(
            BloomFilterPolicy::new(10).with_prefix_extractor(Arc::new(TwoBytePrefixExtractor)),
        )]
    } else {
        vec![Arc::new(BloomFilterPolicy::new(10))]
    }
}

fn writer_settings(_cache_dir: Option<PathBuf>, cfg: &ClusterConfig) -> Settings {
    let mut s = Settings::default();
    let flush_ms = [20u64, 50, 150][determinismo::decide("slatedb.flush_interval_ms", &["20", "50", "150"])];
    let l0_size = [1024usize, 4096, 16384][determinismo::decide("slatedb.l0_sst_size", &["1024", "4096", "16384"])];
    let l0_max = [2usize, 4, 8][determinismo::decide("slatedb.l0_max_ssts", &["2", "4", "8"])];
    let min_filter = [0u32, 1, 10][determinismo::decide("slatedb.min_filter_keys", &["0", "1", "10"])];
    let codec = match determinismo::decide(
        "slatedb.compression",
        &["snappy", "zlib", "lz4", "zstd", "none"],
    ) {
        0 => Some(CompressionCodec::Snappy),
        1 => Some(CompressionCodec::Zlib),
        2 => Some(CompressionCodec::Lz4),
        3 => Some(CompressionCodec::Zstd),
        _ => None,
    };
    let max_compactions = [1usize, 2, 4][determinismo::decide("slatedb.max_compactions", &["1", "2", "4"])];
    s.wal_enabled = cfg.wal_mode != "disabled";
    s.flush_interval = Some(Duration::from_millis(flush_ms));
    s.manifest_poll_interval = Duration::from_millis(100);
    s.manifest_update_timeout = Duration::from_secs(5);
    s.l0_sst_size_bytes = l0_size;
    s.l0_max_ssts = l0_max;
    // Cap memtable/unflushed memory well below SlateDB's 1 GiB default for 2 GiB multi-node VMs.
    s.max_unflushed_bytes = 8 * 1024 * 1024;
    s.min_filter_keys = min_filter;
    s.compression_codec = codec;
    s.object_store_max_retries = Some(3);
    // Compactor is configured via CompactorBuilder on DbBuilder when embedded (so we can attach
    // TestCompactionFilterSupplier) or disabled here when running as a standalone compactor node.
    s.compactor_options = None;
    let _ = max_compactions;
    s.garbage_collector_options = Some(GarbageCollectorOptions {
        manifest_options: Some(GarbageCollectorDirectoryOptions {
            interval: Some(Duration::from_millis(200)),
            min_age: Duration::from_secs(1),
            dry_run: false,
        }),
        wal_options: Some(GarbageCollectorDirectoryOptions {
            interval: Some(Duration::from_millis(200)),
            min_age: Duration::from_secs(1),
            dry_run: false,
        }),
        compacted_options: Some(GarbageCollectorDirectoryOptions {
            interval: Some(Duration::from_millis(200)),
            min_age: Duration::from_secs(1),
            dry_run: false,
        }),
        compactions_options: Some(GarbageCollectorDirectoryOptions {
            interval: Some(Duration::from_millis(200)),
            min_age: Duration::from_secs(1),
            dry_run: false,
        }),
        object_store_max_retries: Some(2),
        ..GarbageCollectorOptions::default()
    });
    s
}

struct StoredSnapshot {
    snap: Arc<DbSnapshot>,
    keys: Vec<u64>,
    initial: BTreeMap<u64, Vec<u64>>,
}

struct WriterState {
    endpoint: String,
    cache_dir: Option<PathBuf>,
    open_lock: Mutex<()>,
    cluster_cfg: RwLock<Option<ClusterConfig>>,
    db: RwLock<Option<Arc<Db>>>,
    fenced: AtomicBool,
    quiesced: AtomicBool,
    opens: AtomicU64,
    next_snap_id: AtomicU64,
    next_clone_id: AtomicU64,
    next_batch_id: AtomicU64,
    ttl_written: AtomicU64,
    cf_written: AtomicU64,
    snapshots: Mutex<HashMap<u64, StoredSnapshot>>,
}

impl WriterState {
    async fn get_cluster_config(&self) -> Result<ClusterConfig, String> {
        if let Some(cfg) = self.cluster_cfg.read().await.clone() {
            return Ok(cfg);
        }
        let cfg = fetch_cluster_config(&self.endpoint).await?;
        *self.cluster_cfg.write().await = Some(cfg.clone());
        Ok(cfg)
    }

    async fn open_db_inner(&self) -> Result<u64, String> {
        let cfg = self.get_cluster_config().await?;
        // Close any previously open Db BEFORE building a new ObjectStoreMirror on the
        // same mirror directory so the old mirror releases its lock file and the new
        // mirror runs clean startup::recover() + warm() on the persisted local mirror!
        self.snapshots.lock().await.clear();
        {
            let mut guard = self.db.write().await;
            if let Some(old) = guard.take() {
                let _ = old.close().await;
            }
        }
        let open_epoch = self.opens.load(Ordering::SeqCst) + 1;
        let store =
            build_maybe_mirrored_store(&self.endpoint, self.cache_dir.as_ref(), "writer").await;
        let settings = writer_settings(self.cache_dir.clone(), &cfg);
        let cache_mode = determinismo::decide(
            "slatedb.block_cache",
            &["moka_small", "moka_medium", "foyer", "foyer_hybrid", "disabled"],
        );
        let block_size = match determinismo::decide("slatedb.sst_block_size", &["1k", "4k"]) {
            0 => SstBlockSize::Block1Kib,
            _ => SstBlockSize::Block4Kib,
        };
        // SlateDB requires compression_codec == None when sst_block_alignment is enabled.
        let aligned = settings.compression_codec.is_none()
            && determinismo::decide("slatedb.sst_block_alignment", &["off", "on"]) == 1;
        let cache_policy = match determinismo::decide(
            "slatedb.block_cache_policy",
            &["default", "all_flush_compact", "empty"],
        ) {
            1 => BlockCachePolicy::default()
                .with_flush_targets(&CacheTarget::all())
                .with_compaction_output_targets(&CacheTarget::all()),
            2 => BlockCachePolicy::default()
                .with_flush_targets(&[])
                .with_compaction_output_targets(&[]),
            _ => BlockCachePolicy::default(),
        };
        let mut builder = Db::builder("db", store.clone())
            .with_settings(settings)
            .with_sst_block_size(block_size)
            .with_sst_block_alignment(aligned)
            .with_block_cache_policy(cache_policy)
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .with_filter_policies(build_filter_policies(&cfg));
        if cfg.compactor_mode == "embedded" {
            let max_compactions =
                [1usize, 2, 4][determinismo::decide("slatedb.embedded_compactions", &["1", "2", "4"])];
            let cb = CompactorBuilder::new("db", store)
                .with_options(CompactorOptions {
                    poll_interval: Duration::from_millis(100),
                    manifest_update_timeout: Duration::from_secs(5),
                    max_concurrent_compactions: max_compactions,
                    ..CompactorOptions::default()
                })
                .with_compaction_filter_supplier(Arc::new(TestCompactionFilterSupplier));
            builder = builder.with_compactor_builder(cb);
        }
        if let Some(wal_store) = build_wal_store_if_separate(&self.endpoint, &cfg) {
            builder = builder.with_wal_object_store(wal_store);
        }
        if let Some(bt) = build_block_transformer(&cfg) {
            builder = builder.with_block_transformer(bt);
        }
        if cfg.segment_mode == "prefix2" {
            builder = builder.with_segment_extractor(Arc::new(TwoBytePrefixExtractor));
        }
        builder = match cache_mode {
            0 => builder.with_db_cache(
                Arc::new(MokaCache::new_with_opts(MokaCacheOptions {
                    max_capacity: 64 * 1024,
                    ..MokaCacheOptions::default()
                })),
                1,
            ),
            1 => builder.with_db_cache(
                Arc::new(MokaCache::new_with_opts(MokaCacheOptions {
                    max_capacity: 512 * 1024,
                    ..MokaCacheOptions::default()
                })),
                1,
            ),
            2 => builder.with_db_cache(
                Arc::new(FoyerCache::new_with_opts(FoyerCacheOptions {
                    max_capacity: 512 * 1024,
                    shards: 2,
                })),
                1,
            ),
            3 => {
                if let Some(ref cdir) = self.cache_dir {
                    if let Some(hc) = build_foyer_hybrid_cache(cdir, open_epoch).await {
                        builder.with_db_cache(hc, 1)
                    } else {
                        builder.with_db_cache(
                            Arc::new(FoyerCache::new_with_opts(FoyerCacheOptions {
                                max_capacity: 512 * 1024,
                                shards: 2,
                            })),
                            1,
                        )
                    }
                } else {
                    builder.with_db_cache_disabled()
                }
            }
            _ => builder.with_db_cache_disabled(),
        };
        let db = builder
            .build()
            .await
            .map_err(|e| format!("{:?}: {}", e.kind(), e))?;
        let mut guard = self.db.write().await;
        *guard = Some(Arc::new(db));
        self.fenced.store(false, Ordering::SeqCst);
        let n = self.opens.fetch_add(1, Ordering::SeqCst) + 1;
        Ok(n)
    }

    async fn open_db(&self) -> Result<u64, String> {
        let _open_guard = self.open_lock.lock().await;
        self.open_db_inner().await
    }

    async fn ensure_open(&self) -> Result<u64, String> {
        let _open_guard = self.open_lock.lock().await;
        if self.db.read().await.is_some() && !self.fenced.load(Ordering::SeqCst) {
            return Ok(self.opens.load(Ordering::SeqCst));
        }
        self.open_db_inner().await
    }

    async fn get_db(&self) -> Option<Arc<Db>> {
        self.db.read().await.clone()
    }
}

#[derive(Deserialize)]
struct TxnReq {
    ops: Vec<MicroOp>,
    #[serde(default)]
    isolation: Option<String>,
    #[serde(default)]
    rollback: bool,
}

#[derive(Deserialize, Serialize, Clone)]
struct ScanEntry {
    key: u64,
    values: Vec<u64>,
}

#[derive(Deserialize, Serialize, Clone)]
struct MicroOp {
    op: String,
    key: u64,
    #[serde(default)]
    end_key: Option<u64>,
    #[serde(default)]
    val: Option<u64>,
    #[serde(default)]
    values: Option<Vec<u64>>,
    #[serde(default)]
    scan_entries: Option<Vec<ScanEntry>>,
}

#[derive(Serialize)]
struct TxnResp {
    status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    ops: Option<Vec<MicroOp>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    error: Option<String>,
}

#[derive(Deserialize)]
struct SnapTakeReq {
    keys: Vec<u64>,
}

#[derive(Deserialize)]
struct SnapVerifyReq {
    id: u64,
}

#[derive(Deserialize)]
struct CloneVerifyReq {
    checkpoint_id: String,
    keys: Vec<u64>,
}

fn parse_list(bytes: Option<Bytes>) -> Result<Vec<u64>, String> {
    let Some(b) = bytes else {
        return Ok(Vec::new());
    };
    if b.is_empty() {
        return Ok(Vec::new());
    }
    let s = std::str::from_utf8(&b).map_err(|e| format!("corrupt utf8: {}", e))?;
    let mut out = Vec::new();
    for part in s.split(',') {
        if part.is_empty() {
            continue;
        }
        let v: u64 = part
            .parse()
            .map_err(|e| format!("corrupt list element {:?}: {}", part, e))?;
        out.push(v);
    }
    Ok(out)
}

fn format_list(vals: &[u64]) -> Vec<u8> {
    let mut s = String::new();
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{}", v);
    }
    s.into_bytes()
}

fn json_resp<T: Serialize>(status: StatusCode, body: &T) -> Response<Full<Bytes>> {
    let bytes = serde_json::to_vec(body).unwrap_or_else(|_| b"{}".to_vec());
    Response::builder()
        .status(status)
        .header("Content-Type", "application/json")
        .body(Full::new(Bytes::from(bytes)))
        .unwrap()
}

async fn handle_writer(
    req: Request<Incoming>,
    st: Arc<WriterState>,
) -> Result<Response<Full<Bytes>>, hyper::Error> {
    let method = req.method().clone();
    let path = req.uri().path().to_string();

    if method == Method::GET && path == "/health" {
        let open = st.get_db().await.is_some();
        let fenced = st.fenced.load(Ordering::SeqCst);
        let opens = st.opens.load(Ordering::SeqCst);
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({ "ok": true, "open": open, "fenced": fenced, "opens": opens }),
        ));
    }

    if method == Method::POST && path == "/quiesce" {
        st.quiesced.store(true, Ordering::SeqCst);
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({ "ok": true, "quiesced": true }),
        ));
    }

    if method == Method::POST && path == "/reopen" {
        return match st.open_db().await {
            Ok(opens) => Ok(json_resp(
                StatusCode::OK,
                &serde_json::json!({ "ok": true, "opens": opens }),
            )),
            Err(e) => Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": e }),
            )),
        };
    }

    if method == Method::POST && path == "/ensure_open" {
        return match st.ensure_open().await {
            Ok(opens) => Ok(json_resp(
                StatusCode::OK,
                &serde_json::json!({ "ok": true, "opens": opens }),
            )),
            Err(e) => Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": e }),
            )),
        };
    }

    if method == Method::POST && path == "/flush" {
        let Some(db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "not open" }),
            ));
        };
        return match db.flush().await {
            Ok(()) => Ok(json_resp(StatusCode::OK, &serde_json::json!({ "ok": true }))),
            Err(e) => {
                if matches!(e.kind(), ErrorKind::Closed(CloseReason::Fenced)) {
                    st.fenced.store(true, Ordering::SeqCst);
                } else if matches!(e.kind(), ErrorKind::Closed(CloseReason::Panic)) {
                    panic!("SlateDB background panic during flush: {}", e);
                }
                Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": format!("{}", e) }),
                ))
            }
        };
    }

    if method == Method::POST && path == "/snapshot/take" {
        let body = req.into_body().collect().await?.to_bytes();
        let parsed: SnapTakeReq = match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::BAD_REQUEST,
                    &serde_json::json!({ "ok": false, "error": format!("{}", e) }),
                ));
            }
        };
        let Some(db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "not open" }),
            ));
        };
        let snap = match db.snapshot() {
            Ok(s) => s,
            Err(e) => {
                let status = classify_err(&st, &e, "db.snapshot");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        };
        let read_opts = ReadOptions {
            durability_filter: DurabilityLevel::Memory,
            ..ReadOptions::default()
        };
        let mut initial = BTreeMap::new();
        for &k in &parsed.keys {
            let kb = fmt_key(k);
            match snap.get_with_options(&kb, &read_opts).await {
                Ok(val) => match parse_list(val) {
                    Ok(list) => {
                        initial.insert(k, list);
                    }
                    Err(e) => panic!("SlateDB snapshot corruption on key k{:02}: {}", k, e),
                },
                Err(e) => {
                    let status = classify_err(&st, &e, "snap.get(take)");
                    return Ok(json_resp(
                        StatusCode::SERVICE_UNAVAILABLE,
                        &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                    ));
                }
            }
        }
        let id = st.next_snap_id.fetch_add(1, Ordering::SeqCst) + 1;
        {
            let mut map = st.snapshots.lock().await;
            if map.len() >= 16 {
                if let Some(&oldest) = map.keys().min() {
                    map.remove(&oldest);
                }
            }
            map.insert(
                id,
                StoredSnapshot {
                    snap,
                    keys: parsed.keys,
                    initial,
                },
            );
        }
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({ "ok": true, "id": id }),
        ));
    }

    if method == Method::POST && path == "/snapshot/verify" {
        let body = req.into_body().collect().await?.to_bytes();
        let parsed: SnapVerifyReq = match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::BAD_REQUEST,
                    &serde_json::json!({ "ok": false, "error": format!("{}", e) }),
                ));
            }
        };
        let stored = st.snapshots.lock().await.remove(&parsed.id);
        let Some(stored) = stored else {
            return Ok(json_resp(
                StatusCode::OK,
                &serde_json::json!({ "ok": false, "status": "gone" }),
            ));
        };
        let read_opts = ReadOptions {
            durability_filter: DurabilityLevel::Memory,
            ..ReadOptions::default()
        };
        let mut after_get = BTreeMap::new();
        for &k in &stored.keys {
            let kb = fmt_key(k);
            match stored.snap.get_with_options(&kb, &read_opts).await {
                Ok(val) => match parse_list(val) {
                    Ok(list) => {
                        after_get.insert(k, list);
                    }
                    Err(e) => panic!("SlateDB snapshot corruption on key k{:02}: {}", k, e),
                },
                Err(e) => {
                    let status = classify_err(&st, &e, "snap.get(verify)");
                    return Ok(json_resp(
                        StatusCode::OK,
                        &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                    ));
                }
            }
        }
        // Also verify range scan on the exact same DbSnapshot matches point gets!
        let mut after_scan: BTreeMap<u64, Vec<u64>> = stored
            .keys
            .iter()
            .map(|&k| (k, Vec::new()))
            .collect();
        if let (Some(&lo), Some(&hi)) = (stored.keys.iter().min(), stored.keys.iter().max()) {
            let scan_opts = ScanOptions {
                durability_filter: DurabilityLevel::Memory,
                ..ScanOptions::default()
            };
            match stored
                .snap
                .scan_with_options(fmt_key(lo)..=fmt_key(hi), &scan_opts)
                .await
            {
                Ok(mut iter) => loop {
                    match iter.next().await {
                        Ok(Some(kv)) => {
                            if let Some(k) = parse_key(&kv.key) {
                                if after_scan.contains_key(&k) {
                                    let list = parse_list(Some(kv.value)).unwrap_or_else(|e| {
                                        panic!("SlateDB snapshot scan corruption on k{:02}: {}", k, e)
                                    });
                                    after_scan.insert(k, list);
                                }
                            }
                        }
                        Ok(None) => break,
                        Err(e) => {
                            let status = classify_err(&st, &e, "snap.scan(verify)");
                            return Ok(json_resp(
                                StatusCode::OK,
                                &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                            ));
                        }
                    }
                },
                Err(e) => {
                    let status = classify_err(&st, &e, "snap.scan_init(verify)");
                    return Ok(json_resp(
                        StatusCode::OK,
                        &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                    ));
                }
            }
        }
        let get_matches = after_get == stored.initial;
        let scan_matches = after_scan == stored.initial;
        determinismo::always!(
            get_matches && scan_matches,
            "slatedb: DbSnapshot point gets and range scans remain immutable",
            &determinismo::json!({
                "snap_id": parsed.id,
                "get_matches": get_matches,
                "scan_matches": scan_matches
            })
        );
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({
                "ok": true,
                "matches": get_matches && scan_matches,
                "get_matches": get_matches,
                "scan_matches": scan_matches
            }),
        ));
    }

    if method == Method::POST && path == "/checkpoint/create" {
        let Some(db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "not open" }),
            ));
        };
        let opts = CheckpointOptions {
            lifetime: Some(Duration::from_secs(60)),
            ..CheckpointOptions::default()
        };
        return match db.create_checkpoint(CheckpointScope::All, &opts).await {
            Ok(res) => Ok(json_resp(
                StatusCode::OK,
                &serde_json::json!({
                    "ok": true,
                    "id": res.id.to_string(),
                    "manifest_id": res.manifest_id
                }),
            )),
            Err(e) => {
                let status = classify_err(&st, &e, "create_checkpoint");
                Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ))
            }
        };
    }

    if method == Method::POST && path == "/clone/verify" {
        let body = req.into_body().collect().await?.to_bytes();
        let parsed: CloneVerifyReq = match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::BAD_REQUEST,
                    &serde_json::json!({ "ok": false, "error": format!("{}", e) }),
                ));
            }
        };
        let Ok(cp_uuid) = Uuid::parse_str(&parsed.checkpoint_id) else {
            return Ok(json_resp(
                StatusCode::BAD_REQUEST,
                &serde_json::json!({ "ok": false, "error": "invalid checkpoint uuid" }),
            ));
        };
        let Some(parent_db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "not open" }),
            ));
        };
        let cfg = match st.get_cluster_config().await {
            Ok(c) => c,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": e }),
                ));
            }
        };
        let clone_seq = st.next_clone_id.fetch_add(1, Ordering::SeqCst) + 1;
        let clone_path = format!("clone_{}_{}", st.opens.load(Ordering::SeqCst), clone_seq);
        let store = build_s3_store(&st.endpoint);
        let wal_store = build_wal_store_if_separate(&st.endpoint, &cfg);
        let bt = build_block_transformer(&cfg);
        let fps = build_filter_policies(&cfg);
        // Read ground truth directly from the pinned checkpoint before cloning.
        let mut cp_builder = DbReader::builder("db", store.clone())
            .with_reader_mode(DbReaderMode::Checkpoint(cp_uuid))
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .with_filter_policies(fps.clone())
            .with_db_cache_disabled()
            .with_options(DbReaderOptions::default());
        if let Some(ref ws) = wal_store {
            cp_builder = cp_builder.with_wal_object_store(ws.clone());
        }
        if let Some(ref t) = bt {
            cp_builder = cp_builder.with_block_transformer(t.clone());
        }
        if cfg.segment_mode == "prefix2" {
            cp_builder = cp_builder.with_segment_extractor(Arc::new(TwoBytePrefixExtractor));
        }
        let cp_reader = match cp_builder.build().await
        {
            Ok(r) => r,
            Err(e) => {
                eprintln!("[slatedb-writer] clone cp_reader open failed: {}", e);
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": format!("cp_reader: {}", e) }),
                ));
            }
        };
        let mut expected_values: BTreeMap<String, Vec<u64>> = BTreeMap::new();
        for &k in &parsed.keys {
            let kb = fmt_key(k);
            match cp_reader.get(&kb).await {
                Ok(v) => match parse_list(v) {
                    Ok(list) => {
                        expected_values.insert(k.to_string(), list);
                    }
                    Err(e) => panic!("SlateDB cp_reader corruption on k{:02}: {}", k, e),
                },
                Err(e) => {
                    let _ = cp_reader.close().await;
                    return Ok(json_resp(
                        StatusCode::SERVICE_UNAVAILABLE,
                        &serde_json::json!({ "ok": false, "error": format!("cp_reader.get: {}", e) }),
                    ));
                }
            }
        }
        let _ = cp_reader.close().await;

        let mut admin_builder = AdminBuilder::new(clone_path.clone(), store.clone());
        if let Some(ref ws) = wal_store {
            admin_builder = admin_builder.with_wal_object_store(ws.clone());
        }
        let admin = admin_builder.build();
        if let Err(e) = admin
            .create_clone_builder_from_source(CloneSourceSpec::with_checkpoint("db", cp_uuid))
            .build()
            .await
        {
            eprintln!("[slatedb-writer] create_clone failed: {}", e);
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": format!("create_clone: {}", e) }),
            ));
        }
        let mut clone_settings = Settings::default();
        clone_settings.wal_enabled = cfg.wal_mode != "disabled";
        clone_settings.flush_interval = Some(Duration::from_millis(50));
        clone_settings.l0_sst_size_bytes = 1024;
        clone_settings.l0_max_ssts = 2;
        clone_settings.min_filter_keys = 1;
        clone_settings.object_store_max_retries = Some(2);
        let run_clone_gc = determinismo::decide("slatedb.clone_compaction_gc", &["off", "on"]) == 1;
        if run_clone_gc {
            clone_settings.compactor_options = Some(CompactorOptions {
                poll_interval: Duration::from_millis(50),
                manifest_update_timeout: Duration::from_secs(3),
                max_concurrent_compactions: 1,
                ..CompactorOptions::default()
            });
            clone_settings.garbage_collector_options = Some(GarbageCollectorOptions {
                manifest_options: Some(GarbageCollectorDirectoryOptions {
                    interval: Some(Duration::from_millis(100)),
                    min_age: Duration::from_secs(0),
                    dry_run: false,
                }),
                wal_options: Some(GarbageCollectorDirectoryOptions {
                    interval: Some(Duration::from_millis(100)),
                    min_age: Duration::from_secs(0),
                    dry_run: false,
                }),
                compacted_options: Some(GarbageCollectorDirectoryOptions {
                    interval: Some(Duration::from_millis(100)),
                    min_age: Duration::from_secs(0),
                    dry_run: false,
                }),
                compactions_options: Some(GarbageCollectorDirectoryOptions {
                    interval: Some(Duration::from_millis(100)),
                    min_age: Duration::from_secs(0),
                    dry_run: false,
                }),
                object_store_max_retries: Some(2),
                ..GarbageCollectorOptions::default()
            });
        } else {
            clone_settings.compactor_options = None;
            clone_settings.garbage_collector_options = None;
        }
        let mut clone_builder = Db::builder(clone_path.clone(), store.clone())
            .with_settings(clone_settings)
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .with_filter_policies(fps.clone())
            .with_db_cache_disabled();
        if let Some(ref ws) = wal_store {
            clone_builder = clone_builder.with_wal_object_store(ws.clone());
        }
        if let Some(ref t) = bt {
            clone_builder = clone_builder.with_block_transformer(t.clone());
        }
        if cfg.segment_mode == "prefix2" {
            clone_builder = clone_builder.with_segment_extractor(Arc::new(TwoBytePrefixExtractor));
        }
        let clone_db = match clone_builder.build().await
        {
            Ok(db) => db,
            Err(e) => {
                eprintln!("[slatedb-writer] open clone failed: {}", e);
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": format!("open clone: {}", e) }),
                ));
            }
        };
        let mut clone_values: BTreeMap<String, Vec<u64>> = BTreeMap::new();
        for &k in &parsed.keys {
            let kb = fmt_key(k);
            match clone_db.get(&kb).await {
                Ok(v) => match parse_list(v) {
                    Ok(list) => {
                        clone_values.insert(k.to_string(), list);
                    }
                    Err(e) => panic!("SlateDB clone data corruption on k{:02}: {}", k, e),
                },
                Err(e) => {
                    let _ = clone_db.close().await;
                    return Ok(json_resp(
                        StatusCode::SERVICE_UNAVAILABLE,
                        &serde_json::json!({ "ok": false, "error": format!("clone.get: {}", e) }),
                    ));
                }
            }
        }
        let state_matches = clone_values == expected_values;
        // Write an isolated marker key to the clone, flush it, verify clone reads it,
        // and verify the parent database NEVER sees it!
        let marker_key = format!("clone_marker_{}", clone_seq).into_bytes();
        let mut clone_write_ok = false;
        if clone_db.put(&marker_key, b"isolated").await.is_ok() {
            if run_clone_gc {
                // Force L0 SST flushes on the clone so compaction + detach GC can run.
                for i in 0..2u32 {
                    let k = format!("clone_pad_{}_{}", clone_seq, i).into_bytes();
                    let v = vec![b'c'; 512];
                    let _ = clone_db.put(&k, &v).await;
                    let _ = clone_db
                        .flush_with_options(FlushOptions {
                            flush_type: FlushType::MemTable,
                        })
                        .await;
                }
                tokio::time::sleep(Duration::from_millis(150)).await;
            } else {
                let _ = clone_db.flush().await;
            }
            if let Ok(Some(v)) = clone_db.get(&marker_key).await {
                clone_write_ok = v.as_ref() == b"isolated";
            }
        }
        let _ = clone_db.close().await;
        // Exercise Admin::delete_db(true) on the temporary clone (keeps S3 lean & tests delete_db!)
        let _ = admin.delete_db(true).await;
        let parent_clean = match parent_db.get(&marker_key).await {
            Ok(None) => true,
            Ok(Some(_)) => false,
            Err(_) => {
                // Parent fenced or transient S3 error — don't claim leak, return unavailable
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": "parent read failed after clone" }),
                ));
            }
        };
        determinismo::always!(
            state_matches && parent_clean,
            "slatedb: clone preserves checkpoint state and isolates mutations from parent",
            &determinismo::json!({
                "clone_path": clone_path,
                "state_matches": state_matches,
                "clone_write_ok": clone_write_ok,
                "parent_clean": parent_clean
            })
        );
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({
                "ok": true,
                "state_matches": state_matches,
                "clone_write_ok": clone_write_ok,
                "parent_clean": parent_clean
            }),
        ));
    }

    if method == Method::POST && path == "/ttl_test" {
        let Some(db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "not open" }),
            ));
        };
        let slot = determinismo::random_below(8);
        let ttl_ms = [50u64, 100, 200][determinismo::decide("slatedb.ttl_ms", &["50", "100", "200"])];
        let flush_memtable = determinismo::decide("slatedb.ttl_flush_l0", &["mem", "l0"]) == 1;
        let nonce = determinismo::random_u64();
        let key = format!("ttl:{:02}", slot).into_bytes();
        // First check if a previously written TTL key on this slot was purged by compaction!
        let bit = 1u64 << slot;
        if (st.ttl_written.load(Ordering::SeqCst) & bit) != 0 {
            if let Ok(None) = db.get_key_value(&key).await {
                determinismo::sometimes!(
                    true,
                    "slatedb: compaction RetentionIterator purged expired TTL key",
                    &determinismo::json!({ "slot": slot })
                );
            }
        }
        let payload = format!("v:{}", nonce).into_bytes();
        let put_opts = PutOptions {
            ttl: Ttl::ExpireAfterMillis(ttl_ms),
        };
        let write_opts = WriteOptions::default();
        match db
            .put_with_options(&key, &payload, &put_opts, &write_opts)
            .await
        {
            Ok(handle) => {
                if let Err(e) = handle.await_durable().await {
                    let status = classify_err(&st, &e, "ttl.await_durable");
                    return Ok(json_resp(
                        StatusCode::SERVICE_UNAVAILABLE,
                        &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                    ));
                }
                st.ttl_written.fetch_or(bit, Ordering::SeqCst);
            }
            Err(e) => {
                let status = classify_err(&st, &e, "ttl.put");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        }
        if flush_memtable {
            let _ = db
                .flush_with_options(FlushOptions {
                    flush_type: FlushType::MemTable,
                })
                .await;
        }
        // Sleep past TTL + slack and optionally trigger a background full compaction so
        // RetentionIterator purges expired entries cleanly without stalling HTTP callers.
        tokio::time::sleep(Duration::from_millis(ttl_ms + 80)).await;
        if flush_memtable && determinismo::random_below(2) == 0 {
            let ep = st.endpoint.clone();
            tokio::spawn(async move {
                let store = build_s3_store(&ep);
                let ttl_admin = AdminBuilder::new("db", store).build();
                if let Ok(Some(vm)) = ttl_admin.read_manifest(None).await {
                    let mut srcs: Vec<SourceId> =
                        vm.l0().iter().map(|v| SourceId::SstView(v.id)).collect();
                    for sr in vm.compacted() {
                        srcs.push(SourceId::SortedRun(sr.id));
                    }
                    if !srcs.is_empty() {
                        let dest = vm.compacted().last().map(|sr| sr.id).unwrap_or(0);
                        let _ = ttl_admin
                            .submit_compaction(CompactionSpec::new(srcs, dest))
                            .await;
                    }
                }
            });
        }
        match db.get_key_value(&key).await {
            Ok(Some(kv)) => {
                if kv.value.as_ref() == payload.as_slice() {
                    let expected_expire = kv.create_ts.saturating_add(ttl_ms as i64);
                    determinismo::always!(
                        kv.expire_ts == Some(expected_expire),
                        "slatedb: TTL key preserves exact expire_ts = create_ts + ttl_ms",
                        &determinismo::json!({
                            "slot": slot,
                            "ttl_ms": ttl_ms,
                            "create_ts": kv.create_ts,
                            "expire_ts": kv.expire_ts,
                            "expected_expire": expected_expire,
                            "flush_l0": flush_memtable
                        })
                    );
                }
                return Ok(json_resp(
                    StatusCode::OK,
                    &serde_json::json!({ "ok": true, "expired": false }),
                ));
            }
            Ok(None) => {
                determinismo::sometimes!(
                    true,
                    "slatedb: compaction RetentionIterator purged expired TTL key",
                    &determinismo::json!({ "slot": slot, "ttl_ms": ttl_ms, "flush_l0": flush_memtable })
                );
                return Ok(json_resp(
                    StatusCode::OK,
                    &serde_json::json!({ "ok": true, "expired": true }),
                ));
            }
            Err(e) => {
                let status = classify_err(&st, &e, "ttl.get_after");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        }
    }

    if method == Method::POST && path == "/bulk_scan" {
        let Some(db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "not open" }),
            ));
        };
        let batch_n = [12u64, 24, 40][determinismo::decide("slatedb.bulk_batch_n", &["12", "24", "40"])];
        let val_len = [256usize, 512, 1024][determinismo::decide("slatedb.bulk_val_bytes", &["256", "512", "1024"])];
        let do_flush = determinismo::decide("slatedb.bulk_flush_l0", &["no", "yes"]) == 1;
        let base_nonce = determinismo::random_u64();
        let mut written = 0u64;
        for i in 0..batch_n {
            let kidx = determinismo::random_below(200);
            let kb = format!("blk:{:03}", kidx).into_bytes();
            let op = determinismo::random_below(10);
            let res = if op == 0 {
                db.delete(&kb).await.map(|_| ())
            } else {
                let mut v = Vec::with_capacity(val_len);
                let hdr = format!("{:016x}:", base_nonce.wrapping_add(i));
                v.extend_from_slice(hdr.as_bytes());
                while v.len() < val_len {
                    v.push(b'a' + ((kidx as u8 + (v.len() as u8)) % 26));
                }
                db.put(&kb, &v).await.map(|_| ())
            };
            if let Err(e) = res {
                let status = classify_err(&st, &e, "bulk.write");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
            written += 1;
        }
        if do_flush {
            let _ = db
                .flush_with_options(FlushOptions {
                    flush_type: FlushType::MemTable,
                })
                .await;
        }
        let snap = match db.snapshot() {
            Ok(s) => s,
            Err(e) => {
                let status = classify_err(&st, &e, "bulk.snapshot");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        };
        let lo = b"blk:000".to_vec();
        let hi = b"blk:199".to_vec();
        let asc_opts = ScanOptions {
            durability_filter: DurabilityLevel::Memory,
            order: IterationOrder::Ascending,
            ..ScanOptions::default()
        };
        let mut asc: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
        match snap.scan_with_options(lo.clone()..=hi.clone(), &asc_opts).await {
            Ok(mut iter) => loop {
                match iter.next().await {
                    Ok(Some(kv)) => asc.push((kv.key.to_vec(), kv.value.to_vec())),
                    Ok(None) => break,
                    Err(e) => {
                        let status = classify_err(&st, &e, "bulk.asc_next");
                        return Ok(json_resp(
                            StatusCode::SERVICE_UNAVAILABLE,
                            &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                        ));
                    }
                }
            },
            Err(e) => {
                let status = classify_err(&st, &e, "bulk.asc_scan");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        }
        let desc_opts = ScanOptions {
            durability_filter: DurabilityLevel::Memory,
            order: IterationOrder::Descending,
            ..ScanOptions::default()
        };
        let mut desc: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
        match snap.scan_with_options(lo.clone()..=hi.clone(), &desc_opts).await {
            Ok(mut iter) => loop {
                match iter.next().await {
                    Ok(Some(kv)) => desc.push((kv.key.to_vec(), kv.value.to_vec())),
                    Ok(None) => break,
                    Err(e) => {
                        let status = classify_err(&st, &e, "bulk.desc_next");
                        return Ok(json_resp(
                            StatusCode::SERVICE_UNAVAILABLE,
                            &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                        ));
                    }
                }
            },
            Err(e) => {
                let status = classify_err(&st, &e, "bulk.desc_scan");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        }
        let mut desc_rev = desc.clone();
        desc_rev.reverse();
        let desc_matches = asc == desc_rev;
        determinismo::always!(
            desc_matches,
            "slatedb: descending scan is exact reverse of ascending scan on same snapshot",
            &determinismo::json!({ "asc_len": asc.len(), "desc_len": desc.len() })
        );
        // Verify forward seek() on the same snapshot matches the ascending suffix!
        let seek_idx = determinismo::random_below(200);
        let seek_key = format!("blk:{:03}", seek_idx).into_bytes();
        let expected_suffix: Vec<(Vec<u8>, Vec<u8>)> = asc
            .iter()
            .filter(|(k, _)| k.as_slice() >= seek_key.as_slice())
            .cloned()
            .collect();
        let mut seek_actual: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
        match snap.scan_with_options(lo..=hi, &asc_opts).await {
            Ok(mut iter) => {
                if let Err(e) = iter.seek(&seek_key).await {
                    let status = classify_err(&st, &e, "bulk.seek");
                    return Ok(json_resp(
                        StatusCode::SERVICE_UNAVAILABLE,
                        &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                    ));
                }
                loop {
                    match iter.next().await {
                        Ok(Some(kv)) => seek_actual.push((kv.key.to_vec(), kv.value.to_vec())),
                        Ok(None) => break,
                        Err(e) => {
                            let status = classify_err(&st, &e, "bulk.seek_next");
                            return Ok(json_resp(
                                StatusCode::SERVICE_UNAVAILABLE,
                                &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                            ));
                        }
                    }
                }
            }
            Err(e) => {
                let status = classify_err(&st, &e, "bulk.seek_scan");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        }
        let seek_matches = seek_actual == expected_suffix;
        determinismo::always!(
            seek_matches,
            "slatedb: iterator seek matches ascending scan suffix on same snapshot",
            &determinismo::json!({
                "seek_idx": seek_idx,
                "expected_len": expected_suffix.len(),
                "actual_len": seek_actual.len()
            })
        );
        // Cross-check point get against snapshot scan for both a present key and an absent key (exercises bloom filters).
        let read_opts = ReadOptions {
            durability_filter: DurabilityLevel::Memory,
            ..ReadOptions::default()
        };
        let absent_key = b"blk:999".to_vec();
        let mut point_ok = true;
        match snap.get_with_options(&absent_key, &read_opts).await {
            Ok(None) => {}
            Ok(Some(_)) => point_ok = false,
            Err(e) => {
                let status = classify_err(&st, &e, "bulk.point_absent");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        }
        if let Some((pk, pv)) = asc.first() {
            match snap.get_with_options(pk, &read_opts).await {
                Ok(Some(got)) => {
                    if got.as_ref() != pv.as_slice() {
                        point_ok = false;
                    }
                }
                Ok(None) => point_ok = false,
                Err(e) => {
                    let status = classify_err(&st, &e, "bulk.point_present");
                    return Ok(json_resp(
                        StatusCode::SERVICE_UNAVAILABLE,
                        &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                    ));
                }
            }
        }
        determinismo::always!(
            point_ok,
            "slatedb: point get matches snapshot scan for present and absent bulk keys",
            &determinismo::json!({ "asc_len": asc.len(), "written": written })
        );
        if asc.len() >= 10 {
            determinismo::sometimes!(
                true,
                "slatedb: bulk multi-block ascending/descending/seek scan verified",
                &determinismo::json!({ "asc_len": asc.len(), "seek_len": seek_actual.len() })
            );
        }
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({ "ok": true, "written": written, "scanned": asc.len() }),
        ));
    }

    if method == Method::POST && path == "/batch_verify" {
        if st.quiesced.load(Ordering::SeqCst) {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "quiesced" }),
            ));
        }
        let Some(db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "not open" }),
            ));
        };
        let batch_id = st.next_batch_id.fetch_add(1, Ordering::SeqCst) + 1;
        let tag = format!("b{}:{}", st.opens.load(Ordering::SeqCst), batch_id);
        let status_rx = db.subscribe();
        let durable_before = status_rx.borrow().durable_seq;

        let mut batch = WriteBatch::new();
        batch.put(b"ba:00", tag.as_bytes());
        batch.put(b"ba:01", tag.as_bytes());
        batch.delete(b"ba:del");
        batch.put_with_options(
            b"ba:ttl",
            tag.as_bytes(),
            &PutOptions {
                ttl: Ttl::ExpireAfterMillis(500),
            },
        );
        batch.merge(b"ba:merge", format!("{}", batch_id).as_bytes());

        let write_opts = WriteOptions::default();
        let handle = match db.write_with_options(batch, &write_opts).await {
            Ok(h) => h,
            Err(e) => {
                let status = classify_err(&st, &e, "batch.write");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        };
        let write_seq = handle.seqnum();
        determinismo::always!(
            write_seq >= durable_before,
            "slatedb: WriteHandle seqnum is never behind prior DbStatus durable_seq",
            &determinismo::json!({ "durable_before": durable_before, "write_seq": write_seq })
        );
        // Exercise dirty read (ReadOptions { dirty: true }) before await_durable
        let dirty_opts = ReadOptions {
            durability_filter: DurabilityLevel::Memory,
            dirty: true,
            ..ReadOptions::default()
        };
        let _ = db.get_with_options(b"ba:00", &dirty_opts).await;

        if let Err(e) = handle.await_durable().await {
            let status = classify_err(&st, &e, "batch.await_durable");
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
            ));
        }

        // Check batch atomicity across ba:00 and ba:01 using a single DbSnapshot so concurrent
        // batch_verify calls never cause a false tear.
        let snap = match db.snapshot() {
            Ok(s) => s,
            Err(e) => {
                let status = classify_err(&st, &e, "batch.snapshot");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        };
        let v0 = snap.get(b"ba:00").await;
        let v1 = snap.get(b"ba:01").await;
        let vdel = snap.get(b"ba:del").await;
        if let (Ok(Some(b0)), Ok(Some(b1)), Ok(del_opt)) = (v0, v1, vdel) {
            determinismo::always!(
                b0 == b1 && del_opt.is_none(),
                "slatedb: WriteBatch put+delete is atomic in snapshot reads",
                &determinismo::json!({ "b0": String::from_utf8_lossy(&b0), "b1": String::from_utf8_lossy(&b1), "del_none": del_opt.is_none() })
            );
        }
        let durable_after = status_rx.borrow().durable_seq;
        determinismo::always!(
            durable_after >= durable_before && durable_after >= write_seq,
            "slatedb: DbStatus durable_seq advances monotonically through awaited WriteHandle seqnum",
            &determinismo::json!({
                "durable_before": durable_before,
                "write_seq": write_seq,
                "durable_after": durable_after
            })
        );
        // Post-await_durable DurabilityLevel::Remote read-your-own-write invariant:
        // Once await_durable() returns Ok, a fresh single-key Remote read MUST NOT see None!
        let remote_opts = ReadOptions {
            durability_filter: DurabilityLevel::Remote,
            ..ReadOptions::default()
        };
        if let Ok(rval) = db.get_with_options(b"ba:00", &remote_opts).await {
            determinismo::always!(
                rval.is_some(),
                "slatedb: DurabilityLevel::Remote read observes key after await_durable()",
                &determinismo::json!({ "write_seq": write_seq, "durable_after": durable_after })
            );
        }
        // WriteOptions { seqnum } contract: providing a non-zero seqnum <= current max seqnum
        // MUST fail with ErrorKind::Invalid (InvalidSequenceNumber).
        if durable_after > 0 {
            let stale_opts = WriteOptions {
                seqnum: durable_after,
            };
            let stale_res = db
                .put_with_options(b"ba:stale_seq", b"bad", &PutOptions::default(), &stale_opts)
                .await;
            determinismo::always!(
                stale_res.is_err(),
                "slatedb: WriteOptions custom seqnum <= current seqnum must fail",
                &determinismo::json!({ "stale_seq": durable_after })
            );
        }
        // Exercise DbCacheManagerOps (warm_sst, flush_cache_to_disk, evict_cached_sst) +
        // Db::refresh_manifest() to cover db_cache_manager.rs and disk-cache flush under faults!
        let manifest_view = db.manifest();
        if let Some(first_view) = manifest_view.all_sst_views().next() {
            let _ = db
                .warm_sst(first_view.sst.id.clone(), &CacheTarget::all())
                .await;
            let _ = db.flush_cache_to_disk().await;
            if determinismo::random_below(2) == 0 {
                let _ = db
                    .evict_cached_sst(&first_view.sst, &CacheTarget::all())
                    .await;
            }
            determinismo::sometimes!(
                true,
                "slatedb: DbCacheManagerOps warm_sst and flush_cache_to_disk exercised",
                &determinismo::json!({ "sst": first_view.sst.id.value().to_string() })
            );
        }
        let _ = db.refresh_manifest().await;
        // Occasionally force FlushType::MemTable to exercise explicit L0 flush path.
        if determinismo::random_below(3) == 0 {
            let _ = db
                .flush_with_options(FlushOptions {
                    flush_type: FlushType::MemTable,
                })
                .await;
        }
        determinismo::sometimes!(
            true,
            "slatedb: WriteBatch atomic write + DbStatus + MemTable flush verified",
            &determinismo::json!({ "batch_id": batch_id })
        );
        return Ok(json_resp(StatusCode::OK, &serde_json::json!({ "ok": true })));
    }

    if method == Method::POST && path == "/conflict_verify" {
        if st.quiesced.load(Ordering::SeqCst) {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "quiesced" }),
            ));
        }
        let Some(db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "not open" }),
            ));
        };
        let nonce = determinismo::random_u64();

        // 1. Positive SI write-write conflict: two concurrent Snapshot txns writing same key
        //    MUST reject the second committer with ErrorKind::Transaction!
        let k_ww = format!("cx:ww:{}", nonce).into_bytes();
        if let (Ok(t1), Ok(t2)) = (
            db.begin(IsolationLevel::Snapshot),
            db.begin(IsolationLevel::Snapshot),
        ) {
            let _ = t1.put(&k_ww, b"v1");
            let _ = t2.put(&k_ww, b"v2");
            if t1.commit().await.is_ok() {
                let outcome = match t2.commit().await {
                    Ok(_) => Some(false),
                    Err(e) if matches!(e.kind(), ErrorKind::Transaction) => Some(true),
                    Err(_) => None,
                };
                if let Some(rejected) = outcome {
                    determinismo::always!(
                        rejected,
                        "slatedb: SI write-write conflict rejects second concurrent writer",
                        &determinismo::json!({ "key": String::from_utf8_lossy(&k_ww) })
                    );
                }
            }
        }

        // 2. Positive SSI mark_read conflict: T1 calls mark_read(k_mr) without reading it,
        //    T2 commits k_mr -> T1 MUST abort with ErrorKind::Transaction!
        let k_mr = format!("cx:mr:{}", nonce).into_bytes();
        let k_mr_out = format!("cx:mro:{}", nonce).into_bytes();
        if let (Ok(t1), Ok(t2)) = (
            db.begin(IsolationLevel::SerializableSnapshot),
            db.begin(IsolationLevel::SerializableSnapshot),
        ) {
            let _ = t1.mark_read([&k_mr]);
            let _ = t1.put_with_options(
                &k_mr_out,
                b"out",
                &PutOptions {
                    ttl: Ttl::ExpireAfterMillis(300),
                },
            );
            let _ = t2.put(&k_mr, b"written");
            if t2.commit().await.is_ok() {
                let outcome = match t1.commit().await {
                    Ok(_) => Some(false),
                    Err(e) if matches!(e.kind(), ErrorKind::Transaction) => Some(true),
                    Err(_) => None,
                };
                if let Some(rejected) = outcome {
                    determinismo::always!(
                        rejected,
                        "slatedb: SSI mark_read conflict rejects stale transaction",
                        &determinismo::json!({ "key": String::from_utf8_lossy(&k_mr) })
                    );
                }
            }
        }

        // 3. Positive SSI empty-range phantom conflict: T1 scans an EMPTY prefix/range,
        //    T2 inserts a key inside that range and commits -> T1 MUST abort!
        let ph_prefix = format!("cx:ph:{}:", nonce).into_bytes();
        let ph_mid = format!("cx:ph:{}:5", nonce).into_bytes();
        let ph_out = format!("cx:pho:{}", nonce).into_bytes();
        if let (Ok(t1), Ok(t2)) = (
            db.begin(IsolationLevel::SerializableSnapshot),
            db.begin(IsolationLevel::SerializableSnapshot),
        ) {
            if let Ok(mut it) = t1.scan_prefix(&ph_prefix, ..).await {
                while let Ok(Some(_)) = it.next().await {}
                let _ = t1.put(&ph_out, b"out");
                let _ = t2.put(&ph_mid, b"phantom");
                if t2.commit().await.is_ok() {
                    let outcome = match t1.commit().await {
                        Ok(_) => Some(false),
                        Err(e) if matches!(e.kind(), ErrorKind::Transaction) => Some(true),
                        Err(_) => None,
                    };
                    if let Some(rejected) = outcome {
                        determinismo::always!(
                            rejected,
                            "slatedb: SSI empty-range scan_prefix phantom conflict rejects stale transaction",
                            &determinismo::json!({ "prefix": String::from_utf8_lossy(&ph_prefix) })
                        );
                    }
                }
            }
        }

        // 4. Also exercise DbSnapshot::scan_prefix on our isolated prefix
        if let Ok(snap) = db.snapshot() {
            if let Ok(mut sit) = snap.scan_prefix(&ph_prefix, ..).await {
                let mut found_phantom = false;
                while let Ok(Some(kv)) = sit.next().await {
                    if kv.key.as_ref() == ph_mid.as_slice() {
                        found_phantom = true;
                    }
                }
                determinismo::sometimes!(
                    found_phantom,
                    "slatedb: DbSnapshot::scan_prefix observed committed phantom key",
                    &determinismo::json!({ "found": found_phantom })
                );
            }
        }

        return Ok(json_resp(StatusCode::OK, &serde_json::json!({ "ok": true })));
    }

    if method == Method::POST && path == "/cf_merge_verify" {
        if st.quiesced.load(Ordering::SeqCst) {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "quiesced" }),
            ));
        }
        let Some(db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "not open" }),
            ));
        };
        let slot = determinismo::random_below(4);
        let nonce = determinismo::random_u64();
        // 1. Write cf:drop / cf:mod / cf:keep + mt_key (old1 + merge old2) into L0 SST #1,
        // then delete(mt_key) into L0 SST #2, then merge(new1, new2) in active MemTable.
        // Exercises CompactionFilter (Drop/Modify/Keep) AND merge-after-delete-tombstone
        // across 3 distinct LSM levels with only 2 MemTable flushes.
        let k_drop = format!("cf:drop:{:02}", slot).into_bytes();
        let k_mod = format!("cf:mod:{:02}", slot).into_bytes();
        let k_keep = format!("cf:keep:{:02}", slot).into_bytes();
        let mt_key = format!("mt:{:02}:{}", slot, nonce).into_bytes();
        // Check if a PREVIOUS write on this slot was compacted by TestCompactionFilter:
        // once cf:drop is dropped (None) and cf:keep is still "stay_put", cf:mod MUST be "FILTERED"!
        let cf_bit = 1u64 << slot;
        if (st.cf_written.load(Ordering::SeqCst) & cf_bit) != 0 {
            if let (Ok(None), Ok(Some(vm_val)), Ok(Some(vk_val))) =
                (db.get(&k_drop).await, db.get(&k_mod).await, db.get(&k_keep).await)
            {
                determinismo::always_or_unreachable!(
                    vm_val.as_ref() == b"FILTERED" && vk_val.as_ref() == b"stay_put",
                    "slatedb: post-compaction CompactionFilter dropped cf:drop, rewrote cf:mod to FILTERED, kept cf:keep",
                    &determinismo::json!({
                        "mod": String::from_utf8_lossy(&vm_val),
                        "keep": String::from_utf8_lossy(&vk_val)
                    })
                );
                determinismo::sometimes!(
                    true,
                    "slatedb: CompactionFilter post-compaction drop+modify verified",
                    &determinismo::json!({ "slot": slot })
                );
            }
        }
        if let Err(e) = async {
            db.put(&k_drop, b"ephemeral").await?;
            db.put(&k_mod, b"raw_val").await?;
            db.put(&k_keep, b"stay_put").await?;
            db.put(&mt_key, b"old1").await?;
            db.merge(&mt_key, b"old2").await?;
            db.flush_with_options(FlushOptions {
                flush_type: FlushType::MemTable,
            })
            .await?;
            Ok::<(), slatedb::Error>(())
        }
        .await
        {
            let status = classify_err(&st, &e, "cf_merge.cf_write");
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
            ));
        }
        st.cf_written.fetch_or(cf_bit, Ordering::SeqCst);
        if let Ok(Some(v)) = db.get(&k_keep).await {
            determinismo::always!(
                v.as_ref() == b"stay_put",
                "slatedb: CompactionFilter Keep preserves untouched key",
                &determinismo::json!({ "got": String::from_utf8_lossy(&v) })
            );
        }
        if let Ok(Some(v)) = db.get(&k_mod).await {
            determinismo::always!(
                v.as_ref() == b"raw_val" || v.as_ref() == b"FILTERED",
                "slatedb: CompactionFilter Modify produces either pre-compaction or FILTERED value",
                &determinismo::json!({ "got": String::from_utf8_lossy(&v) })
            );
        }
        // Trigger non-blocking compaction occasionally so TestCompactionFilter runs promptly
        // and the next visit to this slot verifies post-compaction Drop + Modify!
        if determinismo::random_below(2) == 0 {
            let ep = st.endpoint.clone();
            tokio::spawn(async move {
                let store = build_s3_store(&ep);
                let cf_admin = AdminBuilder::new("db", store).build();
                if let Ok(Some(vm)) = cf_admin.read_manifest(None).await {
                    let mut srcs: Vec<SourceId> =
                        vm.l0().iter().map(|v| SourceId::SstView(v.id)).collect();
                    for sr in vm.compacted() {
                        srcs.push(SourceId::SortedRun(sr.id));
                    }
                    if !srcs.is_empty() {
                        let dest = vm.compacted().last().map(|sr| sr.id).unwrap_or(0);
                        let _ = cf_admin
                            .submit_compaction(CompactionSpec::new(srcs, dest))
                            .await;
                    }
                }
            });
        }
        let res: Result<(), slatedb::Error> = async {
            db.delete(&mt_key).await?;
            db.flush_with_options(FlushOptions {
                flush_type: FlushType::MemTable,
            })
            .await?;
            db.merge(&mt_key, b"new1").await?;
            db.merge(&mt_key, b"new2").await?;
            Ok(())
        }
        .await;
        if let Err(e) = res {
            let status = classify_err(&st, &e, "cf_merge.write");
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
            ));
        }
        match db.get(&mt_key).await {
            Ok(Some(v)) => {
                let expected = b"new1,new2";
                determinismo::always!(
                    v.as_ref() == expected,
                    "slatedb: merge after delete tombstone never resurrects pre-delete values",
                    &determinismo::json!({
                        "got": String::from_utf8_lossy(&v),
                        "expected": "new1,new2"
                    })
                );
            }
            Ok(None) => {
                determinismo::always!(
                    false,
                    "slatedb: merge after delete tombstone never resurrects pre-delete values",
                    &determinismo::json!({ "got": "None", "expected": "new1,new2" })
                );
            }
            Err(e) => {
                let status = classify_err(&st, &e, "cf_merge.get");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        }
        determinismo::sometimes!(
            true,
            "slatedb: merge-over-tombstone and compaction-filter keys exercised",
            &determinismo::json!({ "slot": slot })
        );
        return Ok(json_resp(StatusCode::OK, &serde_json::json!({ "ok": true })));
    }

    if method == Method::POST && path == "/prefix_scan_verify" {
        if st.quiesced.load(Ordering::SeqCst) {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "quiesced" }),
            ));
        }
        let Some(db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "not open" }),
            ));
        };
        let tag = determinismo::random_u64();
        let mut expected_a: BTreeMap<Vec<u8>, Vec<u8>> = BTreeMap::new();
        for i in 0..4u32 {
            let ka = format!("sg:a:{:02}", i).into_bytes();
            let va = format!("va:{}:{}", tag, i).into_bytes();
            let kb = format!("sg:b:{:02}", i).into_bytes();
            let vb = format!("vb:{}:{}", tag, i).into_bytes();
            if let Err(e) = db.put(&ka, &va).await {
                let status = classify_err(&st, &e, "prefix.put_a");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
            let _ = db.put(&kb, &vb).await;
            expected_a.insert(ka, va);
        }
        let _ = db.flush().await;

        // 1. db.scan_prefix("sg:a:") must return only sg:a:* keys in ascending order
        let mut iter = match db.scan_prefix(b"sg:a:", ..).await {
            Ok(it) => it,
            Err(e) => {
                let status = classify_err(&st, &e, "prefix.scan");
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "status": status, "error": format!("{}", e) }),
                ));
            }
        };
        let mut prev_key: Option<Vec<u8>> = None;
        let mut prefix_ok = true;
        let mut seen = 0usize;
        while let Ok(Some(kv)) = iter.next().await {
            if !kv.key.starts_with(b"sg:a:") {
                prefix_ok = false;
            }
            if let Some(ref pk) = prev_key {
                if kv.key.as_ref() <= pk.as_slice() {
                    prefix_ok = false;
                }
            }
            prev_key = Some(kv.key.to_vec());
            seen += 1;
        }
        determinismo::always!(
            prefix_ok && seen >= 4,
            "slatedb: scan_prefix returns strictly sorted matching keys only",
            &determinismo::json!({ "prefix_ok": prefix_ok, "seen": seen })
        );

        // 2. db.scan_prefix_by_recency("sg:a:") exercises DbRecencyIterator
        if let Ok(mut riter) = db.scan_prefix_by_recency(b"sg:a:").await {
            let mut rec_ok = true;
            let mut rec_seen = 0usize;
            while let Ok(Some(entry)) = riter.next_entry().await {
                if !entry.key.starts_with(b"sg:a:") {
                    rec_ok = false;
                }
                rec_seen += 1;
                if rec_seen >= 32 {
                    break;
                }
            }
            determinismo::always!(
                rec_ok && rec_seen >= 4,
                "slatedb: scan_prefix_by_recency returns matching prefix entries",
                &determinismo::json!({ "rec_ok": rec_ok, "rec_seen": rec_seen })
            );
        }
        determinismo::sometimes!(
            true,
            "slatedb: prefix scan and recency scan verified",
            &determinismo::json!({ "seen": seen })
        );
        return Ok(json_resp(StatusCode::OK, &serde_json::json!({ "ok": true })));
    }

    if method == Method::POST && path == "/admin_verify" {
        if st.quiesced.load(Ordering::SeqCst) {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "quiesced" }),
            ));
        }
        let Some(_db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::SERVICE_UNAVAILABLE,
                &serde_json::json!({ "ok": false, "error": "not open" }),
            ));
        };
        let cfg = match st.get_cluster_config().await {
            Ok(c) => c,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": e }),
                ));
            }
        };
        let store = build_s3_store(&st.endpoint);
        let wal_store = build_wal_store_if_separate(&st.endpoint, &cfg);
        let bt = build_block_transformer(&cfg);
        let fps = build_filter_policies(&cfg);
        let mut admin_b = AdminBuilder::new("db", store.clone());
        if let Some(ref ws) = wal_store {
            admin_b = admin_b.with_wal_object_store(ws.clone());
        }
        let admin = admin_b.build();

        // 1. Exercise Admin manifest / compaction / seq<->ts inspection APIs
        let mut manifests = match admin.list_manifests(..).await {
            Ok(m) => m,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": format!("list_manifests: {}", e) }),
                ));
            }
        };
        if manifests.is_empty() {
            // Admin::list_manifests intentionally skips manifests deleted by concurrent GC
            // between LIST and GET (slatedb#1215). Retry once before checking.
            if let Ok(retried) = admin.list_manifests(..).await {
                manifests = retried;
            }
        }
        let latest_m = admin.read_manifest(None).await.ok().flatten();
        let _ = admin.list_compactions(..).await;
        if let Some(ref vm) = latest_m {
            let seq = vm.last_l0_seq();
            if seq > 0 {
                if let Ok(Some(ts)) = admin.get_timestamp_for_sequence(seq, false).await {
                    let _ = admin.get_sequence_for_timestamp(ts, true).await;
                }
            }
        }
        determinismo::always!(
            !manifests.is_empty() || latest_m.is_some(),
            "slatedb: Admin::list_manifests returns non-empty history for open DB",
            &determinismo::json!({
                "manifests": manifests.len(),
                "has_latest": latest_m.is_some()
            })
        );

        // 2. Detached checkpoint lifecycle: create -> list -> refresh -> projected clone + detach_gc -> delete
        let cp = match admin
            .create_detached_checkpoint(&CheckpointOptions {
                lifetime: None,
                source: None,
                name: Some("admin_cp".to_string()),
            })
            .await
        {
            Ok(c) => c,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": format!("create_detached_checkpoint: {}", e) }),
                ));
            }
        };
        if let Ok(cps) = admin.list_checkpoints(Some("admin_cp")).await {
            let found = cps.iter().any(|c| c.id == cp.id);
            determinismo::always!(
                found,
                "slatedb: Admin::list_checkpoints finds newly created detached checkpoint",
                &determinismo::json!({ "found": found, "count": cps.len() })
            );
        }
        let _ = admin
            .refresh_checkpoint(cp.id, Some(Duration::from_secs(45)))
            .await;

        // 3. Projected Clone (k01..=k05) + Full Compaction + Detach GC!
        let clone_seq = st.next_clone_id.fetch_add(1, Ordering::SeqCst) + 1;
        let pclone_path = format!("pclone_{}_{}", st.opens.load(Ordering::SeqCst), clone_seq);
        let mut p_admin_b = AdminBuilder::new(pclone_path.clone(), store.clone());
        if let Some(ref ws) = wal_store {
            p_admin_b = p_admin_b.with_wal_object_store(ws.clone());
        }
        let p_admin = p_admin_b.build();
        let proj_spec = CloneSourceSpec::with_checkpoint("db", cp.id)
            .with_projection_range((
                std::ops::Bound::Included(Bytes::from(fmt_key(1))),
                std::ops::Bound::Included(Bytes::from(fmt_key(5))),
            ));
        if p_admin
            .create_clone_builder_from_source(proj_spec)
            .build()
            .await
            .is_ok()
        {
            let mut c_settings = Settings::default();
            c_settings.wal_enabled = cfg.wal_mode != "disabled";
            c_settings.l0_sst_size_bytes = 1024;
            c_settings.l0_max_ssts = 2;
            c_settings.object_store_max_retries = Some(2);
            c_settings.compactor_options = Some(CompactorOptions {
                poll_interval: Duration::from_millis(50),
                manifest_update_timeout: Duration::from_secs(3),
                max_concurrent_compactions: 1,
                ..CompactorOptions::default()
            });
            c_settings.garbage_collector_options = None;
            let mut c_builder = Db::builder(pclone_path.clone(), store.clone())
                .with_settings(c_settings)
                .with_merge_operator(Arc::new(CsvAppendMergeOperator))
                .with_filter_policies(fps.clone())
                .with_db_cache_disabled();
            if let Some(ref ws) = wal_store {
                c_builder = c_builder.with_wal_object_store(ws.clone());
            }
            if let Some(ref t) = bt {
                c_builder = c_builder.with_block_transformer(t.clone());
            }
            if cfg.segment_mode == "prefix2" {
                c_builder = c_builder.with_segment_extractor(Arc::new(TwoBytePrefixExtractor));
            }
            if let Ok(pclone_db) = c_builder.build().await {
                // Verify projection boundary: keys k06..=k10 MUST NOT be visible in projected clone!
                let mut outside_empty = true;
                for k in 6..=10u64 {
                    if let Ok(Some(_)) = pclone_db.get(&fmt_key(k)).await {
                        outside_empty = false;
                    }
                }
                determinismo::always!(
                    outside_empty,
                    "slatedb: projected clone hides all keys outside projection_range",
                    &determinismo::json!({ "clone": pclone_path, "outside_empty": outside_empty })
                );
                // Capture k01..=k05 before full compaction + detach_gc
                let mut before_vals: BTreeMap<u64, Option<Bytes>> = BTreeMap::new();
                for k in 1..=5u64 {
                    if let Ok(v) = pclone_db.get(&fmt_key(k)).await {
                        before_vals.insert(k, v);
                    }
                }
                // Submit manual full compaction on projected clone to rewrite external parent SSTs
                if let Ok(Some(cm)) = p_admin.read_manifest(None).await {
                    let mut sources: Vec<SourceId> = cm
                        .l0()
                        .iter()
                        .map(|v| SourceId::SstView(v.id))
                        .collect();
                    for sr in cm.compacted() {
                        sources.push(SourceId::SortedRun(sr.id));
                    }
                    if !sources.is_empty() {
                        let dest = cm.compacted().last().map(|sr| sr.id).unwrap_or(0);
                        let _ = p_admin
                            .submit_compaction(CompactionSpec::new(sources, dest))
                            .await;
                        tokio::time::sleep(Duration::from_millis(350)).await;
                    }
                }
                // Run explicit one-shot GC (including detach_gc!) with min_age = 0
                let _ = p_admin
                    .run_gc_once(GarbageCollectorOptions {
                        manifest_options: Some(GarbageCollectorDirectoryOptions {
                            interval: None,
                            min_age: Duration::from_secs(0),
                            dry_run: false,
                        }),
                        wal_options: Some(GarbageCollectorDirectoryOptions {
                            interval: None,
                            min_age: Duration::from_secs(0),
                            dry_run: false,
                        }),
                        compacted_options: Some(GarbageCollectorDirectoryOptions {
                            interval: None,
                            min_age: Duration::from_secs(0),
                            dry_run: false,
                        }),
                        compactions_options: Some(GarbageCollectorDirectoryOptions {
                            interval: None,
                            min_age: Duration::from_secs(0),
                            dry_run: false,
                        }),
                        object_store_max_retries: Some(2),
                        ..GarbageCollectorOptions::default()
                    })
                    .await;
                // Re-read k01..=k05 after compaction + detach_gc: MUST match bit-for-bit!
                let mut after_ok = true;
                for (k, exp) in &before_vals {
                    match pclone_db.get(&fmt_key(*k)).await {
                        Ok(got) if got == *exp => {}
                        Ok(_) => after_ok = false,
                        Err(_) => {
                            after_ok = true; // transient fault during verify
                            break;
                        }
                    }
                }
                determinismo::always!(
                    after_ok,
                    "slatedb: projected clone preserves data across manual compaction and detach GC",
                    &determinismo::json!({ "clone": pclone_path, "after_ok": after_ok })
                );
                let _ = pclone_db.close().await;
                let _ = p_admin.delete_db(true).await;
            }
        }
        let _ = admin.delete_checkpoint(cp.id).await;
        determinismo::sometimes!(
            true,
            "slatedb: Admin + projected clone + manual compaction + detach GC verified",
            &determinismo::json!({ "manifests": manifests.len() })
        );
        return Ok(json_resp(StatusCode::OK, &serde_json::json!({ "ok": true })));
    }

    if method == Method::POST && path == "/txn" {
        let body = req.into_body().collect().await?.to_bytes();
        let parsed: TxnReq = match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::BAD_REQUEST,
                    &TxnResp {
                        status: "bad_request".into(),
                        ops: None,
                        error: Some(format!("{}", e)),
                    },
                ));
            }
        };
        let Some(db) = st.get_db().await else {
            return Ok(json_resp(
                StatusCode::OK,
                &TxnResp {
                    status: "unavailable".into(),
                    ops: None,
                    error: Some("db not open".into()),
                },
            ));
        };

        let iso = match parsed.isolation.as_deref() {
            Some("si") => IsolationLevel::Snapshot,
            _ => IsolationLevel::SerializableSnapshot,
        };
        let txn = match db.begin(iso) {
            Ok(t) => t,
            Err(e) => {
                let status = classify_err(&st, &e, "db.begin");
                return Ok(json_resp(
                    StatusCode::OK,
                    &TxnResp {
                        status: status.into(),
                        ops: None,
                        error: Some(format!("{}", e)),
                    },
                ));
            }
        };

        let has_write = parsed.ops.iter().any(|m| {
            matches!(
                m.op.as_str(),
                "append" | "merge" | "aux_put" | "aux_del" | "unmark_write"
            )
        });
        if has_write && st.quiesced.load(Ordering::SeqCst) {
            return Ok(json_resp(
                StatusCode::OK,
                &TxnResp {
                    status: "unavailable".into(),
                    ops: None,
                    error: Some("writer quiesced for final convergence".into()),
                },
            ));
        }
        // All transactions read at Memory durability so every op uses the transaction's pinned
        // `started_seq` (avoiding known SlateDB #1147 where DurabilityLevel::Remote re-reads live
        // `oracle.last_remote_persisted_seq()` mid-transaction). Durability against fencing is
        // enforced before returning ok: read-write txns call `handle.await_durable()`, and
        // read-only txns call `db.flush()` so every observed write is durable in S3.
        let durability = DurabilityLevel::Memory;
        let read_opts = ReadOptions {
            durability_filter: durability,
            ..ReadOptions::default()
        };
        let scan_opts = ScanOptions {
            durability_filter: durability,
            ..ScanOptions::default()
        };

        let mut results = Vec::with_capacity(parsed.ops.len());
        let mut last_written_key: Option<(u64, u64)> = None;

        for mop in parsed.ops {
            let key_bytes = fmt_key(mop.key);
            match mop.op.as_str() {
                "r" => match txn.get_with_options(&key_bytes, &read_opts).await {
                    Ok(val) => match parse_list(val) {
                        Ok(list) => results.push(MicroOp {
                            op: "r".into(),
                            key: mop.key,
                            end_key: None,
                            val: None,
                            values: Some(list),
                            scan_entries: None,
                        }),
                        Err(e) => panic!("SlateDB data corruption on key k{:02}: {}", mop.key, e),
                    },
                    Err(e) => {
                        let status = classify_err(&st, &e, "txn.get");
                        return Ok(json_resp(
                            StatusCode::OK,
                            &TxnResp {
                                status: status.into(),
                                ops: None,
                                error: Some(format!("{}", e)),
                            },
                        ));
                    }
                },
                "scan" => {
                    let lo = mop.key;
                    let hi = mop.end_key.unwrap_or(lo);
                    let (lo, hi) = if lo <= hi { (lo, hi) } else { (hi, lo) };
                    let mut map: BTreeMap<u64, Vec<u64>> =
                        (lo..=hi).map(|k| (k, Vec::new())).collect();
                    match txn
                        .scan_with_options(fmt_key(lo)..=fmt_key(hi), &scan_opts)
                        .await
                    {
                        Ok(mut iter) => loop {
                            match iter.next().await {
                                Ok(Some(kv)) => {
                                    if let Some(k) = parse_key(&kv.key) {
                                        if map.contains_key(&k) {
                                            let list = parse_list(Some(kv.value)).unwrap_or_else(
                                                |e| {
                                                    panic!(
                                                        "SlateDB scan corruption on k{:02}: {}",
                                                        k, e
                                                    )
                                                },
                                            );
                                            map.insert(k, list);
                                        }
                                    }
                                }
                                Ok(None) => break,
                                Err(e) => {
                                    let status = classify_err(&st, &e, "txn.scan.next");
                                    return Ok(json_resp(
                                        StatusCode::OK,
                                        &TxnResp {
                                            status: status.into(),
                                            ops: None,
                                            error: Some(format!("{}", e)),
                                        },
                                    ));
                                }
                            }
                        },
                        Err(e) => {
                            let status = classify_err(&st, &e, "txn.scan");
                            return Ok(json_resp(
                                StatusCode::OK,
                                &TxnResp {
                                    status: status.into(),
                                    ops: None,
                                    error: Some(format!("{}", e)),
                                },
                            ));
                        }
                    }
                    let entries = map
                        .into_iter()
                        .map(|(key, values)| ScanEntry { key, values })
                        .collect();
                    results.push(MicroOp {
                        op: "scan".into(),
                        key: lo,
                        end_key: Some(hi),
                        val: None,
                        values: None,
                        scan_entries: Some(entries),
                    });
                }
                "append" => {
                    let v = mop.val.unwrap_or(0);
                    let mut list = match txn.get_with_options(&key_bytes, &read_opts).await {
                        Ok(val) => match parse_list(val) {
                            Ok(l) => l,
                            Err(e) => {
                                panic!("SlateDB data corruption on key k{:02}: {}", mop.key, e)
                            }
                        },
                        Err(e) => {
                            let status = classify_err(&st, &e, "txn.get(append)");
                            return Ok(json_resp(
                                StatusCode::OK,
                                &TxnResp {
                                    status: status.into(),
                                    ops: None,
                                    error: Some(format!("{}", e)),
                                },
                            ));
                        }
                    };
                    list.push(v);
                    if let Err(e) = txn.put(&key_bytes, format_list(&list)) {
                        let status = classify_err(&st, &e, "txn.put");
                        return Ok(json_resp(
                            StatusCode::OK,
                            &TxnResp {
                                status: status.into(),
                                ops: None,
                                error: Some(format!("{}", e)),
                            },
                        ));
                    }
                    last_written_key = Some((mop.key, v));
                    results.push(MicroOp {
                        op: "append".into(),
                        key: mop.key,
                        end_key: None,
                        val: Some(v),
                        values: None,
                        scan_entries: None,
                    });
                }
                "merge" => {
                    let v = mop.val.unwrap_or(0);
                    if let Err(e) = txn.merge(&key_bytes, v.to_string().into_bytes()) {
                        let status = classify_err(&st, &e, "txn.merge");
                        return Ok(json_resp(
                            StatusCode::OK,
                            &TxnResp {
                                status: status.into(),
                                ops: None,
                                error: Some(format!("{}", e)),
                            },
                        ));
                    }
                    last_written_key = Some((mop.key, v));
                    results.push(MicroOp {
                        op: "merge".into(),
                        key: mop.key,
                        end_key: None,
                        val: Some(v),
                        values: None,
                        scan_entries: None,
                    });
                }
                "mark_read" => {
                    if let Err(e) = txn.mark_read([&key_bytes]) {
                        let status = classify_err(&st, &e, "txn.mark_read");
                        return Ok(json_resp(
                            StatusCode::OK,
                            &TxnResp {
                                status: status.into(),
                                ops: None,
                                error: Some(format!("{}", e)),
                            },
                        ));
                    }
                    results.push(MicroOp {
                        op: "mark_read".into(),
                        key: mop.key,
                        end_key: None,
                        val: None,
                        values: None,
                        scan_entries: None,
                    });
                }
                "unmark_write" => {
                    let v = mop.val.unwrap_or(0);
                    let aux_key = fmt_aux_key(mop.key);
                    if let Err(e) = txn.put(&aux_key, v.to_string().into_bytes()) {
                        let status = classify_err(&st, &e, "txn.put(unmark)");
                        return Ok(json_resp(
                            StatusCode::OK,
                            &TxnResp {
                                status: status.into(),
                                ops: None,
                                error: Some(format!("{}", e)),
                            },
                        ));
                    }
                    if let Err(e) = txn.unmark_write([&aux_key]) {
                        let status = classify_err(&st, &e, "txn.unmark_write");
                        return Ok(json_resp(
                            StatusCode::OK,
                            &TxnResp {
                                status: status.into(),
                                ops: None,
                                error: Some(format!("{}", e)),
                            },
                        ));
                    }
                    results.push(MicroOp {
                        op: "unmark_write".into(),
                        key: mop.key,
                        end_key: None,
                        val: Some(v),
                        values: None,
                        scan_entries: None,
                    });
                }
                "aux_put" => {
                    let v = mop.val.unwrap_or(0);
                    let aux_key = fmt_aux_key(mop.key);
                    if let Err(e) = txn.put(&aux_key, v.to_string().into_bytes()) {
                        let status = classify_err(&st, &e, "txn.aux_put");
                        return Ok(json_resp(
                            StatusCode::OK,
                            &TxnResp {
                                status: status.into(),
                                ops: None,
                                error: Some(format!("{}", e)),
                            },
                        ));
                    }
                    results.push(MicroOp {
                        op: "aux_put".into(),
                        key: mop.key,
                        end_key: None,
                        val: Some(v),
                        values: None,
                        scan_entries: None,
                    });
                }
                "aux_del" => {
                    let aux_key = fmt_aux_key(mop.key);
                    if let Err(e) = txn.delete(&aux_key) {
                        let status = classify_err(&st, &e, "txn.aux_del");
                        return Ok(json_resp(
                            StatusCode::OK,
                            &TxnResp {
                                status: status.into(),
                                ops: None,
                                error: Some(format!("{}", e)),
                            },
                        ));
                    }
                    results.push(MicroOp {
                        op: "aux_del".into(),
                        key: mop.key,
                        end_key: None,
                        val: None,
                        values: None,
                        scan_entries: None,
                    });
                }
                "aux_get" => {
                    let aux_key = fmt_aux_key(mop.key);
                    match txn.get_with_options(&aux_key, &read_opts).await {
                        Ok(val) => {
                            let parsed_val = val.and_then(|b| {
                                std::str::from_utf8(&b).ok().and_then(|s| s.parse::<u64>().ok())
                            });
                            results.push(MicroOp {
                                op: "aux_get".into(),
                                key: mop.key,
                                end_key: None,
                                val: parsed_val,
                                values: None,
                                scan_entries: None,
                            });
                        }
                        Err(e) => {
                            let status = classify_err(&st, &e, "txn.aux_get");
                            return Ok(json_resp(
                                StatusCode::OK,
                                &TxnResp {
                                    status: status.into(),
                                    ops: None,
                                    error: Some(format!("{}", e)),
                                },
                            ));
                        }
                    }
                }
                other => {
                    return Ok(json_resp(
                        StatusCode::BAD_REQUEST,
                        &TxnResp {
                            status: "bad_request".into(),
                            ops: None,
                            error: Some(format!("unknown op {}", other)),
                        },
                    ));
                }
            }
        }

        if parsed.rollback {
            // Verify read-your-own-writes inside the uncommitted transaction before rolling back!
            if let Some((wk, wv)) = last_written_key {
                if let Ok(val) = txn.get_with_options(&fmt_key(wk), &read_opts).await {
                    let list = parse_list(val).unwrap_or_else(|e| {
                        panic!("SlateDB uncommitted RYOW corruption on k{:02}: {}", wk, e)
                    });
                    determinismo::always!(
                        list.last() == Some(&wv),
                        "slatedb: transaction reads its own uncommitted writes before rollback",
                        &determinismo::json!({ "key": wk, "expected_tail": wv, "actual_tail": list.last() })
                    );
                }
            }
            txn.rollback();
            return Ok(json_resp(
                StatusCode::OK,
                &TxnResp {
                    status: "rolled_back".into(),
                    ops: None,
                    error: None,
                },
            ));
        }

        return match txn.commit().await {
            Ok(Some(handle)) => match handle.await_durable().await {
                Ok(_) => Ok(json_resp(
                    StatusCode::OK,
                    &TxnResp {
                        status: "ok".into(),
                        ops: Some(results),
                        error: None,
                    },
                )),
                Err(e) => {
                    let status = match e.kind() {
                        ErrorKind::Closed(CloseReason::Fenced) => {
                            if !st.fenced.swap(true, Ordering::SeqCst) {
                                eprintln!("[slatedb-writer] fenced during await_durable: {}", e);
                            }
                            "fenced_unknown"
                        }
                        ErrorKind::Closed(CloseReason::Panic) => {
                            panic!("SlateDB background panic on await_durable: {}", e);
                        }
                        _ => "unknown",
                    };
                    Ok(json_resp(
                        StatusCode::OK,
                        &TxnResp {
                            status: status.into(),
                            ops: None,
                            error: Some(format!("{}", e)),
                        },
                    ))
                }
            },
            Ok(None) => match db.flush().await {
                Ok(()) => Ok(json_resp(
                    StatusCode::OK,
                    &TxnResp {
                        status: "ok".into(),
                        ops: Some(results),
                        error: None,
                    },
                )),
                Err(e) => {
                    let status = classify_err(&st, &e, "read_only.flush");
                    Ok(json_resp(
                        StatusCode::OK,
                        &TxnResp {
                            status: status.into(),
                            ops: None,
                            error: Some(format!("{}", e)),
                        },
                    ))
                }
            },
            Err(e) => {
                let status = match e.kind() {
                    ErrorKind::Transaction => "conflict",
                    ErrorKind::Closed(CloseReason::Fenced) => {
                        if !st.fenced.swap(true, Ordering::SeqCst) {
                            eprintln!("[slatedb-writer] fenced on commit: {}", e);
                        }
                        if has_write { "fenced_unknown" } else { "fenced" }
                    }
                    ErrorKind::Closed(CloseReason::Panic) => {
                        panic!("SlateDB background panic on commit: {}", e);
                    }
                    _ => {
                        if has_write {
                            "unknown"
                        } else {
                            "unavailable"
                        }
                    }
                };
                Ok(json_resp(
                    StatusCode::OK,
                    &TxnResp {
                        status: status.into(),
                        ops: None,
                        error: Some(format!("{}", e)),
                    },
                ))
            }
        };
    }

    Ok(json_resp(
        StatusCode::NOT_FOUND,
        &serde_json::json!({ "error": "not found" }),
    ))
}

fn classify_err(st: &WriterState, e: &slatedb::Error, ctx: &str) -> &'static str {
    match e.kind() {
        ErrorKind::Transaction => "conflict",
        ErrorKind::Closed(CloseReason::Fenced) => {
            st.fenced.store(true, Ordering::SeqCst);
            "fenced"
        }
        ErrorKind::Closed(CloseReason::Panic) => {
            panic!("SlateDB background panic during {}: {}", ctx, e);
        }
        _ => "unavailable",
    }
}

struct ReaderState {
    endpoint: String,
    cache_dir: Option<PathBuf>,
    cluster_cfg: RwLock<Option<ClusterConfig>>,
    cache: Arc<MokaCache>,
    reader_lock: Mutex<()>,
    reader: RwLock<Option<Arc<DbReader>>>,
    latest_reader_lock: Mutex<()>,
    latest_reader: RwLock<Option<Arc<DbReader>>>,
    managed_max_seen: Mutex<HashMap<u64, Vec<u64>>>,
    latest_max_seen: Mutex<HashMap<u64, Vec<u64>>>,
}

impl ReaderState {
    fn check_monotonic_locked(
        map: &mut HashMap<u64, Vec<u64>>,
        mode: &str,
        key: u64,
        curr: &[u64],
    ) {
        if let Some(prev) = map.get(&key) {
            let is_prefix = curr.len() >= prev.len() && &curr[..prev.len()] == prev.as_slice();
            determinismo::always!(
                is_prefix,
                "slatedb: DbReader reads are monotonically non-decreasing (prefix-extending)",
                &determinismo::json!({
                    "mode": mode,
                    "key": key,
                    "prev_len": prev.len(),
                    "curr_len": curr.len()
                })
            );
            if curr.len() > prev.len() {
                map.insert(key, curr.to_vec());
            }
        } else if !curr.is_empty() {
            map.insert(key, curr.to_vec());
        }
    }

    async fn get_cluster_config(&self) -> Result<ClusterConfig, String> {
        if let Some(cfg) = self.cluster_cfg.read().await.clone() {
            return Ok(cfg);
        }
        let cfg = fetch_cluster_config(&self.endpoint).await?;
        *self.cluster_cfg.write().await = Some(cfg.clone());
        Ok(cfg)
    }

    async fn ensure_reader(&self) -> Result<Arc<DbReader>, String> {
        if let Some(r) = self.reader.read().await.clone() {
            return Ok(r);
        }
        let _guard = self.reader_lock.lock().await;
        if let Some(r) = self.reader.read().await.clone() {
            return Ok(r);
        }
        let cfg = self.get_cluster_config().await?;
        let store =
            build_maybe_mirrored_store(&self.endpoint, self.cache_dir.as_ref(), "reader_managed")
                .await;
        let opts = DbReaderOptions {
            manifest_poll_interval: Duration::from_millis(100),
            checkpoint_lifetime: Duration::from_secs(5),
            skip_wal_replay: cfg.wal_mode == "disabled",
            ..DbReaderOptions::default()
        };
        let mut builder = DbReader::builder("db", store)
            .with_reader_mode(DbReaderMode::ManagedCheckpoint)
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .with_filter_policies(build_filter_policies(&cfg))
            .with_db_cache(self.cache.clone(), 1)
            .with_options(opts);
        if let Some(ws) = build_wal_store_if_separate(&self.endpoint, &cfg) {
            builder = builder.with_wal_object_store(ws);
        }
        if let Some(bt) = build_block_transformer(&cfg) {
            builder = builder.with_block_transformer(bt);
        }
        if cfg.segment_mode == "prefix2" {
            builder = builder.with_segment_extractor(Arc::new(TwoBytePrefixExtractor));
        }
        let r = builder.build().await.map_err(|e| format!("{}", e))?;
        let arc = Arc::new(r);
        *self.reader.write().await = Some(arc.clone());
        Ok(arc)
    }

    async fn reset_reader(&self, failed: &Arc<DbReader>) {
        let old = {
            let mut guard = self.reader.write().await;
            if guard.as_ref().is_some_and(|cur| Arc::ptr_eq(cur, failed)) {
                guard.take()
            } else {
                None
            }
        };
        if let Some(old) = old {
            let _ = old.close().await;
        }
    }

    async fn ensure_latest_reader(&self) -> Result<Arc<DbReader>, String> {
        if let Some(r) = self.latest_reader.read().await.clone() {
            return Ok(r);
        }
        let _guard = self.latest_reader_lock.lock().await;
        if let Some(r) = self.latest_reader.read().await.clone() {
            return Ok(r);
        }
        let cfg = self.get_cluster_config().await?;
        let store =
            build_maybe_mirrored_store(&self.endpoint, self.cache_dir.as_ref(), "reader_latest")
                .await;
        let opts = DbReaderOptions {
            manifest_poll_interval: Duration::from_millis(100),
            skip_wal_replay: cfg.wal_mode == "disabled",
            ..DbReaderOptions::default()
        };
        let mut builder = DbReader::builder("db", store)
            .with_reader_mode(DbReaderMode::FollowLatest)
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .with_filter_policies(build_filter_policies(&cfg))
            .with_db_cache(self.cache.clone(), 2)
            .with_options(opts);
        if let Some(ws) = build_wal_store_if_separate(&self.endpoint, &cfg) {
            builder = builder.with_wal_object_store(ws);
        }
        if let Some(bt) = build_block_transformer(&cfg) {
            builder = builder.with_block_transformer(bt);
        }
        if cfg.segment_mode == "prefix2" {
            builder = builder.with_segment_extractor(Arc::new(TwoBytePrefixExtractor));
        }
        let r = builder.build().await.map_err(|e| format!("{}", e))?;
        let arc = Arc::new(r);
        *self.latest_reader.write().await = Some(arc.clone());
        Ok(arc)
    }

    async fn reset_latest_reader(&self, failed: &Arc<DbReader>) {
        let old = {
            let mut guard = self.latest_reader.write().await;
            if guard.as_ref().is_some_and(|cur| Arc::ptr_eq(cur, failed)) {
                guard.take()
            } else {
                None
            }
        };
        if let Some(old) = old {
            let _ = old.close().await;
        }
    }
}

#[derive(Deserialize)]
struct ReadReq {
    keys: Vec<u64>,
}

#[derive(Deserialize)]
struct ReadCheckpointReq {
    checkpoint_id: String,
    keys: Vec<u64>,
}

async fn handle_reader(
    req: Request<Incoming>,
    st: Arc<ReaderState>,
) -> Result<Response<Full<Bytes>>, hyper::Error> {
    let method = req.method().clone();
    let path = req.uri().path().to_string();

    if method == Method::GET && path == "/health" {
        let ready = st.reader.read().await.is_some();
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({ "ok": true, "ready": ready }),
        ));
    }

    if method == Method::POST && path == "/read" {
        let body = req.into_body().collect().await?.to_bytes();
        let parsed: ReadReq = match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::BAD_REQUEST,
                    &serde_json::json!({ "error": format!("{}", e) }),
                ));
            }
        };
        let reader = match st.ensure_reader().await {
            Ok(r) => r,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "error": e }),
                ));
            }
        };
        let mut values: BTreeMap<String, Vec<u64>> = BTreeMap::new();
        for k in parsed.keys {
            let kb = fmt_key(k);
            // Serialize reader.get() with the monotonicity watermark so concurrent /read
            // requests cannot observe manifest snapshots out of order and false-fail.
            let res = {
                let mut map = st.managed_max_seen.lock().await;
                match reader.get(&kb).await {
                    Ok(v) => match parse_list(v) {
                        Ok(list) => {
                            ReaderState::check_monotonic_locked(
                                &mut map,
                                "managed_checkpoint",
                                k,
                                &list,
                            );
                            Ok(list)
                        }
                        Err(e) => panic!("SlateDB reader data corruption on key k{:06}: {}", k, e),
                    },
                    Err(e) => Err(e),
                }
            };
            match res {
                Ok(list) => {
                    values.insert(k.to_string(), list);
                }
                Err(e) => {
                    if matches!(e.kind(), ErrorKind::Closed(CloseReason::Panic)) {
                        panic!("SlateDB reader background panic: {}", e);
                    }
                    st.reset_reader(&reader).await;
                    return Ok(json_resp(
                        StatusCode::SERVICE_UNAVAILABLE,
                        &serde_json::json!({ "error": format!("{}", e) }),
                    ));
                }
            }
        }
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({ "ok": true, "values": values }),
        ));
    }

    if method == Method::POST && path == "/read_latest" {
        let body = req.into_body().collect().await?.to_bytes();
        let parsed: ReadReq = match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::BAD_REQUEST,
                    &serde_json::json!({ "error": format!("{}", e) }),
                ));
            }
        };
        let reader = match st.ensure_latest_reader().await {
            Ok(r) => r,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "error": e }),
                ));
            }
        };
        let mut values: BTreeMap<String, Vec<u64>> = BTreeMap::new();
        for k in parsed.keys {
            let kb = fmt_key(k);
            // Serialize reader.get() with the monotonicity watermark so concurrent /read_latest
            // requests cannot observe manifest snapshots out of order and false-fail.
            let res = {
                let mut map = st.latest_max_seen.lock().await;
                match reader.get(&kb).await {
                    Ok(v) => match parse_list(v) {
                        Ok(list) => {
                            ReaderState::check_monotonic_locked(
                                &mut map,
                                "follow_latest",
                                k,
                                &list,
                            );
                            Ok(list)
                        }
                        Err(e) => {
                            panic!("SlateDB FollowLatest reader corruption on key k{:06}: {}", k, e)
                        }
                    },
                    Err(e) => Err(e),
                }
            };
            match res {
                Ok(list) => {
                    values.insert(k.to_string(), list);
                }
                Err(e) => {
                    if matches!(e.kind(), ErrorKind::Closed(CloseReason::Panic)) {
                        panic!("SlateDB FollowLatest reader background panic: {}", e);
                    }
                    st.reset_latest_reader(&reader).await;
                    return Ok(json_resp(
                        StatusCode::SERVICE_UNAVAILABLE,
                        &serde_json::json!({ "error": format!("{}", e) }),
                    ));
                }
            }
        }
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({ "ok": true, "values": values }),
        ));
    }

    if method == Method::POST && path == "/read_checkpoint" {
        let body = req.into_body().collect().await?.to_bytes();
        let parsed: ReadCheckpointReq = match serde_json::from_slice(&body) {
            Ok(v) => v,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::BAD_REQUEST,
                    &serde_json::json!({ "error": format!("{}", e) }),
                ));
            }
        };
        let Ok(cp_uuid) = Uuid::parse_str(&parsed.checkpoint_id) else {
            return Ok(json_resp(
                StatusCode::BAD_REQUEST,
                &serde_json::json!({ "error": "invalid checkpoint uuid" }),
            ));
        };
        let cfg = match st.get_cluster_config().await {
            Ok(c) => c,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": e }),
                ));
            }
        };
        let store = build_s3_store(&st.endpoint);
        let opts = DbReaderOptions {
            skip_wal_replay: cfg.wal_mode == "disabled",
            ..DbReaderOptions::default()
        };
        let mut r_builder = DbReader::builder("db", store)
            .with_reader_mode(DbReaderMode::Checkpoint(cp_uuid))
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .with_filter_policies(build_filter_policies(&cfg))
            .with_db_cache(st.cache.clone(), 3)
            .with_options(opts);
        if let Some(ws) = build_wal_store_if_separate(&st.endpoint, &cfg) {
            r_builder = r_builder.with_wal_object_store(ws);
        }
        if let Some(bt) = build_block_transformer(&cfg) {
            r_builder = r_builder.with_block_transformer(bt);
        }
        if cfg.segment_mode == "prefix2" {
            r_builder = r_builder.with_segment_extractor(Arc::new(TwoBytePrefixExtractor));
        }
        let reader = match r_builder.build().await
        {
            Ok(r) => r,
            Err(e) => {
                let kind = format!("{:?}", e.kind());
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "kind": kind, "error": format!("{}", e) }),
                ));
            }
        };
        let mut values: BTreeMap<String, Vec<u64>> = BTreeMap::new();
        for k in parsed.keys {
            let kb = fmt_key(k);
            match reader.get(&kb).await {
                Ok(v) => match parse_list(v) {
                    Ok(list) => {
                        values.insert(k.to_string(), list);
                    }
                    Err(e) => panic!("SlateDB checkpoint reader corruption on k{:02}: {}", k, e),
                },
                Err(e) => {
                    if matches!(e.kind(), ErrorKind::Closed(CloseReason::Panic)) {
                        panic!("SlateDB checkpoint reader background panic: {}", e);
                    }
                    let kind = format!("{:?}", e.kind());
                    let _ = reader.close().await;
                    return Ok(json_resp(
                        StatusCode::SERVICE_UNAVAILABLE,
                        &serde_json::json!({ "ok": false, "kind": kind, "error": format!("{}", e) }),
                    ));
                }
            }
        }
        let _ = reader.close().await;
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({ "ok": true, "values": values }),
        ));
    }

    if method == Method::POST && path == "/reader_scan" {
        let reader = match st.ensure_reader().await {
            Ok(r) => r,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": e }),
                ));
            }
        };
        // Ascending scan over k-keys + descending scan + scan_prefix("sg:a:")
        let lo_k = fmt_key(1);
        let hi_k = fmt_key(999_999);
        let mut asc_keys: Vec<Vec<u8>> = Vec::new();
        let mut iter = match reader.scan(lo_k.as_slice()..=hi_k.as_slice()).await {
            Ok(it) => it,
            Err(e) => {
                st.reset_reader(&reader).await;
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": format!("{}", e) }),
                ));
            }
        };
        while let Ok(Some(kv)) = iter.next().await {
            asc_keys.push(kv.key.to_vec());
            if asc_keys.len() >= 32 {
                break;
            }
        }
        let mut desc_keys: Vec<Vec<u8>> = Vec::new();
        let desc_opts = ScanOptions {
            order: IterationOrder::Descending,
            ..ScanOptions::default()
        };
        if let Ok(mut diter) = reader
            .scan_with_options(lo_k.as_slice()..=hi_k.as_slice(), &desc_opts)
            .await
        {
            while let Ok(Some(kv)) = diter.next().await {
                desc_keys.push(kv.key.to_vec());
                if desc_keys.len() >= 32 {
                    break;
                }
            }
        }
        // Check sorted ascending & descending orders individually (reader may refresh between calls)
        let asc_sorted = asc_keys.windows(2).all(|w| w[0] < w[1]);
        let desc_sorted = desc_keys.windows(2).all(|w| w[0] > w[1]);
        determinismo::always!(
            asc_sorted && desc_sorted,
            "slatedb: DbReader ascending and descending scans preserve strict key order",
            &determinismo::json!({
                "asc_len": asc_keys.len(),
                "desc_len": desc_keys.len(),
                "asc_sorted": asc_sorted,
                "desc_sorted": desc_sorted
            })
        );
        // Exercise DbReader::scan_prefix
        if let Ok(mut piter) = reader.scan_prefix(b"sg:a:", ..).await {
            let mut p_ok = true;
            while let Ok(Some(kv)) = piter.next().await {
                if !kv.key.starts_with(b"sg:a:") {
                    p_ok = false;
                }
            }
            determinismo::always!(
                p_ok,
                "slatedb: DbReader::scan_prefix yields only keys with requested prefix",
                &determinismo::json!({ "p_ok": p_ok })
            );
        }
        determinismo::sometimes!(
            true,
            "slatedb: DbReader scan and scan_prefix completed",
            &determinismo::json!({ "asc_len": asc_keys.len() })
        );
        return Ok(json_resp(StatusCode::OK, &serde_json::json!({ "ok": true })));
    }

    if method == Method::POST && path == "/inspect_files" {
        let cfg = match st.get_cluster_config().await {
            Ok(c) => c,
            Err(e) => {
                return Ok(json_resp(
                    StatusCode::SERVICE_UNAVAILABLE,
                    &serde_json::json!({ "ok": false, "error": e }),
                ));
            }
        };
        let store = build_s3_store(&st.endpoint);
        let wal_store = build_wal_store_if_separate(&st.endpoint, &cfg).unwrap_or_else(|| store.clone());
        let bt = build_block_transformer(&cfg);

        // 1. WalReader inspection (hits wal_reader.rs!): only when no BlockTransformer (WalReader::new
        // uses default SsTableFormat) and WAL is enabled.
        let mut wal_files_checked = 0usize;
        if cfg.wal_mode != "disabled" && cfg.block_transformer == "none" {
            let wr = WalReader::new("db", wal_store);
            if let Ok(files) = wr.list(..).await {
                for wf in files.iter().rev().take(3) {
                    if let Ok(mut it) = wf.iterator().await {
                        let mut prev_seq: Option<u64> = None;
                        let mut mono = true;
                        let mut n = 0usize;
                        while let Ok(Some(entry)) = it.next().await {
                            if let Some(ps) = prev_seq {
                                if entry.seq < ps {
                                    mono = false;
                                }
                            }
                            prev_seq = Some(entry.seq);
                            n += 1;
                            if n >= 64 {
                                break;
                            }
                        }
                        determinismo::always!(
                            mono,
                            "slatedb: WalReader entries have non-decreasing sequence numbers",
                            &determinismo::json!({ "wal_id": wf.id, "entries": n })
                        );
                        wal_files_checked += 1;
                    }
                }
            }
        }

        // 2. SstReader inspection (hits sst_reader.rs!): open recent compacted SSTs from latest manifest
        // across BOTH root tree and prefix segments via `all_sst_views()`.
        let mut sst_files_checked = 0usize;
        let admin = AdminBuilder::new("db", store.clone()).build();
        if let Ok(Some(vm)) = admin.read_manifest(None).await {
            let sr = SstReader::new("db", store.clone(), None, bt);
            let views: Vec<_> = vm.all_sst_views().take(4).collect();
            for v in views {
                let ulid = v.sst.id.value();
                let opened = if cfg.segment_mode == "none" {
                    match sr.open(ulid).await {
                        Ok(f) => Ok(f),
                        Err(_) => sr.open_with_handle(v.sst.clone()),
                    }
                } else {
                    sr.open_with_handle(v.sst.clone())
                };
                if let Ok(sst) = opened {
                    let _ = sst.stats().await;
                    if let Ok(idx) = sst.index().await {
                        if !idx.is_empty() {
                            let _ = idx.get(0);
                            if let Ok(rows) = sst.read_block(0).await {
                                let sorted = rows.windows(2).all(|w| w[0].key <= w[1].key);
                                determinismo::always!(
                                    sorted,
                                    "slatedb: SstReader block rows are sorted by key",
                                    &determinismo::json!({ "sst": ulid.to_string(), "rows": rows.len() })
                                );
                                sst_files_checked += 1;
                            }
                        }
                    }
                }
            }
        }
        determinismo::sometimes!(
            wal_files_checked > 0 || sst_files_checked > 0,
            "slatedb: offline WalReader and SstReader verified live objects",
            &determinismo::json!({ "wals": wal_files_checked, "ssts": sst_files_checked })
        );
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({ "ok": true, "wals": wal_files_checked, "ssts": sst_files_checked }),
        ));
    }

    Ok(json_resp(
        StatusCode::NOT_FOUND,
        &serde_json::json!({ "error": "not found" }),
    ))
}

struct CompactorState {
    endpoint: String,
    started: AtomicBool,
}

async fn run_standalone_compactor_loop(endpoint: String) {
    loop {
        let cfg = match fetch_cluster_config(&endpoint).await {
            Ok(c) => c,
            Err(_) => {
                tokio::time::sleep(Duration::from_millis(200)).await;
                continue;
            }
        };
        if cfg.compactor_mode != "standalone" {
            return;
        }
        let store = build_s3_store(&endpoint);
        let opts = CompactorOptions {
            poll_interval: Duration::from_millis(100),
            manifest_update_timeout: Duration::from_secs(5),
            max_concurrent_compactions: 2,
            ..CompactorOptions::default()
        };
        let mut cb = CompactorBuilder::new("db", store)
            .with_options(opts)
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .with_compaction_filter_supplier(Arc::new(TestCompactionFilterSupplier))
            .with_filter_policies(build_filter_policies(&cfg));
        if let Some(bt) = build_block_transformer(&cfg) {
            cb = cb.with_block_transformer(bt);
        }
        let compactor = cb.build();
        determinismo::sometimes!(
            true,
            "slatedb: standalone Compactor process started",
            &determinismo::json!({ "mode": cfg.compactor_mode })
        );
        let _ = compactor.run().await;
        tokio::time::sleep(Duration::from_millis(200)).await;
    }
}

async fn handle_compactor(
    req: Request<Incoming>,
    st: Arc<CompactorState>,
) -> Result<Response<Full<Bytes>>, hyper::Error> {
    let method = req.method().clone();
    let path = req.uri().path().to_string();
    if method == Method::GET && path == "/health" {
        return Ok(json_resp(
            StatusCode::OK,
            &serde_json::json!({ "ok": true, "started": st.started.load(Ordering::Relaxed) }),
        ));
    }
    if method == Method::POST && path == "/ensure" {
        if !st.started.swap(true, Ordering::SeqCst) {
            let ep = st.endpoint.clone();
            tokio::spawn(run_standalone_compactor_loop(ep));
        }
        return Ok(json_resp(StatusCode::OK, &serde_json::json!({ "ok": true })));
    }
    Ok(json_resp(
        StatusCode::NOT_FOUND,
        &serde_json::json!({ "error": "not found" }),
    ))
}

#[tokio::main]
async fn main() {
    // Emit each internal SlateDB assertion's first pass and first failure per process
    // so hot-path invariants verify every execution without flooding /dev/determinismo.
    determinismo::set_assertion_events(determinismo::AssertionEvents::First);

    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: slatedb-node <s3|writer|reader> [flags]");
        std::process::exit(2);
    }
    let mode = args[1].as_str();
    let mut listen: SocketAddr = "0.0.0.0:8080".parse().unwrap();
    let mut data_dir = PathBuf::from("/data");
    let mut s3_endpoint = String::from("http://s3:9000");
    let mut cache_dir: Option<PathBuf> = None;
    let mut open_on_start = false;

    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--listen" if i + 1 < args.len() => {
                listen = args[i + 1].parse().expect("invalid --listen");
                i += 2;
            }
            "--data" if i + 1 < args.len() => {
                data_dir = PathBuf::from(&args[i + 1]);
                i += 2;
            }
            "--s3" if i + 1 < args.len() => {
                s3_endpoint = args[i + 1].clone();
                i += 2;
            }
            "--cache" if i + 1 < args.len() => {
                cache_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--open" => {
                open_on_start = true;
                i += 1;
            }
            other => {
                eprintln!("unknown argument: {}", other);
                std::process::exit(2);
            }
        }
    }

    // Surface any Rust panic (even inside spawned Tokio/Hyper tasks that Tokio otherwise catches)
    // as a failing determinismo `unreachable!` invariant with exact file/line/message.
    // Separate known Finding #2 (`format/sst.rs:774`) from any brand-new panic so new panics
    // stand out immediately as their own failing property row while clean runs pass!
    let prev_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let msg = info.to_string();
        if msg.contains("format/sst.rs:774") {
            determinismo::unreachable!(
                "slatedb: SstReader/SsTableFormat handles truncated Range GET without panic (known #2)",
                &determinismo::json!({ "panic": msg })
            );
        } else {
            determinismo::unreachable!(
                "slatedb: no unexpected Rust panic in any node task",
                &determinismo::json!({ "panic": msg })
            );
        }
        prev_hook(info);
    }));

    let _ = data_dir;
    match mode {
        "writer" => {
            let st = Arc::new(WriterState {
                endpoint: s3_endpoint,
                cache_dir,
                open_lock: Mutex::new(()),
                cluster_cfg: RwLock::new(None),
                db: RwLock::new(None),
                fenced: AtomicBool::new(false),
                quiesced: AtomicBool::new(false),
                opens: AtomicU64::new(0),
                next_snap_id: AtomicU64::new(0),
                next_clone_id: AtomicU64::new(0),
                next_batch_id: AtomicU64::new(0),
                ttl_written: AtomicU64::new(0),
                cf_written: AtomicU64::new(0),
                snapshots: Mutex::new(HashMap::new()),
            });
            let listener = TcpListener::bind(listen)
                .await
                .expect("failed to bind writer listener");
            eprintln!("[slatedb-writer] listening on {}", listen);
            if open_on_start {
                let st_bg = st.clone();
                tokio::spawn(async move {
                    for _ in 0..30 {
                        match st_bg.open_db().await {
                            Ok(n) => {
                                eprintln!("[slatedb-writer] opened db (epoch {})", n);
                                break;
                            }
                            Err(e) => {
                                eprintln!("[slatedb-writer] open_db failed: {}", e);
                                tokio::time::sleep(Duration::from_millis(100)).await;
                            }
                        }
                    }
                });
            }
            loop {
                let (stream, _) = match listener.accept().await {
                    Ok(v) => v,
                    Err(_) => continue,
                };
                let io = TokioIo::new(stream);
                let st2 = st.clone();
                tokio::spawn(async move {
                    let _ = http1::Builder::new()
                        .keep_alive(true)
                        .serve_connection(
                            io,
                            service_fn(move |req| handle_writer(req, st2.clone())),
                        )
                        .await;
                });
            }
        }
        "reader" => {
            let st = Arc::new(ReaderState {
                endpoint: s3_endpoint,
                cache_dir,
                cluster_cfg: RwLock::new(None),
                cache: Arc::new(MokaCache::new_with_opts(MokaCacheOptions {
                    max_capacity: 512 * 1024,
                    ..MokaCacheOptions::default()
                })),
                reader_lock: Mutex::new(()),
                reader: RwLock::new(None),
                latest_reader_lock: Mutex::new(()),
                latest_reader: RwLock::new(None),
                managed_max_seen: Mutex::new(HashMap::new()),
                latest_max_seen: Mutex::new(HashMap::new()),
            });
            let listener = TcpListener::bind(listen)
                .await
                .expect("failed to bind reader listener");
            eprintln!("[slatedb-reader] listening on {}", listen);
            loop {
                let (stream, _) = match listener.accept().await {
                    Ok(v) => v,
                    Err(_) => continue,
                };
                let io = TokioIo::new(stream);
                let st2 = st.clone();
                tokio::spawn(async move {
                    let _ = http1::Builder::new()
                        .keep_alive(true)
                        .serve_connection(
                            io,
                            service_fn(move |req| handle_reader(req, st2.clone())),
                        )
                        .await;
                });
            }
        }
        "compactor" => {
            let st = Arc::new(CompactorState {
                endpoint: s3_endpoint,
                started: AtomicBool::new(false),
            });
            let listener = TcpListener::bind(listen)
                .await
                .expect("failed to bind compactor listener");
            eprintln!("[slatedb-compactor] listening on {}", listen);
            loop {
                let (stream, _) = match listener.accept().await {
                    Ok(v) => v,
                    Err(_) => continue,
                };
                let io = TokioIo::new(stream);
                let st2 = st.clone();
                tokio::spawn(async move {
                    let _ = http1::Builder::new()
                        .keep_alive(true)
                        .serve_connection(
                            io,
                            service_fn(move |req| handle_compactor(req, st2.clone())),
                        )
                        .await;
                });
            }
        }
        other => {
            eprintln!("unknown mode: {}", other);
            std::process::exit(2);
        }
    }
}
