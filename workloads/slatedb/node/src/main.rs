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

mod s3;

use bytes::Bytes;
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
use slatedb::config::{
    CheckpointOptions, CheckpointScope, CompactorOptions, CompressionCodec, DbReaderOptions,
    DurabilityLevel, FlushOptions, FlushType, GarbageCollectorDirectoryOptions,
    GarbageCollectorOptions, PutOptions, ReadOptions, ScanOptions, Settings, Ttl, WriteOptions,
};
use slatedb::db_cache::moka::{MokaCache, MokaCacheOptions};
use slatedb::{
    CloneSourceSpec, CloseReason, Db, DbReader, DbReaderMode, DbSnapshot, ErrorKind,
    IsolationLevel, IterationOrder, MergeOperator, MergeOperatorError,
};
use std::collections::{BTreeMap, HashMap};
use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Duration;
use tokio::net::TcpListener;
use tokio::sync::{Mutex, RwLock};
use uuid::Uuid;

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
    format!("k{:02}", k).into_bytes()
}

fn parse_key(bytes: &[u8]) -> Option<u64> {
    let s = std::str::from_utf8(bytes).ok()?;
    let rest = s.strip_prefix('k')?;
    rest.parse::<u64>().ok()
}

fn fmt_aux_key(k: u64) -> Vec<u8> {
    format!("d{:02}", k).into_bytes()
}

fn build_s3_store(endpoint: &str) -> Arc<dyn ObjectStore> {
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
        .with_bucket_name("slate")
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

fn writer_settings(_cache_dir: Option<PathBuf>) -> Settings {
    let mut s = Settings::default();
    let flush_ms = [20u64, 50, 150][determinismo::decide("slatedb.flush_interval_ms", &["20", "50", "150"])];
    let l0_size = [1024usize, 4096, 16384][determinismo::decide("slatedb.l0_sst_size", &["1024", "4096", "16384"])];
    let l0_max = [2usize, 4, 8][determinismo::decide("slatedb.l0_max_ssts", &["2", "4", "8"])];
    let min_filter = [0u32, 1, 10][determinismo::decide("slatedb.min_filter_keys", &["0", "1", "10"])];
    let codec = match determinismo::decide("slatedb.compression", &["snappy", "none"]) {
        0 => Some(CompressionCodec::Snappy),
        _ => None,
    };
    let max_compactions = [1usize, 2, 4][determinismo::decide("slatedb.max_compactions", &["1", "2", "4"])];
    s.flush_interval = Some(Duration::from_millis(flush_ms));
    s.manifest_poll_interval = Duration::from_millis(100);
    s.manifest_update_timeout = Duration::from_secs(5);
    s.l0_sst_size_bytes = l0_size;
    s.l0_max_ssts = l0_max;
    s.min_filter_keys = min_filter;
    s.compression_codec = codec;
    s.object_store_max_retries = Some(3);
    s.compactor_options = Some(CompactorOptions {
        poll_interval: Duration::from_millis(100),
        manifest_update_timeout: Duration::from_secs(5),
        max_concurrent_compactions: max_compactions,
        ..CompactorOptions::default()
    });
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
    db: RwLock<Option<Arc<Db>>>,
    fenced: AtomicBool,
    quiesced: AtomicBool,
    opens: AtomicU64,
    next_snap_id: AtomicU64,
    next_clone_id: AtomicU64,
    snapshots: Mutex<HashMap<u64, StoredSnapshot>>,
}

impl WriterState {
    async fn open_db(&self) -> Result<u64, String> {
        let _open_guard = self.open_lock.lock().await;
        let store = build_s3_store(&self.endpoint);
        let settings = writer_settings(self.cache_dir.clone());
        let cache_mode = determinismo::decide("slatedb.block_cache", &["moka_small", "moka_medium", "disabled"]);
        let mut builder = Db::builder("db", store)
            .with_settings(settings)
            .with_merge_operator(Arc::new(CsvAppendMergeOperator));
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
            _ => builder.with_db_cache_disabled(),
        };
        let db = builder
            .build()
            .await
            .map_err(|e| format!("{:?}: {}", e.kind(), e))?;
        // Drop any old snapshots tied to the previous Db instance before closing it.
        self.snapshots.lock().await.clear();
        let mut guard = self.db.write().await;
        if let Some(old) = guard.take() {
            let _ = old.close().await;
        }
        *guard = Some(Arc::new(db));
        self.fenced.store(false, Ordering::SeqCst);
        let n = self.opens.fetch_add(1, Ordering::SeqCst) + 1;
        Ok(n)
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
        let clone_seq = st.next_clone_id.fetch_add(1, Ordering::SeqCst) + 1;
        let clone_path = format!("clone_{}_{}", st.opens.load(Ordering::SeqCst), clone_seq);
        let store = build_s3_store(&st.endpoint);
        // Read ground truth directly from the pinned checkpoint before cloning.
        let cp_reader = match DbReader::builder("db", store.clone())
            .with_reader_mode(DbReaderMode::Checkpoint(cp_uuid))
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .with_options(DbReaderOptions::default())
            .build()
            .await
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

        let admin = AdminBuilder::new(clone_path.clone(), store.clone()).build();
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
        let clone_db = match Db::builder(clone_path.clone(), store)
            .with_settings(clone_settings)
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .build()
            .await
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
                for i in 0..4u32 {
                    let k = format!("clone_pad_{}_{}", clone_seq, i).into_bytes();
                    let v = vec![b'c'; 512];
                    let _ = clone_db.put(&k, &v).await;
                    let _ = clone_db
                        .flush_with_options(FlushOptions {
                            flush_type: FlushType::MemTable,
                        })
                        .await;
                }
                tokio::time::sleep(Duration::from_millis(350)).await;
            } else {
                let _ = clone_db.flush().await;
            }
            if let Ok(Some(v)) = clone_db.get(&marker_key).await {
                clone_write_ok = v.as_ref() == b"isolated";
            }
        }
        let _ = clone_db.close().await;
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
        let slot = determinismo::random_below(16);
        let ttl_ms = [200u64, 400, 700][determinismo::decide("slatedb.ttl_ms", &["200", "400", "700"])];
        let flush_memtable = determinismo::decide("slatedb.ttl_flush_l0", &["mem", "l0"]) == 1;
        let nonce = determinismo::random_u64();
        let key = format!("ttl:{:02}", slot).into_bytes();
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
        // Sleep past TTL + slack so compaction RetentionIterator can purge expired SST entries.
        // Note: SlateDB intentionally removed read-time TTL filtering (PR #1387); reads return
        // expired rows until compaction purges them, while `get_key_value` exposes `expire_ts`.
        tokio::time::sleep(Duration::from_millis(ttl_ms + 150)).await;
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
    cache: Arc<MokaCache>,
    reader_lock: Mutex<()>,
    reader: RwLock<Option<Arc<DbReader>>>,
    latest_reader_lock: Mutex<()>,
    latest_reader: RwLock<Option<Arc<DbReader>>>,
}

impl ReaderState {
    async fn ensure_reader(&self) -> Result<Arc<DbReader>, String> {
        if let Some(r) = self.reader.read().await.clone() {
            return Ok(r);
        }
        let _guard = self.reader_lock.lock().await;
        if let Some(r) = self.reader.read().await.clone() {
            return Ok(r);
        }
        let store = build_s3_store(&self.endpoint);
        let opts = DbReaderOptions {
            manifest_poll_interval: Duration::from_millis(100),
            checkpoint_lifetime: Duration::from_secs(5),
            ..DbReaderOptions::default()
        };
        let r = DbReader::builder("db", store)
            .with_reader_mode(DbReaderMode::ManagedCheckpoint)
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .with_db_cache(self.cache.clone(), 1)
            .with_options(opts)
            .build()
            .await
            .map_err(|e| format!("{}", e))?;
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
        let store = build_s3_store(&self.endpoint);
        let opts = DbReaderOptions {
            manifest_poll_interval: Duration::from_millis(100),
            ..DbReaderOptions::default()
        };
        let r = DbReader::builder("db", store)
            .with_reader_mode(DbReaderMode::FollowLatest)
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .with_db_cache(self.cache.clone(), 2)
            .with_options(opts)
            .build()
            .await
            .map_err(|e| format!("{}", e))?;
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
            match reader.get(&kb).await {
                Ok(v) => match parse_list(v) {
                    Ok(list) => {
                        values.insert(k.to_string(), list);
                    }
                    Err(e) => panic!("SlateDB reader data corruption on key k{:02}: {}", k, e),
                },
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
            match reader.get(&kb).await {
                Ok(v) => match parse_list(v) {
                    Ok(list) => {
                        values.insert(k.to_string(), list);
                    }
                    Err(e) => panic!("SlateDB FollowLatest reader corruption on key k{:02}: {}", k, e),
                },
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
        let store = build_s3_store(&st.endpoint);
        let opts = DbReaderOptions::default();
        let reader = match DbReader::builder("db", store)
            .with_reader_mode(DbReaderMode::Checkpoint(cp_uuid))
            .with_merge_operator(Arc::new(CsvAppendMergeOperator))
            .with_db_cache(st.cache.clone(), 3)
            .with_options(opts)
            .build()
            .await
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

    match mode {
        "s3" => s3::serve(listen, data_dir).await,
        "writer" => {
            let st = Arc::new(WriterState {
                endpoint: s3_endpoint,
                cache_dir,
                open_lock: Mutex::new(()),
                db: RwLock::new(None),
                fenced: AtomicBool::new(false),
                quiesced: AtomicBool::new(false),
                opens: AtomicU64::new(0),
                next_snap_id: AtomicU64::new(0),
                next_clone_id: AtomicU64::new(0),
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
                cache: Arc::new(MokaCache::new_with_opts(MokaCacheOptions {
                    max_capacity: 512 * 1024,
                    ..MokaCacheOptions::default()
                })),
                reader_lock: Mutex::new(()),
                reader: RwLock::new(None),
                latest_reader_lock: Mutex::new(()),
                latest_reader: RwLock::new(None),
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
        other => {
            eprintln!("unknown mode: {}", other);
            std::process::exit(2);
        }
    }
}
