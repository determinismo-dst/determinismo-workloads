# SlateDB (`workloads/slatedb`)

Distributed deterministic simulation workload for [SlateDB](https://github.com/slatedb/slatedb)
`0.18.1` (pinned at commit `5c3c3031d2d61df5fb08569608aa4a8b7b9cf215`), testing SlateDB's
consistency models, recovery guarantees, and storage invariants under full fault injection with
Rust SanCov coverage, internal SDK assertions, and host-side [Elle](https://github.com/jepsen-io/elle).

## Topology

Five deterministic nodes per timeline:

| Node | Role |
|---|---|
| `s3` | Determinismo's reusable `determinismo-s3` service (`services/s3`): durable multi-bucket S3-compatible HTTP object store (`If-None-Match: *`, `If-Match`, durable `x-amz-meta-*` sidecars, `Range`, `ListObjectsV2`, `CopyObject`, multipart upload, batch delete, `/_kv` config store) on ext4 with valid cloud S3 fault injection (`503 SlowDown` after durable conditional PUT commit, transient `503/500/429`, truncated `Range` GET, multi-page `ListObjectsV2` continuation-token pagination via `list_page_cap`, asymmetric latency spikes) |
| `writer-1` | Primary SlateDB `Db` writer exercising per-timeline `wal_mode` (`enabled` / `separate` / `disabled`), `block_transformer` (`none` / `xor_tag`), `segment_mode` (`none` / `prefix2` with RFC-0024 `PrefixExtractor`), `compactor_mode` (`embedded` / `standalone`), `storage_mirror` (`off` / `mirror` via `slatedb-mirror` `ObjectStoreMirror` + `SlateDbMirrorPolicy`), `block_cache` (`moka` / `foyer` / `foyer_hybrid` / `moka_disk` / `none`), `sst_block_alignment`, `block_cache_policy`, `DbCacheManagerOps`, Snappy/Zlib/LZ4/Zstd/none compression, `CompactionFilter`, TTL, `WriteBatch`, `DbStatus`, SSI & SI conflict verification, `DbSnapshot`, checkpoints, projected clones, and `Admin` |
| `writer-2` | Competing SlateDB `Db` writer exercising S3 conditional-PUT fencing, WAL fence objects, `ObjectStoreMirror` + `FoyerHybridCache`, and failover |
| `reader-1` | Independent SlateDB `DbReader` (`ManagedCheckpoint` + pinned `Checkpoint(uuid)` + `CsvAppendMergeOperator` + `ObjectStoreMirror` + `FoyerHybridCache`) with read-after-read prefix monotonicity checks, plus `WalReader` and `SstReader` on-disk file inspection |
| `compactor` | Optional standalone SlateDB `Compactor` node (`compactor_mode=standalone`) running `CompactionFilter` and `MergeOperator` independently of writers |

## Consistency Models & Promises Checked

1. **Strict Serializability / SSI (`IsolationLevel::SerializableSnapshot`) — Elle `list-append` (`serializable`):**
   * Concurrent transactions mix put-based `append` (40%), associative `MergeOperator` `merge` (25%), point `get` (20%), and SSI range `scan` over 2–3 keys (15%, exercising `DbIteratorRangeTracker` phantom detection).
   * Write/RW transactions read at `DurabilityLevel::Memory` and call `WriteHandle::await_durable()`. Read-only transactions read at `DurabilityLevel::Remote`.
   * Post-fault crash recovery: `writer-1` forces a fresh `/reopen` (full WAL + L0 + SR replay) and `sdk.elle.final_reads` verifies every acknowledged append and merge survived.
2. **Rollback Isolation (`G1a`):**
   * Explicit `txn.rollback()` transactions write recognizable sentinel values, assert read-your-own-writes inside the uncommitted transaction, then roll back; every read path asserts rolled-back sentinels never appear.
3. **`DbSnapshot` Immutability:**
   * Takes a `DbSnapshot`, waits across concurrent transactions, flushes, and compactions, then verifies both point gets and range scans return bit-for-bit identical values.
4. **Pinned Checkpoints Under Aggressive GC:**
   * Creates `CheckpointScope::All`, reads via `DbReaderMode::Checkpoint(uuid)`, sleeps past GC `min_age` (`1s`) while Manifest/WAL/Compacted/Compactions GC delete obsolete objects, then re-reads and asserts bit-for-bit identical values.
5. **Database Clones (`AdminBuilder` + `CloneSourceSpec::with_checkpoint` + `Admin::delete_db`):**
   * Clones from a verified checkpoint, asserts clone state matches the checkpoint, writes & flushes an isolated marker key to the clone, asserts the parent DB never observes it, and exercises `Admin::delete_db(true)` cleanup on closed temporary clones.
6. **Snapshot Isolation (`IsolationLevel::Snapshot`), SSI Conflicts, `mark_read`, `unmark_write`, and `delete` Tombstones:**
   * Exercises `d01..d06` auxiliary keys (asserting intra-transaction delete masks prior writes and read-your-own-writes holds) plus dedicated positive conflict verification (`POST /conflict_verify`): SI write-write conflict, SSI `mark_read` read-write conflict, SSI empty-range `scan_prefix` phantom conflict, `DbTransaction::put_with_options(TTL)`, and `DbSnapshot::scan_prefix`.
7. **Independent `DbReader` Monotonicity, Convergence & File-Level Inspection:**
   * Continuously checks `ManagedCheckpoint` and latest-checkpoint reads for zero duplicates/corruptions and **read-after-read prefix monotonicity** (values never regress or shrink across reads), verifies full convergence to recovered writer state once faults stop, plus `WalReader` sequence monotonicity and `SstReader` block key ordering.
8. **`WriteBatch` Atomicity, `DbStatus`, `DbCacheManagerOps`, `ObjectStoreMirror`, `FoyerHybridCache`, `CompactionFilter`, TTL, Segments & Projected Clones:**
   * Exercises atomic multi-op `WriteBatch` (`put` + `delete` + `merge` + TTL), `DbStatus::durable_seq` monotonicity, post-`await_durable()` `DurabilityLevel::Remote` read-your-own-write, `WriteOptions { seqnum }` stale-seqnum rejection, `DbCacheManagerOps` (`warm_sst`, `flush_cache_to_disk`, `evict_cached_sst`), `db.refresh_manifest()`, `FoyerHybridCache` (RAM + disk hybrid tier), `ObjectStoreMirror` + `SlateDbMirrorPolicy` (RFC-0034 local mirror under disk/crash faults), `CompactionFilter` post-compaction drop/modify verification, `Ttl::ExpireAfterMillis` expiration + purge under NTP clock skew/skip, `scan_prefix` & `scan_prefix_by_recency`, and `Admin` detached checkpoints + projected clones (`with_projection_range`) + manual compaction + `detach_gc`.
9. **Internal SlateDB Rust SDK Assertions ([patches/determinismo-assertions.patch](patches/determinismo-assertions.patch)):**
   * 35+ `always!` / `sometimes!` invariants directly inside `slatedb` and `slatedb-txn-obj` covering transaction conflict checks, sequence oracle monotonicity, WAL flush ordering and fencing, WAL replay, L0 `last_l0_seq` monotonicity, manifest/compactor epochs, compaction retention (`retention_min_seq`), `point get seq <= max_seq`, monotonic GC boundary files, and GC safety across manifests, compactions, SSTs, WALs, and clone detach.

## Build & Run

### Build the test program

```sh
zig build slatedb-test
```

### Run with Docker profile (Linux bare-metal KVM)

```sh
determinismo explore --program zig-out/bin/slatedb-test --scenario append \
  --memory-mib 2048 --timeline 40s --branches 64
```

### Run with local ARM64 binary profile (macOS Apple Silicon HVF)

```sh
# 1. Clone SlateDB 0.18.1 (5c3c3031d2d61df5fb08569608aa4a8b7b9cf215) and apply the SDK patch:
patch -p1 -d /path/to/slatedb < workloads/slatedb/patches/determinismo-assertions.patch

# 2. Cross-compile determinismo-s3 and slatedb-node with Rust SanCov + DWARF symbols:
COVERAGE=1 /path/to/determinismo/services/s3/build-arm64.sh
SLATEDB_SRC=/path/to/slatedb DETERMINISMO_SDK=/path/to/determinismo/sdk/rust \
  workloads/slatedb/node/build-arm64.sh

# 3. Build ARM64 guest + host macOS test binaries:
zig build slatedb-test -Dtarget=aarch64-linux-musl -Drelease=true
zig build slatedb-test -Dtarget=aarch64-macos -Drelease=true

# 4. Explore using the `binary` profile:
determinismo explore --profile binary --program zig-out/bin/slatedb-test \
  --scenario append --memory-mib 2048 --timeline 40s --jobs 8 --time-budget 3h
```

## Findings

### 1. Mid-transaction snapshot jump on `DurabilityLevel::Remote` reads (`:internal` + `:G-single-item`)

* **Where:** `slatedb/src/reader.rs` (`Reader::prepare_max_seq`) + `slatedb/src/db_transaction.rs` / `slatedb/src/db_snapshot.rs`.
* **What happens:** `DbTransaction::new` (and `DbSnapshot::new`) pins `started_seq = oracle.last_committed_seq()`, but does **not** pin `oracle.last_remote_persisted_seq()`. On every `get_with_options` / `scan_with_options` with `DurabilityLevel::Remote`, `Reader::prepare_max_seq` re-reads the live `self.oracle.last_remote_persisted_seq()` and computes `min(last_remote_persisted_seq, last_committed_seq, started_seq)`.
* **Impact:** When a background WAL flush finishes between two reads inside a single `SerializableSnapshot` (or `Snapshot`) transaction (or `DbSnapshot`), the effective snapshot sequence number jumps forward mid-transaction, producing:
  * **Non-repeatable reads (`:internal`)**: reading the same key twice in one transaction returns different values.
  * **Fractured atomic reads (`:G-single-item`)**: reading key A before a concurrent multi-key transaction T and key B after T within the same read-only transaction.
  * **4-transaction serialization cycles (`:G2-item` / `:G-nonadjacent-item`)**: read-only transactions observing post-flush writes while missing earlier writes committed before the flush.

### 2. Unhandled panics in `SstReader` / `WalReader` / `SsTableFormat` on truncated S3 `Range` GET (`format/sst.rs:774` & `bytes.rs:374`)

* **Where:** `slatedb/src/sst_reader.rs` (`SstReader::new`), `slatedb/src/wal_reader.rs` (`WalReader::new`), `slatedb/src/format/sst.rs:774` (`SsTableFormat::read_length_and_metadata_offset_and_version`), and `slatedb/src/format/sst.rs:1092` / metadata decoding (`Bytes::slice` at `bytes-1.12.2/src/bytes.rs:374`).
* **What happens:** `Db` and `DbReader` wrap their `ObjectStore` in `RetryingObjectStore`, which explicitly validates range read byte counts (`retrying_object_store.rs:350`) and retries truncated responses. However, the public `SstReader::new` and `WalReader::new` constructors pass the raw `ObjectStore` straight to `TableStore` without `RetryingObjectStore`. When an HTTP `206 Partial Content` range response is truncated:
  * If `< 10` bytes, `SsTableFormat::read_length_and_metadata_offset_and_version` trips a hard `assert_eq!(header.len(), NUM_FOOTER_BYTES)` (`format/sst.rs:774`, e.g. `left: 5, right: 10`).
  * If `>= 10` bytes, footer parsing reads offsets/lengths against the truncated buffer and trips an unchecked `Bytes::slice` panic (`bytes-1.12.2/src/bytes.rs:374:28`, e.g. `range end out of bounds: 87126 <= 77866` or `range start must not be greater than end: 11529215046068469645 <= 105`) instead of returning `Err(SlateDBError::TruncatedSSTable)`.
* **Impact:** A single short/truncated HTTP `206 Partial Content` range response from an S3-compatible store or proxy panics the worker thread (at either `format/sst.rs:774` or `bytes.rs:374`) instead of retrying or returning a `Result::Err`.

### 3. `FoyerHybridCache` (`foyer-storage 0.22.6`) double-finish panic & permanent `BlockManager` `RwLock` poisoning after local disk `EIO` (`engine/block/manager.rs:326` + `:444`)

* **Where:** `foyer-storage 0.22.6` (SlateDB's `FoyerHybridCache` disk backend) — `src/engine/block/flusher.rs:479–655` (`Runner::submit_io_task`) + `flusher.rs:391–395` (`Runner::run`) + `src/engine/block/manager.rs:319–327` (`BlockManager::on_writing_finish`) + `manager.rs:443–444` (`BlockManager::wait_reclaim`).
* **What happens:** When `Runner::submit_io_task` flushes a batch spanning `blocks >= 2`, it binds `block_handle_iter[0]` to `self.current_block_handle` (Block A), allocates `blocks - 1` fresh clean blocks via `block_manager.get_clean_block()` (Block B, …), and writes all blocks concurrently via `try_join_all`. Each non-last block (`i != blocks - 1`) calls `block_manager.on_writing_finish(block)` as soon as its own writes complete (`flusher.rs:588–589`), moving Block A from `writing_blocks` to `evictable_blocks`. If a later block's write (`i == blocks - 1`) or `tombstone_log.append` fails with a transient disk I/O error (`EIO`), `try_join` returns `Ok(Err(e))` and the error arm (`flusher.rs:631–640`) returns `IoTaskCtx { handle: None, … }`:
  1. The newly allocated clean block(s) (Block B, …) are leaked permanently in `writing_blocks`.
  2. In `Runner::run` (`flusher.rs:392–394`), `if let Some(handle) = handle { self.current_block_handle = handle; }` is skipped, leaving `self.current_block_handle` still pointing at **Block A**, which is already in `evictable_blocks`.
  3. Subsequent flushes overwrite the already-evictable Block A (racing with cache reads and reclamation), and the next multi-block flush calls `block_manager.on_writing_finish(Block A)` a second time, tripping `assert!(inserted)` at `manager.rs:326` while holding `self.inner.state.write().unwrap()`.
* **Impact:** A single transient local disk `EIO` on the cache volume during a multi-block `FoyerHybridCache` flush leaks clean blocks, overwrites an already-evictable block, panics a Tokio worker thread, and **permanently poisons `BlockManager`'s `RwLock`**. Every subsequent `BlockEngine::wait()` (`engine.rs:557` → `manager.rs:444:50`, triggered by `DbCacheManagerOps::flush_cache_to_disk` or `Db::close`) panics with `PoisonError { .. }`.
