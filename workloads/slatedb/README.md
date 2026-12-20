# SlateDB (`workloads/slatedb`)

Distributed deterministic simulation workload for [SlateDB](https://github.com/slatedb/slatedb)
`0.18.1` (pinned at commit `5c3c3031d2d61df5fb08569608aa4a8b7b9cf215`), testing SlateDB's
consistency models, recovery guarantees, and storage invariants under full fault injection with
Rust SanCov coverage, internal SDK assertions, and host-side [Elle](https://github.com/jepsen-io/elle).

## Topology

Four deterministic nodes per timeline:

| Node | Role |
|---|---|
| `s3` | Durable S3-compatible HTTP object store (`If-None-Match: *`, `If-Match`, `Range`, `ListObjectsV2`, `CopyObject`, multipart upload, batch delete) backed by an ext4 disk with power-loss faults |
| `writer-1` | Primary SlateDB `Db` writer (SSI & SI transactions, WAL flush `50ms`, L0 `4 KiB` / `l0_max_ssts = 4`, Snappy, embedded compactor `100ms`, all 4 GC tasks `200ms` interval / `1s` `min_age`, associative `CsvAppendMergeOperator`) |
| `writer-2` | Competing SlateDB `Db` writer exercising S3 conditional-PUT fencing, WAL fence objects, and failover |
| `reader-1` | Independent SlateDB `DbReader` (`ManagedCheckpoint` polling every `100ms` + pinned `DbReaderMode::Checkpoint(uuid)` + `CsvAppendMergeOperator`) |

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
5. **Database Clones (`AdminBuilder` + `CloneSourceSpec::with_checkpoint`):**
   * Clones from a verified checkpoint, asserts clone state matches the checkpoint, writes & flushes an isolated marker key to the clone, and asserts the parent DB never observes it.
6. **Snapshot Isolation (`IsolationLevel::Snapshot`), `mark_read`, `unmark_write`, and `delete` Tombstones:**
   * Exercised on dedicated auxiliary keys (`d01..d06`), asserting intra-transaction delete masks prior writes and read-your-own-writes holds.
7. **Independent `DbReader` Convergence & Integrity:**
   * Continuously checks `ManagedCheckpoint` reads for zero duplicates/corruptions and verifies full convergence to recovered writer state once faults stop.
8. **Internal SlateDB Rust SDK Assertions ([patches/determinismo-assertions.patch](patches/determinismo-assertions.patch)):**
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

# 2. Cross-compile slatedb-node with Rust SanCov + DWARF symbols:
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
