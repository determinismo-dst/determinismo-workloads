# SlateDB Clojure Workload (`workloads/slatedb-clj`)

1-to-1 Clojure replication of [workloads/slatedb](../slatedb/README.md) (Hardcore v3) built on
Determinismo's `determinismo.workload` Clojure SDK, running all 16 scenario commands inside a
**warm long-lived JVM** (`serve-commands` + `warm-run`) with a live **nREPL + CIDER** server
(`port 7888`) on the `:client` node.

## Why Clojure for the Driver

- **Exact parity with `slatedb_test.zig`**: same 5 SlateDB/S3 nodes (`s3`, `writer-1`, `writer-2`,
  `reader-1`, `compactor`), same fault configs, all 16 commands (`ready`, `txn`, `failover`,
  `snapshot`, `checkpoint_clone`, `aux_txn`, `reader`, `reader_latest`, `bulk_scan`, `ttl_check`,
  `batch_status`, `cf_merge_ttl`, `admin_clone_gc`, `segments_scan`, `inspect_files`,
  `conflict_verify`, `converge`), same `serializable` Elle check, and same assertions.
- **Zero per-command JVM startup cost**: the `:client` node boots once during `setup`, AOT-compiles
  `slatedb-clj-workload`, and serves commands over `127.0.0.1:7889` (`warm-run`).
- **Live nREPL & interactive exploration**: connect via `nrepl-proxy.py` inside any Determinismo
  session to inspect cluster state (`(status!)`), hot-redefine driver functions, trigger faults
  (`(w/node! :crash :writer-1)`), or fork/explore directly from the REPL (`(w/fork! 4)`,
  `(w/explore-here! {:branches 16})`).

## Build & Run

```sh
# Build the single-file packed Clojure test program:
zig build slatedb-clj-test

# Explore on Linux KVM (Docker profile):
determinismo explore --program zig-out/bin/slatedb-clj-test --scenario append \
  --memory-mib 2048 --timeline 40s --branches 32

# Explore on macOS Apple Silicon HVF (binary profile for Rust SUT + Clojure client container):
determinismo explore --profile binary --program zig-out/bin/slatedb-clj-test \
  --scenario append --memory-mib 2048 --timeline 40s --branches 16
```
