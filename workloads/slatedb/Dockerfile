# SPDX-License-Identifier: MIT
# SlateDB 0.18.1 (Apache-2.0, github.com/slatedb/slatedb at 5c3c3031d2) under a determinismo
# workload:
#   - s3:        durable multi-bucket S3-compatible HTTP object store (If-None-Match: *, If-Match,
#                x-amz-meta-* sidecars, Range, ListObjectsV2, CopyObject, multipart upload, batch
#                delete + valid cloud S3 fault injection) on ext4
#   - writer-1:  primary SlateDB Db writer (SSI & SI transactions, WriteBatch, put/get/merge/delete/
#                scan/scan_prefix/scan_prefix_by_recency, mark_read/unmark_write/rollback, TTL,
#                CompactionFilter, BlockTransformer, PrefixExtractor/segments, Foyer+Moka caches,
#                DbSnapshot, Checkpoints, Projected Clones, Admin, WAL separate/disabled, GC)
#   - writer-2:  competing SlateDB Db writer (exercises manifest & WAL fencing + failover)
#   - reader-1:  independent SlateDB DbReader (ManagedCheckpoint + pinned Checkpoint(uuid),
#                WalReader & SstReader file inspection)
#   - compactor: optional standalone SlateDB Compactor process (compactor_mode=standalone)
#
# Built with determinismo's Rust trace-pc-guard coverage (`coverage` feature) + internal SlateDB
# SDK assertions (`patches/determinismo-assertions.patch`) and unstripped symbols in /symbols.
FROM docker.io/library/rust:1.95-slim-bookworm AS build
ARG SLATEDB_COMMIT=5c3c3031d2d61df5fb08569608aa4a8b7b9cf215
RUN apt-get update -q \
 && DEBIAN_FRONTEND=noninteractive apt-get install -y -q --no-install-recommends \
      ca-certificates cmake curl g++ gcc libc6-dev make patch pkg-config \
 && rm -rf /var/lib/apt/lists/*
RUN curl -fsSL -o /tmp/slatedb.tar.gz \
      "https://github.com/slatedb/slatedb/archive/${SLATEDB_COMMIT}.tar.gz" \
 && mkdir -p /src/slatedb \
 && tar -xzf /tmp/slatedb.tar.gz -C /src/slatedb --strip-components=1 \
 && rm /tmp/slatedb.tar.gz
COPY patches /tmp/patches
RUN patch -p1 -d /src/slatedb < /tmp/patches/determinismo-assertions.patch
COPY node /src/app
COPY --from=determinismo-sdk rust /src/determinismo-sdk
WORKDIR /src/app
RUN TARGET="$(rustc -vV | awk '/^host:/{print $2}')" \
 && RUSTFLAGS="-C passes=sancov-module -C llvm-args=-sanitizer-coverage-level=3 \
      -C llvm-args=-sanitizer-coverage-trace-pc-guard -C dwarf-version=5 -C link-arg=-Wl,--build-id \
      --remap-path-prefix=/src/slatedb=/slatedb" \
    cargo build --release --target "${TARGET}" \
 && cp "target/${TARGET}/release/slatedb-node" /usr/local/bin/slatedb-node

FROM docker.io/library/debian:bookworm-slim
RUN apt-get update -q \
 && DEBIAN_FRONTEND=noninteractive apt-get install -y -q --no-install-recommends ca-certificates libgcc-s1 \
 && rm -rf /var/lib/apt/lists/*
COPY --from=build /usr/local/bin/slatedb-node /usr/local/bin/slatedb-node
COPY --from=build /usr/local/bin/slatedb-node /symbols/slatedb-node
ENTRYPOINT ["/usr/local/bin/slatedb-node"]
