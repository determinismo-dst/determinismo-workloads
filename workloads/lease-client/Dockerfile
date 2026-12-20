# SPDX-License-Identifier: MIT
# lease-client (Apache-2.0, github.com/marcbrooker/lease-client at 91b4325) under a determinismo
# workload: one node is a linearizable lock store over TCP (over its records, a fence order); the
# others are clients of distributed-lock-client, the crate's real driver and verified core, with
# the crate's test hooks (validity observer, clock rate error) compiled in, and the crate itself
# built with its determinismo assertions and events (`--features determinismo`, from the patch
# below). The clients record each lease validity interval and each timing-guarded act; the store
# records every applied write and fenced write, and asserts the protocol's shape as it applies them.
#
# Rust is built with determinismo's trace-pc-guard coverage (the SDK's `coverage` feature) and
# debug information kept, so a run's edges are source lines: the crate's, the workload's, and the
# platform's Rust SDK's. The unstripped binary is in /symbols (the platform matches it by build
# id); coverage flags are the ones docs/SDKS.md gives for Rust.
FROM docker.io/library/rust:1.95-slim-bookworm AS build
ARG LEASE_CLIENT_COMMIT=91b432534547d50c11eaeeaf33b04e157a13c7a4
ARG LEASE_CLIENT_SHA256=982959761afd2e8a87762f4866eb587a6a15889e1c33b51ca6f4f76b8fd31ada
RUN apt-get update -q \
 && DEBIAN_FRONTEND=noninteractive apt-get install -y -q --no-install-recommends \
      ca-certificates curl gcc libc6-dev patch \
 && rm -rf /var/lib/apt/lists/*
RUN curl -fsSL -o /tmp/lease-client.tar.gz \
      "https://github.com/marcbrooker/lease-client/archive/${LEASE_CLIENT_COMMIT}.tar.gz" \
 && echo "${LEASE_CLIENT_SHA256}  /tmp/lease-client.tar.gz" | sha256sum -c - \
 && mkdir -p /src/lease-client \
 && tar -xzf /tmp/lease-client.tar.gz -C /src/lease-client --strip-components=1 \
 && rm /tmp/lease-client.tar.gz
# The crate under test's own determinismo assertions and events: the patch adds the optional
# `determinismo` feature to distributed-lock-client, so the driver checks each write the core
# orders and each session it ends inside the crate, not only from the workload around it.
COPY patches /tmp/patches
RUN patch -p1 -d /src/lease-client < /tmp/patches/determinismo-assertions.patch
# The workload's node: /src/app/src, its Cargo.toml and lock. Its dependencies: the crate under
# test (path, the repository's own sources) and the platform's Rust SDK (the determinismo-sdk
# build context).
COPY node /src/app
COPY --from=determinismo-sdk rust /src/determinismo-sdk
WORKDIR /src/app
# The test hooks are a cfg (not a feature), as the crate requires; coverage is rustc's
# trace-pc-guard on the program's own code (--target keeps the flags out of build scripts).
RUN TARGET="$(rustc -vV | awk '/^host:/{print $2}')" \
 && RUSTFLAGS="--cfg distributed_lock_test_hooks \
      -C passes=sancov-module -C llvm-args=-sanitizer-coverage-level=3 \
      -C llvm-args=-sanitizer-coverage-trace-pc-guard -C link-arg=-Wl,--build-id" \
    cargo build --release --target "${TARGET}" --locked --features determinismo \
 && cp "target/${TARGET}/release/lease-node" /usr/local/bin/lease-node

FROM docker.io/library/debian:bookworm-slim
RUN apt-get update -q \
 && DEBIAN_FRONTEND=noninteractive apt-get install -y -q --no-install-recommends libgcc-s1 \
 && rm -rf /var/lib/apt/lists/*
COPY --from=build /usr/local/bin/lease-node /usr/local/bin/lease-node
COPY --from=build /usr/local/bin/lease-node /symbols/lease-node
ENTRYPOINT ["/usr/local/bin/lease-node"]
