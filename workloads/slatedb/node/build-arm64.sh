#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Cross-compile slatedb-node for aarch64-unknown-linux-musl on macOS (or Linux)
# with full Rust SanCov trace-pc-guard coverage + DWARF debug info for determinismo.
#
# Usage:
#   SLATEDB_SRC=/path/to/slatedb DETERMINISMO_SDK=/path/to/determinismo/sdk/rust ./build-arm64.sh
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd -P)"
WORKLOAD_DIR="$(cd "$DIR/.." && pwd -P)"
SLATEDB_SRC="$(cd "${SLATEDB_SRC:?set SLATEDB_SRC to a SlateDB checkout with patches/determinismo-assertions.patch applied}" && pwd -P)"
DETERMINISMO_SDK="$(cd "${DETERMINISMO_SDK:?set DETERMINISMO_SDK to determinismo/sdk/rust}" && pwd -P)"

# Stage in a fixed path outside DIR so node/Cargo.toml's [workspace] doesn't shadow slatedb's
# workspace root, while keeping RUSTFLAGS remap prefixes stable across incremental builds.
mkdir -p "${TMPDIR:-/tmp}/slatedb-stage-cache"
STAGE="$(cd "${TMPDIR:-/tmp}/slatedb-stage-cache" && pwd -P)"
ln -sfn "$SLATEDB_SRC" "$STAGE/slatedb"
ln -sfn "$DETERMINISMO_SDK" "$STAGE/determinismo-sdk"
mkdir -p "$STAGE/app"
cp "$DIR/Cargo.toml" "$STAGE/app/Cargo.toml"
ln -sfn "$DIR/src" "$STAGE/app/src"

WRAP="${DIR}/target/.zig-wrap"
mkdir -p "$WRAP"

cat > "$WRAP/cc" << 'EOF'
#!/bin/sh
args=""
for a in "$@"; do
    case "$a" in
        --target=*|-U_FORTIFY_SOURCE|-D_FORTIFY_SOURCE*) ;;
        *) args="$args \"$(printf '%s' "$a" | sed 's/"/\\"/g')\"" ;;
    esac
done
eval "exec zig cc -target aarch64-linux-musl $args"
EOF
cat > "$WRAP/cxx" << 'EOF'
#!/bin/sh
args=""
for a in "$@"; do
    case "$a" in
        --target=*|-U_FORTIFY_SOURCE|-D_FORTIFY_SOURCE*) ;;
        *) args="$args \"$(printf '%s' "$a" | sed 's/"/\\"/g')\"" ;;
    esac
done
eval "exec zig c++ -target aarch64-linux-musl $args"
EOF
cat > "$WRAP/ar" << 'EOF'
#!/bin/sh
exec zig ar "$@"
EOF
cat > "$WRAP/ld" << 'EOF'
#!/bin/sh
if [ "${1:-}" = "-flavor" ]; then shift 2; fi
exec zig ld.lld "$@"
EOF
chmod +x "$WRAP/cc" "$WRAP/cxx" "$WRAP/ar" "$WRAP/ld"

export CC_aarch64_unknown_linux_musl="$WRAP/cc"
export CXX_aarch64_unknown_linux_musl="$WRAP/cxx"
export AR_aarch64_unknown_linux_musl="$WRAP/ar"
# Link with zig ld.lld + rustc's self-contained musl libc (futex-based mallocng) instead of
# zig cc's libc (Zig 0.17's SmpAllocator uses a pure spinlock that can trip HVF's 15s
# un-preemptable spin watchdog on 1 vCPU under process_pause).
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER="$WRAP/ld"
export CARGO_TARGET_DIR="${DIR}/target"
export AWS_LC_SYS_NO_ASM=1
export AWS_LC_SYS_NO_JITTER_ENTROPY=1
export RUSTFLAGS="-C linker-flavor=ld.lld -C passes=sancov-module -C llvm-args=-sanitizer-coverage-level=3 -C llvm-args=-sanitizer-coverage-trace-pc-guard -C dwarf-version=5 -C link-arg=--build-id --remap-path-prefix=${SLATEDB_SRC}=/slatedb --remap-path-prefix=${STAGE}/slatedb=/slatedb --remap-path-prefix=${STAGE}/app=/src/app --remap-path-prefix=${DIR}=/src/app"

cd "$STAGE/app"
cargo build --release --target aarch64-unknown-linux-musl
ls -lh "${DIR}/target/aarch64-unknown-linux-musl/release/slatedb-node"
