#!/bin/sh
# The ORC/LLJIT slice used by C98: LLJIT, the JITDylib/materialization core, the object-layer
# bridge and the IR compile layer, with the ORC headers they reach. The full JITLink library is
# external; the real one-shot source is extracted by extract-jitlink.sh. This is the release
# (NDEBUG) ORC slice; this slice is the ORC side.
#   R: the unpacked/built LLVM release; S: llvm-project at the pinned tag; OUT: where the JSON goes.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
OUT=${OUT:-ir-jit}
TC=${TC:-/opt/homebrew/Cellar/x86_64-unknown-linux-gnu/15.2.0/toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
KEEP='llvm/lib/ExecutionEngine/Orc/,llvm/ExecutionEngine/Orc/|llvm/ADT/,llvm/Support/'
mkdir -p "$OUT"
for f in LLJIT Core ObjectLinkingLayer IRCompileLayer; do
  $R/bin/cpp2lean-ir "$KEEP" $S/llvm/lib/ExecutionEngine/Orc/$f.cpp -- \
    -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot=$SYS \
    -I$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0 \
    -I$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu \
    -I$S/clang/include -I$S/llvm/include -I$R/include -I$R/tools/clang/include \
    -resource-dir $R/lib/clang/23 \
    -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
    > $OUT/$f.json 2> $OUT/$f.err
  echo "$f exit $? $(wc -c < $OUT/$f.json)"
done
