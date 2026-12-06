#!/bin/sh
# The real JITLink one-shot source slice: generic linker phases, the MachO x86_64 fixup/link
# path, and the x86_64 fixup implementation, with their JITLink headers (release NDEBUG).
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
OUT=${OUT:-ir-jitlink}
TC=${TC:-/opt/homebrew/Cellar/x86_64-unknown-linux-gnu/15.2.0/toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
KEEP='llvm/lib/ExecutionEngine/JITLink/,llvm/ExecutionEngine/JITLink/|llvm/ADT/,llvm/Support/'
mkdir -p "$OUT"
for f in JITLink JITLinkGeneric MachO_x86_64 x86_64; do
  $R/bin/cpp2lean-ir "$KEEP" $S/llvm/lib/ExecutionEngine/JITLink/$f.cpp -- \
    -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot=$SYS \
    -I$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0 \
    -I$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu \
    -I$S/clang/include -I$S/llvm/include -I$R/include -I$R/tools/clang/include \
    -resource-dir $R/lib/clang/23 \
    -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
    > $OUT/$f.json 2> $OUT/$f.err
  echo "$f exit $? $(wc -c < $OUT/$f.json)"
done
