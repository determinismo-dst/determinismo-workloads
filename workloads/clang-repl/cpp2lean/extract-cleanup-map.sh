#!/bin/sh
# The CleanUpPTU lookup-map loop as a reduced slice, translated to GenCleanup.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-cleanup-map}
mkdir -p "$OUT" slices
python3 extract-cleanup-map.py "$S/clang/lib/Interpreter/IncrementalParser.cpp" slices/CleanupMapSlice.cpp
$R/bin/cpp2lean-ir 'CleanupMapSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/CleanupMapSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/llvm/include" -I"$R/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/CleanupMapSlice.json" 2> "$OUT/CleanupMapSlice.err"
python3 gen.py "$OUT/CleanupMapSlice.json" --out ../lean/GenCleanup --namespace GenCleanup
