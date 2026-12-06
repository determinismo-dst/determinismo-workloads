#!/bin/sh
# The mangleSourceName null-identifier dereference as a reduced slice, translated to GenMangleSource.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-mangle-source}
mkdir -p "$OUT" slices
python3 extract-mangle-source.py "$S/clang/lib/AST/ItaniumMangle.cpp" slices/MangleSourceSlice.cpp
$R/bin/cpp2lean-ir 'MangleSourceSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/MangleSourceSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/clang/include" -I"$S/llvm/include" -I"$R/include" -I"$R/tools/clang/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/MangleSourceSlice.json" 2> "$OUT/MangleSourceSlice.err"
python3 gen.py "$OUT/MangleSourceSlice.json" --out ../lean/GenMangleSource --namespace GenMangleSource
