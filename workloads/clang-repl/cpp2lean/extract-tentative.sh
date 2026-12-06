#!/bin/sh
# The tentative-definition emission branch as a reduced slice, translated to GenTentative.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-tentative}
mkdir -p "$OUT" slices
python3 extract-tentative.py "$S/clang/lib/CodeGen/CodeGenModule.cpp" slices/TentativeSlice.cpp
$R/bin/cpp2lean-ir 'TentativeSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/TentativeSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/clang/include" -I"$S/llvm/include" -I"$R/include" -I"$R/tools/clang/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/TentativeSlice.json" 2> "$OUT/TentativeSlice.err"
python3 gen.py "$OUT/TentativeSlice.json" --out ../lean/GenTentative --namespace GenTentative
