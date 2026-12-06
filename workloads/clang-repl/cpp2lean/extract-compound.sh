#!/bin/sh
# The compound-statement and inner-namespace parser loops as a function-level slice, translated
# to GenCompound.  `extract-compound.py` copies ParseStmt.cpp:1141-1292 and
# ParseDeclCXX.cpp:226-262 verbatim; this script runs cpp2lean's front end and back end on them.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-parse-compound}
mkdir -p "$OUT" slices
python3 extract-compound.py "$S/clang/lib/Parse/ParseStmt.cpp" \
  "$S/clang/lib/Parse/ParseDeclCXX.cpp" slices/ParseCompoundSlice.cpp
$R/bin/cpp2lean-ir 'ParseCompoundSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/ParseCompoundSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/clang/lib/Interpreter" -I"$S/clang/lib/Parse" -I"$S/clang/lib/Sema" \
  -I"$S/clang/include" -I"$S/llvm/include" \
  -I"$R/include" -I"$R/tools/clang/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/ParseCompoundSlice.json" 2> "$OUT/ParseCompoundSlice.err"
python3 gen.py "$OUT/ParseCompoundSlice.json" --out ../lean/GenCompound --namespace GenCompound
