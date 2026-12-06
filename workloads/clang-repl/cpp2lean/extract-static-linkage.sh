#!/bin/sh
# The internal-linkage branch as a reduced slice, translated to GenStaticLinkage.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-static-linkage}
mkdir -p "$OUT" slices
python3 extract-static-linkage.py "$S/clang/lib/CodeGen/CodeGenModule.cpp" slices/StaticLinkageSlice.cpp
$R/bin/cpp2lean-ir 'StaticLinkageSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/StaticLinkageSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/clang/include" -I"$S/llvm/include" -I"$R/include" -I"$R/tools/clang/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/StaticLinkageSlice.json" 2> "$OUT/StaticLinkageSlice.err"
python3 gen.py "$OUT/StaticLinkageSlice.json" --out ../lean/GenStaticLinkage --namespace GenStaticLinkage
