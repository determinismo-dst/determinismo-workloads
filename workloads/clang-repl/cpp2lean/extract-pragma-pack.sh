#!/bin/sh
# The unterminated #pragma pack diagnostic stack walk as a reduced slice, translated to
# GenPragmaPack.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-pragma-pack}
mkdir -p "$OUT" slices
python3 extract-pragma-pack.py "$S/clang/lib/Sema/SemaAttr.cpp" slices/PragmaPackSlice.cpp
$R/bin/cpp2lean-ir 'PragmaPackSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/PragmaPackSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/llvm/include" -I"$R/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/PragmaPackSlice.json" 2> "$OUT/PragmaPackSlice.err"
python3 gen.py "$OUT/PragmaPackSlice.json" --out ../lean/GenPragmaPack --namespace GenPragmaPack
