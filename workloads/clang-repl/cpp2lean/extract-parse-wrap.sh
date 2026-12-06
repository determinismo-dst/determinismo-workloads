#!/bin/sh
# Translate the checked-in ParseOrWrapSlice.cpp (IncrementalParser.cpp 76-96 function-level
# slice: the consumer-rejection return and the hasErrorOccurred branch) into GenParseWrap.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-parse-wrap}
mkdir -p "$OUT"
$R/bin/cpp2lean-ir 'ParseOrWrapSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/ParseOrWrapSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/clang/lib/Interpreter" -I"$S/clang/include" -I"$S/llvm/include" \
  -I"$R/include" -I"$R/tools/clang/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/ParseOrWrapSlice.json" 2> "$OUT/ParseOrWrapSlice.err"
python3 gen.py "$OUT/ParseOrWrapSlice.json" --out ../lean/GenParseWrap --namespace GenParseWrap
