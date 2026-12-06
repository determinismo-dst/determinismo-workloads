#!/bin/sh
# The failed-parse branch of clang::Interpreter::Parse as a function-level slice, translated to
# GenInterpParse.  `extract-interp-parse.py` copies Interpreter.cpp 565-571 verbatim into
# slices/InterpParseSlice.cpp; this script runs cpp2lean's front end and back end on it.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-interp-parse}
mkdir -p "$OUT" slices
python3 extract-interp-parse.py "$S/clang/lib/Interpreter/Interpreter.cpp" slices/InterpParseSlice.cpp
$R/bin/cpp2lean-ir 'InterpParseSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/InterpParseSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/clang/lib/Interpreter" -I"$S/clang/include" -I"$S/llvm/include" \
  -I"$R/include" -I"$R/tools/clang/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/InterpParseSlice.json" 2> "$OUT/InterpParseSlice.err"
python3 gen.py "$OUT/InterpParseSlice.json" --out ../lean/GenInterpParse --namespace GenInterpParse
