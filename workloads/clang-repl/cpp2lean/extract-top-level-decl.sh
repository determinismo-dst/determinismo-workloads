#!/bin/sh
# `TopLevelStmtDecl::getSourceRange` as a function-level slice, translated to GenTopLevel.
# `extract-top-level-decl.py` copies Decl.cpp:5883-5885 verbatim into
# slices/TopLevelDeclSlice.cpp; this script runs cpp2lean's front end and back end on it.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-top-level-decl}
mkdir -p "$OUT" slices
python3 extract-top-level-decl.py "$S/clang/lib/AST/Decl.cpp" slices/TopLevelDeclSlice.cpp
$R/bin/cpp2lean-ir 'TopLevelDeclSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/TopLevelDeclSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/clang/lib/Interpreter" -I"$S/clang/include" -I"$S/llvm/include" \
  -I"$R/include" -I"$R/tools/clang/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/TopLevelDeclSlice.json" 2> "$OUT/TopLevelDeclSlice.err"
python3 gen.py "$OUT/TopLevelDeclSlice.json" --out ../lean/GenTopLevel --namespace GenTopLevel
