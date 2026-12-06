#!/bin/sh
# The actual clang-repl driver loop as a function-level slice, translated to GenReplLoop.
# `extract-repl-loop.py` copies ClangRepl.cpp 373-422 verbatim into slices/ReplLoopSlice.cpp;
# this script then runs cpp2lean's front end and back end on that slice.  The standard library
# is outside the slice (std::string/std::optional calls are explicit external models in
# Diff/ReplLoop.lean); llvm/ADT and llvm/Support are followed.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-repl-loop}
mkdir -p "$OUT" slices
python3 extract-repl-loop.py "$S/clang/tools/clang-repl/ClangRepl.cpp" slices/ReplLoopSlice.cpp
$R/bin/cpp2lean-ir 'ReplLoopSlice.cpp|llvm/ADT/,llvm/Support/,clang/include/clang/Interpreter/' \
  "$PWD/slices/ReplLoopSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/clang/include" -I"$S/llvm/include" -I"$R/include" -I"$R/tools/clang/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/ReplLoopSlice.json" 2> "$OUT/ReplLoopSlice.err"
python3 gen.py "$OUT/ReplLoopSlice.json" --out ../lean/GenReplLoop --namespace GenReplLoop
