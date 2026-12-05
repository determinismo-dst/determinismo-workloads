#!/bin/sh
# The resolved form of every interpreter source (cpp2lean's front end, tool/ir.cpp), from a
# release's compiler and headers, with the source tree's own headers first so that the
# interpreter's headers are the pinned files. Functions in the C++ standard library's and LLVM's
# ADT/Support headers are translated when the interpreter's code reaches them.
#   R: the unpacked LLVM release; S: llvm-project at the pinned tag; OUT: where the JSON goes.
R=${R:?set R to the unpacked LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
OUT=${OUT:-ir}
KEEP="clang/lib/Interpreter/,include/clang/Interpreter/,clang/tools/clang-repl/|${FOLLOW-/c++/,llvm/ADT/,llvm/Support/}"
EXTRA_INC=${EXTRA_INC:-}
mkdir -p $OUT
for f in ${FILES:-$S/clang/tools/clang-repl/ClangRepl.cpp $S/clang/lib/Interpreter/*.cpp}; do
  b=$(basename $f .cpp); extra=""
  [ $b = Wasm ] && extra="-D__EMSCRIPTEN__"
  $R/bin/cpp2lean-ir "$KEEP" $f -- -std=c++17 -fno-rtti $extra -I$S/clang/lib/Interpreter -I$S/clang/include -I$R/include $EXTRA_INC > $OUT/$b.json 2> $OUT/$b.err
  echo "$b exit $? $(wc -c < $OUT/$b.json)"
done
