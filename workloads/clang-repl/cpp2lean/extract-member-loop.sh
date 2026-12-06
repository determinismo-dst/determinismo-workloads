#!/bin/sh
# The member-specification loop as a reduced function-level slice, translated to GenMemberLoop.
# `extract-member-loop.py` copies ParseDeclCXX.cpp:3689-3701 verbatim into the wrapper.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-member-loop}
mkdir -p "$OUT" slices
python3 extract-member-loop.py "$S/clang/lib/Parse/ParseDeclCXX.cpp" slices/MemberLoopSlice.cpp
$R/bin/cpp2lean-ir 'MemberLoopSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/MemberLoopSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/clang/include" -I"$S/llvm/include" \
  -I"$R/include" -I"$R/tools/clang/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/MemberLoopSlice.json" 2> "$OUT/MemberLoopSlice.err"
python3 gen.py "$OUT/MemberLoopSlice.json" --out ../lean/GenMemberLoop --namespace GenMemberLoop
