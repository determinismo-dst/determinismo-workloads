#!/bin/sh
# The anonymous-namespace identity branch as a reduced slice, translated to GenAnonNamespace.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-anon-namespace}
mkdir -p "$OUT" slices
python3 extract-anon-namespace.py "$S/clang/lib/Sema/SemaDeclCXX.cpp" slices/AnonNamespaceSlice.cpp
$R/bin/cpp2lean-ir 'AnonNamespaceSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/AnonNamespaceSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/llvm/include" -I"$R/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/AnonNamespaceSlice.json" 2> "$OUT/AnonNamespaceSlice.err"
python3 gen.py "$OUT/AnonNamespaceSlice.json" --out ../lean/GenAnonNamespace --namespace GenAnonNamespace
