#!/bin/sh
# Sema::PopDeclContext and forRedeclarationInCurContext as a function-level slice, translated
# to GenSemaNull.  `extract-sema-null.py` copies the two bodies verbatim.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-sema-null}
mkdir -p "$OUT" slices
python3 extract-sema-null.py "$S/clang/lib/Sema/SemaDecl.cpp" \
  "$S/clang/lib/Sema/SemaLookup.cpp" slices/SemaNullSlice.cpp
$R/bin/cpp2lean-ir 'SemaNullSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/SemaNullSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/clang/include" -I"$S/llvm/include" \
  -I"$R/include" -I"$R/tools/clang/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/SemaNullSlice.json" 2> "$OUT/SemaNullSlice.err"
python3 gen.py "$OUT/SemaNullSlice.json" --out ../lean/GenSemaNull --namespace GenSemaNull
