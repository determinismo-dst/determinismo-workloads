#!/bin/sh
# The #225868 ExprWithCleanups strip + ActOnFinishFullExpr slice, translated to GenValueCleanup.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-value-cleanup}
mkdir -p "$OUT" slices
python3 extract-value-cleanup.py "$S/clang/lib/Interpreter/InterpreterValuePrinter.cpp" \
  slices/ValueCleanupSlice.cpp
$R/bin/cpp2lean-ir 'ValueCleanupSlice.cpp|' \
  "$PWD/slices/ValueCleanupSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/clang/include" -I"$S/llvm/include" -I"$R/include" -I"$R/tools/clang/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/ValueCleanupSlice.json" 2> "$OUT/ValueCleanupSlice.err"
python3 gen.py "$OUT/ValueCleanupSlice.json" --out ../lean/GenValueCleanup --namespace GenValueCleanup
