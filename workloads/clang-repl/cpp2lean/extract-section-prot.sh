#!/bin/sh
# The Mach-O section permission choice as a reduced slice, translated to GenSectionProt.
set -e
R=${R:?set R to the built LLVM release}
S=${S:?set S to llvm-project at llvmorg-23.1.0}
TC=${TC:?set TC to the x86_64 Linux cross toolchain}
SYS=${SYS:-$TC/x86_64-unknown-linux-gnu/sysroot}
OUT=${OUT:-ir-section-prot}
mkdir -p "$OUT" slices
python3 extract-section-prot.py "$S/llvm/lib/ExecutionEngine/JITLink/MachOLinkGraphBuilder.cpp" \
  slices/SectionProtSlice.cpp
$R/bin/cpp2lean-ir 'SectionProtSlice.cpp|llvm/ADT/,llvm/Support/' \
  "$PWD/slices/SectionProtSlice.cpp" -- \
  -std=c++17 -fno-rtti -DNDEBUG --target=x86_64-unknown-linux-gnu --sysroot="$SYS" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0" \
  -I"$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu" \
  -I"$S/llvm/include" -I"$R/include" \
  -resource-dir "$R/lib/clang/23" \
  -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins \
  > "$OUT/SectionProtSlice.json" 2> "$OUT/SectionProtSlice.err"
python3 gen.py "$OUT/SectionProtSlice.json" --out ../lean/GenSectionProt --namespace GenSectionProt
