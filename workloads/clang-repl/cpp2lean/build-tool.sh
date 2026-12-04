#!/bin/sh
# Builds cpp2lean's front end against a release's static Clang libraries (R: the unpacked
# release). Polly's archives are not in the release; polly_stub.cpp registers nothing in its place.
R=${R:?set R to the unpacked LLVM release}
D=$(dirname $0)/tool
$R/bin/clang++ -std=c++17 -fno-rtti -I$R/include $D/ir.cpp $D/polly_stub.cpp -o $R/bin/cpp2lean-ir \
  -Wl,--start-group $R/lib/libclang[A-Z]*.a $R/lib/libLLVM*.a -Wl,--end-group \
  -lz ${ZSTD:--lzstd} -lpthread -ldl -lrt -lm
