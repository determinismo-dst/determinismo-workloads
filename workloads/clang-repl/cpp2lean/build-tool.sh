#!/bin/sh
# Builds cpp2lean's front end against a release's static Clang libraries (R: the unpacked
# release). Polly's archives are not in the release; polly_stub.cpp registers nothing in its place.
R=${R:?set R to the unpacked LLVM release or an in-tree build}
CXX=${CXX:-$R/bin/clang++}
D=$(dirname $0)/tool
INCS="-I$R/include"
# An in-tree build keeps Clang's headers in the source/CMake trees.
if [ -d "$R/tools/clang/include" ]; then
  INCS="$INCS -I$R/tools/clang/include -I$R/../clang/include -I$R/../llvm/include"
fi
case "$(uname -s)" in
Darwin)
  # macOS has no --start-group and no libdl/librt; force-load each archive instead.
  set --
  for l in "$R"/lib/libclang[A-Z]*.a "$R"/lib/libLLVM*.a; do
    set -- "$@" -Wl,-force_load,"$l"
  done
  SYSTEM_LIBS=${SYSTEM_LIBS:--L/opt/homebrew/lib -lz -lzstd -lcurses -lxml2}
  $CXX -std=c++17 -fno-rtti $INCS $D/ir.cpp $D/polly_stub.cpp \
    -o $R/bin/cpp2lean-ir "$@" $SYSTEM_LIBS -lpthread -lm
  ;;
*)
  $CXX -std=c++17 -fno-rtti $INCS $D/ir.cpp $D/polly_stub.cpp -o $R/bin/cpp2lean-ir \
    -Wl,--start-group $R/lib/libclang[A-Z]*.a $R/lib/libLLVM*.a -Wl,--end-group \
    -lz ${ZSTD:--lzstd} -lpthread -ldl -lrt -lm
  ;;
esac
