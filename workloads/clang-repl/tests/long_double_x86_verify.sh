#!/bin/sh
# Cross-compile the C5 long-double format test for x86_64 and run it under Rosetta on arm64.
# On an x86_64 host, `arch -x86_64` is a no-op and the program runs natively.
set -eu
SDK=$(xcrun --show-sdk-path)
CC=${CC:-/usr/bin/clang}
OUT=${TMPDIR:-/tmp}/long_double_x86_verify
"$CC" -arch x86_64 -isysroot "$SDK" -Wno-format \
  -o "$OUT" "$(dirname "$0")/long_double_x86_verify.c"
arch -x86_64 "$OUT"
