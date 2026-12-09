#!/bin/sh
# java2lean's front end: Java sources to JSON.
#
#   tool/run.sh OUT.json CLASSPATH FILE.java...
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec java \
  --add-exports jdk.compiler/com.sun.tools.javac.api=ALL-UNNAMED \
  --add-exports jdk.compiler/com.sun.tools.javac.code=ALL-UNNAMED \
  --add-exports jdk.compiler/com.sun.tools.javac.tree=ALL-UNNAMED \
  --add-exports jdk.compiler/com.sun.tools.javac.util=ALL-UNNAMED \
  -cp "$here/classes" JavaFront "$@"
