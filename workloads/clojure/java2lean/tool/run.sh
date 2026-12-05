#!/bin/sh
# Run java2lean's front end.
#
#   CLOJURE_HOME=/path/to/clojure tool/run.sh FILE OUT
set -eu
: "${CLOJURE_HOME:?set CLOJURE_HOME to the pinned Clojure checkout}"
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec java -cp "$here/classes" JavaIr \
  --cp "$CLOJURE_HOME/target/classes" \
  --src "$CLOJURE_HOME/src/jvm" \
  "$@"
