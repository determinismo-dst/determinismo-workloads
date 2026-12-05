#!/bin/sh
# Run clj2lean's front end: analyze FILE and write its JSON IR to OUT.
#
#   CLOJURE_CP=... tool/run.sh FILE OUT
set -eu
: "${CLOJURE_CP:?set CLOJURE_CP to the pinned Clojure classpath}"
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec java -cp "$CLOJURE_CP:$here/classes" clojure.main "$here/analyze.clj" "$@"
