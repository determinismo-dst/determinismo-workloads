#!/bin/sh
# The whole Clojure translation slices end to end.
#
#   CLOJURE_HOME=/path/to/clojure \
#   CLOJURE_CP="$CLOJURE_HOME/target/classes:...spec jars..." tests/run.sh
set -eu
: "${CLOJURE_HOME:?set CLOJURE_HOME to the pinned Clojure checkout}"
: "${CLOJURE_CP:?set CLOJURE_CP to the pinned Clojure classpath}"
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/.." && pwd)

(cd "$root/clj2lean" && tests/run.sh)
(cd "$root/java2lean" && tests/run.sh)
