#!/bin/sh
set -eu
set -o pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/../.." && pwd)
cd "$root"
export CLOJURE_HOME="${CLOJURE_HOME:?set CLOJURE_HOME to the pinned Clojure checkout}"
export CLOJURE_CP="${CLOJURE_CP:?set CLOJURE_CP to the pinned Clojure classpath}"
{
  (cd lean && lake build Clj Clj.BytecodeProofs Clj.DynamicClassLoader Clj.ClojureProofs core-analyze core-eval core-reader)
  tests/run.sh
} 2>&1 | tee lean/results/summary.txt
