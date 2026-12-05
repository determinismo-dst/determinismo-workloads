#!/bin/sh
# Start the pinned Clojure REPL (or run a file).
set -eu
: "${CLOJURE_HOME:?set CLOJURE_HOME to the pinned Clojure checkout}"
if [ -n "${CLOJURE_CP:-}" ]; then
  cp="$CLOJURE_CP"
else
  cp="$CLOJURE_HOME/target/classes:$HOME/.m2/repository/org/clojure/spec.alpha/0.6.249/spec.alpha-0.6.249.jar:$HOME/.m2/repository/org/clojure/core.specs.alpha/0.6.148-alpha12/core.specs.alpha-0.6.148-alpha12.jar"
fi
exec java -cp "$cp" clojure.main "$@"
