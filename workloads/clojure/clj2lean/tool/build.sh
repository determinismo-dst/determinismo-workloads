#!/bin/sh
# Build clj2lean's front end against the pinned Clojure build.
#
#   CLOJURE_CP=/path/to/clojure/target/classes:/path/to/spec.alpha.jar:/path/to/core.specs.alpha.jar \
#     tool/build.sh
#
# CLOJURE_CP must contain Clojure's classes and the two spec jars its boot requires.
set -eu
: "${CLOJURE_CP:?set CLOJURE_CP to the pinned Clojure classpath}"
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mkdir -p "$here/classes"
javac -cp "$CLOJURE_CP" -d "$here/classes" "$here/Analyze.java"
