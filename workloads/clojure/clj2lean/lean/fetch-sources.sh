#!/bin/sh
# Fetch the pinned Clojure source tree into upstream/ (git-ignored), the same layout the other
# Lean workloads use for the system they replicate.
#
# The front end and the differentials need a built Clojure checkout on the classpath
# (target/classes). If you already have one, point CLOJURE_HOME at it instead; this script only
# fetches the exact source commit.
set -eu
cd "$(dirname "$0")"
commit=fa861c4ea728b99cdd8daee82de3ae7bb8dfea77
if [ -d upstream/.git ] && [ "$(git -C upstream rev-parse HEAD)" = "$commit" ]; then
  echo "upstream: at $commit"
else
  rm -rf ./upstream
  mkdir -p upstream
  git -C upstream init -q
  git -C upstream remote add origin https://github.com/clojure/clojure.git
  git -C upstream fetch -q --depth 1 origin "$commit"
  git -C upstream checkout -q FETCH_HEAD
  echo "upstream: fetched $commit"
fi
echo "build it with Maven, then set CLOJURE_HOME=$PWD/upstream and CLOJURE_CP to"
echo "  \$CLOJURE_HOME/target/classes:\$HOME/.m2/repository/org/clojure/spec.alpha/0.6.249/spec.alpha-0.6.249.jar:\$HOME/.m2/repository/org/clojure/core.specs.alpha/0.6.148-alpha12/core.specs.alpha-0.6.148-alpha12.jar"
