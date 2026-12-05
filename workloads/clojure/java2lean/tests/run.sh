#!/bin/sh
# The first Java slice end to end: javac AST -> JSON -> Lean -> compare with the JVM.
#
#   CLOJURE_HOME=/path/to/clojure tests/run.sh
set -eu
: "${CLOJURE_HOME:?set CLOJURE_HOME to the pinned Clojure checkout}"
: "${CLOJURE_CP:=${CLOJURE_HOME}/target/classes}"
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/.." && pwd)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/java2lean.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

tool/build.sh

# The object bootstrap: MapEntry (fields, constructors, virtual/static calls, new).
tool/run.sh "$CLOJURE_HOME/src/jvm/clojure/lang/MapEntry.java" "$tmp/mapentry.json"
python3 gen.py --ir "$tmp/mapentry.json" --out ../clj2lean/lean

# The kernel's equality/hash: Util's identical, equals, hash, hashCombine, isInteger.
tool/run.sh "$CLOJURE_HOME/src/jvm/clojure/lang/Util.java" "$tmp/util.json"
python3 gen.py --ir "$tmp/util.json" --out ../clj2lean/lean \
  --methods equals/2,identical/2,hash/1,hashCombine/2,isInteger/1 \
  --ns UtilGen --suite util --main MainUtil

# Symbol: the first class the reader needs, over Util's equality/hash.
tool/run.sh "$CLOJURE_HOME/src/jvm/clojure/lang/Symbol.java" "$tmp/symbol.json"
python3 gen.py --ir "$tmp/symbol.json" --out ../clj2lean/lean \
  --methods '<init>/2,intern/2,intern/1,getName/0,getNamespace/0,equals/1,hashCode/0,toString/0,meta/0' \
  --ns SymbolGen --suite symbol --main MainSymbol

(cd ../clj2lean/lean && lake build java-model util-model symbol-model)
CLOJURE_CP="$CLOJURE_CP" python3 tests/java_diff.py
CLOJURE_CP="$CLOJURE_CP" python3 tests/util_diff.py
CLOJURE_CP="$CLOJURE_CP" python3 tests/symbol_diff.py
