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
  --methods '<init>/2,intern/2,intern/1,getName/0,getNamespace/0,equals/1,hashCode/0,hasheq/0,toString/0,meta/0' \
  --ns SymbolGen --suite symbol --main MainSymbol

# Keyword: its constructor and methods over Symbol/Murmur3; the static intern table is not
# modelled yet, so the differential constructs a Keyword from an interned Symbol.
tool/run.sh "$CLOJURE_HOME/src/jvm/clojure/lang/Keyword.java" "$tmp/keyword.json"
python3 gen.py --ir "$tmp/keyword.json" --out ../clj2lean/lean \
  --methods '<init>/1,hashCode/0,hasheq/0,toString/0,getNamespace/0,getName/0' \
  --ns KeywordGen --suite keyword --main MainKeyword

# Lists: multi-class, inheritance and super dispatch, nested EmptyList, static EMPTY.
for c in Obj ASeq Cons PersistentList; do
  tool/run.sh "$CLOJURE_HOME/src/jvm/clojure/lang/$c.java" "$tmp/$c.json"
done
python3 gen_multi.py --ir "$tmp/Obj.json" "$tmp/ASeq.json" "$tmp/Cons.json" "$tmp/PersistentList.json" \
  --out ../clj2lean/lean --ns ListGen --main MainList

# Maps: arrays and persistent array maps (small maps; the hash-map transition is external).
tool/run.sh "$CLOJURE_HOME/src/jvm/clojure/lang/PersistentArrayMap.java" "$tmp/PersistentArrayMap.json"
python3 gen_multi.py --ir "$tmp/PersistentArrayMap.json" --out ../clj2lean/lean \
  --ns MapGen --suite map --main MainMap

# Vectors: arrays and the small-vector tail (the >32 trie path is external).
tool/run.sh "$CLOJURE_HOME/src/jvm/clojure/lang/PersistentVector.java" "$tmp/PersistentVector.json"
python3 gen_multi.py --ir "$tmp/PersistentVector.json" --out ../clj2lean/lean \
  --ns VectorGen --suite vector --main MainVector

# Var and Namespace: the read-only slice (root, dynamic flag, names, printing).
for c in Var Namespace; do
  tool/run.sh "$CLOJURE_HOME/src/jvm/clojure/lang/$c.java" "$tmp/$c.json"
done
python3 gen_multi.py --ir "$tmp/Var.json" "$tmp/Namespace.json" \
  --out ../clj2lean/lean --ns VarGen --suite var --main MainVar

(cd ../clj2lean/lean && lake build java-model util-model symbol-model keyword-model list-model map-model vector-model var-model world-model)
CLOJURE_CP="$CLOJURE_CP" python3 tests/java_diff.py
CLOJURE_CP="$CLOJURE_CP" python3 tests/util_diff.py
CLOJURE_CP="$CLOJURE_CP" python3 tests/symbol_diff.py
CLOJURE_CP="$CLOJURE_CP" python3 tests/keyword_diff.py
CLOJURE_CP="$CLOJURE_CP" python3 tests/list_diff.py
CLOJURE_CP="$CLOJURE_CP" python3 tests/map_diff.py
CLOJURE_CP="$CLOJURE_CP" python3 tests/vector_diff.py
CLOJURE_CP="$CLOJURE_CP" python3 tests/var_diff.py
CLOJURE_CP="$CLOJURE_CP" python3 tests/world_diff.py
