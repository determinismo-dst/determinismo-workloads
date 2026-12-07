#!/bin/sh
# The vertical slices end to end: analyze the consumer (and, for clojure.set, its source),
# generate Lean, build, and compare each slice with real Clojure on its cases.
#
#   CLOJURE_CP=... tests/run.sh
set -eu
: "${CLOJURE_CP:?set CLOJURE_CP to the pinned Clojure classpath}"
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/.." && pwd)
cd "$root"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/clj2lean.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

# Slice 1: the kernel example.
tool/run.sh examples/total.clj "$tmp/total.json"
python3 gen.py --ir "$tmp/total.json" --out lean --cases tests/cases.edn --name Total

# Slice 2: clojure.set, translated from its pinned source, plus a consumer namespace.
tool/run.sh examples/clojure_set.clj "$tmp/set.json"
tool/run.sh examples/set_slice.clj "$tmp/set_slice.json"
python3 gen.py \
  --ir "$tmp/set.json" "$tmp/set_slice.json" \
  --out lean --cases tests/cases_set.edn --name Set \
  --defs clojure.set/union,clojure.set/intersection,clojure.set/difference,clojure.set/select,clojure.set/rename-keys,clojure.set/index,clojure.set/map-invert,clojure.set/join,clojure.set/subset?,clojure.set/superset?,set-slice/union-count,set-slice/union-has,set-slice/union-empty-count,set-slice/union-one-count,set-slice/difference-count,set-slice/intersection-count,set-slice/index-count,set-slice/index-contains,set-slice/rename-get,set-slice/invert-get,set-slice/join-count,set-slice/join-has,set-slice/join-keymap-count,set-slice/join-keymap-has,set-slice/subset?,set-slice/superset?,set-slice/select-positive-count

(cd lean && lake build)
(cd lean && lake build Clj.ClojureProofs)

python3 tests/diff.py --lean lean/.lake/build/bin/total-model \
  --client examples/total.clj --cases tests/cases.edn
python3 tests/diff.py --lean lean/.lake/build/bin/set-model \
  --client examples/set_slice.clj --cases tests/cases_set.edn
if [ -n "${CLOJURE_HOME:-}" ]; then
  python3 tests/core_expand_diff.py
fi
python3 tests/reader_diff.py
python3 tests/reader_macros_diff.py
python3 tests/reader_io_diff.py
python3 tests/reader_state_diff.py
python3 tests/compiler_analyzer_diff.py
python3 tests/compiler_analyze_diff.py
python3 tests/compiler_state_check.py
python3 tests/bytecode_diff.py
python3 tests/protocol_diff.py
python3 tests/runtime_diff.py
python3 tests/map_diff.py
python3 tests/rt_diff.py
python3 ../java2lean/tests/vector_diff.py
python3 tests/classloader_check.py
