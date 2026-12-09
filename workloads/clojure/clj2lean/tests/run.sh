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
  --defs clojure.set/union,clojure.set/intersection,clojure.set/difference,clojure.set/select,clojure.set/rename-keys,clojure.set/index,clojure.set/map-invert,clojure.set/join,clojure.set/subset?,clojure.set/superset?,set-slice/union-count,set-slice/union-has,set-slice/union-empty-count,set-slice/union-one-count,set-slice/difference-count,set-slice/intersection-count,set-slice/index-count,set-slice/index-contains,set-slice/rename-get,set-slice/invert-get,set-slice/join-count,set-slice/join-has,set-slice/join-keymap-count,set-slice/join-keymap-has,set-slice/subset?,set-slice/superset?,set-slice/select-positive-count,set-slice/difference-three-count

# Slice 3: threads, atoms, futures, promises, refs, channels, go blocks; every interleaving
# (Clj/Sched.lean).
tool/run.sh examples/conc.clj "$tmp/conc.json"
python3 gen.py --ir "$tmp/conc.json" --out lean --cases tests/cases_conc.edn --name Conc --conc

# Slice 4: control forms: keyword lookup, case, try/catch/finally, throw, ex-info.
tool/run.sh examples/ctl.clj "$tmp/ctl.json"
python3 gen.py --ir "$tmp/ctl.json" --out lean --cases tests/cases_ctl.edn --name Ctl --conc

# Slice 5: protocols, records, deftypes, extend-protocol, reify.
tool/run.sh examples/types.clj "$tmp/types.json"
python3 gen.py --ir "$tmp/types.json" --out lean --cases tests/cases_types.edn --name Types --conc

# Slice 6: lazy seqs, over clojure.core's own map, filter, take, drop, iterate, concat, ...
# translated from core.clj (examples/clojure_core.clj, the pinned source) with --closure.
tool/run.sh examples/clojure_core.clj "$tmp/core.json"
tool/run.sh examples/lazy.clj "$tmp/lazy.json"
python3 gen.py --ir "$tmp/core.json" "$tmp/lazy.json" --out lean --cases tests/cases_lazy.edn \
  --name Lazy --conc --closure \
  --defs lazy/infinite,lazy/finite,lazy/laziness,lazy/equality,lazy/realized-once,lazy/identity-of-objects,lazy/volatiles,clojure.core/map,clojure.core/filter

(cd lean && lake build)

python3 tests/diff.py --lean lean/.lake/build/bin/total-model \
  --client examples/total.clj --cases tests/cases.edn
python3 tests/diff.py --lean lean/.lake/build/bin/set-model \
  --client examples/set_slice.clj --cases tests/cases_set.edn
python3 tests/conc_diff.py --trials 2000
python3 tests/conc_diff.py --lean lean/.lake/build/bin/ctl-model --client examples/ctl.clj \
  --cases tests/cases_ctl.edn --trials 1
python3 tests/conc_diff.py --lean lean/.lake/build/bin/types-model --client examples/types.clj \
  --cases tests/cases_types.edn --trials 1
python3 tests/conc_diff.py --lean lean/.lake/build/bin/lazy-model --client examples/lazy.clj \
  --cases tests/cases_lazy.edn --trials 1
python3 tests/reader_diff.py
python3 tests/reader_io_diff.py
python3 tests/reader_state_diff.py
