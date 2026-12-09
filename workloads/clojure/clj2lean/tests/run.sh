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

# Slice 7: dom-top (aphyr/dom-top at v1.0.11; its src and riddley's on CLOJURE_CP, DOMTOP_SRC the
# checkout): real-pmap's threads, thread group and interrupts, as released and with
# tests/domtop_fix.patch.
: "${DOMTOP_SRC:?set DOMTOP_SRC to a checkout of aphyr/dom-top at v1.0.11}"
domtop_defs=domtop/pmap-inc,domtop/pmap-throws,domtop/pmap-interrupts-waiter,domtop/pmap-interrupts-started-waiter,domtop/retries
mkdir -p "$tmp/domtop-fix"
cp -r "$DOMTOP_SRC/src" "$tmp/domtop-fix/"
(cd "$tmp/domtop-fix" && patch -s -p1 < "$here/domtop_fix.patch")
tool/run.sh "$DOMTOP_SRC/src/dom_top/core.clj" "$tmp/domtop.json"
tool/run.sh examples/domtop.clj "$tmp/domtop-x.json"
python3 gen.py --ir "$tmp/core.json" "$tmp/domtop.json" "$tmp/domtop-x.json" --out lean \
  --cases tests/cases_domtop.edn --name DomTop --conc --closure --defs "$domtop_defs"
CLOJURE_CP="$tmp/domtop-fix/src:$CLOJURE_CP" tool/run.sh "$tmp/domtop-fix/src/dom_top/core.clj" "$tmp/domtop-fix.json"
python3 gen.py --ir "$tmp/core.json" "$tmp/domtop-fix.json" "$tmp/domtop-x.json" --out lean \
  --cases tests/cases_domtop.edn --name DomTopFixed --conc --closure --defs "$domtop_defs"

# Slice 8: tesser (aphyr/tesser at release 1.0.10, TESSER_SRC the checkout; its core/src and
# interval-metrics on CLOJURE_CP): a parallel fold's worker futures, an iterator under a lock, a
# combine under another.
: "${TESSER_SRC:?set TESSER_SRC to a checkout of aphyr/tesser at 1.0.10}"
tool/run.sh "$TESSER_SRC/core/src/tesser/utils.clj" "$tmp/tesser-utils.json"
tool/run.sh "$TESSER_SRC/core/src/tesser/core.clj" "$tmp/tesser-core.json"
tool/run.sh examples/tesser.clj "$tmp/tesser-x.json"
python3 gen.py --ir "$tmp/core.json" "$tmp/tesser-utils.json" "$tmp/tesser-core.json" "$tmp/tesser-x.json" \
  --out lean --cases tests/cases_tesser.edn --name Tesser --conc --closure \
  --defs tesser/sum,tesser/strs,tesser/mapped,tesser/counted

# Slice 9: bifurcan-clj (aphyr/bifurcan-clj at fd9185f, BCLJ_SRC the checkout; its src and
# lacuna/bifurcan's classes at fd02488, the commit java2lean translates, on CLOJURE_CP): Clojure
# calling the translated bifurcan in one world, linked through lean/link-bifurcan.json (java2lean's
# bifurcan suite writes it). clojure.core.protocols and clojure.datafy are the pinned commit's.
: "${BCLJ_SRC:?set BCLJ_SRC to a checkout of aphyr/bifurcan-clj at fd9185f}"
tool/run.sh examples/clojure_core_protocols.clj "$tmp/clj-protocols.json"
tool/run.sh examples/clojure_datafy.clj "$tmp/clj-datafy.json"
for n in core map list set; do
  tool/run.sh "$BCLJ_SRC/src/bifurcan_clj/$n.clj" "$tmp/bclj-$n.json"
done
tool/run.sh examples/bclj.clj "$tmp/bclj-x.json"
python3 gen.py --ir "$tmp/core.json" "$tmp/clj-protocols.json" "$tmp/clj-datafy.json" \
  "$tmp/bclj-core.json" "$tmp/bclj-map.json" "$tmp/bclj-list.json" "$tmp/bclj-set.json" \
  "$tmp/bclj-x.json" --out lean --cases tests/cases_bclj.edn --name Bclj --solo --closure \
  --java lean/link-bifurcan.json \
  --defs bclj/map-put-get,bclj/map-from-size,bclj/map-remove,bclj/map-update,bclj/map-datafy,bclj/list-ops,bclj/list-seq,bclj/set-ops

# Slice 10: jepsen.history.core (jepsen-io/history at 1a00dec, HISTORY_SRC the checkout; its src,
# potemkin's, dom-top's and tesser's on CLOJURE_CP): deftypes the runtime calls through their
# interfaces, as released and with tests/history_fix.patch (H1).
: "${HISTORY_SRC:?set HISTORY_SRC to a checkout of jepsen-io/history at 1a00dec}"
hcore_defs=hcore/sv-count,hcore/sv-nth,hcore/sv-nth-default,hcore/sv-seq,hcore/sv-get,hcore/sv-invoke,hcore/sv-vector?,hcore/sv-eq,hcore/sv-peek,hcore/sv-chunks,hcore/sv-loads-once,hcore/sv-reduce,hcore/sv-reduce-init,hcore/sv-into,hcore/sv-conj,hcore/sv-eq-left,hcore/chunked-reduce,hcore/chunks-vec,hcore/scv-nth,hcore/scv-count,hcore/scv-reduce,hcore/scv-seq,hcore/scv-into,hcore/scv-eq,hcore/chunk-id
mkdir -p "$tmp/history-fix"
cp -r "$HISTORY_SRC/src" "$tmp/history-fix/"
(cd "$tmp/history-fix" && patch -s -p1 < "$here/history_fix.patch")
tool/run.sh "$HISTORY_SRC/src/jepsen/history/core.clj" "$tmp/hcore.json"
tool/run.sh examples/hcore.clj "$tmp/hcore-x.json"
python3 gen.py --ir "$tmp/core.json" "$tmp/tesser-utils.json" "$tmp/hcore.json" "$tmp/hcore-x.json" \
  --out lean --cases tests/cases_hcore.edn --name HCore --conc --closure --defs "$hcore_defs"
CLOJURE_CP="$tmp/history-fix/src:$CLOJURE_CP" tool/run.sh "$tmp/history-fix/src/jepsen/history/core.clj" "$tmp/hcore-fix.json"
python3 gen.py --ir "$tmp/core.json" "$tmp/tesser-utils.json" "$tmp/hcore-fix.json" "$tmp/hcore-x.json" \
  --out lean --cases tests/cases_hcore.edn --name HCoreFixed --conc --closure --defs "$hcore_defs"

# Slice 11: jepsen.history.task (the same checkout; tools.logging on CLOJURE_CP): tasks, deftypes
# with mutable fields, and the executor's state over translated bifurcan (linked as slice 9's).
tool/run.sh "$HISTORY_SRC/src/jepsen/history/task.clj" "$tmp/htask.json"
tool/run.sh examples/htask.clj "$tmp/htask-x.json"
python3 gen.py --ir "$tmp/core.json" "$tmp/domtop.json" "$tmp/htask.json" "$tmp/htask-x.json" \
  --out lean --cases tests/cases_htask.edn --name HTask --conc --closure --java lean/link-bifurcan.json \
  --defs htask/submit-one,htask/run-one,htask/with-deps,htask/chain,htask/throws,htask/catch-passes,htask/cancel,htask/equality,htask/claim,htask/bfs

# Slice 12: jepsen.history.task's executor: a ThreadPoolExecutor's workers taking tasks from the
# StateQueue under a ReentrantLock and its Condition, explored at synchronization actions with
# one keep-alive timeout anywhere.
tool/run.sh examples/hexec.clj "$tmp/hexec-x.json"
python3 gen.py --ir "$tmp/core.json" "$tmp/domtop.json" "$tmp/htask.json" "$tmp/hexec-x.json" \
  --out lean --cases tests/cases_hexec.edn --name HExec --conc --atomic-heap --timeouts 1 --closure \
  --java lean/link-bifurcan.json --defs hexec/one,hexec/one-throws,hexec/dep-txn

(cd lean && lake build && lake build bclj-model htask-model hexec-model)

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
python3 tests/conc_diff.py --lean lean/.lake/build/bin/domtop-model --client examples/domtop.clj \
  --cases tests/cases_domtop.edn --trials 300
CLOJURE_CP="$tmp/domtop-fix/src:$CLOJURE_CP" python3 tests/conc_diff.py \
  --lean lean/.lake/build/bin/domtop-fixed-model --client examples/domtop.clj \
  --cases tests/cases_domtop.edn --trials 300
python3 tests/conc_diff.py --lean lean/.lake/build/bin/tesser-model --client examples/tesser.clj \
  --cases tests/cases_tesser.edn --trials 500
python3 tests/diff.py --lean lean/.lake/build/bin/bclj-model \
  --client examples/bclj.clj --cases tests/cases_bclj.edn
python3 tests/conc_diff.py --lean lean/.lake/build/bin/hcore-model --client examples/hcore.clj \
  --cases tests/cases_hcore.edn --trials 1
CLOJURE_CP="$tmp/history-fix/src:$CLOJURE_CP" python3 tests/conc_diff.py \
  --lean lean/.lake/build/bin/hcore-fixed-model --client examples/hcore.clj \
  --cases tests/cases_hcore.edn --trials 1
python3 tests/conc_diff.py --lean lean/.lake/build/bin/htask-model --client examples/htask.clj \
  --cases tests/cases_htask.edn --trials 1
python3 tests/conc_diff.py --lean lean/.lake/build/bin/hexec-model --client examples/hexec.clj \
  --cases tests/cases_hexec.edn --trials 20
python3 tests/reader_diff.py
python3 tests/reader_io_diff.py
python3 tests/reader_state_diff.py
