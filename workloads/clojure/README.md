# Clojure

Lean models of Clojure's runtime and libraries, written from their source and checked against
real Clojure, and a translator that turns a Clojure project's own code into Lean over those
models, for searches and proofs about the project. The plan and its rules are in
[PLAN.md](PLAN.md).

## What is here

- [`clj2lean`](clj2lean/README.md), the user-code translator. Real Clojure (pinned to master
  `fa861c4`) reads, macroexpands and analyzes a namespace; `gen.py` lowers the analyzed tree to
  Lean over the hand-written runtime `clj2lean/lean/Clj/Rt.lean`. Two slices, each compared with
  real Clojure: a small example (9 cases) and `clojure.set` with a consumer namespace (28 cases).
- Reader models (`clj2lean/lean/Clj/Reader.lean`, `ReaderIO.lean`), compared with
  `clojure.lang.LispReader` on `tests/reader_corpus.txt` (34 forms), on failing reads (7 cases)
  and on the reader's state across reads (10 cases).
- Theorems about the runtime (`clj2lean/lean/Clj/Proofs.lean`, `RuntimeProofs.lean`): checked
  `long` arithmetic in general, and fixed cases pinning the runtime to the JVM's answers (hashes,
  UTF-16 string counts, map and seq operations). Kernel-checked; axioms `propext`,
  `Classical.choice`, `Quot.sound`.

Next is core.async (PLAN.md, Order).

## Running it

CI runs all of it (`.github/workflows/clojure-lean.yml`). By hand:

```sh
cd clj2lean/lean && lake build            # the models, the slices, the theorems

# real Clojure at the pinned commit, and its spec dependencies
git clone https://github.com/clojure/clojure /tmp/clojure
git -C /tmp/clojure checkout fa861c4ea728b99cdd8daee82de3ae7bb8dfea77
(cd /tmp/clojure && mvn -q -B -Dmaven.test.skip=true package \
  dependency:build-classpath -Dmdep.outputFile=/tmp/clojure-deps.txt)
export CLOJURE_CP="/tmp/clojure/target/classes:$(cat /tmp/clojure-deps.txt)"

cd clj2lean && tool/build.sh && tests/run.sh   # translate, build, compare
```
