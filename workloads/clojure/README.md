# Clojure

Lean models of Clojure's runtime and libraries, written from their source and checked against
real Clojure, and a translator that turns a Clojure project's own code into Lean over those
models, for searches and proofs about the project. The plan and its rules are in
[PLAN.md](PLAN.md).

Findings, each with its reproduction on the real release: [REPROS.md](REPROS.md).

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

- [`core.async`](core.async/README.md): a replica of its channels, written from the source of
  v1.9.865; a search over its interleavings; and A1, found by the search and raced on the real
  core.async: an `alts` that registered an operation, then reaches a put on a closed channel,
  answers `[false closed-port]` even when another thread completed that operation in between, so
  a value taken is lost, a put done is reported not done, and a go block runs on twice. A
  one-expression fix, checked in the replica and on the JVM.
- [`stm`](stm/README.md): a replica of refs and the STM, written from Clojure 1.12.3's
  `LockingTransaction.java`; a search over its interleavings whose histories the Lean replica of
  Elle (`workloads/elle/lean`) judges, as it judges histories recorded on the JVM: snapshot
  isolation holds, and serializability when reads are `ensure`s. And S1: a read after `commute`
  sees commits made after the transaction's read point, so a committed transaction can see part
  of another (`doCommute` starts from the newest value, not the snapshot). A one-line fix,
  checked in the replica and on the JVM.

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
