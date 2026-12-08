# Clojure: the plan

Lean models of Clojure's runtime and libraries, written from their source and checked against
real Clojure, that a Clojure project is translated against, so that properties of the project can
be searched for counterexamples and proved.

## How the work is done

1. **Models are written by hand, from the source.** Each model follows the code it models,
   citing file and line at a pinned commit (`src/clj/clojure/core/async/impl/channels.clj`,
   `src/jvm/clojure/lang/Atom.java`), at the level of detail a proof can use. They are not
   mechanical translations of Clojure's Java or Clojure source, and they are not written from
   the documentation alone: a model written from the docs repeats the reader's assumptions, one
   written from the code finds where the code departs from the docs.
2. **Each area has a spec and a replica.** The spec is what Clojure promises: the docstrings and
   reference pages, cited. The replica is how the code does it. A Lean proof that the replica
   refines the spec is the main result; where the proof fails, the failing case is a
   counterexample, run on real Clojure as a test. A search over the replica comes first, to find
   such cases cheaply before the proof.
3. **Every model is checked against real Clojure.** The same operations run on the model and on
   the pinned Clojure (and library) release, compared output for output, in CI.
4. **A project's own code is translated; what it calls is modeled.** `clj2lean` uses the real
   Clojure compiler as its front end (macroexpansion, analysis, resolved calls) and lowers the
   result to Lean over the models. Whatever the models do not cover is an explicit external that
   stops the run, listed per project; nothing is guessed.
5. **Translation of Clojure's own code comes later, piece by piece.** Only where a proof that the
   actual code matches the replica is worth its cost, as for clang-repl's `Value`
   (`Diff.Sim.refines`): intricate code where a bug would matter.
6. **Concurrency is part of the model.** Threads interleave at the model's atomic steps (a
   channel's lock, a compare-and-set, a volatile write) under a scheduler the searches enumerate
   and the proofs quantify over. Interleavings are sequentially consistent at first, stated as an
   assumption; the Java memory model comes in where a result depends on it.
7. **Promised consistency models are checked with Elle.** Where Clojure promises one (refs and
   the STM: snapshot isolation, serializable reads with `ensure`; an atom: linearizable), the
   histories of the replica's interleavings and of JVM runs are judged by the Lean replica of
   Elle in `workloads/elle/lean` (list-append and rw-register, Adya's anomalies), refs holding
   vectors written with `alter conj`. A channel promises no transactional model: each operation
   is atomic, so JVM histories of channel operations are checked for linearizability against
   the channel replica.
8. **A finding is one root cause.** Reproduced on a released version, with a control that does
   not fail, and the tracker searched. Variants of one cause are one finding.

## Order

1. **core.async**, pinned to a release when its replica starts:
   - `ManyToManyChannel`: put, take, close; the fixed, dropping and sliding buffers; the queues of
     pending puts and takes and their cleanup; the limit of 1024 pending operations;
   - `alts!`: one flag shared by the handlers, so one operation commits; the port order;
   - go blocks as lightweight threads that park at channel operations, on the dispatch pool;
     `thread`, `timeout`;
   - spec: values leave a channel in the order they entered it; none is lost or delivered twice;
     after `close!`, buffered values are still taken, then `nil`; `alts!` completes exactly one
     operation; pending puts past the limit throw.
2. **Reference state**: refs and the STM (first, for Elle: `stm/`), atoms (compare-and-set,
   validators, watches), Vars (roots, thread bindings, binding conveyance to futures and go
   blocks), then agents.
3. **Values**: the persistent collections, seqs and laziness, equality and hashing. The runtime
   in `clj2lean/lean/Clj/Rt.lean` is the start; it is reviewed against the source.
4. **The translator**: rest parameters, `try`/`catch`, protocols, records, and calls into the
   models above, driven by real projects.

## Gates

- CI green on every push (`.github/workflows/clojure-lean.yml`): the models build, every theorem
  is checked by the kernel, and every comparison with real Clojure agrees.
- Each theorem's `#print axioms` shows at most `propext`, `Classical.choice` and `Quot.sound`:
  no `sorry`, no `native_decide`.
- A count of theorems is not a result. A theorem about a fixed input pins the model to the JVM's
  answer; the results are the general ones.

## What was kept from the earlier branch

The earlier `clojure-reader` branch translated Clojure's own compiler and Java classes. This
branch keeps its user-code translator (`clj2lean`: the front end and `gen.py`) with its two
slices, the hand-written runtime, the reader models and the comparisons with real Clojure.
The translated compiler, the bytecode emitter and the Java translator stay in that branch's
history.
