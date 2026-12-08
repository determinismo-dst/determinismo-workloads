# Adya's thesis in Lean 4

A machine-checked formalization of Atul Adya's PhD thesis, *Weak Consistency: A Generalized
Theory and Optimistic Implementations for Distributed Transactions* (MIT, 1999;
[MIT-LCS-TR-786](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-786.pdf), advisor
Barbara Liskov). The thesis is the origin of the "Adya" definitions of isolation levels (G0,
G1a–c, G2, G-single, PL-1 … PL-3, PL-2+, PL-SI) that Jepsen's Elle, Hermitage and most later
work use.

* **The thesis's theory and mechanisms are formalized and proved**: Chapters 3 and 4 and
  Appendix A, and the mechanisms of Chapter 5 and Appendix B, both from the rules they enforce
  and, for CLOCC and multistamps, as a message-level state machine. 8,000 lines of Lean 4.36 in
  `Adya/`, no `sorry`, only Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`). `Axioms.lean` prints the axioms of 97 headline theorems. The simulation study
  is the main thing left out ([what else, and why](#what-is-not-formalized)).
* **No dependencies** (not even Mathlib): `lake build` checks it all in about 15 seconds.
* **Three of the thesis's results are false as stated.** Each is repaired by an assumption the
  thesis uses implicitly, and each counterexample is checked: [Findings](#findings). A review
  of the thesis is in [REVIEW.md](REVIEW.md).

```sh
cd workloads/adya/lean
lake build                  # checks every proof
lake env lean Axioms.lean   # lists the axioms of the main theorems
```

## The thesis's idea in one paragraph

Before Adya, the ANSI SQL isolation levels were defined by forbidding interleavings of reads and
writes (dirty reads, fuzzy reads, phantoms). That amounts to describing a lock-based
implementation, and it rules out optimistic and multi-version databases. Adya instead defines a
**history**: which transaction read which version of which object, and the **version order** of
each object. From it he builds the **direct serialization graph** (DSG), whose nodes are the
committed transactions and whose edges are *write-dependencies* (`ww`: installs the next
version), *read-dependencies* (`wr`: reads a version) and *anti-dependencies* (`rw`: overwrites
a version read). Each isolation level is then defined by the **cycles it forbids**. PL-3
(serializability) forbids every cycle; PL-2+ forbids cycles with exactly one anti-dependency
edge; and so on. The definitions say nothing about locks or timestamps, so any implementation
can be checked against them.

## What is formalized

Thesis results, with the Lean names that state them:

| Thesis | Lean | Status |
|---|---|---|
| §3.1 histories, version order `≪`, Defs 2–8: `wr`, `rw`, `ww`, DSG | `History`, `VO`, `WR`, `RW`, `WW`, `dsg` (History.lean) | modelled ([simplifications](#the-model-and-its-simplifications)) |
| §3.2 G0, G1a–c, G2, G2-item; PL-1, PL-2, PL-2.99, PL-3 | Phenomena.lean | modelled; the thesis's cycle wording proved equal to relational forms; hierarchy |
| §3.1.3, §3.2 predicates: version sets, predicate dependencies, G2-item, G1-predB, PL-2″, phantoms | `PHistory` (Predicates.lean) | modelled; agrees with the item levels when there are no predicates; **H_phantom: PL-2.99 but not PL-3**; H_atomicreads: PL-2 but not PL-2″ |
| §3.2 G1-predA, PL-2′ | `PTiming`, `G1predA` (PredicatesMore.lean) | modelled with the times of generated writes and predicate reads; PL-2″ ⇒ PL-2′; H_atomicreads PL-2′ but not PL-2″; with the read mid-write, not PL-2′ |
| §3.3 mixed histories, MSG, Def. 10 mixing-correct, **Mixing Theorem** (informal in the thesis) | Mixing.lean | **proved, made precise**: mixing-correct ⇔ one serial order explains every transaction at its own level (`mixingCorrect_iff`); locking produces mixing-correct histories |
| §3.3.2 SQL statement atomicity: MSSG, G-SQL-atomic | PredicatesMore.lean | **proved**: statements of PL-3 transactions are atomic when the MSG is acyclic; H_sqlinsert is PL-2″ and mixing-correct at PL-2, yet G-SQL-atomic |
| §3.4 PL-3 is conflict-serializability (cited, not proved, in the thesis) | `PL3_iff_serializable` | **proved**, both directions; with predicates, PL-3 ⇒ a serial order that also explains what predicate reads matched (`serial_of_PL3`) |
| §3.4 **Flexibility Theorem**: the preventative (locking) reading is strictly more restrictive | Flexibility.lean | **proved** for PL-1/2/3 under explicit single-version assumptions (checked satisfiable); strictness for P0, P1, P2 |
| §3.4 predicate locking, P3 | PredicatesMore.lean | **proved**: no P0–P3 (and no P1 for predicate operations) ⇒ PL-3 with predicate edges; strictness for P3 |
| §3.5, App. A: running transactions, DTG, P1, E2, E-single, E-update, E-SI; EPL-1/2/2+/3/3U/SI/FCV/CS | Executing.lean | modelled; hierarchy; **E-single ⇔ depend-miss** (no extra assumption needed); for read-only transactions, run-time and commit-time phenomena coincide; H_inconsview, H_antidepcycle |
| App. A: UTG, E-monotonic, EPL-2L, SUTG, EPL-MSR | Monotonic.lean | **E-monotonic ⇔ not lock-monotonic** for running transactions; EPL-2+ ⇒ EPL-2L (strict: H_inconsview); EPL-MSR ⇒ EPL-2L |
| §4.1 G-single, PL-2+, Defs 12–13, **Theorem 2+** | PL2Plus.lean | **false as stated**; true without G1c, so `PL2plus_iff` holds |
| §4.1.2 **basic consistency** (sufficiency argued in prose, necessity by example) | BasicConsistency.lean | **proved**: PL-2+ (per transaction) + serializable updates ⇒ basic consistency; necessity by example (read skew, dirty read) |
| §4.2 USG, G-monotonic, PL-2L, lock-monotonicity "equivalence" | Monotonic.lean | **only one direction holds**; the equivalence holds when transactions read before they write (as in Thor), and for the graph entered only at reads; PL-2+ ⇒ PL-2L; H_monotonic: PL-2L but not PL-2+ |
| §4.3 time-precedes order, Snapshot Read/Write, SSG, G-SIa/b, PL-SI, PL-FCV, **Theorem 2** | SnapshotIsolation.lean | **false as stated**; true when the version order follows commits |
| §4.5 SUSG, G-MSRa/b, PL-MSR | Monotonic.lean | PL-MSR ⇒ PL-2L; **PL-MSR and PL-2+ incomparable** (H_nonMSR, and read skew with a late second read) |
| §4.6 LDSG, G-cursor, PL-CS | MoreLevels.lean | thesis's cycle wording = relational; PL-2+ ⊊ PL-CS ⊊ PL-2 (read skew, lost update) |
| §4.7 G-update, PL-3U, no-update-conflict-misses | MoreLevels.lean | **equivalence proved** for read-only transactions (when updates have no conflict cycle); PL-3 ⊊ PL-3U ⊊ PL-2+ (long fork, write skew) |
| §4.9 PL-SS, real-time serialization graph | MoreLevels.lean | **PL-SS ⇔ a serial order that respects real time**; stale read: PL-3 but not PL-SS |
| §5.1–5.2 **CLOCC, Weak-CLOCC** | Protocols.lean | **proved**: mixing-correct, so PL-3 / PL-2; the timestamp-order invariant needs reads-before-writes (counterexample otherwise) |
| §5.3 **multistamps**, read-dependency check, truncation | Protocols.lean | **proved**: multistamps cover dependencies; a read-only transaction passing the check gets PL-2+; truncation is safe |
| §5.3.5, §5.4: EPL-2+ at each fetch; PL-3U, EPL-3U and EPL-3 multistamps | Mechanisms.lean | **proved**: one check, with stamps merged along dependencies / update conflicts / all conflicts, gives EPL-2+ / EPL-3U and PL-3U / EPL-3 |
| App. B.1: the EPL-2L scheme, PL-2L, read-only commits at the client | Mechanisms.lean | **proved**: the scheme makes transactions lock-monotonic, hence EPL-2L running and PL-2L committed (with read-before-write) |
| App. B.2: local, global and no causality (PREVREQ, ALLSTAMP, SSTAMP) | Mechanisms.lean | **proved** for each mechanism; causality is not implied even by PL-3 |
| App. B.3: serializable read-only commits with `maxread` and watermarks; EPL-3 variant | Mechanisms.lean | **proved** (with check 1 read as "at most `maxread`"; see [the note](#a-note-on-appendix-b3)) |
| §5.1–5.3 as a system: clients, caches, servers, invalidation channels | ThorModel.lean | **proved**: every reachable history is mixing-correct (PL-3 if all validated); read-only commits at clients get PL-2+; a reachable trace uses both kinds of commit |

Beyond the thesis:

| Result | Lean |
|---|---|
| Cerone & Gotsman (PODC'16, J.ACM'18): a history is SI for some choice of times iff every cycle has two adjacent `rw` edges | `SIrealizable_iff`, `CG_iff_noCGCycle` (CeroneGotsman.lean) |
| Every serializable history is PL-SI for a suitable choice of times | `PL3.exists_PLSI` |
| Topological sort of a finite acyclic relation | `exists_rank` (TopoSort.lean) |

## Findings

Three of the thesis's results fail as stated. All three come from a case the proof overlooks
(two transactions named in the argument being the same one, or an edge reaching a transaction
through a write), or from an assumption the thesis relies on without stating it. In each case
the thesis's *use* of the result survives.

### 1. Theorem 2+ needs "no G1c"

**The claim (§4.1).** A history has no G-single cycle iff it satisfies *no-depend-misses*:
whenever `Tj` depends on `Ti`, `Tj` did not read a version older than one `Ti` installed.

**The gap.** The "no G-single ⇒ no-depend-misses" proof uses the anti-dependency from `Tj` to
the transaction `Tu` that installed the version after the one `Tj` read. It considers `Tu = Ti`
but not `Tu = Tj`: the reader itself may have overwritten what it read. Then there is no
anti-dependency, because edges join different transactions.

**Counterexample** (`theorem2plus_counterexample`). `T0` writes `x0`, `y0`; `T1` reads `x0`,
writes `x1`, reads `y2`; `T2` writes `x2`, `y2`; `x0 ≪ x1 ≪ x2`. `T1` depends on `T2` yet read
`x0 ≪ x2`, but the DSG has no anti-dependency at all. It has a G1c cycle instead.

**Repair.** With G1c excluded the theorem holds (`noDependMisses_of_noGSingle`). PL-2+ excludes
G1, so PL-2+ = PL-2 + no-depend-misses (`PL2plus_iff`). The same exclusion is needed in the
basic-consistency theorem (§4.1.2) and is built into `basicConsistent_of_noGSingle`. For
*running* transactions (Appendix A) no exclusion is needed (`ESingle_iff_dependMiss`), because a
running transaction installs nothing.

### 2. Theorem 2 (Snapshot Isolation) needs the version order to follow commits

**The claim (§4.3).** Snapshot Read and Snapshot Write (Definitions 17–18, relative to the
scheduler's start and commit times) hold iff there is no G1 and no G-SI.

**The gap.** The thesis lets the version order differ from the commit order, and nothing in §4.3
ties them together. The proof's step "then `Ti` and `Tj` are concurrent" (G-SIa) assumes they
agree.

**Counterexample** (`theorem2_counterexample`). `T0` writes `x0` during `[0, 1]`; `T1` (`[2, 3]`)
and `T2` (`[4, 5]`) blindly write `x`; `x0 ≪ x2 ≪ x1`. Snapshot Read and Snapshot Write hold, but
`T2 →ww T1` has no start-dependency: G-SIa.

**Repair** (`PLSI_iff`). PL-SI ⇔ Snapshot Read ∧ Snapshot Write ∧ (`xi ≪ xj` ⇒ `ci` before
`cj`). This assumption had been noted (not as an error) in a 2024 paper defining SI with
"BC-graphs" (DOI 10.1145/3642976.3653032), which lists among the assumptions of Adya's proof that
an overwritten version's writer committed before the overwriter began.

### 3. G-monotonic is not equivalent to lock-monotonicity

**The claim (§4.2).** G-monotonic (a USG cycle with exactly one anti-dependency, leaving a read
event of `Ti`) is equivalent to the failure of *lock-monotonicity*: after an event `ri(xj)`,
`Ti` does not miss the effects of `Tj` or of anything `Tj` depends on. The thesis argues only the
direction "not lock-monotonic ⇒ G-monotonic".

**The gap.** The USG unfolds `Ti` into its read *and write* events, and edges from other
transactions can reach `Ti` at a write event (`Tk →ww wi(x)`). Lock-monotonicity only constrains
reads.

**Counterexample** (`lockMonotonic_counterexample`). `T1` writes `x1`, `y1` and commits; `T2`
then overwrites `x` and reads the old `y0`. The cycle `T1 →ww w2(x2) →order r2(y0) →rw T1` is
G-monotonic, the history is PL-2, and `T2` is lock-monotonic (it reads nothing after its only
read). So PL-2L is strictly stronger than "PL-2 + lock-monotonicity".

**Repair.** The thesis's direction holds with G1c excluded (`Unfold.PL2L.lockMonotonic`). The
equivalence holds when `Ti` reads every object before writing it, as Thor's clients do
(`gmonotonic_iff_not_lockMonotonic_of_rbw`; the counterexample's `T2` writes `x` blind), and for
the graph in which other transactions reach `Ti` only at its reads
(`gmonotonicR_iff_not_lockMonotonic`). That is the graph the thesis itself uses for running
transactions (the UTG of Appendix A), where the equivalence holds too
(`emonotonic_iff_not_lockMonotonic`).

### Checking the findings against the text

Each finding was checked once more against the thesis's own wording; this is a self-audit, not
an independent review. Theorem 2+ is stated as a plain equivalence (no G-single iff
no-depend-misses), and its proof draws the anti-dependency from the reader to the next
installer without considering that they may be the same transaction. Theorem 2 is stated for
any history of committed transactions, and §4.3 never ties the version order to commit order
(Snapshot Read constrains reads only). §4.2 calls disallowing G-monotonic identical to
lock-monotonicity. The Lean statements say the same things, so the counterexamples refute the
results as written; the repairs are the weakest assumptions we found that make them true.

### A note on CLOCC's invariant

The thesis argues CLOCC's correctness from "an MSG edge `Ti → Tj` implies `Ti.ts < Tj.ts`". That
invariant needs every transaction to read the objects it writes. Thor's data-shipping design
guarantees this, but the checks alone don't: two blind writers can validate in the order
opposite to their timestamps (`clocc_blind_counterexample`). Correctness does not depend on the
invariant. Every MSG edge goes forward in *validation* order, with or without blind writes
(`CLOCCRun.msg_forward`), so CLOCC histories are mixing-correct and PL-3 regardless. The
invariant matters only for the stronger claim that the timestamp order is the serial order
(`CLOCCRun.ts_forward`).

### A note on Appendix B.3

The client commits a read-only `Tr` locally if it has the invalidations of the transactions
with timestamps *less than* `Tr.maxread` and `Tr.maxread` is below the watermarks. Taken alone,
these conditions miss the transaction whose timestamp *is* `Tr.maxread`: if it wrote at two
servers and `Tr` saw one write but not the other, `Tr` commits after a fractured read, a G-single
cycle (`watermark_lt_counterexample`). Thor may rule this out through the order in which a server
sends watermarks and invalidations on a channel, which the appendix does not describe; we did
not count it as a finding. With "at most `Tr.maxread`" no such argument is needed, and the
scheme is serializable with `Tr` placed just after `Tr.maxread` (`WatermarkRead.PL3`).

## The model and its simplifications

A `History T O` (History.lean) keeps what the isolation definitions use:

* `txns`: the committed transactions (any other transaction aborted, or is still running);
* `nw t x`: how many times `t` wrote `x` (its last version is the one it installs);
* `rd t x w k`: `t` read version `k` of `x` written by `w`;
* `pos x t`: the place of `t`'s installed version of `x` in the version order.

Extensions add what particular chapters need: predicate operations (`PHistory`), the program
order of one transaction's events (`Unfold`), start and commit times (`TimeOrder`), times of
individual events (`Execution`), per-transaction levels, and the protocols' validation order,
timestamps and multistamps.

What this leaves out, and what that changes:

* **Event order inside a transaction** is kept only where a level needs it (PL-2L, PL-MSR). Reads
  of a transaction's own writes are allowed and create no edge, as in the thesis.
* **Edges use installed versions**, as in Definition 2; reads of intermediate or aborted versions
  are G1a/G1b, which every level from PL-2 up forbids.
* **Snapshot Read** asks a read of committed data to return the installed version (the snapshot
  holds committed state), which the thesis leaves implicit.
* **The Flexibility Theorem** and **locking for mixed histories** assume single-version storage
  (`SingleVersion`): the version order is the order of final writes, and reads return the latest
  surviving value. The thesis uses these facts in prose.
* **The protocols** are modelled twice. Protocols.lean and Mechanisms.lean state the rules each
  mechanism enforces: one validation order (Thor validates per server and uses two-phase commit;
  the per-object checks are the same), unique timestamps, and, for multistamps, the invalidation
  semantics as an assumption (`coherent`: once a client has processed an invalidation, the
  transaction cannot keep a version it makes stale). ThorModel.lean derives those rules for CLOCC
  and multistamps from a state machine of clients, caches, servers and FIFO invalidation
  channels. Its simplifications all allow more behaviours, so the proofs cover the real ones:
  atomic fetches and two-phase commit, an invalidation (possibly empty) from every server to every
  other client at each commit, any multistamp above the merge rule's bound, and invalidation
  stamps from one counter, so each channel's FIFO order is its stamp order.
* **Values** are versions: two reads see the same value when they see the same version. This
  matters for basic consistency and for the thesis's warning (H_mixing) that a mixing-correct
  history can still show a PL-3 transaction a broken invariant.

## What is not formalized

* **Chapters 6–7 (the simulation study).** These are performance measurements, not claims that
  can be proved.
* **Values and application invariants.** Versions stand for values, so the thesis's warnings
  about invariants (H_mixing) are outside the model.
* **Clocks, message loss and failures** in the protocols. The message-level model has reliable
  FIFO channels and no crashes, as the thesis's correctness arguments assume.

## Reading the Lean

| File | Contents |
|---|---|
| `Relation.lean` | closures, labelled walks, "cycle with exactly one / at least one edge of a kind" |
| `History.lean` | histories, the version order, the DSG |
| `Phenomena.lean` | G0–G2, G-single, levels, cycle wording, hierarchy |
| `TopoSort.lean` | topological sort |
| `Serializability.lean` | serial orders, PL-3 ⇔ serializable |
| `Build.lean` | `simple`, a constructor for small concrete histories; decidable edges |
| `PL2Plus.lean` | Theorem 2+ (finding 1) |
| `SnapshotIsolation.lean` | time orders, SI, PL-SI, PL-FCV, Theorem 2 (finding 2) |
| `CeroneGotsman.lean` | SI from the graph alone |
| `Examples.lean` | the anomalies; strictness of the basic hierarchy |
| `Flexibility.lean` | preventative phenomena P0–P2, the Flexibility Theorem |
| `MoreLevels.lean` | PL-CS, PL-3U, PL-SS |
| `Mixing.lean` | mixed histories, the Mixing Theorem |
| `BasicConsistency.lean` | basic consistency |
| `Executing.lean` | levels for running transactions |
| `Monotonic.lean` | unfolded graphs, PL-2L (finding 3), PL-MSR |
| `Predicates.lean` | predicates, phantoms, PL-2.99, PL-2″ |
| `PredicatesMore.lean` | G1-predA and PL-2′, predicate locking (P3), SQL statement atomicity |
| `Protocols.lean` | CLOCC, Weak-CLOCC, multistamps |
| `Mechanisms.lean` | §5.3.5, §5.4 and Appendix B: EPL levels, PL-3U, causality, EPL-2L, watermarks |
| `ThorModel.lean` | a message-level model of CLOCC and multistamps, and its invariant |

Most phenomena are stated twice: as in the thesis ("a cycle with exactly one anti-dependency
edge", over walks whose edges carry labels) and relationally ("an `rw` edge `a → b` and a path of
dependency edges from `b` back to `a`"). The `…_iff_…Cycle` theorems prove the two agree.

## Related work

* Adya, Liskov, O'Neil, *Generalized Isolation Level Definitions*, ICDE 2000: the conference
  version of Chapter 3.
* Cerone, Gotsman, *Analysing Snapshot Isolation*, PODC 2016 / J. ACM 2018.
* Crooks, Pu, Alvisi, Clement, *Seeing is Believing*, PODC 2017: isolation defined from states
  clients can observe, with a pen-and-paper equivalence to Adya's definitions.
* Kingsbury, Alvaro, *Elle*, VLDB 2020: infers Adya-style graphs from black-box histories (this
  repository's [elle/lean](../../elle/lean/README.md) replicates it).
* Machine-checked work on isolation in other provers: VerIso (Isabelle/HOL, VLDB 2025), and
  separation-logic and anomaly-pattern mechanizations in Rocq. We did not find an earlier
  mechanization of the thesis's own theorems.
