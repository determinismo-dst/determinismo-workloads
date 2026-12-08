# Adya's thesis in Lean 4

A machine-checked formalization of the theory in Atul Adya's PhD thesis, *Weak Consistency: A
Generalized Theory and Optimistic Implementations for Distributed Transactions* (MIT, 1999;
[MIT-LCS-TR-786](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-786.pdf), advisor
Barbara Liskov). The thesis is the origin of the "Adya" definitions of isolation levels (G0,
G1a–c, G2, G-single, PL-1 … PL-3, PL-2+, PL-SI) that Jepsen's Elle, Hermitage and most later
work use.

* **Everything is proved**: 2,400 lines of Lean 4.36 in `Adya/`, no `sorry`, only Lean's standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`). `Axioms.lean` prints the axioms of
  each headline theorem.
* **No dependencies** (not even Mathlib): `lake build` checks it all in a few seconds.
* **Two of the thesis's theorems are false as stated.** Both are repaired by an assumption the
  thesis uses implicitly, and both counterexamples are checked here. See [the findings](#findings)
  and the review of the thesis in [REVIEW.md](REVIEW.md).

```sh
cd workloads/adya/lean
lake build                  # checks every proof
lake env lean Axioms.lean   # lists the axioms of the main theorems
```

## The thesis's idea in one paragraph

Before Adya, the ANSI SQL isolation levels were defined by forbidding interleavings of reads and
writes (dirty reads, fuzzy reads, phantoms), which amounts to describing a lock-based
implementation and rules out optimistic and multi-version databases. Adya instead defines a
**history** (which transaction read which version of which object, and the **version order** of
each object), builds the **direct serialization graph** (DSG) whose nodes are committed
transactions and whose edges are *write-dependencies* (`ww`: installs the next version),
*read-dependencies* (`wr`: reads a version) and *anti-dependencies* (`rw`: overwrites a version
read), and defines each isolation level by the **cycles it forbids**. For example, PL-3
(serializability) forbids every cycle; PL-2+ forbids cycles with exactly one anti-dependency
edge. The definitions say nothing about locks or timestamps, so any implementation can be
checked against them.

## What is formalized

Each row is a definition or result of the thesis, the Lean name(s), and what was found.

| Thesis | Lean | Status |
|---|---|---|
| §3.1 histories, versions, version order `≪` | `History`, `VO`, `Next` (History.lean) | modelled (item reads/writes; see [simplifications](#the-model-and-its-simplifications)) |
| Defs 2–8: `wr`, `rw`, `ww` edges, DSG | `WR`, `RW`, `WW`, `Dep`, `Conf`, `dsg` | modelled |
| §3.2 G0, G1a, G1b, G1c, G2, G2-item | `G0` … `G2item` (Phenomena.lean) | modelled; cycle wording proved equal to the relational one (`G0_iff_G0Cycle`, `G1c_iff_G1cCycle`, `G2_iff_G2Cycle`) |
| §3.2 PL-1, PL-2, PL-2.99, PL-3 | `PL1`, `PL2`, `PL299`, `PL3` | hierarchy proved; PL-2.99 = PL-3 without predicates (`PL299_iff_PL3`) |
| §3.4 PL-3 is conflict-serializability (cited, not proved, in the thesis) | `PL3_iff_serializable` (Serializability.lean) | **proved**, both directions |
| §3.4 Flexibility Theorem: the preventative (locking) reading is strictly more restrictive | `PL1_of_preventative`, `PL2_of_preventative`, `PL3_of_preventative`, `strict_P0/P1/P2` (Flexibility.lean) | **proved**, under explicit single-version assumptions; checked satisfiable (`EflexSerial_preventative`) |
| §4.1 G-single, PL-2+ | `GSingle`, `PL2plus` | modelled; cycle wording: `GSingle_iff_GSingleCycle` |
| §4.1 Defs 12–13, **Theorem 2+**: no G-single ⇔ no-depend-misses | `noGSingle_of_noDependMisses`, `noDependMisses_of_noGSingle`, `theorem2plus_counterexample` (PL2Plus.lean) | **false as stated**; true without G1c, so `PL2plus_iff` holds |
| §4.3 Defs 15–20: time-precedes order, Snapshot Read/Write, start-dependencies, SSG | `TimeOrder`, `SnapshotRead`, `SnapshotWrite`, `SD`, `ssg` (SnapshotIsolation.lean) | modelled |
| §4.3 G-SIa, G-SIb, PL-SI, PL-FCV | `GSIa`, `GSIb`, `PLSI`, `PLFCV` | modelled; `GSIb_iff_GSIbCycle`; PL-SI ⇒ PL-FCV ⇒ PL-2+ |
| §4.3 **Theorem 2**: SI ⇔ no G1, no G-SI | `PLSI_iff`, `theorem2_counterexample` | **false as stated**; true when the version order follows commits |
| Example histories (read skew, lost update, write skew, H_blindnonSI, …) | `HreadSkew`, `HlostUpdate`, `HwriteSkew`, `HblindWrites`, `HdirtyRead`, `hierarchy_strict` (Examples.lean) | each level separated from the next |

Beyond the thesis:

| Result | Lean | Why it is here |
|---|---|---|
| Cerone & Gotsman (PODC'16, J.ACM'18): SI is recognisable from the graph alone, iff every cycle has two adjacent `rw` edges | `SIrealizable_iff`, `CG_iff_noCGCycle` (CeroneGotsman.lean) | removes the scheduler's times from Adya's SI |
| Every serializable history is PL-SI for a suitable choice of times | `PL3.exists_PLSI` | shows the thesis's "SI and PL-3 are incomparable" depends on the times chosen |
| Topological sort of a finite acyclic relation | `exists_rank` (TopoSort.lean) | the order-theory step the thesis takes from textbooks |

## Findings

### 1. Theorem 2+ needs "no G1c"

**The claim (§4.1).** A history has no G-single cycle if and only if it satisfies
*no-depend-misses*: whenever `Tj` depends on `Ti` (a path of `ww`/`wr` edges from `Ti` to `Tj`),
`Tj` did not read a version of some object older than the one `Ti` installed.

**The gap.** In the "no G-single ⇒ no-depend-misses" direction, the proof takes the
transaction `Tu` that installed the version right after the one `Tj` read, and uses the
anti-dependency `Tj → Tu`. It considers `Tu = Ti` but not `Tu = Tj`: the reader itself may have
overwritten what it read. Then there is no anti-dependency edge, because edges join different
transactions.

**Counterexample** (`theorem2plus_counterexample`). `T0` writes `x0`, `y0`. `T1` reads `x0`,
writes `x1`, and reads `y2`. `T2` writes `x2`, `y2`. All commit, `x0 ≪ x1 ≪ x2`. `T1` depends
on `T2` (it read `y2`) yet read `x0 ≪ x2`, so it misses `T2`'s effects. But the DSG has no
anti-dependency edge at all, so there is no G-single. What it does have is a G1c cycle,
`T1 →ww T2 →wr T1`.

**Repair** (`noDependMisses_of_noGSingle`). With G1c excluded, the theorem holds. PL-2+
excludes G1 anyway, so the way the thesis *uses* the theorem is sound: `PL2plus_iff` proves that
PL-2+ is exactly PL-2 plus no-depend-misses. The other direction (`noGSingle_of_noDependMisses`)
holds as stated.

### 2. Theorem 2 (Snapshot Isolation) needs the version order to follow commits

**The claim (§4.3).** A history of committed transactions satisfies Snapshot Isolation
(Definitions 17 and 18: Snapshot Read and Snapshot Write, relative to the scheduler's start and
commit times) if and only if it has no G1 and no G-SI.

**The gap.** The thesis lets the version order differ from the commit order (§3.1 gives an
example), and nothing in §4.3 ties them together. Snapshot Read constrains the version order
only for objects that are read. The proof's "SI ⇒ no G-SIa" step assumes that a
write-dependency without a start-dependency joins two *concurrent* transactions. That fails when
the version order runs against the commit order.

**Counterexample** (`theorem2_counterexample`). `T0`, the initial transaction, writes `x0` and
runs from time 0 to 1; `T1` runs from 2 to 3 and `T2` from 4 to 5, both blindly writing `x`. The
version order is `x0 ≪ x2 ≪ x1`: the initial version first, then against the commit order.
Snapshot Read holds (there are no reads) and so does Snapshot Write (no two writers are
concurrent). But `T2 →ww T1` has no start-dependency (`T2` commits after `T1` starts): that is
G-SIa.

**Repair** (`PLSI_iff`). PL-SI holds exactly when Snapshot Read and Snapshot Write hold *and*
`xi ≪ xj` implies `ci` before `cj`. The thesis's other direction (PL-SI ⇒ SI) is correct, and
PL-SI also forces versions into commit order. One of its sub-cases (the reader itself overwrote
the version it read) is closed by a timing argument rather than by the G-SIb cycle the thesis
describes.

Both gaps are the kind that are easy to miss on paper: a degenerate case where two of the
transactions a proof names turn out to be the same transaction, and an unstated link between
two orders that are usually equal in practice.

## The model and its simplifications

A `History T O` (History.lean) keeps what the thesis's isolation definitions use:

* `txns`: the committed transactions (any other transaction aborted);
* `nw t x`: how many times `t` wrote `x` (its last version is the one it installs);
* `rd t x w k`: `t` read version `k` of `x` written by `w`;
* `pos x t`: the place of `t`'s installed version of `x` in the version order.

What is left out, and what that changes:

* **Predicates** (Vset, phantoms, G1-pred, P3) are not modelled. Every anti-dependency is then
  an item anti-dependency, so G2-item is G2 and PL-2.99 is PL-3. Separating them needs
  predicate reads.
* **The order of events inside a transaction** is not kept. The graph phenomena do not use it,
  apart from G1b ("a later write"), which the version index captures. Reads of a transaction's
  own writes are allowed and create no edge, as in the thesis; the serial-order and Snapshot
  Read definitions do not constrain them.
* **Edges use installed versions.** A read-dependency means reading the installed version, as
  in the thesis's Definition 2. Reads of intermediate or aborted versions are G1a/G1b, which
  every level from PL-2 up forbids.
* **Snapshot Read** asks a read of a committed transaction to return its installed version
  (the snapshot holds committed state); the thesis's Definition 17 leaves this implicit.
* **The Flexibility Theorem** needs single-version storage (`SingleVersion`): the version order
  is the order of the final writes, and a read returns the latest surviving value. The thesis
  uses these facts in prose. `EflexSerial_preventative` checks the assumptions can hold
  together, so the containment theorems are not vacuous.
* **T_init**, the transaction that creates every object, is an ordinary committed transaction
  placed first in every version order. No theorem needs it to be special.

Not formalized: PL-2L and G-monotonic, PL-3U and G-update, PL-MSR, PL-CS (§4.2–4.6; their
definitions need event-level graphs such as the USG, and the thesis sketches their proofs only);
the isolation conditions for *executing* transactions (EPL levels, Appendix A); mixed-level
histories and the Mixing Theorem (§3.3, stated informally in the thesis); the basic-consistency
theorem (§4.1.2, whose necessity half is an example rather than a proof); and Chapters 5–7
(the CLOCC and multistamp protocols and their simulation study). Proving the protocols correct
would need a transition-system model of them, a separate project in the style of VerIso
(Isabelle/HOL).

## Reading the Lean

| File | Contents |
|---|---|
| `Relation.lean` | reflexive–transitive closure `Star`, labelled `Walk`s, and the lemmas turning "a cycle with exactly one / at least one edge of kind `q`" into relational statements |
| `History.lean` | histories, the version order and its chains, the DSG edges |
| `Phenomena.lean` | G0–G2, G-single, the levels, cycle wording, hierarchy |
| `TopoSort.lean` | topological sort of a finite acyclic relation |
| `Serializability.lean` | serial orders, PL-3 ⇔ serializable |
| `Build.lean` | `simple`, a constructor for small concrete histories, with lemmas |
| `PL2Plus.lean` | Theorem 2+, its counterexample and repair |
| `SnapshotIsolation.lean` | time orders, SI, PL-SI, PL-FCV, Theorem 2, its counterexample and repair |
| `CeroneGotsman.lean` | SI from the graph alone, PL-3 ⇒ PL-SI at some times |
| `Examples.lean` | the anomalies, and strictness of the hierarchy |
| `Flexibility.lean` | the preventative phenomena P0–P2, the Flexibility Theorem |

Each phenomenon is stated twice: as in the thesis ("DSG(H) contains a directed cycle with
exactly one anti-dependency edge", over walks whose edges carry labels) and relationally ("an
`rw` edge `a → b` and a path of dependency edges from `b` back to `a`"). The `…_iff_…Cycle`
theorems prove the two agree, so the results are about the thesis's own definitions.

## Related work

* Adya, Liskov, O'Neil, *Generalized Isolation Level Definitions*, ICDE 2000: the conference
  version of Chapter 3.
* Cerone, Gotsman, *Analysing Snapshot Isolation*, PODC 2016 / J. ACM 2018: the dependency-graph
  characterisation of SI formalized in `CeroneGotsman.lean`.
* Crooks, Pu, Alvisi, Clement, *Seeing is Believing*, PODC 2017: isolation defined from states
  clients can observe, with a pen-and-paper equivalence to Adya's definitions.
* Kingsbury, Alvaro, *Elle*, VLDB 2020: infers Adya-style graphs from black-box histories
  (this repository's [elle/lean](../../elle/lean/README.md) replicates it).
* Machine-checked work on isolation in other provers: VerIso (Isabelle/HOL, VLDB 2025), and
  separation-logic and anomaly-pattern mechanizations in Rocq. We did not find an earlier
  mechanization of the thesis's own theorems.
