# A review of the thesis

Adya, *Weak Consistency: A Generalized Theory and Optimistic Implementations for Distributed
Transactions*, MIT PhD thesis, 1999
([MIT-LCS-TR-786](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-786.pdf)).

The thesis's main idea holds up: isolation levels defined by the cycles forbidden in a dependency
graph, independent of how a database is implemented. It is still the vocabulary of the field,
and nothing below changes that. These are the problems found while formalizing it
([README.md](README.md)), and what could be improved, from most to least serious.

## 1. Two theorems are false as stated

Both are checked in Lean, each with a counterexample and a repaired statement. Details are in the
README's [Findings](README.md#findings).

* **Theorem 2+** (§4.1) says that no G-single is equivalent to no-depend-misses. The
  "⇒" direction fails when the transaction that reads an old version also wrote the next
  version itself: the proof's anti-dependency edge would be a self-loop. It holds once G1c is
  excluded, which is enough for PL-2+ (`PL2plus_iff`).
* **Theorem 2** (§4.3) says that Snapshot Isolation is equivalent to no G1 and no G-SI. The
  "⇒" direction fails when the version order of blindly written objects runs against the
  commit order, which the thesis's model allows. It holds once "versions are ordered as their
  writers commit" is added to the definition of SI (`PLSI_iff`).

*Improvement*: state Theorem 2+ for histories without G1 (or G1c), and add the version-order
condition to Definition 18 (Snapshot Write), e.g. "if `xi ≪ xj` then `ci ≺t sj`".

## 2. Several results are only sketched

Seen while reading the proofs. Each is a place where a careful reader has to supply the
argument.

* **PL-3 ⇔ conflict-serializability** is cited to textbooks [BHG87, GR93], whose multi-version
  setting differs in detail (Adya's version order is free; reads may be of aborted or
  intermediate versions). It is proved here (`PL3_iff_serializable`).
* **Flexibility Theorem** (§3.4): the PL-3 case is called simple and left out; the other cases
  rely on single-version facts stated in prose. Proved here under explicit assumptions
  (`PL3_of_preventative` and the `SingleVersion` structure).
* **Mixing Theorem** (§3.3): stated and argued informally.
* **PL-2L ⇔ no G-monotonic** (§4.2): said to be proved "in a way similar to Theorem 2+", with one
  direction sketched. (Since Theorem 2+ itself needs a repair, the similar argument should be
  checked for the same self-loop case.)
* **Basic consistency** (§4.1.2): sufficiency is argued in prose; necessity is shown by a family
  of example histories rather than a proof.
* **Chapter 5's protocols** (CLOCC, multistamps, truncation) come with informal correctness
  arguments; the claim that the mixed serialization graph is acyclic is sketched.

*Improvement*: complete proofs for these, or mark them as conjectures. The protocols would need
a state-machine model and a refinement proof (as VerIso does for other protocols in
Isabelle/HOL).

## 3. The definitions rest on information clients do not have

* **The version order is not observable.** Every phenomenon is stated over the version order
  `≪`, which a client of a database does not see, and which a database may not even have. Elle
  (Kingsbury and Alvaro, VLDB 2020) has to infer it from carefully designed workloads; Crooks,
  Pu, Alvisi and Clement (*Seeing is Believing*, PODC 2017) redefine isolation over states the
  client can observe and show the definitions agree with Adya's.
* **PL-SI depends on the scheduler's times.** Whether a history is PL-SI depends on the start and
  commit times the scheduler chose (Definition 15), which is also how Jepsen describes Adya's SI.
  A consequence, proved here (`PL3.exists_PLSI`): every serializable history is PL-SI for *some*
  choice of times, so the thesis's examples of serializable but not-SI histories
  (H_blindnonSI, H_serialnonSI) are statements about particular times. Cerone and Gotsman
  (PODC 2016) later characterised SI from the graph alone (every cycle has two adjacent
  anti-dependency edges); `SIrealizable_iff` proves that this matches PL-SI over Adya's
  histories.

*Improvement*: give each level a characterisation that does not mention the version order or
times, or say precisely which observations determine them.

## 4. Predicates are the least settled part

Predicate reads and writes (version sets `Vset(P)`, "changing the matches", ghost writes,
G1-predA/B) carry most of the definitional weight that distinguishes PL-2.99 from PL-3, yet:

* Definition 3 ("overwriting a predicate-based operation") is worded loosely: "installs a later
  version" and its "or vice versa" clause leave room for interpretation;
* ghost writes are described rather than defined;
* the version order `≪` is used before it is formally introduced;
* the variants PL-2′ and PL-2″ are named inconsistently in the text;
* Elle, the most widely used Adya-based checker, checks every anomaly except the predicate ones.

This formalization models item reads and writes only (so PL-2.99 is PL-3 here).

*Improvement*: a precise model of predicate operations, checked against its examples (H_phantom
and others), would be the most useful extension of this work.

## 5. The evaluation is narrow

* Simulation only, of one architecture: data-shipping client–server systems where transaction
  code runs at clients. The thesis notes that its low-cost-of-aborts argument does not hold for
  centralized systems.
* Multistamp checks are page-level in the simulator; the thesis estimates that object-level
  checks would cut consistency stalls by 25–30%.
* Parameters are 1999-era (600 MIPS clients) and chosen pessimistically for multistamps (two
  preferred servers per client); stall rates reach 11.8% with more non-preferred servers.

*Improvement*: an implementation measured on current replicated and geo-distributed systems,
where the thesis's multistamps resemble the dependency vectors later causal-consistency
systems use.

## 6. Small things

* Some proof steps live in figures rather than text (Theorem 2+, Part A), which makes them
  harder to check.
* Claims about commercial systems (SQL statement atomicity, Oracle's Read Consistency) are
  asserted rather than shown.

## Sources

* The thesis: <https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-786.pdf>
* Crooks, Pu, Alvisi, Clement, *Seeing is Believing: A Client-Centric Specification of Database
  Isolation*, PODC 2017: <https://www.cs.cornell.edu/~youerpu/papers/2017-podc-seeing.pdf>
* Kingsbury, Alvaro, *Elle: Inferring Isolation Anomalies from Experimental Observations*,
  VLDB 2020: <https://arxiv.org/abs/2003.10554>
* Cerone, Gotsman, *Analysing Snapshot Isolation*, J. ACM 2018:
  <https://software.imdea.org/~gotsman/papers/si-jacm.pdf>
* Jepsen, *Snapshot Isolation*: <https://jepsen.io/consistency/models/snapshot-isolation>
* Ghasemirad et al., *VerIso: Verifiable Isolation Guarantees for Database Transactions*,
  VLDB 2025: <https://www.vldb.org/pvldb/vol18/p1362-ghasemirad.pdf>
