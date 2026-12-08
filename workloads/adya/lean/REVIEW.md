# A review of the thesis

Adya, *Weak Consistency: A Generalized Theory and Optimistic Implementations for Distributed
Transactions*, MIT PhD thesis, 1999
([MIT-LCS-TR-786](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-786.pdf)).

The thesis's main idea holds up: isolation levels defined by the cycles forbidden in a dependency
graph, independent of how a database is implemented. It is still the vocabulary of the field,
and nothing below changes that. These are the problems found while formalizing it
([README.md](README.md)), and what could be improved, from most to least serious.

## 1. Three results are false as stated

All three are checked in Lean, each with a counterexample and a repaired statement. Details are
in the README's [Findings](README.md#findings). In each case the thesis's *use* of the result
survives.

* **Theorem 2+** (§4.1) says that no G-single is equivalent to no-depend-misses. The
  "⇒" direction fails when the transaction that reads an old version also wrote the next
  version itself: the proof's anti-dependency edge would be a self-loop. It holds once G1c is
  excluded, which is enough for PL-2+ (`PL2plus_iff`). The basic-consistency theorem (§4.1.2)
  needs the same exclusion.
* **Theorem 2** (§4.3) says that Snapshot Isolation is equivalent to no G1 and no G-SI. The
  "⇒" direction fails when the version order of blindly written objects runs against the
  commit order, which the thesis's model allows. It holds once "versions are ordered as their
  writers commit" is added to the definition of SI (`PLSI_iff`). A 2024 paper defining SI with
  "BC-graphs" (DOI 10.1145/3642976.3653032) had already listed this among the assumptions of
  Adya's proof, without calling it an error.
* **PL-2L** (§4.2): G-monotonic is said to be equivalent to the failure of lock-monotonicity,
  with one direction argued. The other direction fails. The unfolded graph includes `Tᵢ`'s
  *write* events, so a G-monotonic cycle can enter `Tᵢ` where it overwrote another
  transaction's version, which lock-monotonicity (a property of reads) does not see
  (`lockMonotonic_counterexample`). The equivalence holds for the graph entered only at reads
  (`gmonotonicR_iff_not_lockMonotonic`), the one the thesis uses for running transactions, and
  for the full graph when every transaction reads an object before writing it, as clients do in
  Thor (`gmonotonic_iff_not_lockMonotonic_of_rbw`).

Each finding was checked once more against the thesis's own wording (a self-audit, not an
independent review): Theorem 2+ is stated as a plain equivalence between no G-single and
no-depend-misses, and its proof takes the anti-dependency from the reader to the next
installer without considering that they may be the same transaction; Theorem 2 is stated for
any history of committed transactions, and §4.3 never ties the version order to commit order
(Snapshot Read constrains only reads); §4.2 calls disallowing G-monotonic identical to
lock-monotonicity. The Lean statements say the same things, so the counterexamples refute the
results as written.

A related point, not an error: CLOCC's correctness is argued from "an MSG edge `Tᵢ → Tⱼ`
implies `Tᵢ.ts < Tⱼ.ts`", which needs every transaction to read what it writes (true in Thor).
With blind writes the checks pass while timestamps run backwards along a write-dependency
(`clocc_blind_counterexample`). CLOCC is still correct, because every edge goes forward in
validation order.

*Improvement*: state Theorem 2+ for histories without G1 (or G1c); add the version-order
condition to Definition 18 (Snapshot Write), e.g. "if `xi ≪ xj` then `ci ≺t sj`"; and either
attach only read events to incoming edges in the USG or extend lock-monotonicity to write events.

## 2. Several results are only sketched

Each is a place where a careful reader has to supply the argument. All of them are now proved
here, under the assumptions the thesis uses implicitly.

* **PL-3 ⇔ conflict-serializability** is cited to textbooks [BHG87, GR93], whose multi-version
  setting differs in detail (Adya's version order is free; reads may be of aborted or
  intermediate versions). Proved here (`PL3_iff_serializable`), and with predicates
  (`serial_of_PL3`).
* **Flexibility Theorem** (§3.4): the PL-3 case is called simple and left out; the other cases
  rely on single-version facts stated in prose. Proved under explicit assumptions
  (`PL3_of_preventative` and the `SingleVersion` structure).
* **Mixing Theorem** (§3.3): stated informally ("each transaction is provided the guarantees of
  its level"). Made precise and proved: mixing-correct exactly when one serial order explains
  every transaction at its own level (`mixingCorrect_iff`).
* **PL-2L, PL-3U** (§4.2, §4.7): equivalences said to follow "similarly to Theorem 2+". For
  PL-2L only one direction holds (section 1); for PL-3U it holds for read-only transactions
  (`GUpdate_iff_updateConflictMiss`).
* **Basic consistency** (§4.1.2): sufficiency argued in prose; necessity shown by example.
  Sufficiency proved (`basicConsistent_of_noGSingle`); necessity is, as in the thesis, by
  example.
* **Chapter 5's protocols** (CLOCC, multistamps, truncation): informal correctness arguments.
  Proved at the level of the rules each protocol enforces (Protocols.lean), and again for a
  message-level model with clients, caches, servers and FIFO invalidation channels
  (ThorModel.lean): every reachable history is mixing-correct (PL-3 when every transaction is
  validated), and read-only transactions committed at their clients get PL-2+.
* **The extensions of §5.3.5, §5.4 and Appendix B** (EPL-2+ checked at each fetch, PL-3U and
  EPL-3U multistamps, EPL-3, the EPL-2L scheme, causality, read-only commits under watermarks):
  argued in a sentence or two each. Proved from the facts each mechanism establishes
  (Mechanisms.lean).
* **SQL statement atomicity** (§3.3.2): "for PL-3 transactions no additional constraints are
  needed". Proved (`statement_atomic_of_PL3`), and H_sqlinsert checked: PL-2″ and
  mixing-correct at PL-2, yet its INSERT … SELECT is not atomic.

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

The formalization gives one precise reading (Predicates.lean), checked against H_phantom and
H_atomicreads. G1-predA needs the times of the writes a predicate write generates and of the
predicate read; with those added (PredicatesMore.lean), H_atomicreads is PL-2′ but not PL-2″, and
with the read in the middle of the predicate write it is not even PL-2′. Predicate locking (no
P3) gives PL-3 with predicate edges, under single-version assumptions like those of the item
case.

*Improvement*: state Definition 3 as "installs a later version `xⱼ` of an object whose selected
version `x_k` is in `Vset(P)`, with exactly one of `x_k`, `xⱼ` matching `P`", and define ghost
writes as the non-matching members of the version set.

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
* Appendix B.3 asks the client for the invalidations of transactions with timestamps *less
  than* `Tr.maxread`. Taken alone, with the watermark condition, that leaves out the transaction
  whose timestamp equals `Tr.maxread`, and the conditions then admit a fractured read across two
  servers (`watermark_lt_counterexample`). Thor may exclude it through the order of watermark
  announcements and invalidations on each channel, which the appendix does not describe.
  "At most `Tr.maxread`" needs no such argument (`WatermarkRead.PL3`).

## Sources

* The thesis: <https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-786.pdf>
* Crooks, Pu, Alvisi, Clement, *Seeing is Believing: A Client-Centric Specification of Database
  Isolation*, PODC 2017: <https://www.cs.cornell.edu/~youerpu/papers/2017-podc-seeing.pdf>
* Kingsbury, Alvaro, *Elle: Inferring Isolation Anomalies from Experimental Observations*,
  VLDB 2020: <https://arxiv.org/abs/2003.10554>
* Cerone, Gotsman, *Analysing Snapshot Isolation*, J. ACM 2018:
  <https://software.imdea.org/~gotsman/papers/si-jacm.pdf>
* Jepsen, *Snapshot Isolation*: <https://jepsen.io/consistency/models/snapshot-isolation>
* The 2024 BC-graph SI paper (DOI 10.1145/3642976.3653032): <https://par.nsf.gov/servlets/purl/10559721>
* Ghasemirad et al., *VerIso: Verifiable Isolation Guarantees for Database Transactions*,
  VLDB 2025: <https://www.vldb.org/pvldb/vol18/p1362-ghasemirad.pdf>
