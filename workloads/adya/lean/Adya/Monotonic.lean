import Adya.Executing

/-!
# PL-2L and PL-MSR: graphs that unfold a transaction into its events (Sections 4.2, 4.5)

Some levels constrain a transaction `Tᵢ` read by read, so the thesis *unfolds* `Tᵢ` into its
events.

* **USG(H, Tᵢ)** (§4.2): DSG(H) with `Tᵢ`'s node replaced by one node per read or write event of
  `Tᵢ`, consecutive events joined by *order* edges; each DSG edge incident on `Tᵢ` is attached to
  the event that causes it.
* **G-monotonic**: USG(H, Tᵢ) has a cycle with exactly one anti-dependency edge, from a read
  node to a transaction node (plus any order and dependency edges). **PL-2L** proscribes G1 and
  G-monotonic.
* **Lock-monotonicity**: after an event `rᵢ(xⱼ)`, `Tᵢ` does not miss the effects of `Tⱼ` or of
  any transaction `Tⱼ` depends on. The thesis states that G-monotonic is equivalent to (the
  failure of) lock-monotonicity, "proved in a way similar to Theorem 2+", and argues one
  direction.
* **SUSG(H, Tᵢ)** (§4.5) adds start-dependency edges, from a transaction into `Tᵢ`'s events when
  it committed before the event. **G-MSRa**: a read-dependency into a read node without a
  start-dependency; **G-MSRb**: a G-monotonic-shaped cycle in SUSG. **PL-MSR** proscribes G1,
  G-MSRa and G-MSRb.

## What the formalization finds

* The thesis's direction holds, with G1c excluded (as for Theorem 2+): if `Tᵢ` is not
  lock-monotonic, there is a G-monotonic cycle (`gmonotonic_of_not_lockMonotonic`). So
  PL-2L ⇒ lock-monotonicity.
* **The other direction is false as the USG is defined** (`lockMonotonic_counterexample`). A
  G-monotonic cycle can enter `Tᵢ` through one of its *write* events, which lock-monotonicity
  (stated for reads only) does not see: `T1` commits `x1` and `y1`, then `T2` overwrites `x`
  (`T1 →ww w2(x2)`) and reads the old `y0` (`r2(y0) →rw T1`). The cycle
  `T1 → w2(x2) → r2(y0) → T1` is G-monotonic, yet `T2` is lock-monotonic. So PL-2L is strictly
  stronger than PL-2 plus lock-monotonicity.
* The equivalence holds for the graph in which other transactions' edges reach `Tᵢ` only at its
  *read* events (as in the UTG the thesis uses for running transactions in Appendix A):
  `gmonotonicR_iff_not_lockMonotonic`.
* PL-2+ ⇒ PL-2L (`PL2plus.PL2L`), and `Hmonotonic` (the thesis's H_monotonic) is PL-2L but not
  PL-2+. PL-MSR ⇒ PL-2L (`PLMSR.PL2L`). PL-MSR and PL-2+ are incomparable: `HnonMSR` (the
  thesis's H_nonMSR with an item read instead of a predicate read) is serializable but not
  PL-MSR, and read skew whose second read starts after the writer commits is PL-MSR but not
  PL-2+.
-/

open Relation

namespace Adya

namespace History

variable {T O : Type}

/-- An event of the unfolded transaction: a read of version `k` of `x` written by `w`, or the
`k`-th write of `x`. -/
inductive UEv (T O : Type)
  | r (x : O) (w : T) (k : Nat)
  | w (x : O) (k : Nat)
  deriving DecidableEq

/-- Nodes of the unfolded graphs: another transaction, or the `n`-th event of `Tᵢ`. -/
inductive UNode (T : Type)
  | tx (t : T)
  | ev (n : Nat)

/-- The events of a transaction `Tᵢ`, in program order. `Tᵢ` may be committed (for the USG) or
still running (for the UTG of Appendix A: a running transaction installs nothing, so its write
events get no edges). -/
structure Unfold (H : History T O) (i : T) where
  seq : List (UEv T O)
  reads_ok : ∀ (n : Nat) (x : O) (w : T) (k : Nat), seq[n]? = some (UEv.r x w k) → H.rd i x w k
  writes_ok : ∀ (n : Nat) (x : O) (k : Nat), seq[n]? = some (UEv.w x k) → k < H.nw i x

variable {H : History T O} {i : T} (U : Unfold H i)

/-- Event `n` reads the installed version `x_w`. -/
def Unfold.readNode (n : Nat) (x : O) (w : T) : Prop :=
  U.seq[n]? = some (UEv.r x w (H.final w x)) ∧ H.Installs w x

/-- Event `n` is `Tᵢ`'s last write of `x` (the version it installs). -/
def Unfold.writeNode (n : Nat) (x : O) : Prop := U.seq[n]? = some (UEv.w x (H.final i x))

/-- Dependency edges of USG(H, Tᵢ): between other transactions; into a read node from the
transaction read; into a write node from the transaction whose version it overwrote; out of a
write node to the transaction that overwrote or read it. -/
inductive Unfold.UDep (U : Unfold H i) : UNode T → UNode T → Prop
  | tt {a b : T} : a ≠ i → b ≠ i → H.Dep a b → Unfold.UDep U (.tx a) (.tx b)
  | toRead {a : T} {n : Nat} {x : O} : a ≠ i → U.readNode n x a → Unfold.UDep U (.tx a) (.ev n)
  | toWrite {a : T} {n : Nat} {x : O} : a ≠ i → U.writeNode n x → H.Next x a i →
      Unfold.UDep U (.tx a) (.ev n)
  | fromWrite {b : T} {n : Nat} {x : O} : b ≠ i → U.writeNode n x →
      (H.Next x i b ∨ (H.Committed b ∧ H.ReadsInst b x i)) → Unfold.UDep U (.ev n) (.tx b)

/-- The same, without edges into write nodes: other transactions reach `Tᵢ` only at its reads. -/
inductive Unfold.UDepR (U : Unfold H i) : UNode T → UNode T → Prop
  | tt {a b : T} : a ≠ i → b ≠ i → H.Dep a b → Unfold.UDepR U (.tx a) (.tx b)
  | toRead {a : T} {n : Nat} {x : O} : a ≠ i → U.readNode n x a → Unfold.UDepR U (.tx a) (.ev n)
  | fromWrite {b : T} {n : Nat} {x : O} : b ≠ i → U.writeNode n x →
      (H.Next x i b ∨ (H.Committed b ∧ H.ReadsInst b x i)) → Unfold.UDepR U (.ev n) (.tx b)

/-- Order edges between consecutive events. -/
def Unfold.UOrd : UNode T → UNode T → Prop
  | .ev n, .ev m => m = n + 1 ∧ m < U.seq.length
  | _, _ => False

/-- An anti-dependency edge from read node `n` to transaction `u`. -/
def Unfold.RWread (n : Nat) (u : T) : Prop := u ≠ i ∧ ∃ x w, U.readNode n x w ∧ H.Next x w u

/-- Non-anti-dependency edges of USG(H, Tᵢ). -/
def Unfold.UStep (a b : UNode T) : Prop := U.UDep a b ∨ U.UOrd a b

/-- … and of the variant with reads as the only way in. -/
def Unfold.UStepR (a b : UNode T) : Prop := U.UDepR a b ∨ U.UOrd a b

/-- **G-monotonic.** -/
def Unfold.GMonotonic : Prop := ∃ n u, U.RWread n u ∧ Star U.UStep (.tx u) (.ev n)

/-- G-monotonic in the variant graph. -/
def Unfold.GMonotonicR : Prop := ∃ n u, U.RWread n u ∧ Star U.UStepR (.tx u) (.ev n)

/-- **PL-2L** for `Tᵢ`. -/
def Unfold.PL2L : Prop := ¬ H.G1 ∧ ¬ U.GMonotonic

/-- **Lock-monotonicity**: after reading another transaction's `xⱼ`, `Tᵢ` reads no version older
than one installed by `Tⱼ` or by a transaction `Tⱼ` depends on. -/
def Unfold.LockMonotonic : Prop :=
  ∀ n m x j y k, n < m → U.readNode n x j → j ≠ i → U.readNode m y k →
    ∀ l, (l = j ∨ TransGen H.Dep l j) → ¬ H.VO y k l

variable {U}

theorem Unfold.UDepR.udep {a b : UNode T} (h : U.UDepR a b) : U.UDep a b := by
  cases h with
  | tt ha hb h => exact .tt ha hb h
  | toRead ha h => exact .toRead ha h
  | fromWrite hb hw h => exact .fromWrite hb hw h

theorem Unfold.GMonotonicR.gmonotonic (h : U.GMonotonicR) : U.GMonotonic := by
  obtain ⟨n, u, hrw, hp⟩ := h
  exact ⟨n, u, hrw, Star.mono (fun _ _ h => by
    rcases h with h | h
    · exact Or.inl h.udep
    · exact Or.inr h) hp⟩

theorem Unfold.uord_cases {a b : UNode T} (h : U.UOrd a b) : ∃ p, a = .ev p ∧ b = .ev (p + 1) := by
  match a, b, h with
  | .ev p, .ev q, ⟨hq, _⟩ => exact ⟨p, rfl, by rw [hq]⟩

/-- A dependency path avoiding `Tᵢ` is a path between transaction nodes. -/
theorem Unfold.lift_avoid {a b : T} (h : Star (fun x y => H.Dep x y ∧ x ≠ i ∧ y ≠ i) a b) :
    Star U.UStepR (.tx a) (.tx b) := by
  induction h with
  | refl => exact Star.refl _
  | tail _ h ih => exact Star.tail ih (Or.inl (.tt h.2.1 h.2.2 h.1))

/-- Order edges reach every later event. -/
theorem Unfold.ord_star {n m : Nat} (hnm : n ≤ m) (hm : m < U.seq.length) :
    Star U.UOrd (.ev n) (.ev m) := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; exact Star.refl _
  | succ m ih =>
    by_cases h : n = m + 1
    · subst h; exact Star.refl _
    · exact Star.tail (ih (by omega) (by omega)) ⟨rfl, hm⟩

theorem Unfold.readNode_lt {n : Nat} {x : O} {w : T} (h : U.readNode n x w) : n < U.seq.length := by
  have h1 := h.1
  rcases Nat.lt_or_ge n U.seq.length with hlt | hge
  · exact hlt
  · rw [List.getElem?_eq_none hge] at h1; cases h1

/-- The read-dependency `Tⱼ →wr Tᵢ` behind a read node. -/
theorem Unfold.readNode_wr (hic : H.Committed i) {n : Nat} {x : O} {j : T}
    (h : U.readNode n x j) (hj : j ≠ i) : H.WR j i := ⟨hj, hic, x, h.2, U.reads_ok n x j _ h.1⟩

/-! ## The thesis's direction: not lock-monotonic ⇒ G-monotonic -/

/-- A dependency path into a transaction that `Tᵢ` read from avoids `Tᵢ`, unless there is a G1c
cycle through `Tᵢ`. -/
theorem dep_path_avoids (h1c : ¬ H.G1c) {a b : T} (hab : Star H.Dep a b)
    (hbi : TransGen H.Dep b i) : Star (fun x y => H.Dep x y ∧ x ≠ i ∧ y ≠ i) a b := by
  induction hab with
  | refl => exact Star.refl _
  | @tail y z hay hyz ih =>
    have hzi : z ≠ i := by rintro rfl; exact h1c ⟨z, hbi⟩
    have hyi : y ≠ i := by rintro rfl; exact h1c ⟨y, TG.of_head_star hyz (TG.toStar hbi)⟩
    exact Star.tail (ih (TG.of_head_star hyz (TG.toStar hbi))) ⟨hyz, hyi, hzi⟩

theorem gmonotonicR_of_not_lockMonotonic (hic : H.Committed i) (h1c : ¬ H.G1c)
    (h : ¬ U.LockMonotonic) :
    U.GMonotonicR := by
  have hex : ∃ n m x j y k, n < m ∧ U.readNode n x j ∧ j ≠ i ∧ U.readNode m y k ∧
      ∃ l, (l = j ∨ TransGen H.Dep l j) ∧ H.VO y k l := by
    refine Classical.byContradiction fun hne => h ?_
    intro n m x j y k hnm hn hji hm l hl hvo
    exact hne ⟨n, m, x, j, y, k, hnm, hn, hji, hm, l, hl, hvo⟩
  obtain ⟨n, m, x, j, y, k, hnm, hn, hji, hm, l, hl, hvo⟩ := hex
  obtain ⟨u, hku, hul⟩ := VO.exists_next hvo
  have hlj : Star H.Dep l j := by
    rcases hl with rfl | hl
    · exact Star.refl _
    · exact TG.toStar hl
  have huj : Star H.Dep u j := by
    refine Star.trans ?_ hlj
    rcases hul with rfl | hul
    · exact Star.refl _
    · exact TG.toStar (TG.mono (fun _ _ h => WW.dep h) (VO.ww_chain hul))
  have hji' : TransGen H.Dep j i := .single (WR.dep (U.readNode_wr hic hn hji))
  have hui : u ≠ i := by
    rintro rfl
    exact h1c ⟨u, TG.of_star_trans huj hji'⟩
  refine ⟨m, u, ⟨hui, y, k, hm, hku⟩, ?_⟩
  have hpath : Star U.UStepR (.tx u) (.tx j) := U.lift_avoid (dep_path_avoids h1c huj hji')
  exact Star.trans (Star.tail hpath (Or.inl (.toRead hji hn)))
    (Star.mono (fun _ _ h => Or.inr h) (U.ord_star (Nat.le_of_lt hnm) (U.readNode_lt hm)))

/-- The thesis's direction: PL-2L gives lock-monotonicity. -/
theorem Unfold.PL2L.lockMonotonic (hic : H.Committed i) (h : U.PL2L) : U.LockMonotonic :=
  Classical.byContradiction fun hl =>
    h.2 (gmonotonicR_of_not_lockMonotonic hic (fun h' => h.1 (Or.inr (Or.inr h'))) hl).gmonotonic

/-! ## The other direction, for the graph entered only at reads -/

/-- What a path from `Tᵤ` knows when it reaches a node: at a transaction `Tₜ`, a dependency path
`u ⇝ t`; at an event of `Tᵢ`, an earlier read of some `Tⱼ` with a dependency path `u ⇝ j`. -/
def Unfold.Reach (u : T) : UNode T → Prop
  | .tx t => Star H.Dep u t
  | .ev p => ∃ n x j, n ≤ p ∧ U.readNode n x j ∧ j ≠ i ∧ Star H.Dep u j

theorem Unfold.reach_of_path (hic : H.Committed i) {u : T} {z : UNode T}
    (h : Star U.UStepR (.tx u) z) : U.Reach u z := by
  induction h with
  | refl => exact Star.refl _
  | @tail y z _ hyz ih =>
    rcases hyz with hyz | hyz
    · cases hyz with
      | tt ha hb hd => exact Star.tail ih hd
      | toRead ha hr => exact ⟨_, _, _, Nat.le_refl _, hr, ha, ih⟩
      | @fromWrite b n x hb hw hb' =>
        obtain ⟨n', x', j, -, hr, hji, huj⟩ := ih
        have hd : H.Dep i b := by
          rcases hb' with hn | ⟨hbc, hri⟩
          · exact Or.inl ⟨Ne.symm hb, _, hn⟩
          · exact Or.inr ⟨Ne.symm hb, hbc, _, hri⟩
        exact Star.tail (Star.tail huj (WR.dep (U.readNode_wr hic hr hji))) hd
    · obtain ⟨p, rfl, rfl⟩ := U.uord_cases hyz
      obtain ⟨n', x', j, hle, hr, hji, huj⟩ := ih
      exact ⟨n', x', j, by omega, hr, hji, huj⟩

theorem not_lockMonotonic_of_gmonotonicR (hic : H.Committed i) (h1c : ¬ H.G1c)
    (h : U.GMonotonicR) :
    ¬ U.LockMonotonic := by
  obtain ⟨m, u, ⟨hui, y, k, hm, hku⟩, hp⟩ := h
  obtain ⟨n, x, j, hnm, hn, hji, huj⟩ := U.reach_of_path hic hp
  intro hlock
  rcases Nat.lt_or_ge n m with hlt | hge
  · apply hlock n m x j y k hlt hn hji hm u
    · rcases Star.cases_head huj with rfl | ⟨c, hc, hcj⟩
      · exact Or.inl rfl
      · exact Or.inr (TG.of_head_star hc hcj)
    · exact hku.1
  · -- the same read: `Tᵢ` read `x_j`, and `x_u` is right after it, yet `u ⇝ j`: a G1c cycle
    have hnm' : n = m := by omega
    subst hnm'
    have := hn.1
    rw [hm.1] at this
    simp only [Option.some.injEq, UEv.r.injEq] at this
    obtain ⟨hyx, hkj, -⟩ := this
    subst hyx; subst hkj
    exact h1c ⟨_, TG.of_head_star (WW.dep hku.ww) huj⟩

/-- **G-monotonic ⇔ not lock-monotonic**, for the graph in which other transactions reach `Tᵢ`
only at its reads (assuming no G1c). -/
theorem gmonotonicR_iff_not_lockMonotonic (hic : H.Committed i) (h1c : ¬ H.G1c) :
    U.GMonotonicR ↔ ¬ U.LockMonotonic :=
  ⟨not_lockMonotonic_of_gmonotonicR hic h1c, gmonotonicR_of_not_lockMonotonic hic h1c⟩

/-! ## PL-2+ ⇒ PL-2L -/

/-- What a USG path from `Tᵤ` gives in the DSG: a dependency path to the transaction reached, or
to `Tᵢ` when an event of `Tᵢ` is reached. -/
def Unfold.ReachD (_U : Unfold H i) (u : T) : UNode T → Prop
  | .tx t => Star H.Dep u t
  | .ev _ => Star H.Dep u i

theorem Unfold.reachD_of_path (hic : H.Committed i) {u : T} {z : UNode T}
    (h : Star U.UStep (.tx u) z) :
    U.ReachD u z := by
  induction h with
  | refl => exact Star.refl _
  | @tail y z _ hyz ih =>
    rcases hyz with hyz | hyz
    · cases hyz with
      | tt ha hb hd => exact Star.tail ih hd
      | toRead ha hr => exact Star.tail ih (WR.dep (U.readNode_wr hic hr ha))
      | toWrite ha hw hn => exact Star.tail ih (Or.inl ⟨ha, _, hn⟩)
      | @fromWrite b n x hb hw hb' =>
        rcases hb' with hn | ⟨hbc, hri⟩
        · exact Star.tail ih (Or.inl ⟨Ne.symm hb, _, hn⟩)
        · exact Star.tail ih (Or.inr ⟨Ne.symm hb, hbc, _, hri⟩)
    · obtain ⟨p, rfl, rfl⟩ := U.uord_cases hyz
      exact ih

/-- A G-monotonic cycle collapses to a G-single cycle of the DSG. -/
theorem Unfold.GMonotonic.GSingle (hic : H.Committed i) (h : U.GMonotonic) : H.GSingle := by
  obtain ⟨m, u, ⟨hui, y, k, hm, hku⟩, hp⟩ := h
  exact ⟨i, u, ⟨Ne.symm hui, hic, y, k, ⟨hm.2, U.reads_ok m y k _ hm.1⟩, hku⟩,
    U.reachD_of_path hic hp⟩

theorem PL2plus.PL2L (hic : H.Committed i) (h : H.PL2plus) : U.PL2L :=
  ⟨h.1, fun hg => h.2 (hg.GSingle hic)⟩

/-! ## Read-before-write: the equivalence in Thor's setting

In Thor a client fetches an object before modifying it, so a transaction reads the version it
overwrites before writing. Then an edge reaching a write event of `Tᵢ` can be rerouted through
that earlier read, and G-monotonic is the read-entry variant: the thesis's equivalence holds. -/

/-- Before each installed write of `x`, `Tᵢ` read the version it overwrites. -/
def Unfold.ReadBeforeWrite : Prop :=
  ∀ n x a, U.writeNode n x → H.Next x a i → a ≠ i → ∃ n', n' < n ∧ U.readNode n' x a

theorem Unfold.writeNode_lt {n : Nat} {x : O} (h : U.writeNode n x) : n < U.seq.length := by
  rcases Nat.lt_or_ge n U.seq.length with hlt | hge
  · exact hlt
  · unfold Unfold.writeNode at h; rw [List.getElem?_eq_none hge] at h; cases h

theorem Unfold.star_R_of_rbw (hrbw : U.ReadBeforeWrite) {a z : UNode T}
    (hp : Star U.UStep a z) : Star U.UStepR a z := by
  induction hp with
  | refl => exact Star.refl _
  | @tail y z _ hyz ih =>
    rcases hyz with hyz | hyz
    · cases hyz with
      | tt ha hb hd => exact Star.tail ih (Or.inl (.tt ha hb hd))
      | toRead ha hr => exact Star.tail ih (Or.inl (.toRead ha hr))
      | @toWrite a n x ha hw hn =>
        -- reroute through the read of the overwritten version
        obtain ⟨n', hlt, hr⟩ := hrbw n x a hw hn ha
        exact Star.trans (Star.tail ih (Or.inl (.toRead ha hr)))
          (Star.mono (fun _ _ h => Or.inr h) (U.ord_star (Nat.le_of_lt hlt) (U.writeNode_lt hw)))
      | fromWrite hb hw h => exact Star.tail ih (Or.inl (.fromWrite hb hw h))
    · exact Star.tail ih (Or.inr hyz)

theorem Unfold.gmonotonic_iff_R_of_rbw (hrbw : U.ReadBeforeWrite) :
    U.GMonotonic ↔ U.GMonotonicR :=
  ⟨fun ⟨n, u, hrw, hp⟩ => ⟨n, u, hrw, U.star_R_of_rbw hrbw hp⟩, fun h => h.gmonotonic⟩

/-- **The PL-2L equivalence, for transactions that read before they write.** -/
theorem gmonotonic_iff_not_lockMonotonic_of_rbw (hic : H.Committed i) (h1c : ¬ H.G1c)
    (hrbw : U.ReadBeforeWrite) : U.GMonotonic ↔ ¬ U.LockMonotonic :=
  (U.gmonotonic_iff_R_of_rbw hrbw).trans (gmonotonicR_iff_not_lockMonotonic hic h1c)

/-! ## Running transactions: EPL-2L (Appendix A)

For a running transaction the USG is the UTG: its uncommitted writes install nothing, so no edge
reaches or leaves its write events. **E-monotonic** is G-monotonic on this graph; **EPL-2L**
proscribes run-time P1 and E-monotonic. -/

/-- **EPL-2L** for the running `Tᵢ`. -/
def Unfold.EPL2L : Prop := ¬ H.RunP1 i ∧ ¬ U.GMonotonic

theorem Unfold.udepR_of_running (hi : ¬ H.Committed i) {a b : UNode T} (h : U.UDep a b) :
    U.UDepR a b := by
  cases h with
  | tt ha hb hd => exact .tt ha hb hd
  | toRead ha hr => exact .toRead ha hr
  | toWrite ha hw hn => exact absurd hn.1.2.1.1 hi
  | fromWrite hb hw h =>
    rcases h with hn | ⟨-, hr⟩
    · exact absurd hn.1.1.1 hi
    · exact absurd hr.1.1 hi

theorem Unfold.gmonotonic_running (hi : ¬ H.Committed i) : U.GMonotonic ↔ U.GMonotonicR := by
  refine ⟨fun ⟨n, u, hrw, hp⟩ => ⟨n, u, hrw, Star.mono (fun _ _ h => ?_) hp⟩, fun h => h.gmonotonic⟩
  rcases h with h | h
  · exact Or.inl (U.udepR_of_running hi h)
  · exact Or.inr h

/-- What a UTG path from `Tᵤ` gives: dependency paths among committed transactions, and at an
event of `Tᵢ`, an earlier read of some `Tⱼ` with `u ⇝ j`. -/
def Unfold.RReach (u : T) : UNode T → Prop
  | .tx t => Star H.Dep u t
  | .ev p => ∃ n x j, n ≤ p ∧ U.readNode n x j ∧ Star H.Dep u j

theorem Unfold.rreach_of_path (hi : ¬ H.Committed i) {u : T} {z : UNode T}
    (h : Star U.UStepR (.tx u) z) : U.RReach u z := by
  induction h with
  | refl => exact Star.refl _
  | @tail y z _ hyz ih =>
    rcases hyz with hyz | hyz
    · cases hyz with
      | tt ha hb hd => exact Star.tail ih hd
      | toRead ha hr => exact ⟨_, _, _, Nat.le_refl _, hr, ih⟩
      | fromWrite hb hw h =>
        rcases h with hn | ⟨-, hr⟩
        · exact absurd hn.1.1.1 hi
        · exact absurd hr.1.1 hi
    · obtain ⟨p, rfl, rfl⟩ := U.uord_cases hyz
      obtain ⟨n', x', j, hle, hr, huj⟩ := ih
      exact ⟨n', x', j, by omega, hr, huj⟩

/-- **E-monotonic ⇔ the running transaction is not lock-monotonic** (Appendix A), assuming the
committed transactions have no G1c cycle. -/
theorem emonotonic_iff_not_lockMonotonic (hi : ¬ H.Committed i) (h1c : ¬ H.G1c) :
    U.GMonotonic ↔ ¬ U.LockMonotonic := by
  rw [U.gmonotonic_running hi]
  constructor
  · rintro ⟨m, u, ⟨hui, y, k, hm, hku⟩, hp⟩ hlock
    obtain ⟨n, x, j, hnm, hn, huj⟩ := U.rreach_of_path hi hp
    have hji : j ≠ i := by rintro rfl; exact hi hn.2.1
    rcases Nat.lt_or_ge n m with hlt | hge
    · apply hlock n m x j y k hlt hn hji hm u
      · rcases Star.cases_head huj with rfl | ⟨c, hc, hcj⟩
        · exact Or.inl rfl
        · exact Or.inr (TG.of_head_star hc hcj)
      · exact hku.1
    · have hnm' : n = m := by omega
      subst hnm'
      have := hn.1
      rw [hm.1] at this
      simp only [Option.some.injEq, UEv.r.injEq] at this
      obtain ⟨hyx, hkj, -⟩ := this
      subst hyx; subst hkj
      exact h1c ⟨_, TG.of_head_star (WW.dep hku.ww) huj⟩
  · intro h
    have hex : ∃ n m x j y k, n < m ∧ U.readNode n x j ∧ j ≠ i ∧ U.readNode m y k ∧
        ∃ l, (l = j ∨ TransGen H.Dep l j) ∧ H.VO y k l := by
      refine Classical.byContradiction fun hne => h ?_
      intro n m x j y k hnm hn hji hm l hl hvo
      exact hne ⟨n, m, x, j, y, k, hnm, hn, hji, hm, l, hl, hvo⟩
    obtain ⟨n, m, x, j, y, k, hnm, hn, hji, hm, l, hl, hvo⟩ := hex
    obtain ⟨u, hku, hul⟩ := VO.exists_next hvo
    have huj : Star H.Dep u j := by
      refine Star.trans ?_ (show Star H.Dep l j by
        rcases hl with rfl | hl
        · exact Star.refl _
        · exact TG.toStar hl)
      rcases hul with rfl | hul
      · exact Star.refl _
      · exact TG.toStar (TG.mono (fun _ _ h => WW.dep h) (VO.ww_chain hul))
    -- every transaction on the path committed, so none is the running `Tᵢ`
    have havoid : Star (fun x y => H.Dep x y ∧ x ≠ i ∧ y ≠ i) u j :=
      Star.mono (fun a b h => ⟨h, fun h' => hi (h' ▸ h.committed.1),
        fun h' => hi (h' ▸ h.committed.2)⟩) huj
    have hui : u ≠ i := fun h' => hi (h' ▸ hku.1.2.1.1)
    exact ⟨m, u, ⟨hui, y, k, hm, hku⟩, Star.trans (Star.tail (U.lift_avoid havoid)
      (Or.inl (.toRead hji hn)))
      (Star.mono (fun _ _ h => Or.inr h) (U.ord_star (Nat.le_of_lt hnm) (U.readNode_lt hm)))⟩

/-- **EPL-2+ ⇒ EPL-2L**: an E-monotonic cycle collapses to an E-single cycle of the DTG. -/
theorem Unfold.EPL2L_of_EPL2plus (hi : ¬ H.Committed i) (h : H.EPL2plus i) : U.EPL2L := by
  refine ⟨h.1, fun hg => h.2 ?_⟩
  obtain ⟨m, u, ⟨hui, y, k, hm, hku⟩, hp⟩ := (U.gmonotonic_running hi).mp hg
  obtain ⟨n, x, j, -, hn, huj⟩ := U.rreach_of_path hi hp
  have hji : j ≠ i := by rintro rfl; exact hi hn.2.1
  exact ⟨u, j, ⟨hui, y, k, ⟨hm.2, U.reads_ok m y k _ hm.1⟩, hku⟩, huj,
    ⟨hji, x, ⟨hn.2, U.reads_ok n x j _ hn.1⟩⟩⟩

/-! ## PL-MSR -/

section MSR

variable (τ : TimeOrder H) (cb : T → Nat → Prop)

/-- Non-anti-dependency edges of SUSG(H, Tᵢ): those of the USG, start-dependencies between other
transactions, and a start-dependency from `Tₐ` to event `n` of `Tᵢ` when `Tₐ` committed before
that event (`cb a n`). -/
inductive Unfold.SStep (U : Unfold H i) : UNode T → UNode T → Prop
  | step {a b : UNode T} : U.UStep a b → Unfold.SStep U a b
  | sdtt {a b : T} : a ≠ i → b ≠ i → H.SD τ a b → Unfold.SStep U (.tx a) (.tx b)
  | sdev {a : T} {n : Nat} : a ≠ i → H.Committed a → cb a n → n < U.seq.length →
      Unfold.SStep U (.tx a) (.ev n)

/-- **G-MSRa, action interference**: `Tᵢ` reads from a transaction that had not committed before
the read. -/
def Unfold.GMSRa : Prop := ∃ n x j, U.readNode n x j ∧ j ≠ i ∧ ¬ cb j n

/-- **G-MSRb, action missed effects**: a cycle in SUSG(H, Tᵢ) with exactly one anti-dependency
edge, from a read node to a transaction node. -/
def Unfold.GMSRb : Prop := ∃ n u, U.RWread n u ∧ Star (U.SStep τ cb) (.tx u) (.ev n)

/-- **PL-MSR** for `Tᵢ`. -/
def Unfold.PLMSR : Prop := ¬ H.G1 ∧ ¬ U.GMSRa cb ∧ ¬ U.GMSRb τ cb

variable {τ cb}

theorem Unfold.PLMSR.PL2L (h : U.PLMSR τ cb) : U.PL2L := by
  refine ⟨h.1, fun ⟨n, u, hrw, hp⟩ => h.2.2 ⟨n, u, hrw, Star.mono (fun _ _ h => .step h) hp⟩⟩

/-- **EPL-MSR** for a running `Tᵢ`: no run-time P1, E-MSRa or E-MSRb (G-MSRa/b on the SUTG). -/
def Unfold.EPLMSR (τ : TimeOrder H) (cb : T → Nat → Prop) : Prop :=
  ¬ H.RunP1 i ∧ ¬ U.GMSRa cb ∧ ¬ U.GMSRb τ cb

theorem Unfold.EPLMSR.EPL2L (h : U.EPLMSR τ cb) : U.EPL2L :=
  ⟨h.1, fun ⟨n, u, hrw, hp⟩ => h.2.2 ⟨n, u, hrw, Star.mono (fun _ _ h => .step h) hp⟩⟩

end MSR

/-! ## Examples -/

/-- **G-monotonic without a lock-monotonicity violation.** `T1` writes `x1`, `y1` and commits;
`T2` overwrites `x` (`x2`), then reads the old `y0`. -/
abbrev Hlm : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)] [(2, 1, 0)] id
    (by intro a _ b _ h; exact h)

/-- `T2`'s events: `w2(x2)`, then `r2(y0)`. -/
def HlmU : Unfold Hlm 2 where
  seq := [UEv.w 0 0, UEv.r 1 0 0]
  reads_ok := by
    intro n x w k h
    rcases n with _ | _ | n
    · simp at h
    · simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact simple_rd.mpr ⟨by decide, by decide, rfl⟩
    · simp at h
  writes_ok := by
    intro n x k h
    rcases n with _ | _ | n
    · simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact simple_nw_pos.mpr (by decide)
    · simp at h
    · simp at h

theorem HlmU_GMonotonic : HlmU.GMonotonic := by
  refine ⟨1, 1, ⟨by decide, 1, 0, ⟨by decide, simple_installs.mpr ⟨by decide, by decide⟩⟩,
    by decide⟩, ?_⟩
  -- `T1 →ww w2(x2) →order r2(y0)`
  refine Star.tail (Star.single (Or.inl (.toWrite (x := 0) (by decide)
    (by unfold Unfold.writeNode; decide) (by decide))))
    (Or.inr ⟨rfl, by decide⟩)

theorem HlmU_lockMonotonic : HlmU.LockMonotonic := by
  intro n m x j y k hnm hn _ hm _ _ _
  have hm2 := HlmU.readNode_lt hm
  have hn0 : n = 0 := by simp [HlmU] at hm2; omega
  subst hn0
  have := hn.1
  simp [HlmU] at this

theorem Hlm_PL2 : Hlm.PL2 := simple_PL2 (by decide)

/-- **The claimed equivalence fails**: a PL-2 history in which `T2` is lock-monotonic but has a
G-monotonic cycle, so it is not PL-2L. -/
theorem lockMonotonic_counterexample :
    ∃ (H : History Nat Nat) (i : Nat) (U : Unfold H i), H.PL2 ∧ U.LockMonotonic ∧ U.GMonotonic :=
  ⟨Hlm, 2, HlmU, Hlm_PL2, HlmU_lockMonotonic, HlmU_GMonotonic⟩

/-- **H_monotonic**: `w1(x1) c1 w2(y2) w2(x2) r3(x1) r3(y2) c2 c3`, `[x1 ≪ x2]`. -/
abbrev Hmonotonic : History Nat Nat :=
  simple [1, 2, 3] [(1, 0), (2, 1), (2, 0)] [(3, 0, 1), (3, 1, 2)] id
    (by intro a _ b _ h; exact h)

/-- `T3`'s events: `r3(x1)`, then `r3(y2)`. -/
def HmonotonicU : Unfold Hmonotonic 3 where
  seq := [UEv.r 0 1 0, UEv.r 1 2 0]
  reads_ok := by
    intro n x w k h
    rcases n with _ | _ | n
    · simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact simple_rd.mpr ⟨by decide, by decide, rfl⟩
    · simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact simple_rd.mpr ⟨by decide, by decide, rfl⟩
    · simp at h
  writes_ok := by
    intro n x k h
    rcases n with _ | _ | n <;> simp at h

/-- A rank on the nodes of USG(Hmonotonic, T3). -/
def fMono : UNode Nat → Nat
  | .tx 1 => 0
  | .ev 0 => 1
  | .tx 2 => 2
  | .ev 1 => 3
  | _ => 4

theorem HmonotonicU_rank {a b : UNode Nat} (h : HmonotonicU.UStep a b) : fMono a < fMono b := by
  rcases h with h | h
  · cases h with
    | @tt a b ha hb hd =>
      have hab : ∀ a ∈ [1, 2, 3], ∀ b ∈ [1, 2, 3], Hmonotonic.Dep a b → (a = 1 ∧ b = 2) ∨ b = 3 := by
        decide
      rcases hab a hd.committed.1 b hd.committed.2 hd with ⟨rfl, rfl⟩ | rfl
      · decide
      · exact absurd rfl hb
    | @toRead a n x ha hr =>
      have := hr.1
      rcases n with _ | _ | n
      · simp [HmonotonicU] at this; obtain ⟨rfl, rfl, -⟩ := this; decide
      · simp [HmonotonicU] at this; obtain ⟨rfl, rfl, -⟩ := this; decide
      · simp [HmonotonicU] at this
    | toWrite ha hw hn =>
      rename_i n x
      have := hw
      rcases n with _ | _ | n <;> simp [Unfold.writeNode, HmonotonicU] at this
    | fromWrite hb hw hb' =>
      rename_i b n x
      have := hw
      rcases n with _ | _ | n <;> simp [Unfold.writeNode, HmonotonicU] at this
  · obtain ⟨p, rfl, rfl⟩ := HmonotonicU.uord_cases h
    have hp := h.2
    simp [HmonotonicU] at hp
    have : p = 0 := by omega
    subst this; decide

theorem HmonotonicU_PL2L : HmonotonicU.PL2L := by
  refine ⟨simple_PL2 (by decide), ?_⟩
  rintro ⟨n, u, ⟨hu, y, k, hr, hn⟩, hp⟩
  have hle := TG.star_le_of_rank fMono (fun _ _ h => HmonotonicU_rank h) hp
  have := hr.1
  rcases n with _ | _ | n
  · simp [HmonotonicU] at this
    obtain ⟨rfl, rfl, -⟩ := this
    -- the version after `x1` is `x2`
    have hu2 : u = 2 := by
      have hv := simple_vo.mp hn.1
      have hg := hn.2
      simp at hv
      omega
    subst hu2
    simp [fMono] at hle
  · simp [HmonotonicU] at this
    obtain ⟨rfl, rfl, -⟩ := this
    -- nothing overwrites `y2`
    have hv := simple_vo.mp hn.1
    simp at hv
    omega
  · simp [HmonotonicU] at this

theorem Hmonotonic_not_PL2plus : ¬ Hmonotonic.PL2plus := by
  rintro ⟨-, h⟩
  exact h ⟨3, 2, by decide, Star.single (show Hmonotonic.Dep 2 3 by decide)⟩

/-- PL-2L is strictly weaker than PL-2+. -/
theorem PL2L_strictly_weaker :
    ∃ (H : History Nat Nat) (i : Nat) (U : Unfold H i), U.PL2L ∧ ¬ H.PL2plus :=
  ⟨Hmonotonic, 3, HmonotonicU, HmonotonicU_PL2L, Hmonotonic_not_PL2plus⟩

/-! ### PL-MSR and PL-2+ are incomparable -/

/-- **H_nonMSR** (with an item read for the thesis's predicate read): `T1` writes `x1`, `T2`
writes `y2`, both commit; then `T3` reads `x0` and `y2`. -/
abbrev HnonMSR : History Nat Nat :=
  simple [0, 1, 2, 3] [(0, 0), (0, 1), (1, 0), (2, 1)] [(3, 0, 0), (3, 1, 2)] id
    (by intro a _ b _ h; exact h)

def HnonMSRU : Unfold HnonMSR 3 where
  seq := [UEv.r 0 0 0, UEv.r 1 2 0]
  reads_ok := by
    intro n x w k h
    rcases n with _ | _ | n
    · simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact simple_rd.mpr ⟨by decide, by decide, rfl⟩
    · simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact simple_rd.mpr ⟨by decide, by decide, rfl⟩
    · simp at h
  writes_ok := by
    intro n x k h
    rcases n with _ | _ | n <;> simp at h

/-- Every transaction runs during `[2t, 2t + 1]`, so `T1` and `T2` commit before `T3`'s reads. -/
def τnonMSR : TimeOrder HnonMSR :=
  TimeOrder.ofTimes HnonMSR (fun t => 2 * t) (fun t => 2 * t + 1)
    (fun _ _ => by omega) (fun _ _ _ _ _ => by omega)

theorem HnonMSR_PL3 : HnonMSR.PL3 := by
  refine PL3_of_acyclic (simple_noG1a (by decide)) simple_noG1b ?_
  intro a ha
  let f : Nat → Nat := fun t => match t with | 0 => 0 | 2 => 1 | 3 => 2 | _ => 3
  have := no_cycle_of_rank (R := HnonMSR.Conf) (l := [0, 1, 2, 3]) f (fun _ _ h => h.committed)
    (by decide) ha
  omega

theorem HnonMSR_not_PLMSR : ¬ HnonMSRU.PLMSR τnonMSR (fun j _ => j ∈ [0, 1, 2]) := by
  rintro ⟨-, -, h⟩
  -- `r3(x0) →rw T1`, and `T1` committed before that read
  refine h ⟨0, 1, ⟨by decide, 0, 0, ⟨by decide, simple_installs.mpr ⟨by decide, by decide⟩⟩,
    by decide⟩, Star.single (.sdev (by decide) (by decide) (by decide) (by decide))⟩

/-- Read skew whose second read starts after the writer commits: `T2` reads `x0`, then `T1`
commits `x1`, `y1`, then `T2` reads `y1`. -/
def HreadSkewU : Unfold HreadSkew 2 where
  seq := [UEv.r 0 0 0, UEv.r 1 1 0]
  reads_ok := by
    intro n x w k h
    rcases n with _ | _ | n
    · simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact simple_rd.mpr ⟨by decide, by decide, rfl⟩
    · simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact simple_rd.mpr ⟨by decide, by decide, rfl⟩
    · simp at h
  writes_ok := by
    intro n x k h
    rcases n with _ | _ | n <;> simp at h

/-- Transaction times: `T0` in `[0, 1]`, `T1` in `[2, 3]`, `T2` in `[4, 5]`. -/
def τreadSkew : TimeOrder HreadSkew :=
  TimeOrder.ofTimes HreadSkew (fun t => 2 * t) (fun t => 2 * t + 1)
    (fun _ _ => by omega) (fun _ _ _ _ _ => by omega)

/-- `T0` committed before both reads; `T1` before the second only. -/
def cbReadSkew (j n : Nat) : Prop := j = 0 ∨ (j = 1 ∧ n = 1)

def fSkew : UNode Nat → Nat
  | .tx 0 => 0
  | .ev 0 => 1
  | .tx 1 => 2
  | .ev 1 => 3
  | _ => 4

theorem HreadSkewU_rank {a b : UNode Nat} (h : HreadSkewU.SStep τreadSkew cbReadSkew a b) :
    fSkew a < fSkew b := by
  cases h with
  | step h =>
    rcases h with h | h
    · cases h with
      | @tt a b ha hb hd =>
        have hab : ∀ a ∈ [0, 1, 2], ∀ b ∈ [0, 1, 2], HreadSkew.Dep a b → (a = 0 ∧ b = 1) ∨ b = 2 := by
          decide
        rcases hab a hd.committed.1 b hd.committed.2 hd with ⟨rfl, rfl⟩ | rfl
        · decide
        · exact absurd rfl hb
      | @toRead a n x ha hr =>
        have := hr.1
        rcases n with _ | _ | n
        · simp [HreadSkewU] at this; obtain ⟨rfl, rfl, -⟩ := this; decide
        · simp [HreadSkewU] at this; obtain ⟨rfl, rfl, -⟩ := this; decide
        · simp [HreadSkewU] at this
      | toWrite ha hw hn =>
        rename_i n x
        have := hw
        rcases n with _ | _ | n <;> simp [Unfold.writeNode, HreadSkewU] at this
      | fromWrite hb hw hb' =>
        rename_i b n x
        have := hw
        rcases n with _ | _ | n <;> simp [Unfold.writeNode, HreadSkewU] at this
    · obtain ⟨p, rfl, rfl⟩ := HreadSkewU.uord_cases h
      have hp := h.2
      simp [HreadSkewU] at hp
      have : p = 0 := by omega
      subst this; decide
  | @sdtt a b ha hb hsd =>
    obtain ⟨-, hac, hbc, hlt⟩ := hsd
    change 2 * a + 1 < 2 * b at hlt
    simp at hac hbc
    rcases hac with rfl | rfl | rfl <;> rcases hbc with rfl | rfl | rfl <;>
      first | omega | exact absurd rfl hb | exact absurd rfl ha | decide
  | @sdev a n ha hac hcb hn =>
    simp [HreadSkewU] at hn
    rcases hcb with rfl | ⟨rfl, rfl⟩
    · rcases n with _ | _ | n
      · decide
      · decide
      · omega
    · decide

theorem HreadSkewU_PLMSR : HreadSkewU.PLMSR τreadSkew cbReadSkew := by
  refine ⟨HreadSkew_PL2, ?_, ?_⟩
  · rintro ⟨n, x, j, hr, hj, hcb⟩
    have := hr.1
    rcases n with _ | _ | n
    · simp [HreadSkewU] at this; obtain ⟨rfl, rfl, -⟩ := this; exact hcb (Or.inl rfl)
    · simp [HreadSkewU] at this; obtain ⟨rfl, rfl, -⟩ := this; exact hcb (Or.inr ⟨rfl, rfl⟩)
    · simp [HreadSkewU] at this
  · rintro ⟨n, u, ⟨hu, y, k, hr, hn⟩, hp⟩
    have hle := TG.star_le_of_rank fSkew (fun _ _ h => HreadSkewU_rank h) hp
    have := hr.1
    rcases n with _ | _ | n
    · simp [HreadSkewU] at this
      obtain ⟨rfl, rfl, -⟩ := this
      have hu1 : u = 1 := by
        have hv := simple_vo.mp hn.1
        have hg := hn.2
        simp at hv
        omega
      subst hu1
      simp [fSkew] at hle
    · simp [HreadSkewU] at this
      obtain ⟨rfl, rfl, -⟩ := this
      have hv := simple_vo.mp hn.1
      simp at hv
      omega
    · simp [HreadSkewU] at this

/-- **PL-MSR and PL-2+ are incomparable.** -/
theorem PLMSR_PL2plus_incomparable :
    (∃ (H : History Nat Nat) (i : Nat) (U : Unfold H i) (τ : TimeOrder H) (cb : Nat → Nat → Prop),
      H.PL2plus ∧ ¬ U.PLMSR τ cb) ∧
    (∃ (H : History Nat Nat) (i : Nat) (U : Unfold H i) (τ : TimeOrder H) (cb : Nat → Nat → Prop),
      U.PLMSR τ cb ∧ ¬ H.PL2plus) :=
  ⟨⟨HnonMSR, 3, HnonMSRU, τnonMSR, _, PL3.PL2plus HnonMSR_PL3, HnonMSR_not_PLMSR⟩,
   ⟨HreadSkew, 2, HreadSkewU, τreadSkew, cbReadSkew, HreadSkewU_PLMSR, HreadSkew_not_PL2plus⟩⟩

/-! ### The counterexample breaks read-before-write; EPL-2L is weaker than EPL-2+ -/

/-- In `Hlm`, `T2` overwrites `x1` without having read it: the read-before-write discipline (under
which the equivalence holds) is exactly what the counterexample violates. -/
theorem HlmU_not_readBeforeWrite : ¬ HlmU.ReadBeforeWrite := by
  intro h
  obtain ⟨n', hlt, hr⟩ := h 0 0 1 (by unfold Unfold.writeNode; decide) (by decide) (by decide)
  omega

/-- The running `T2` of H_inconsview reads `x0`, then `y1`. -/
def HinconsviewU : Unfold Hinconsview 2 where
  seq := [UEv.r 0 0 0, UEv.r 1 1 0]
  reads_ok := by
    intro n x w k h
    rcases n with _ | _ | n
    · simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact simple_rd.mpr ⟨by decide, by decide, rfl⟩
    · simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact simple_rd.mpr ⟨by decide, by decide, rfl⟩
    · simp at h
  writes_ok := by
    intro n x k h
    rcases n with _ | _ | n <;> simp at h

def fIncons : UNode Nat → Nat
  | .tx 0 => 0
  | .ev 0 => 1
  | .tx 1 => 2
  | .ev 1 => 3
  | _ => 4

theorem HinconsviewU_rank {a b : UNode Nat} (h : HinconsviewU.UStep a b) : fIncons a < fIncons b := by
  rcases h with h | h
  · cases h with
    | @tt a b ha hb hd =>
      have hab : ∀ a ∈ [0, 1], ∀ b ∈ [0, 1], Hinconsview.Dep a b → a = 0 ∧ b = 1 := by decide
      obtain ⟨rfl, rfl⟩ := hab a hd.committed.1 b hd.committed.2 hd
      decide
    | @toRead a n x ha hr =>
      have := hr.1
      rcases n with _ | _ | n
      · simp [HinconsviewU] at this; obtain ⟨rfl, rfl, -⟩ := this; decide
      · simp [HinconsviewU] at this; obtain ⟨rfl, rfl, -⟩ := this; decide
      · simp [HinconsviewU] at this
    | toWrite ha hw hn => exact absurd hn.1.2.1.1 (by decide)
    | fromWrite hb hw h =>
      rcases h with hn | ⟨-, hr⟩
      · exact absurd hn.1.1.1 (by decide)
      · exact absurd hr.1.1 (by decide)
  · obtain ⟨p, rfl, rfl⟩ := HinconsviewU.uord_cases h
    have hp := h.2
    simp [HinconsviewU] at hp
    have : p = 0 := by omega
    subst this; decide

/-- The running `T2` of H_inconsview satisfies EPL-2L (its stale read comes first, so it never
reads stale data after depending on the writer) but not EPL-2+. -/
theorem HinconsviewU_EPL2L : HinconsviewU.EPL2L := by
  refine ⟨Hinconsview_EPL2, ?_⟩
  rintro ⟨n, u, ⟨hu, y, k, hr, hn⟩, hp⟩
  have hle := TG.star_le_of_rank fIncons (fun _ _ h => HinconsviewU_rank h) hp
  have := hr.1
  rcases n with _ | _ | n
  · simp [HinconsviewU] at this
    obtain ⟨rfl, rfl, -⟩ := this
    have hu1 : u = 1 := by
      have hv := simple_vo.mp hn.1
      simp at hv
      omega
    subst hu1
    simp [fIncons] at hle
  · simp [HinconsviewU] at this
    obtain ⟨rfl, rfl, -⟩ := this
    have hv := simple_vo.mp hn.1
    simp at hv
    omega
  · simp [HinconsviewU] at this

theorem EPL2L_strictly_weaker :
    ∃ (H : History Nat Nat) (i : Nat) (U : Unfold H i), U.EPL2L ∧ ¬ H.EPL2plus i :=
  ⟨Hinconsview, 2, HinconsviewU, HinconsviewU_EPL2L, Hinconsview_not_EPL2plus⟩

end History

end Adya
