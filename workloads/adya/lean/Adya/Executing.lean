import Adya.MoreLevels

/-!
# Isolation for running transactions (Section 3.5, Appendix A)

The levels so far constrain *committed* transactions. A transaction that will later abort can
still be hurt by what it sees while it runs (an infinite loop, a crash on an impossible state),
so the thesis also defines levels for a transaction `Tᵢ` that is still executing. They constrain
only `Tᵢ`'s reads.

* **The graph.** DTG(H, Tᵢ) is DSG(H) plus a node for `Tᵢ` and the edges caused by its reads:
  `Tⱼ →wr Tᵢ` when `Tᵢ` read `xⱼ`, and `Tᵢ →rw Tₖ` when `Tₖ` installed the version after one
  `Tᵢ` read. Edges caused by `Tᵢ`'s own (uncommitted) writes are ignored.
* **P1 at run time**: `Tᵢ` reads a version of another transaction that has not committed, or an
  intermediate one.
* **E2**: DTG(H, Tᵢ) has a cycle through `Tᵢ` with one or more anti-dependency edges.
  **E-single**: … with exactly one. **E-update**: … among update transactions only.
  **E-SIa**: `Tᵢ` reads from a transaction that had not committed when `Tᵢ` started.
  **E-SIb**: a cycle through `Tᵢ` with exactly one anti-dependency edge, in the graph that also
  has start-dependency edges.
* **Levels.** EPL-1: nothing. EPL-2: no P1. EPL-2+: no P1, no E-single. EPL-3: no P1, no E2.
  EPL-3U: no P1, no E-update. EPL-SI: no P1, E-SIa, E-SIb. EPL-FCV: no P1, E-SIb. EPL-CS: no P1.

Results:

* the hierarchy (EPL-3 ⇒ EPL-3U ⇒ EPL-2+ ⇒ EPL-2, EPL-SI ⇒ EPL-FCV ⇒ EPL-2+);
* `ESingle_iff_dependMiss`: **E-single is exactly a depend-miss by `Tᵢ`'s reads**, the
  equivalence the thesis states (Appendix A) "by a proof similar to Theorem 2+". Unlike Theorem 2+,
  it needs no extra assumption: a running transaction installs nothing, so the case that breaks
  Theorem 2+ (the reader overwrote what it read) cannot occur;
* `commitRO`: for a **read-only** transaction, committing it without further events turns
  run-time phenomena into commit-time ones and back: P1 is G1a/G1b by `Tᵢ`, E2 is a G2 cycle
  leaving `Tᵢ`, E-single a G-single cycle leaving `Tᵢ` (`commitRO_E2_iff`, …);
* the thesis's examples: `Hinconsview` (EPL-2 but not EPL-2+/EPL-3) and `Hantidepcycle`
  (EPL-3 while running, yet not PL-3 once it commits: its cycle goes through its own write,
  which execution-time levels ignore, so commit-time validation is still needed).
-/

open Relation

namespace Adya

namespace History

variable {T O : Type} (H : History T O) (i : T)

/-- `Tⱼ →wr Tᵢ` in DTG(H, Tᵢ): `Tᵢ` read the installed `xⱼ`. -/
def WRrun (j : T) : Prop := j ≠ i ∧ ∃ x, H.ReadsInst i x j

/-- `Tᵢ →rw Tₖ` in DTG(H, Tᵢ): `Tₖ` installed the version after one `Tᵢ` read. -/
def RWrun (k : T) : Prop := k ≠ i ∧ ∃ x w, H.ReadsInst i x w ∧ H.Next x w k

/-- **P1 at run time**: `Tᵢ` read an uncommitted or intermediate version of another
transaction. -/
def RunP1 : Prop := ∃ x w k, H.rd i x w k ∧ w ≠ i ∧ (¬ H.Committed w ∨ k ≠ H.final w x)

/-- **E2**: a cycle through `Tᵢ` with one or more anti-dependency edges. (Out of `Tᵢ` there are
only anti-dependency edges, into it only read-dependencies.) -/
def E2 : Prop := ∃ k j, H.RWrun i k ∧ Star H.Conf k j ∧ H.WRrun i j

/-- **E-single**: a cycle through `Tᵢ` with exactly one anti-dependency edge. -/
def ESingle : Prop := ∃ k j, H.RWrun i k ∧ Star H.Dep k j ∧ H.WRrun i j

/-- **E-update**: a cycle through `Tᵢ` with anti-dependency edges, among update transactions. -/
def EUpdate : Prop := ∃ k j, H.RWrun i k ∧ Star H.ConfU k j ∧ H.WRrun i j

def EPL1 : Prop := True
def EPL2 : Prop := ¬ H.RunP1 i
def EPL2plus : Prop := ¬ H.RunP1 i ∧ ¬ H.ESingle i
def EPL3 : Prop := ¬ H.RunP1 i ∧ ¬ H.E2 i
def EPL3U : Prop := ¬ H.RunP1 i ∧ ¬ H.EUpdate i
def EPLCS : Prop := ¬ H.RunP1 i

section SI

variable (τ : TimeOrder H)

/-- **E-SIa**: `Tᵢ` read from a transaction that had not committed before `Tᵢ` started. -/
def ESIa : Prop := ∃ j, H.WRrun i j ∧ ¬ τ.lt (.c j) (.s i)

/-- **E-SIb**: a cycle through `Tᵢ` with exactly one anti-dependency edge, start-dependencies
included. -/
def ESIb : Prop :=
  ∃ k j, H.RWrun i k ∧ Star (fun a b => H.Dep a b ∨ H.SD τ a b) k j ∧
    (H.WRrun i j ∨ τ.lt (.c j) (.s i))

def EPLSI : Prop := ¬ H.RunP1 i ∧ ¬ H.ESIa i τ ∧ ¬ H.ESIb i τ
def EPLFCV : Prop := ¬ H.RunP1 i ∧ ¬ H.ESIb i τ

end SI

/-- `Tᵢ` depends on `Tₖ` through its reads, and misses its effects. -/
def RunDependMiss : Prop :=
  ∃ k j, Star H.Dep k j ∧ H.WRrun i j ∧ ∃ x m, H.ReadsInst i x m ∧ H.VO x m k

variable {H i}

/-! ## Hierarchy -/

theorem EPL3.EPL3U (h : H.EPL3 i) : H.EPL3U i :=
  ⟨h.1, fun ⟨k, j, hk, hkj, hj⟩ => h.2 ⟨k, j, hk, Star.mono (fun _ _ h => h.1) hkj, hj⟩⟩

theorem EPL3U.EPL2plus (h : H.EPL3U i) : H.EPL2plus i := by
  refine ⟨h.1, fun ⟨k, j, hk, hkj, hj⟩ => h.2 ⟨k, j, hk, ?_, hj⟩⟩
  have hku : H.Update k := by obtain ⟨-, x, w, -, hn⟩ := hk; exact ⟨x, hn.1.2.1.2⟩
  have hju : H.Update j := by obtain ⟨-, x, hr⟩ := hj; exact ⟨x, hr.1.2⟩
  clear hk hj
  induction hkj with
  | refl => exact Star.refl _
  | @tail y z _ hyz ih => exact Star.tail (ih hyz.update_src) ⟨Dep.conf hyz, hyz.update_src, hju⟩

theorem EPL2plus.EPL2 (h : H.EPL2plus i) : H.EPL2 i := h.1

theorem EPLSI.EPLFCV {τ : TimeOrder H} (h : H.EPLSI i τ) : H.EPLFCV i τ := ⟨h.1, h.2.2⟩

theorem EPLFCV.EPL2plus {τ : TimeOrder H} (h : H.EPLFCV i τ) : H.EPL2plus i :=
  ⟨h.1, fun ⟨k, j, hk, hkj, hj⟩ => h.2 ⟨k, j, hk, Star.mono (fun _ _ h => Or.inl h) hkj, Or.inl hj⟩⟩

/-! ## E-single is a depend-miss -/

/-- **E-single ⇔ `Tᵢ` misses the effects of a transaction it depends on** (Appendix A). -/
theorem ESingle_iff_dependMiss (hi : ¬ H.Committed i) : H.ESingle i ↔ H.RunDependMiss i := by
  constructor
  · rintro ⟨k, j, ⟨-, x, m, hrd, hn⟩, hkj, hj⟩
    exact ⟨k, j, hkj, hj, x, m, hrd, hn.1⟩
  · rintro ⟨k, j, hkj, hj, x, m, hrd, hvo⟩
    obtain ⟨u, hn, huk⟩ := VO.exists_next hvo
    -- `u` installed a version, so it committed, so it is not the running `Tᵢ`
    have hui : u ≠ i := by rintro rfl; exact hi hn.1.2.1.1
    refine ⟨u, j, ⟨hui, x, m, hrd, hn⟩, Star.trans ?_ hkj, hj⟩
    rcases huk with rfl | h
    · exact Star.refl _
    · exact TG.toStar (TG.mono (fun _ _ h => WW.dep h) (VO.ww_chain h))

/-! ## Read-only transactions: run time and commit time agree -/

/-- `H` with the read-only running transaction `Tᵢ` committed, without further events. -/
def commitRO (H : History T O) (i : T) (hro : ∀ x, H.nw i x = 0) : History T O where
  txns := i :: H.txns
  nw := H.nw
  rd := H.rd
  pos := H.pos
  rd_valid := H.rd_valid
  pos_inj := by
    intro x a b ha hax hb hbx h
    have ha' : a ∈ H.txns := by
      rcases List.mem_cons.mp ha with rfl | h'
      · rw [hro x] at hax; exact absurd hax (Nat.lt_irrefl 0)
      · exact h'
    have hb' : b ∈ H.txns := by
      rcases List.mem_cons.mp hb with rfl | h'
      · rw [hro x] at hbx; exact absurd hbx (Nat.lt_irrefl 0)
      · exact h'
    exact H.pos_inj ha' hax hb' hbx h

section CommitRO

variable (hro : ∀ x, H.nw i x = 0)

theorem commitRO_installs {t : T} {x : O} : (commitRO H i hro).Installs t x ↔ H.Installs t x := by
  constructor
  · rintro ⟨ht, hx⟩
    rcases List.mem_cons.mp ht with rfl | h
    · exact absurd hx (by rw [show (commitRO H t hro).nw t x = H.nw t x from rfl, hro x]; exact Nat.lt_irrefl 0)
    · exact ⟨h, hx⟩
  · rintro ⟨ht, hx⟩; exact ⟨List.mem_cons_of_mem _ ht, hx⟩

theorem commitRO_vo {x : O} {a b : T} : (commitRO H i hro).VO x a b ↔ H.VO x a b := by
  simp only [VO, commitRO_installs]; rfl

theorem commitRO_next {x : O} {a b : T} : (commitRO H i hro).Next x a b ↔ H.Next x a b := by
  simp only [Next, commitRO_vo, commitRO_installs]; rfl

theorem commitRO_readsInst {t w : T} {x : O} :
    (commitRO H i hro).ReadsInst t x w ↔ H.ReadsInst t x w := by
  simp only [ReadsInst, commitRO_installs]; rfl

theorem commitRO_ww {a b : T} : (commitRO H i hro).WW a b ↔ H.WW a b := by
  simp only [WW, commitRO_next]

theorem commitRO_dep (hi : ¬ H.Committed i) {a b : T} :
    (commitRO H i hro).Dep a b ↔ H.Dep a b ∨ (b = i ∧ H.WRrun i a) := by
  simp only [Dep, WR, commitRO_ww, commitRO_readsInst]
  constructor
  · rintro (h | ⟨hne, hb, x, hr⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inr ⟨rfl, hne, x, hr⟩
      · exact Or.inl (Or.inr ⟨hne, hb, x, hr⟩)
  · rintro ((h | ⟨hne, hb, x, hr⟩) | ⟨rfl, hne, x, hr⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hne, List.mem_cons_of_mem _ hb, x, hr⟩
    · exact Or.inr ⟨hne, List.mem_cons_self .., x, hr⟩

theorem commitRO_rw (hi : ¬ H.Committed i) {a b : T} :
    (commitRO H i hro).RW a b ↔ H.RW a b ∨ (a = i ∧ H.RWrun i b) := by
  simp only [RW, commitRO_readsInst, commitRO_next]
  constructor
  · rintro ⟨hne, ha, x, w, hr, hn⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inr ⟨rfl, Ne.symm hne, x, w, hr, hn⟩
    · exact Or.inl ⟨hne, ha, x, w, hr, hn⟩
  · rintro (⟨hne, ha, x, w, hr, hn⟩ | ⟨rfl, hne, x, w, hr, hn⟩)
    · exact ⟨hne, List.mem_cons_of_mem _ ha, x, w, hr, hn⟩
    · exact ⟨Ne.symm hne, List.mem_cons_self .., x, w, hr, hn⟩

theorem commitRO_conf (hi : ¬ H.Committed i) {a b : T} :
    (commitRO H i hro).Conf a b ↔
      H.Conf a b ∨ (b = i ∧ H.WRrun i a) ∨ (a = i ∧ H.RWrun i b) := by
  simp only [Conf, commitRO_dep hro hi, commitRO_rw hro hi]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-- Once committed, the read-only `Tᵢ` has no outgoing dependency edge. -/
theorem commitRO_no_dep_out (hi : ¬ H.Committed i) {z : T} : ¬ (commitRO H i hro).Dep i z := by
  intro h
  rcases (commitRO_dep hro hi).mp h with h | ⟨rfl, hne, -⟩
  · exact hi h.committed.1
  · exact hne rfl

/-- … and its incoming edges are read-dependencies. -/
theorem commitRO_into (hi : ¬ H.Committed i) {y : T} (h : (commitRO H i hro).Conf y i) :
    H.WRrun i y := by
  rcases (commitRO_conf hro hi).mp h with h | ⟨-, h⟩ | ⟨rfl, hne, -⟩
  · exact absurd h.committed.2 hi
  · exact h
  · exact absurd rfl hne

/-- **Run time vs commit time, E-single.** For a read-only transaction, E-single while running is
a G-single cycle whose anti-dependency leaves `Tᵢ` once it commits. -/
theorem commitRO_ESingle_iff (hi : ¬ H.Committed i) :
    H.ESingle i ↔ ∃ u, (commitRO H i hro).RW i u ∧ Star (commitRO H i hro).Dep u i := by
  constructor
  · rintro ⟨k, j, hk, hkj, hj⟩
    exact ⟨k, (commitRO_rw hro hi).mpr (Or.inr ⟨rfl, hk⟩),
      Star.tail (Star.mono (fun _ _ h => (commitRO_dep hro hi).mpr (Or.inl h)) hkj)
        ((commitRO_dep hro hi).mpr (Or.inr ⟨rfl, hj⟩))⟩
  · rintro ⟨u, hu, hui⟩
    have hk : H.RWrun i u := by
      rcases (commitRO_rw hro hi).mp hu with h | ⟨-, h⟩
      · exact absurd h.committed.1 hi
      · exact h
    -- along the path, nodes before `Tᵢ` are linked by dependencies of `H`
    have key : ∀ b, Star (commitRO H i hro).Dep u b →
        (b = i → ∃ j, Star H.Dep u j ∧ H.WRrun i j) ∧ (b ≠ i → Star H.Dep u b) := by
      intro b hub
      induction hub with
      | refl => exact ⟨fun h => absurd h hk.1, fun _ => Star.refl _⟩
      | @tail y z _ hyz ih =>
        have hy : y ≠ i := by rintro rfl; exact commitRO_no_dep_out hro hi hyz
        refine ⟨fun hz => ?_, fun hz => ?_⟩
        · subst hz; exact ⟨y, ih.2 hy, commitRO_into hro hi (Or.inl hyz)⟩
        · rcases (commitRO_dep hro hi).mp hyz with h | ⟨h, -⟩
          · exact Star.tail (ih.2 hy) h
          · exact absurd h hz
    obtain ⟨j, huj, hj⟩ := (key i hui).1 rfl
    exact ⟨u, j, hk, huj, hj⟩

/-- **Run time vs commit time, E2.** For a read-only transaction, E2 while running is a G2 cycle
whose anti-dependency leaves `Tᵢ` once it commits. -/
theorem commitRO_E2_iff (hi : ¬ H.Committed i) :
    H.E2 i ↔ ∃ u, (commitRO H i hro).RW i u ∧ Star (commitRO H i hro).Conf u i := by
  constructor
  · rintro ⟨k, j, hk, hkj, hj⟩
    exact ⟨k, (commitRO_rw hro hi).mpr (Or.inr ⟨rfl, hk⟩),
      Star.tail (Star.mono (fun _ _ h => (commitRO_conf hro hi).mpr (Or.inl h)) hkj)
        ((commitRO_conf hro hi).mpr (Or.inr (Or.inl ⟨rfl, hj⟩)))⟩
  · rintro ⟨u, hu, hui⟩
    have hk : H.RWrun i u := by
      rcases (commitRO_rw hro hi).mp hu with h | ⟨-, h⟩
      · exact absurd h.committed.1 hi
      · exact h
    -- the first time the path reaches `Tᵢ` closes a cycle of `H`'s edges
    have key : ∀ b, Star (commitRO H i hro).Conf u b →
        (∃ j, Star H.Conf u j ∧ H.WRrun i j) ∨ (b ≠ i ∧ Star H.Conf u b) := by
      intro b hub
      induction hub with
      | refl => exact Or.inr ⟨hk.1, Star.refl _⟩
      | @tail y z _ hyz ih =>
        rcases ih with ih | ⟨hy, huy⟩
        · exact Or.inl ih
        · by_cases hz : z = i
          · subst hz; exact Or.inl ⟨y, huy, commitRO_into hro hi hyz⟩
          · rcases (commitRO_conf hro hi).mp hyz with h | ⟨h, -⟩ | ⟨h, -⟩
            · exact Or.inr ⟨hz, Star.tail huy h⟩
            · exact absurd h hz
            · exact absurd h hy
    rcases key i hui with ⟨j, huj, hj⟩ | ⟨h, -⟩
    · exact ⟨u, j, hk, huj, hj⟩
    · exact absurd rfl h

/-- **Run time vs commit time, P1.** For a read-only transaction, P1 while running is G1a or G1b
committed by `Tᵢ`. -/
theorem commitRO_RunP1_iff (hi : ¬ H.Committed i) :
    H.RunP1 i ↔ ∃ x w k, H.rd i x w k ∧ w ≠ i ∧
      (¬ (commitRO H i hro).Committed w ∨ k ≠ (commitRO H i hro).final w x) := by
  constructor
  · rintro ⟨x, w, k, hrd, hwi, h⟩
    refine ⟨x, w, k, hrd, hwi, ?_⟩
    rcases h with h | h
    · exact Or.inl (fun hc => by
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hwi rfl
        · exact h hc)
    · exact Or.inr h
  · rintro ⟨x, w, k, hrd, hwi, h⟩
    refine ⟨x, w, k, hrd, hwi, ?_⟩
    rcases h with h | h
    · exact Or.inl (fun hc => h (List.mem_cons_of_mem _ hc))
    · exact Or.inr h

end CommitRO

/-! ## Examples -/

/-- **H_inconsview**: `T1` overwrites `x` and `y` and commits; the running `T2` then reads `x0`
and `y1`. -/
abbrev Hinconsview : History Nat Nat :=
  simple [0, 1] [(0, 0), (0, 1), (1, 0), (1, 1)] [(2, 0, 0), (2, 1, 1)] id
    (by intro a _ b _ h; exact h)

theorem Hinconsview_EPL2 : Hinconsview.EPL2 2 := by
  rintro ⟨x, w, k, hrd, -, h⟩
  obtain ⟨hr, hw, rfl⟩ := simple_rd.mp hrd
  simp at hr
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h with h | h
    · exact h (by decide)
    · exact h (simple_final_of_writes hw).symm
  · rcases h with h | h
    · exact h (by decide)
    · exact h (simple_final_of_writes hw).symm

theorem Hinconsview_ESingle : Hinconsview.ESingle 2 :=
  ⟨1, 1, ⟨by decide, 0, 0, by decide, by decide⟩, Star.refl _, ⟨by decide, 1, by decide⟩⟩

theorem Hinconsview_not_EPL2plus : ¬ Hinconsview.EPL2plus 2 := fun h => h.2 Hinconsview_ESingle

theorem Hinconsview_not_EPL3 : ¬ Hinconsview.EPL3 2 := by
  rintro ⟨-, h⟩
  obtain ⟨k, j, hk, hkj, hj⟩ := Hinconsview_ESingle
  exact h ⟨k, j, hk, Star.mono (fun _ _ h => Dep.conf h) hkj, hj⟩

/-- **H_antidepcycle** while `T1` runs: `T1` reads `x0`; `T2` writes `x2`, reads `y0` and
commits; `T1` writes `y1` (not yet committed). -/
abbrev Hantidepcycle : History Nat Nat :=
  simple [0, 2] [(0, 0), (0, 1), (2, 0), (1, 1)] [(1, 0, 0), (2, 1, 0)] id
    (by intro a _ b _ h; exact h)

/-- … and once `T1` commits. -/
abbrev HantidepcycleCommitted : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (0, 1), (2, 0), (1, 1)] [(1, 0, 0), (2, 1, 0)] id
    (by intro a _ b _ h; exact h)

/-- While running, `T1` satisfies EPL-3: the would-be cycle goes through `T1`'s own uncommitted
write of `y`, which execution-time levels ignore. -/
theorem Hantidepcycle_EPL3 : Hantidepcycle.EPL3 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, w, k, hrd, -, h⟩
    obtain ⟨hr, hw, rfl⟩ := simple_rd.mp hrd
    simp at hr
    obtain ⟨rfl, rfl⟩ := hr
    rcases h with h | h
    · exact h (by decide)
    · exact h (simple_final_of_writes hw).symm
  · rintro ⟨k, j, ⟨-, x, w, -, hn⟩, hkj, ⟨-, x', hj⟩⟩
    -- `T1` read only from `T0`; the transaction after the version it read comes later; and
    -- every edge of `H` goes forward
    have hj0 : j = 0 := by
      obtain ⟨-, -, hr⟩ := simple_readsInst.mp hj
      simp at hr; omega
    subst hj0
    have hk : 0 < k := by
      have := (simple_vo.mp hn.1).2.2
      simp at this; omega
    have hconf : ∀ a ∈ [0, 2], ∀ b ∈ [0, 2], Hantidepcycle.Conf a b → a < b := by decide
    have := TG.star_le_of_rank id
      (fun a b h => hconf a h.committed.1 b h.committed.2 h) hkj
    simp at this
    omega

/-- Once committed, the same history is not PL-3: `T1 →rw T2 →rw T1`. -/
theorem HantidepcycleCommitted_not_PL3 : ¬ HantidepcycleCommitted.PL3 := by
  rintro ⟨-, h⟩
  exact h ⟨1, 2, by decide, Star.single (Or.inr (by decide))⟩

end History

end Adya
