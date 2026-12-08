import Adya.Phenomena
import Adya.Build

/-!
# Snapshot Isolation, PL-SI and Theorem 2 (Section 4.3)

Snapshot Isolation (Berenson et al.) is defined operationally: a transaction reads from a
snapshot of the committed data as of its start, and commits only if no concurrent transaction
that already committed wrote an object it writes ("first committer wins"). The thesis makes
this precise relative to a **time-precedes order** chosen by the scheduler:

* **Definition 15.** `≺t` is a partial order on the start points `sᵢ` and commit points `cᵢ`
  with `sᵢ ≺t cᵢ`, and for any two different transactions either `cᵢ ≺t sⱼ` or `sⱼ ≺t cᵢ`.
* **Definition 17 (Snapshot Read).** If `Tᵢ` reads `xⱼ`, then `cⱼ ≺t sᵢ`, and every other
  committed write `x_k` of `x` either commits after `sᵢ`, or before it with `x_k ≪ xⱼ`.
* **Definition 18 (Snapshot Write).** Two transactions that both write `x` are not concurrent:
  `cᵢ ≺t sⱼ` or `cⱼ ≺t sᵢ`.
* **Definitions 19–20.** `Tⱼ` *start-depends* on `Tᵢ` when `cᵢ ≺t sⱼ`; the start-ordered
  serialization graph SSG(H) is the DSG plus these start-dependency edges.
* **G-SIa (interference):** a read- or write-dependency `Tᵢ → Tⱼ` without a start-dependency
  `Tᵢ → Tⱼ`. **G-SIb (missed effects):** a cycle in SSG(H) with exactly one anti-dependency
  edge. **PL-SI** proscribes G1, G-SIa and G-SIb. **PL-FCV** (forward consistent view)
  proscribes only G1 and G-SIb.
* **Theorem 2.** A committed history executes under Snapshot Isolation iff it disallows G1
  and G-SI.

## What the formalization finds

**Theorem 2 is false as stated** (`theorem2_counterexample`). The thesis lets the version order
differ from the commit order (Section 3.1, and Section 4.3 never ties them together), and
Definitions 17–18 constrain the version order only through reads. Two non-concurrent blind
writers `T1` (committing first) and `T2` (starting after `T1` committed) whose versions are
ordered `x2 ≪ x1` (after the initial `x0`) satisfy Snapshot Read and Snapshot Write, but the
write-dependency `T2 →ww T1` has no start-dependency: G-SIa. The proof's step "then `Tᵢ` and `Tⱼ` are
concurrent" (Part A, G-SIa case) and its Fact 1 for write-dependencies assume the version
order follows the commit order.

Adding exactly that assumption repairs the theorem, in both directions (`PLSI_iff`):

  PL-SI  ⇔  Snapshot Read ∧ Snapshot Write ∧ (`xᵢ ≪ xⱼ` ⇒ `cᵢ ≺t cⱼ`).

Part B of the thesis's proof (PL-SI ⇒ SI) is correct, and PL-SI in fact also forces the version
order to follow commits. In the case "Tᵢ misses an update by Tₖ with cₖ ≺t sᵢ", the thesis's
cycle is a G-SIb cycle unless the overwriter of the version read is `Tᵢ` itself; that sub-case
is closed by the time order instead (see `SI_of_PLSI`).

Also proved: PL-SI ⇒ PL-FCV ⇒ PL-2+ (`PLSI.PLFCV`, `PLFCV.PL2plus`), and G-SIb agrees with its
cycle formulation on the SSG (`GSIb_iff_GSIbCycle`).
-/

open Relation

namespace Adya

namespace History

variable {T O : Type}

/-- Start and commit points of transactions. -/
inductive Ev (T : Type)
  | s (t : T)
  | c (t : T)

/-- **Definition 15**: a time-precedes order for the committed transactions of `H`. -/
structure TimeOrder (H : History T O) where
  lt : Ev T → Ev T → Prop
  irrefl : ∀ e, ¬ lt e e
  trans : ∀ e₁ e₂ e₃, lt e₁ e₂ → lt e₂ e₃ → lt e₁ e₃
  start_commit : ∀ t, H.Committed t → lt (.s t) (.c t)
  cs : ∀ i j, H.Committed i → H.Committed j → i ≠ j → lt (.c i) (.s j) ∨ lt (.s j) (.c i)

variable (H : History T O) (τ : TimeOrder H)

/-- **Definition 17 (Snapshot Read)**, for reads of other transactions' data. Reading a
committed transaction's data means reading its installed version (the snapshot holds only
committed state). -/
def SnapshotRead : Prop :=
  ∀ i x j k, H.Committed i → H.rd i x j k → j ≠ i →
    H.Committed j ∧ k = H.final j x ∧ τ.lt (.c j) (.s i) ∧
      ∀ m, H.Installs m x → m ≠ j → τ.lt (.s i) (.c m) ∨ (τ.lt (.c m) (.s i) ∧ H.VO x m j)

/-- **Definition 18 (Snapshot Write)**: two writers of the same object are not concurrent. -/
def SnapshotWrite : Prop :=
  ∀ i j x, H.Installs i x → H.Installs j x → i ≠ j → τ.lt (.c i) (.s j) ∨ τ.lt (.c j) (.s i)

/-- **Snapshot Isolation** (Definition 14, made precise by Definitions 17 and 18). -/
def SI : Prop := H.SnapshotRead τ ∧ H.SnapshotWrite τ

/-- The assumption Theorem 2 needs: versions are ordered as their writers commit. -/
def VOFollowsCommits : Prop := ∀ x i j, H.VO x i j → τ.lt (.c i) (.c j)

/-- **Definition 19**: `j` start-depends on `i`, `cᵢ ≺t sⱼ`. Edge `i →s j`. -/
def SD (i j : T) : Prop := i ≠ j ∧ H.Committed i ∧ H.Committed j ∧ τ.lt (.c i) (.s j)

/-- **Definition 20**: the start-ordered serialization graph, as a labelled graph. -/
def ssg : Lbl → T → T → Prop
  | .ww => H.WW
  | .wr => H.WR
  | .rw => H.RW
  | .sd => H.SD τ

/-- **G-SIa, interference.** -/
def GSIa : Prop := ∃ i j, (H.WR i j ∨ H.WW i j) ∧ ¬ H.SD τ i j

/-- **G-SIb, missed effects**: an `rw` edge `i → j` and a path of dependency and
start-dependency edges from `j` back to `i`. -/
def GSIb : Prop := ∃ i j, H.RW i j ∧ Star (fun a b => H.Dep a b ∨ H.SD τ a b) j i

/-- G-SIb as in the thesis: a cycle in SSG(H) with exactly one anti-dependency edge. -/
def GSIbCycle : Prop := ∃ a ls, Walk (H.ssg τ) a a ls ∧ ls.count Lbl.rw = 1

/-- **G-SI** is G-SIa or G-SIb. -/
def GSI : Prop := H.GSIa τ ∨ H.GSIb τ

/-- **PL-SI** proscribes G1 and G-SI. -/
def PLSI : Prop := ¬ H.G1 ∧ ¬ H.GSI τ

/-- **PL-FCV** (forward consistent view) proscribes G1 and G-SIb. -/
def PLFCV : Prop := ¬ H.G1 ∧ ¬ H.GSIb τ

variable {H τ}

theorem GSIb_iff_GSIbCycle : H.GSIb τ ↔ H.GSIbCycle τ := by
  have hrel : ∀ a b, edgeWith (H.ssg τ) (· ≠ Lbl.rw) a b ↔ (H.Dep a b ∨ H.SD τ a b) := by
    intro a b
    constructor
    · rintro ⟨l, hl, h⟩
      cases l with
      | ww => exact Or.inl (Or.inl h)
      | wr => exact Or.inl (Or.inr h)
      | rw => exact absurd rfl hl
      | sd => exact Or.inr h
    · rintro ((h | h) | h)
      · exact ⟨.ww, by decide, h⟩
      · exact ⟨.wr, by decide, h⟩
      · exact ⟨.sd, by decide, h⟩
  rw [GSIbCycle, cycle_count_one_iff]
  constructor
  · rintro ⟨a, b, h, hs⟩
    exact ⟨a, b, h, Star.mono (fun _ _ h => (hrel _ _).mpr h) hs⟩
  · rintro ⟨a, b, h, hs⟩
    exact ⟨a, b, h, Star.mono (fun _ _ h => (hrel _ _).mp h) hs⟩

/-! ## The hierarchy around PL-SI -/

theorem PLSI.PLFCV (h : H.PLSI τ) : H.PLFCV τ := ⟨h.1, fun h' => h.2 (Or.inr h')⟩

theorem GSingle.GSIb (h : H.GSingle) : H.GSIb τ := by
  obtain ⟨a, b, hab, hba⟩ := h
  exact ⟨a, b, hab, Star.mono (fun _ _ h => Or.inl h) hba⟩

theorem PLFCV.PL2plus (h : H.PLFCV τ) : H.PL2plus := ⟨h.1, fun h' => h.2 (GSingle.GSIb h')⟩

theorem PLSI.PL2plus (h : H.PLSI τ) : H.PL2plus := PLFCV.PL2plus (PLSI.PLFCV h)

/-! ## Time arguments -/

theorem TimeOrder.cc_of_cs {a b : T} (hb : H.Committed b) (h : τ.lt (.c a) (.s b)) :
    τ.lt (.c a) (.c b) := τ.trans _ _ _ h (τ.start_commit b hb)

/-- Along a path of edges each of which goes from a commit point to a later start point, the
first commit precedes the last start. -/
theorem TimeOrder.path_cs {E : T → T → Prop} (hE : ∀ a b, E a b → τ.lt (.c a) (.s b))
    (hc : ∀ a b, E a b → H.Committed a) {a b : T} (h : TransGen E a b) :
    τ.lt (.c a) (.s b) := by
  induction h with
  | single h => exact hE _ _ h
  | @tail y b' _ hyb ih =>
    exact τ.trans _ _ _ (τ.trans _ _ _ ih (τ.start_commit y (hc _ _ hyb))) (hE _ _ hyb)

/-! ## Theorem 2, Part A: SI (with versions in commit order) gives PL-SI -/

/-- Fact 1 of the proof: a dependency edge goes from a commit to a later start. -/
theorem SI.dep_cs (hsi : H.SI τ) (hvo : H.VOFollowsCommits τ) {a b : T} (h : H.Dep a b) :
    τ.lt (.c a) (.s b) := by
  rcases h with ⟨hne, x, hn⟩ | ⟨hne, hb, x, hw, hr⟩
  · rcases hsi.2 a b x hn.1.1 hn.1.2.1 hne with h | h
    · exact h
    · -- `c_b ≺ s_a ≺ c_a`, against `c_a ≺ c_b`
      exact absurd (τ.trans _ _ _ (hvo x a b hn.1)
        (τ.trans _ _ _ h (τ.start_commit a hn.1.1.1))) (τ.irrefl _)
  · exact (hsi.1 b x a _ hb hr hne).2.2.1

/-- Fact 2 of the proof: an anti-dependency edge goes from a start to a later commit. -/
theorem SI.rw_sc (hsi : H.SI τ) (hvo : H.VOFollowsCommits τ) {a b : T} (h : H.RW a b) :
    τ.lt (.s a) (.c b) := by
  obtain ⟨hne, ha, x, w, ⟨hw, hr⟩, hn⟩ := h
  by_cases hwa : w = a
  · subst hwa
    exact τ.trans _ _ _ (τ.start_commit w ha) (hvo x w b hn.1)
  · obtain ⟨-, -, -, hlatest⟩ := hsi.1 a x w _ ha hr hwa
    rcases hlatest b hn.1.2.1 (Ne.symm hn.ne) with h | ⟨-, h⟩
    · exact h
    · exact (VO.asymm h hn.1).elim

/-- **Theorem 2, Part A** (corrected): SI with the version order following commits gives PL-SI. -/
theorem PLSI_of_SI (hsi : H.SI τ) (hvo : H.VOFollowsCommits τ) : H.PLSI τ := by
  have hdep := fun {a b : T} (h : H.Dep a b) => SI.dep_cs hsi hvo h
  have hpath : ∀ {a b : T}, TransGen (fun a b => H.Dep a b ∨ H.SD τ a b) a b →
      τ.lt (.c a) (.s b) := by
    intro a b h
    refine TimeOrder.path_cs (fun a b h => ?_) (fun a b h => ?_) h
    · rcases h with h | h
      · exact hdep h
      · exact h.2.2.2
    · rcases h with h | h
      · exact h.committed.1
      · exact h.2.1
  refine ⟨?_, ?_⟩
  · rintro (⟨r, x, w, k, hr, hrd, hw⟩ | ⟨r, x, w, k, hr, hne, hrd, hk⟩ | ⟨a, ha⟩)
    · by_cases hwr : w = r
      · subst hwr; exact hw hr
      · exact hw (hsi.1 r x w k hr hrd hwr).1
    · exact hk (hsi.1 r x w k hr hrd (Ne.symm hne)).2.1
    · obtain ⟨_, -, hlast⟩ := TG.cases_tail ha
      have hac : H.Committed a := (Dep.committed hlast).2
      have := hpath (TG.mono (fun _ _ h => Or.inl h) ha)
      exact τ.irrefl _ (τ.trans _ _ _ this (τ.start_commit a hac))
  · rintro (⟨i, j, hij, hsd⟩ | ⟨i, j, hij, hji⟩)
    · have hd : H.Dep i j := by
        rcases hij with h | h
        · exact WR.dep h
        · exact WW.dep h
      exact hsd ⟨hd.ne, hd.committed.1, hd.committed.2, hdep hd⟩
    · rcases Star.cases_head hji with rfl | ⟨c, hjc, hci⟩
      · exact hij.ne rfl
      · have h₁ := hpath (TG.of_head_star hjc hci)
        exact τ.irrefl _ (τ.trans _ _ _ (SI.rw_sc hsi hvo hij) h₁)

/-! ## Theorem 2, Part B: PL-SI gives SI, and versions in commit order -/

/-- **Theorem 2, Part B.** PL-SI gives Snapshot Isolation, and also forces the version order
to follow the commit order. -/
theorem SI_of_PLSI (h : H.PLSI τ) : H.SI τ ∧ H.VOFollowsCommits τ := by
  obtain ⟨hG1, hGSI⟩ := h
  have hG1a : ¬ H.G1a := fun h => hG1 (Or.inl h)
  have hG1b : ¬ H.G1b := fun h => hG1 (Or.inr (Or.inl h))
  have hA : ¬ H.GSIa τ := fun h => hGSI (Or.inl h)
  have hB : ¬ H.GSIb τ := fun h => hGSI (Or.inr h)
  -- every dependency edge carries a start-dependency
  have hsd : ∀ {a b : T}, H.Dep a b → H.SD τ a b := by
    intro a b hd
    refine Classical.byContradiction fun hn => hA ⟨a, b, ?_, hn⟩
    rcases hd with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hww : ∀ {a b : T}, TransGen H.WW a b → τ.lt (.c a) (.s b) := fun h =>
    TimeOrder.path_cs (fun _ _ h => (hsd (WW.dep h)).2.2.2) (fun _ _ h => h.committed.1) h
  have hvo : H.VOFollowsCommits τ := fun x i j h =>
    TimeOrder.cc_of_cs h.2.1.1 (hww (VO.ww_chain h))
  refine ⟨⟨?_, ?_⟩, hvo⟩
  · -- Snapshot Read
    intro i x j k hi hrd hji
    have hjc : H.Committed j := Classical.byContradiction fun hc => hG1a ⟨i, x, j, k, hi, hrd, hc⟩
    have hk : k = H.final j x :=
      Classical.byContradiction fun hk => hG1b ⟨i, x, j, k, hi, Ne.symm hji, hrd, hk⟩
    have hinst : H.Installs j x := ⟨hjc, H.rd_writes hrd⟩
    have hreads : H.ReadsInst i x j := ⟨hinst, hk ▸ hrd⟩
    have hwr : H.WR j i := ⟨hji, hi, x, hreads⟩
    refine ⟨hjc, hk, (hsd (WR.dep hwr)).2.2.2, ?_⟩
    intro m hm hmj
    by_cases hmi : m = i
    · subst hmi; exact Or.inl (τ.start_commit m hi)
    · rcases τ.cs m i hm.1 hi hmi with hlt | hlt
      · refine Or.inr ⟨hlt, ?_⟩
        rcases VO.total hm hinst hmj with h | h
        · exact h
        · -- `x_j ≪ x_m` though `m` committed before `i` started: the version after `x_j` …
          exfalso
          obtain ⟨n, hn, hnm⟩ := VO.exists_next h
          have hnm' : Star H.WW n m := by
            rcases hnm with rfl | h'
            · exact Star.refl _
            · exact TG.toStar (VO.ww_chain h')
          by_cases hni : n = i
          · -- … is `i`'s own: then `c_i ≺ c_m ≺ s_i ≺ c_i`
            subst hni
            have hnm'' : TransGen H.WW n m := by
              rcases Star.cases_head hnm' with heq | ⟨d, hd, hdm⟩
              · exact absurd heq.symm hmi
              · exact TG.of_head_star hd hdm
            exact τ.irrefl _ (τ.trans _ _ _ (TimeOrder.cc_of_cs hm.1 (hww hnm''))
              (τ.trans _ _ _ hlt (τ.start_commit n hi)))
          · -- … is another transaction's: `i →rw n →ww* m →s i` is a G-SIb cycle
            refine hB ⟨i, n, ⟨Ne.symm hni, hi, x, j, hreads, hn⟩, ?_⟩
            exact Star.tail (Star.mono (fun _ _ h => Or.inl (WW.dep h)) hnm')
              (Or.inr ⟨hmi, hm.1, hi, hlt⟩)
      · exact Or.inl hlt
  · -- Snapshot Write
    intro i j x hi hj hne
    rcases VO.total hi hj hne with h | h
    · exact Or.inl (hww (VO.ww_chain h))
    · exact Or.inr (hww (VO.ww_chain h))

/-- **Theorem 2, corrected**: PL-SI is Snapshot Isolation with the version order following
the commit order. -/
theorem PLSI_iff : H.PLSI τ ↔ H.SI τ ∧ H.VOFollowsCommits τ :=
  ⟨SI_of_PLSI, fun ⟨h₁, h₂⟩ => PLSI_of_SI h₁ h₂⟩

/-! ## Time orders from numbers -/

/-- A time-precedes order given by numeric start and commit times. -/
def TimeOrder.ofTimes (H : History T O) (st ct : T → Nat)
    (hsc : ∀ t, H.Committed t → st t < ct t)
    (hne : ∀ i j, H.Committed i → H.Committed j → i ≠ j → ct i ≠ st j) : TimeOrder H where
  lt e e' :=
    (match e with | .s t => st t | .c t => ct t) < (match e' with | .s t => st t | .c t => ct t)
  irrefl _ := Nat.lt_irrefl _
  trans _ _ _ h₁ h₂ := Nat.lt_trans h₁ h₂
  start_commit t ht := hsc t ht
  cs i j hi hj hij := by
    have := hne i j hi hj hij
    show ct i < st j ∨ st j < ct i
    omega

/-! ## The counterexample to Theorem 2 as stated

One object `x = 0`. `T0`, the initial transaction, writes `x0` during `[0, 1]`; `T1` runs during
`[2, 3]` and `T2` during `[4, 5]`, both blindly writing `x`. The version order is
`x0 ≪ x2 ≪ x1`: the initial version first, as the thesis requires, then against the commit
order. -/

/-- The history of the counterexample: version order reversed with respect to commits. -/
abbrev HSI : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (1, 0), (2, 0)] [] (fun t => match t with | 0 => 0 | 1 => 2 | _ => 1)
    (by decide)

/-- `Tt` runs during `[2t, 2t + 1]`. -/
def τSI : TimeOrder HSI :=
  TimeOrder.ofTimes HSI (fun t => 2 * t) (fun t => 2 * t + 1)
    (fun _ _ => by omega) (fun _ _ _ _ _ => by omega)

theorem HSI_SI : HSI.SI τSI := by
  refine ⟨?_, ?_⟩
  · rintro i x j k - ⟨h, -, -⟩ -
    simp at h
  · intro i j x hi hj hne
    show 2 * i + 1 < 2 * j ∨ 2 * j + 1 < 2 * i
    omega

theorem HSI_not_PLSI : ¬ HSI.PLSI τSI := by
  rintro ⟨-, h⟩
  apply h
  -- `T2 →ww T1` (`x2` is followed by `x1`), but `T2` commits after `T1` starts
  refine Or.inl ⟨2, 1, Or.inr ⟨by decide, 0, ?_⟩, ?_⟩
  · refine simple_next ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) ?_
    intro c hc _ h
    simp at hc
    rcases hc with rfl | rfl | rfl <;> simp at h
  · rintro ⟨-, -, -, h⟩
    change 2 * 2 + 1 < 2 * 1 at h
    omega

/-- **Theorem 2 fails as stated**: a history that satisfies Snapshot Read and Snapshot Write
(Definitions 17 and 18) but not PL-SI. -/
theorem theorem2_counterexample : ∃ (H : History Nat Nat) (τ : TimeOrder H), H.SI τ ∧ ¬ H.PLSI τ :=
  ⟨HSI, τSI, HSI_SI, HSI_not_PLSI⟩

end History

end Adya
