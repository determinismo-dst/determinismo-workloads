import Adya.Phenomena

/-!
# Building concrete histories

A small constructor for the example histories (the thesis's H_readskew, H_lostupdate,
H_wskew, …) and for the counterexamples. Transactions and objects are natural numbers; each
transaction writes each object at most once (so every version is final and G1b cannot occur);
a transaction is committed when it is listed in `txns`; and the version order of every object
follows a single `rank` on transactions.

`simple txns writes reads rank _`:
* `writes` lists pairs `(t, x)`: `t` wrote `x`;
* `reads` lists triples `(r, x, w)`: `r` read the version of `x` written by `w`;
* `rank` orders versions: `x_a ≪ x_b` iff both are installed and `rank a < rank b`.
-/

open Relation

namespace Adya

namespace History

/-- A history where each transaction writes each object at most once. -/
def simple (txns : List Nat) (writes : List (Nat × Nat)) (reads : List (Nat × Nat × Nat))
    (rank : Nat → Nat) (hrank : ∀ a ∈ txns, ∀ b ∈ txns, rank a = rank b → a = b) :
    History Nat Nat where
  txns := txns
  nw t x := if (t, x) ∈ writes then 1 else 0
  rd t x w k := (t, x, w) ∈ reads ∧ (w, x) ∈ writes ∧ k = 0
  pos _ t := rank t
  rd_valid := by
    intro t x w k ⟨_, hw, hk⟩
    simp [hw, hk]
  pos_inj := by
    intro x a b ha _ hb _ h
    exact hrank a ha b hb h

section

variable {txns : List Nat} {writes : List (Nat × Nat)} {reads : List (Nat × Nat × Nat)}
  {rank : Nat → Nat} {hrank : ∀ a ∈ txns, ∀ b ∈ txns, rank a = rank b → a = b}

@[simp] theorem simple_committed {t : Nat} :
    (simple txns writes reads rank hrank).Committed t ↔ t ∈ txns := Iff.rfl

@[simp] theorem simple_installs {t x : Nat} :
    (simple txns writes reads rank hrank).Installs t x ↔ t ∈ txns ∧ (t, x) ∈ writes := by
  simp only [Installs, Committed, simple]
  constructor
  · rintro ⟨h, hw⟩
    refine ⟨h, ?_⟩
    by_cases hn : (t, x) ∈ writes
    · exact hn
    · simp [hn] at hw
  · rintro ⟨h, hw⟩
    exact ⟨h, by simp [hw]⟩

@[simp] theorem simple_rd {t x w k : Nat} :
    (simple txns writes reads rank hrank).rd t x w k ↔ (t, x, w) ∈ reads ∧ (w, x) ∈ writes ∧ k = 0 :=
  Iff.rfl

@[simp] theorem simple_pos {x t : Nat} : (simple txns writes reads rank hrank).pos x t = rank t := rfl

theorem simple_final_of_writes {t x : Nat} (h : (t, x) ∈ writes) :
    (simple txns writes reads rank hrank).final t x = 0 := by
  simp [final, simple, h]

theorem simple_readsInst {r x w : Nat} :
    (simple txns writes reads rank hrank).ReadsInst r x w ↔
      w ∈ txns ∧ (w, x) ∈ writes ∧ (r, x, w) ∈ reads := by
  simp only [ReadsInst, simple_installs, simple_rd]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, -, -⟩; exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, h₂⟩, h₃, h₂, simple_final_of_writes (txns := txns) (reads := reads) (hrank := hrank) h₂⟩

theorem simple_vo {x a b : Nat} :
    (simple txns writes reads rank hrank).VO x a b ↔
      (a ∈ txns ∧ (a, x) ∈ writes) ∧ (b ∈ txns ∧ (b, x) ∈ writes) ∧ rank a < rank b := by
  simp [VO]

/-- No G1b: every version is final. -/
theorem simple_noG1b : ¬ (simple txns writes reads rank hrank).G1b := by
  rintro ⟨r, x, w, k, -, -, ⟨-, hw, rfl⟩, hk⟩
  exact hk (simple_final_of_writes hw).symm

/-- No G1a when every read by a committed transaction is of a committed one. -/
theorem simple_noG1a (h : ∀ e ∈ reads, e.1 ∈ txns → e.2.2 ∈ txns) :
    ¬ (simple txns writes reads rank hrank).G1a := by
  rintro ⟨r, x, w, k, hr, ⟨hrd, -, -⟩, hw⟩
  exact hw (h (r, x, w) hrd hr)

/-- When every committed read is of a committed version whose writer has a smaller rank,
dependencies increase the rank. -/
theorem simple_dep_rank (h : ∀ e ∈ reads, e.1 ∈ txns → e.2.2 ∈ txns ∧ rank e.2.2 < rank e.1)
    {a b : Nat} (hab : (simple txns writes reads rank hrank).Dep a b) : rank a < rank b := by
  rcases hab with ⟨-, x, hn⟩ | ⟨-, hb, x, hri⟩
  · exact (simple_vo.mp hn.1).2.2
  · obtain ⟨-, -, hrd⟩ := simple_readsInst.mp hri
    exact (h (b, x, a) hrd hb).2

/-- Such histories satisfy PL-2. -/
theorem simple_PL2 (h : ∀ e ∈ reads, e.1 ∈ txns → e.2.2 ∈ txns ∧ rank e.2.2 < rank e.1) :
    (simple txns writes reads rank hrank).PL2 := by
  rintro (h1a | h1b | ⟨a, ha⟩)
  · exact simple_noG1a (fun e he hr => (h e he hr).1) h1a
  · exact simple_noG1b h1b
  · exact Nat.lt_irrefl _ (TG.irrefl_of_rank rank (fun _ _ h' => simple_dep_rank h h') ha)

/-- Without reads there are no anti-dependencies. -/
theorem simple_noRW_of_nil {a b : Nat} : ¬ (simple txns writes [] rank hrank).RW a b := by
  rintro ⟨-, -, x, w, hri, -⟩
  simp [simple_readsInst] at hri

/-- `x_b` is the version right after `x_a` when no installed version's rank lies strictly
between theirs. -/
theorem simple_next {x a b : Nat} (ha : a ∈ txns ∧ (a, x) ∈ writes)
    (hb : b ∈ txns ∧ (b, x) ∈ writes) (hlt : rank a < rank b)
    (hgap : ∀ c, c ∈ txns → (c, x) ∈ writes → ¬ (rank a < rank c ∧ rank c < rank b)) :
    (simple txns writes reads rank hrank).Next x a b :=
  ⟨simple_vo.mpr ⟨ha, hb, hlt⟩, fun c hc => hgap c (simple_installs.mp hc).1 (simple_installs.mp hc).2⟩

/-! ## Deciding edges of small histories

For `simple` histories every edge relation is equivalent to a check over the finite lists, so
`decide` can settle questions about a concrete history. -/

/-- `x_b` is right after `x_a`, as a check over the lists. -/
def nextB (txns : List Nat) (writes : List (Nat × Nat)) (rank : Nat → Nat) (x a b : Nat) : Prop :=
  a ∈ txns ∧ (a, x) ∈ writes ∧ b ∈ txns ∧ (b, x) ∈ writes ∧ rank a < rank b ∧
    ∀ c ∈ txns, (c, x) ∈ writes → ¬ (rank a < rank c ∧ rank c < rank b)

instance (txns : List Nat) (writes : List (Nat × Nat)) (rank : Nat → Nat) (x a b : Nat) :
    Decidable (nextB txns writes rank x a b) := by
  unfold nextB; infer_instance

theorem simple_next_iff {x a b : Nat} :
    (simple txns writes reads rank hrank).Next x a b ↔ nextB txns writes rank x a b := by
  simp only [Next, simple_vo, simple_installs, simple_pos, nextB]
  constructor
  · rintro ⟨⟨⟨ha, haw⟩, ⟨hb, hbw⟩, hlt⟩, hgap⟩
    exact ⟨ha, haw, hb, hbw, hlt, fun c hc hcw => hgap c ⟨hc, hcw⟩⟩
  · rintro ⟨ha, haw, hb, hbw, hlt, hgap⟩
    exact ⟨⟨⟨ha, haw⟩, ⟨hb, hbw⟩, hlt⟩, fun c ⟨hc, hcw⟩ => hgap c hc hcw⟩

theorem simple_ww_iff {a b : Nat} :
    (simple txns writes reads rank hrank).WW a b ↔
      a ≠ b ∧ ∃ e ∈ writes, e.1 = a ∧ nextB txns writes rank e.2 a b := by
  simp only [WW, simple_next_iff]
  constructor
  · rintro ⟨hne, x, hn⟩
    exact ⟨hne, (a, x), hn.2.1, rfl, hn⟩
  · rintro ⟨hne, e, -, -, hn⟩
    exact ⟨hne, e.2, hn⟩

theorem simple_wr_iff {a b : Nat} :
    (simple txns writes reads rank hrank).WR a b ↔
      a ≠ b ∧ b ∈ txns ∧ ∃ e ∈ reads, e.1 = b ∧ e.2.2 = a ∧ a ∈ txns ∧ (a, e.2.1) ∈ writes := by
  simp only [WR, simple_committed, simple_readsInst]
  constructor
  · rintro ⟨hne, hb, x, ha, haw, hr⟩
    exact ⟨hne, hb, (b, x, a), hr, rfl, rfl, ha, haw⟩
  · rintro ⟨hne, hb, ⟨r, x, w⟩, hr, rfl, rfl, ha, haw⟩
    exact ⟨hne, hb, x, ha, haw, hr⟩

theorem simple_rw_iff {a b : Nat} :
    (simple txns writes reads rank hrank).RW a b ↔
      a ≠ b ∧ a ∈ txns ∧ ∃ e ∈ reads, e.1 = a ∧ e.2.2 ∈ txns ∧ (e.2.2, e.2.1) ∈ writes ∧
        nextB txns writes rank e.2.1 e.2.2 b := by
  simp only [RW, simple_committed, simple_readsInst, simple_next_iff]
  constructor
  · rintro ⟨hne, ha, x, w, ⟨hw, hww, hr⟩, hn⟩
    exact ⟨hne, ha, (a, x, w), hr, rfl, hw, hww, hn⟩
  · rintro ⟨hne, ha, ⟨r, x, w⟩, hr, rfl, hw, hww, hn⟩
    exact ⟨hne, ha, x, w, ⟨hw, hww, hr⟩, hn⟩

instance instDecNext (x a b : Nat) : Decidable ((simple txns writes reads rank hrank).Next x a b) :=
  decidable_of_iff _ simple_next_iff.symm

instance instDecReadsInst (r x w : Nat) :
    Decidable ((simple txns writes reads rank hrank).ReadsInst r x w) :=
  decidable_of_iff _ simple_readsInst.symm

theorem simple_nw_pos {t x : Nat} :
    0 < (simple txns writes reads rank hrank).nw t x ↔ (t, x) ∈ writes := by
  by_cases h : (t, x) ∈ writes <;> simp [simple, h]

instance instDecWW (a b : Nat) : Decidable ((simple txns writes reads rank hrank).WW a b) :=
  decidable_of_iff _ simple_ww_iff.symm

instance instDecWR (a b : Nat) : Decidable ((simple txns writes reads rank hrank).WR a b) :=
  decidable_of_iff _ simple_wr_iff.symm

instance instDecRW (a b : Nat) : Decidable ((simple txns writes reads rank hrank).RW a b) :=
  decidable_of_iff _ simple_rw_iff.symm

instance instDecDep (a b : Nat) : Decidable ((simple txns writes reads rank hrank).Dep a b) := by
  unfold Dep; infer_instance

instance instDecConf (a b : Nat) : Decidable ((simple txns writes reads rank hrank).Conf a b) := by
  unfold Conf; infer_instance

end

/-- A relation whose edges stay inside a list and increase a rank (checked on the list's
members) has no cycle. With the instances above this makes acyclicity a matter of `decide`. -/
theorem no_cycle_of_rank {R : Nat → Nat → Prop} {l : List Nat} (f : Nat → Nat)
    (hin : ∀ a b, R a b → a ∈ l ∧ b ∈ l)
    (hf : ∀ a ∈ l, ∀ b ∈ l, R a b → f a < f b) {a b : Nat} (h : TransGen R a b) : f a < f b :=
  TG.irrefl_of_rank f (fun x y h => hf x (hin x y h).1 y (hin x y h).2 h) h

end History

end Adya
