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

end

end History

end Adya
