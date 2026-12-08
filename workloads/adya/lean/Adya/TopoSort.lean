import Adya.Relation

/-!
# Topological sorting of a finite acyclic relation

The one piece of order theory the thesis takes for granted (Section 3.4 cites [BHG87] for it):
a relation without cycles on a finite set of nodes can be laid out in a line so that every
edge points forward. Here "laid out in a line" is a rank function `f : α → Nat`, injective on
the nodes, with `f a < f b` for every edge `a → b`.

It is used twice: to build the serial order of a PL-3 history (`Serializability.lean`) and to
build the start and commit times of a history that satisfies Cerone and Gotsman's condition
(`CeroneGotsman.lean`).

The proof is the usual one: pick a node with no incoming edge, give it rank 0, and rank the rest
recursively. A node with no incoming edge exists because, starting from any node, walking
backwards cannot go on for ever without repeating a node; the proof below finds one by
recursion on the set of a node's strict predecessors.
-/

open Relation

namespace Adya

/-- In a finite set `l` closed under nothing in particular, an acyclic relation has a minimal
element among the members of `l`: one with no incoming edge from `l`. -/
theorem exists_minimal {α : Type _} (R : α → α → Prop) (hac : ∀ a, ¬ TransGen R a a) :
    ∀ (l : List α) (x : α), x ∈ l → ∃ m ∈ l, ∀ z ∈ l, ¬ R z m := by
  classical
  suffices key : ∀ n (l : List α), l.length = n → ∀ x, x ∈ l → ∃ m ∈ l, ∀ z ∈ l, ¬ R z m from
    fun l x hx => key _ l rfl x hx
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro l hl x hx
    -- the strict predecessors of `x` inside `l`
    let S := l.filter (fun y => decide (TransGen R y x))
    by_cases hS : ∃ y, y ∈ S
    · obtain ⟨y, hy⟩ := hS
      have hlt : S.length < n := by
        rw [← hl]
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨x, hx, by simpa using hac x⟩
      obtain ⟨m, hmS, hmin⟩ := ih S.length hlt S rfl y hy
      have hm : m ∈ l ∧ TransGen R m x := by simpa [S] using hmS
      refine ⟨m, hm.1, fun z hz hzm => ?_⟩
      exact hmin z (by simpa [S, hz] using TransGen.trans (.single hzm) hm.2) hzm
    · refine ⟨x, hx, fun z hz hzx => hS ⟨z, ?_⟩⟩
      simpa [S, hz] using (TransGen.single hzx : TransGen R z x)

/-- **Topological sort.** An acyclic relation whose edges stay inside a finite set `l` has a
rank function that is injective on `l` and increases along every edge. -/
theorem exists_rank {α : Type _} :
    ∀ (R : α → α → Prop), (∀ a, ¬ TransGen R a a) → ∀ (l : List α), (∀ a b, R a b → a ∈ l ∧ b ∈ l) →
      ∃ f : α → Nat, (∀ a b, R a b → f a < f b) ∧ (∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) := by
  classical
  suffices key : ∀ n (R : α → α → Prop), (∀ a, ¬ TransGen R a a) → ∀ (l : List α),
      l.length = n → (∀ a b, R a b → a ∈ l ∧ b ∈ l) →
      ∃ f : α → Nat, (∀ a b, R a b → f a < f b) ∧ (∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) from
    fun R hac l hR => key _ R hac l rfl hR
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro R hac l hl hR
    cases l with
    | nil =>
      refine ⟨fun _ => 0, fun a b h => ?_, fun a _ ha => ?_⟩
      · exact absurd (hR a b h).1 (List.not_mem_nil)
      · exact absurd ha (List.not_mem_nil)
    | cons x xs =>
      obtain ⟨m, hm, hmin⟩ := exists_minimal R hac (x :: xs) x (List.mem_cons_self ..)
      let l' := (x :: xs).filter (fun y => decide (y ≠ m))
      let R' : α → α → Prop := fun a b => R a b ∧ a ≠ m ∧ b ≠ m
      have hac' : ∀ a, ¬ TransGen R' a a := fun a h => hac a (TG.mono (fun _ _ h => h.1) h)
      have hR' : ∀ a b, R' a b → a ∈ l' ∧ b ∈ l' := by
        intro a b ⟨h, ha, hb⟩
        have := hR a b h
        exact ⟨by simp [l', this.1, ha], by simp [l', this.2, hb]⟩
      have hlt : l'.length < n := by
        rw [← hl]
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨m, hm, by simp⟩
      obtain ⟨f', hf'R, hf'inj⟩ := ih _ hlt R' hac' l' rfl hR'
      refine ⟨fun t => if t = m then 0 else f' t + 1, ?_, ?_⟩
      · intro a b hab
        have hbm : b ≠ m := by
          rintro rfl; exact hmin a (hR a _ hab).1 hab
        by_cases ham : a = m
        · simp [ham, hbm]
        · have := hf'R a b ⟨hab, ham, hbm⟩
          simp [ham, hbm]; omega
      · intro a b ha hb hab
        by_cases ham : a = m <;> by_cases hbm : b = m
        · rw [ham, hbm]
        · simp [ham, hbm] at hab
        · simp [ham, hbm] at hab
        · simp [ham, hbm] at hab
          exact hf'inj a b (by simp [l', ha, ham]) (by simp [l', hb, hbm]) hab

end Adya
