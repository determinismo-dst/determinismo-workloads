/-
# Relations, closures and labelled walks

Adya states every phenomenon as "the graph has a directed cycle such that …". This file gives
the graph vocabulary used for that: the reflexive–transitive closure `Star`, the transitive
closure `Relation.TransGen` (from Lean's core library), and `Walk`, a path whose edges carry a
label (for Adya: `ww`, `wr`, `rw`, and `s` for start-dependencies). A cycle is a walk from a
node back to itself with at least one edge.

Phenomena that count edge kinds along a cycle ("exactly one anti-dependency edge") need the
labels, so they are stated on walks. The lemmas at the end turn such counting statements into
plain relational ones ("an `rw` edge `u → v`, then a path of non-`rw` edges back from `v` to
`u`"), which is what the later proofs use.

Nothing here is specific to transactions.
-/

open Relation

namespace Adya

/-! ## Reflexive–transitive closure -/

/-- `Star r a b`: there is a path of zero or more `r`-steps from `a` to `b`. -/
inductive Star {α : Type _} (r : α → α → Prop) : α → α → Prop
  | refl (a : α) : Star r a a
  | tail {a b c : α} : Star r a b → r b c → Star r a c

namespace Star

variable {α : Type _} {r s : α → α → Prop}

theorem single {a b : α} (h : r a b) : Star r a b := tail (refl a) h

theorem trans {a b c : α} (h₁ : Star r a b) (h₂ : Star r b c) : Star r a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h ih => exact tail ih h

theorem head {a b c : α} (h : r a b) (h₂ : Star r b c) : Star r a c := trans (single h) h₂

theorem mono (hrs : ∀ x y, r x y → s x y) {a b : α} (h : Star r a b) : Star s a b := by
  induction h with
  | refl => exact refl _
  | tail _ h ih => exact tail ih (hrs _ _ h)

/-- Splitting off the first step of a path. -/
theorem cases_head {a b : α} (h : Star r a b) : a = b ∨ ∃ c, r a c ∧ Star r c b := by
  induction h with
  | refl => exact Or.inl rfl
  | tail h₁ h₂ ih =>
    rcases ih with rfl | ⟨c, hc, hcb⟩
    · exact Or.inr ⟨_, h₂, refl _⟩
    · exact Or.inr ⟨c, hc, tail hcb h₂⟩

end Star

/-! ## Transitive closure (extra lemmas) -/

namespace TG

variable {α : Type _} {r s : α → α → Prop}

theorem mono (hrs : ∀ x y, r x y → s x y) {a b : α} (h : TransGen r a b) : TransGen s a b := by
  induction h with
  | single h => exact .single (hrs _ _ h)
  | tail _ h ih => exact .tail ih (hrs _ _ h)

theorem toStar {a b : α} (h : TransGen r a b) : Star r a b := by
  induction h with
  | single h => exact Star.single h
  | tail _ h ih => exact Star.tail ih h

theorem of_star_tail {a b c : α} (h₁ : Star r a b) (h₂ : r b c) : TransGen r a c := by
  induction h₁ generalizing c with
  | refl => exact .single h₂
  | tail _ h ih => exact .tail (ih h) h₂

theorem of_head_star {a b c : α} (h₁ : r a b) (h₂ : Star r b c) : TransGen r a c := by
  induction h₂ with
  | refl => exact .single h₁
  | tail _ h ih => exact .tail ih h

theorem cases_tail {a c : α} (h : TransGen r a c) : ∃ b, Star r a b ∧ r b c := by
  cases h with
  | single h => exact ⟨a, Star.refl a, h⟩
  | tail h₁ h₂ => exact ⟨_, toStar h₁, h₂⟩

theorem cases_head {a c : α} (h : TransGen r a c) : ∃ b, r a b ∧ Star r b c := by
  obtain ⟨b, hab, hbc⟩ := cases_tail h
  rcases Star.cases_head hab with rfl | ⟨d, hd, hdb⟩
  · exact ⟨c, hbc, Star.refl c⟩
  · exact ⟨d, hd, Star.tail hdb hbc⟩

theorem of_star_trans {a b c : α} (h₁ : Star r a b) (h₂ : TransGen r b c) : TransGen r a c := by
  obtain ⟨d, hbd, hdc⟩ := cases_tail h₂
  exact of_star_tail (Star.trans h₁ hbd) hdc

theorem trans_star {a b c : α} (h₁ : TransGen r a b) (h₂ : Star r b c) : TransGen r a c := by
  obtain ⟨d, had, hdb⟩ := cases_head h₁
  exact of_head_star had (Star.trans hdb h₂)

/-- A relation that strictly increases a natural-number measure has an irreflexive transitive
closure: the standard way to show that a graph has no cycle. -/
theorem irrefl_of_rank (f : α → Nat) (hf : ∀ x y, r x y → f x < f y) {a b : α}
    (h : TransGen r a b) : f a < f b := by
  induction h with
  | single h => exact hf _ _ h
  | tail _ h ih => exact Nat.lt_trans ih (hf _ _ h)

theorem star_le_of_rank (f : α → Nat) (hf : ∀ x y, r x y → f x < f y) {a b : α}
    (h : Star r a b) : f a ≤ f b := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ h ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (hf _ _ h))

/-- A map that sends edges to edges sends paths to paths. -/
theorem map {β : Type _} {q : β → β → Prop} (f : α → β) (hf : ∀ x y, r x y → q (f x) (f y))
    {a b : α} (h : TransGen r a b) : TransGen q (f a) (f b) := by
  induction h with
  | single h => exact .single (hf _ _ h)
  | tail _ h ih => exact .tail ih (hf _ _ h)

end TG

/-! ## Labelled walks -/

/-- `Walk E a b ls`: a path from `a` to `b` whose edges, in order, carry the labels `ls`;
`E l x y` says there is an edge labelled `l` from `x` to `y`. -/
inductive Walk {L α : Type _} (E : L → α → α → Prop) : α → α → List L → Prop
  | nil (a : α) : Walk E a a []
  | cons {a b c : α} {l : L} {ls : List L} : E l a b → Walk E b c ls → Walk E a c (l :: ls)

namespace Walk

variable {L α : Type _} {E : L → α → α → Prop}

theorem append {a b c : α} {l₁ l₂ : List L} (h₁ : Walk E a b l₁) (h₂ : Walk E b c l₂) :
    Walk E a c (l₁ ++ l₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact cons h (ih h₂)

theorem split {a c : α} {l₁ l₂ : List L} (h : Walk E a c (l₁ ++ l₂)) :
    ∃ b, Walk E a b l₁ ∧ Walk E b c l₂ := by
  induction l₁ generalizing a with
  | nil => exact ⟨a, nil a, h⟩
  | cons l ls ih =>
    cases h with
    | cons hab hrest =>
      obtain ⟨b, h₁, h₂⟩ := ih hrest
      exact ⟨b, cons hab h₁, h₂⟩

theorem single {a b : α} {l : L} (h : E l a b) : Walk E a b [l] := cons h (nil b)

theorem mono {E' : L → α → α → Prop} (hE : ∀ l x y, E l x y → E' l x y) {a b : α} {ls : List L}
    (h : Walk E a b ls) : Walk E' a b ls := by
  induction h with
  | nil => exact nil _
  | cons h _ ih => exact cons (hE _ _ _ h) ih

/-- A closed walk can be started at any of its nodes: rotating the label list. -/
theorem rotate {a : α} {l₁ l₂ : List L} (h : Walk E a a (l₁ ++ l₂)) :
    ∃ b, Walk E b b (l₂ ++ l₁) := by
  obtain ⟨b, h₁, h₂⟩ := split h
  exact ⟨b, append h₂ h₁⟩

end Walk

section Closures

variable {L α : Type _} (E : L → α → α → Prop)

/-- The relation "an edge whose label satisfies `p`". -/
def edgeWith (p : L → Prop) : α → α → Prop := fun x y => ∃ l, p l ∧ E l x y

variable {E}

theorem star_iff_walk (p : L → Prop) {a b : α} :
    Star (edgeWith E p) a b ↔ ∃ ls, Walk E a b ls ∧ ∀ l ∈ ls, p l := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], Walk.nil _, by simp⟩
    | tail _ h ih =>
      obtain ⟨ls, hw, hp⟩ := ih
      obtain ⟨l, hl, he⟩ := h
      refine ⟨ls ++ [l], Walk.append hw (Walk.single he), ?_⟩
      intro l' hl'
      rcases List.mem_append.mp hl' with h' | h'
      · exact hp l' h'
      · simp at h'; subst h'; exact hl
  · rintro ⟨ls, hw, hp⟩
    induction hw with
    | nil => exact Star.refl _
    | cons he _ ih =>
      exact Star.head ⟨_, hp _ (List.mem_cons_self ..), he⟩
        (ih (fun l hl => hp l (List.mem_cons_of_mem _ hl)))

theorem transGen_iff_walk (p : L → Prop) {a b : α} :
    TransGen (edgeWith E p) a b ↔ ∃ ls, ls ≠ [] ∧ Walk E a b ls ∧ ∀ l ∈ ls, p l := by
  constructor
  · intro h
    obtain ⟨c, ⟨l, hl, he⟩, hcb⟩ := TG.cases_head h
    obtain ⟨ls, hw, hp⟩ := (star_iff_walk p).mp hcb
    refine ⟨l :: ls, by simp, Walk.cons he hw, ?_⟩
    intro l' hl'
    rcases List.mem_cons.mp hl' with rfl | h'
    · exact hl
    · exact hp l' h'
  · rintro ⟨ls, hne, hw, hp⟩
    cases hw with
    | nil => exact absurd rfl hne
    | cons he hrest =>
      exact TG.of_head_star ⟨_, hp _ (List.mem_cons_self ..), he⟩
        ((star_iff_walk p).mpr ⟨_, hrest, fun l hl => hp l (List.mem_cons_of_mem _ hl)⟩)

/-- **Cycles with exactly one edge of kind `q`.** A closed walk in which the label `q` occurs
exactly once is the same as a `q`-edge `u → v` followed by a path of non-`q` edges from `v` back
to `u`. (Adya's G-single and G-SIb are of this shape, with `q` the anti-dependency label.) -/
theorem cycle_count_one_iff [DecidableEq L] (q : L) :
    (∃ a ls, Walk E a a ls ∧ ls.count q = 1) ↔
      ∃ u v, E q u v ∧ Star (edgeWith E (· ≠ q)) v u := by
  constructor
  · rintro ⟨a, ls, hw, hc⟩
    have hmem : q ∈ ls := List.count_pos_iff.mp (by omega)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
    have hc' : l₁.count q + l₂.count q = 0 := by
      simp [List.count_append] at hc; omega
    have h₁ : ∀ l ∈ l₁, l ≠ q := by
      intro l hl hlq; subst hlq
      have := List.count_pos_iff.mpr hl; omega
    have h₂ : ∀ l ∈ l₂, l ≠ q := by
      intro l hl hlq; subst hlq
      have := List.count_pos_iff.mpr hl; omega
    obtain ⟨u, hau, hrest⟩ := Walk.split hw
    cases hrest with
    | cons huv hva =>
      refine ⟨u, _, huv, ?_⟩
      exact Star.trans ((star_iff_walk _).mpr ⟨_, hva, h₂⟩) ((star_iff_walk _).mpr ⟨_, hau, h₁⟩)
  · rintro ⟨u, v, huv, hvu⟩
    obtain ⟨ls, hw, hp⟩ := (star_iff_walk _).mp hvu
    refine ⟨u, q :: ls, Walk.cons huv hw, ?_⟩
    have : ls.count q = 0 := List.count_eq_zero.mpr (fun h => hp q h rfl)
    simp [this]

/-- **Cycles with at least one edge of kind `q`.** (Adya's G2.) -/
theorem cycle_mem_iff (q : L) :
    (∃ a ls, Walk E a a ls ∧ q ∈ ls) ↔ ∃ u v, E q u v ∧ Star (edgeWith E (fun _ => True)) v u := by
  constructor
  · rintro ⟨a, ls, hw, hmem⟩
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
    obtain ⟨u, hau, hrest⟩ := Walk.split hw
    cases hrest with
    | cons huv hva =>
      refine ⟨u, _, huv, ?_⟩
      exact Star.trans ((star_iff_walk _).mpr ⟨_, hva, fun _ _ => trivial⟩)
        ((star_iff_walk _).mpr ⟨_, hau, fun _ _ => trivial⟩)
  · rintro ⟨u, v, huv, hvu⟩
    obtain ⟨ls, hw, -⟩ := (star_iff_walk _).mp hvu
    exact ⟨u, q :: ls, Walk.cons huv hw, List.mem_cons_self ..⟩

end Closures

end Adya
