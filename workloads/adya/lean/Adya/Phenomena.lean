import Adya.History

/-!
# Phenomena and isolation levels

Thesis: Section 3.2 (G0, G1a, G1b, G1c, G2, G2-item; PL-1, PL-2, PL-2.99, PL-3) and Section 4.1
(G-single, PL-2+).

Each phenomenon is given twice:

* **as in the thesis** (`…Cycle`): "DSG(H) contains a directed cycle consisting entirely of …" /
  "… with exactly one anti-dependency edge", stated on labelled walks (`Walk`), counting labels;
* **relationally**: a transitive-closure statement (`TransGen`, `Star`) that the proofs use.

The `…_iff_…Cycle` theorems prove the two agree, so every later theorem is about the thesis's
definitions.

## Note on PL-2.99

PL-2.99 differs from PL-3 only for predicate anti-dependencies (it allows phantoms). In this
item-only model every anti-dependency is an item anti-dependency, so G2-item is G2 and PL-2.99
is PL-3 (`PL299_iff_PL3`). Separating them needs predicate reads, which are not modelled.
-/

open Relation

namespace Adya

namespace History

variable {T O : Type} (H : History T O)

/-! ## The phenomena -/

/-- **G0, write cycles**: DSG(H) has a cycle made only of write-dependency edges. -/
def G0 : Prop := ∃ a, TransGen H.WW a a

/-- **G1a, aborted reads**: a committed transaction read a version written by a transaction
that aborted. -/
def G1a : Prop := ∃ r x w k, H.Committed r ∧ H.rd r x w k ∧ ¬ H.Committed w

/-- **G1b, intermediate reads**: a committed transaction read a version `x_w:k` of another
transaction that is not `w`'s final version of `x` (so `w` wrote `x` again afterwards). -/
def G1b : Prop := ∃ r x w k, H.Committed r ∧ r ≠ w ∧ H.rd r x w k ∧ k ≠ H.final w x

/-- **G1c, circular information flow**: DSG(H) has a cycle made only of dependency
(`ww`/`wr`) edges. -/
def G1c : Prop := ∃ a, TransGen H.Dep a a

/-- **G1** is G1a, G1b or G1c. -/
def G1 : Prop := H.G1a ∨ H.G1b ∨ H.G1c

/-- **G2, anti-dependency cycles**: DSG(H) has a cycle with at least one anti-dependency edge.
Relationally: an `rw` edge `a → b` and a path of any edges from `b` back to `a`. -/
def G2 : Prop := ∃ a b, H.RW a b ∧ Star H.Conf b a

/-- **G2-item**: as G2 but counting only item anti-dependencies. In this item-only model, all
anti-dependencies are item ones. -/
def G2item : Prop := H.G2

/-- **G-single, single anti-dependency cycles** (Section 4.1): DSG(H) has a cycle with exactly
one anti-dependency edge. Relationally: an `rw` edge `a → b` and a path of dependency edges
from `b` back to `a`. -/
def GSingle : Prop := ∃ a b, H.RW a b ∧ Star H.Dep b a

/-! ## The isolation levels -/

/-- **PL-1** proscribes G0. -/
def PL1 : Prop := ¬ H.G0

/-- **PL-2** proscribes G1. -/
def PL2 : Prop := ¬ H.G1

/-- **PL-2+** proscribes G1 and G-single. -/
def PL2plus : Prop := ¬ H.G1 ∧ ¬ H.GSingle

/-- **PL-2.99** proscribes G1 and G2-item. -/
def PL299 : Prop := ¬ H.G1 ∧ ¬ H.G2item

/-- **PL-3** proscribes G1 and G2. -/
def PL3 : Prop := ¬ H.G1 ∧ ¬ H.G2

/-! ## The thesis's cycle formulations -/

/-- G0 as in the thesis: a nonempty closed walk of DSG(H) whose edges are all `ww`. -/
def G0Cycle : Prop := ∃ a ls, ls ≠ [] ∧ Walk H.dsg a a ls ∧ ∀ l ∈ ls, l = Lbl.ww

/-- G1c as in the thesis: a nonempty closed walk whose edges are all `ww` or `wr`. -/
def G1cCycle : Prop := ∃ a ls, ls ≠ [] ∧ Walk H.dsg a a ls ∧ ∀ l ∈ ls, l = .ww ∨ l = .wr

/-- G2 as in the thesis: a closed walk with one or more `rw` edges. -/
def G2Cycle : Prop := ∃ a ls, Walk H.dsg a a ls ∧ Lbl.rw ∈ ls

/-- G-single as in the thesis: a closed walk with exactly one `rw` edge. -/
def GSingleCycle : Prop := ∃ a ls, Walk H.dsg a a ls ∧ ls.count Lbl.rw = 1

variable {H}

theorem G0_iff_G0Cycle : H.G0 ↔ H.G0Cycle := by
  constructor
  · rintro ⟨a, h⟩
    have h' := TG.mono (fun _ _ h => dsg_ww_iff.mpr h) h
    obtain ⟨ls, hne, hw, hp⟩ := (transGen_iff_walk _).mp h'
    exact ⟨a, ls, hne, hw, hp⟩
  · rintro ⟨a, ls, hne, hw, hp⟩
    exact ⟨a, TG.mono (fun _ _ h => dsg_ww_iff.mp h) ((transGen_iff_walk _).mpr ⟨ls, hne, hw, hp⟩)⟩

theorem G1c_iff_G1cCycle : H.G1c ↔ H.G1cCycle := by
  constructor
  · rintro ⟨a, h⟩
    have h' := TG.mono (fun _ _ h => dsg_dep_iff.mpr h) h
    obtain ⟨ls, hne, hw, hp⟩ := (transGen_iff_walk _).mp h'
    exact ⟨a, ls, hne, hw, hp⟩
  · rintro ⟨a, ls, hne, hw, hp⟩
    exact ⟨a, TG.mono (fun _ _ h => dsg_dep_iff.mp h) ((transGen_iff_walk _).mpr ⟨ls, hne, hw, hp⟩)⟩

theorem G2_iff_G2Cycle : H.G2 ↔ H.G2Cycle := by
  rw [G2Cycle, cycle_mem_iff]
  constructor
  · rintro ⟨a, b, h, hs⟩
    exact ⟨a, b, h, Star.mono (fun _ _ h => dsg_any_iff.mpr h) hs⟩
  · rintro ⟨a, b, h, hs⟩
    exact ⟨a, b, h, Star.mono (fun _ _ h => dsg_any_iff.mp h) hs⟩

theorem GSingle_iff_GSingleCycle : H.GSingle ↔ H.GSingleCycle := by
  rw [GSingleCycle, cycle_count_one_iff]
  constructor
  · rintro ⟨a, b, h, hs⟩
    exact ⟨a, b, h, Star.mono (fun _ _ h => dsg_nonrw_iff.mpr h) hs⟩
  · rintro ⟨a, b, h, hs⟩
    exact ⟨a, b, h, Star.mono (fun _ _ h => dsg_nonrw_iff.mp h) hs⟩

/-! ## Basic facts -/

/-- A cycle of conflicts is either all dependencies (G1c) or contains an anti-dependency (G2):
the DSG is acyclic exactly when neither G1c nor G2 occurs. -/
theorem conf_path_cases {a b : T} (h : TransGen H.Conf a b) :
    TransGen H.Dep a b ∨ ∃ u v, H.RW u v ∧ Star H.Conf a u ∧ Star H.Conf v b := by
  induction h with
  | single h =>
    rcases h with h | h
    · exact Or.inl (.single h)
    · exact Or.inr ⟨_, _, h, Star.refl _, Star.refl _⟩
  | @tail b c hab hbc ih =>
    rcases ih with ih | ⟨u, v, huv, hau, hvb⟩
    · rcases hbc with h | h
      · exact Or.inl (.tail ih h)
      · exact Or.inr ⟨b, c, h, Star.mono (fun _ _ h => Dep.conf h) (TG.toStar ih), Star.refl _⟩
    · exact Or.inr ⟨u, v, huv, hau, Star.tail hvb hbc⟩

theorem dsg_acyclic_iff : (∀ a, ¬ TransGen H.Conf a a) ↔ ¬ H.G1c ∧ ¬ H.G2 := by
  constructor
  · intro h
    refine ⟨fun ⟨a, ha⟩ => h a (TG.mono (fun _ _ h => Dep.conf h) ha), ?_⟩
    rintro ⟨a, b, hab, hba⟩
    exact h a (TG.of_head_star (RW.conf hab) hba)
  · rintro ⟨h1, h2⟩ a ha
    rcases conf_path_cases ha with h | ⟨u, v, huv, hau, hva⟩
    · exact h1 ⟨a, h⟩
    · exact h2 ⟨u, v, huv, Star.trans hva hau⟩

/-- PL-3 from its three ingredients: no aborted reads, no intermediate reads, and an acyclic
DSG. -/
theorem PL3_of_acyclic (h1a : ¬ H.G1a) (h1b : ¬ H.G1b) (hac : ∀ a, ¬ TransGen H.Conf a a) :
    H.PL3 := by
  obtain ⟨h1c, h2⟩ := dsg_acyclic_iff.mp hac
  exact ⟨fun h => by rcases h with h | h | h <;> contradiction, h2⟩

/-! ## The level hierarchy -/

theorem G0.G1c : H.G0 → H.G1c := fun ⟨a, h⟩ => ⟨a, TG.mono (fun _ _ h => WW.dep h) h⟩

theorem GSingle.G2 : H.GSingle → H.G2 := fun ⟨a, b, h, hs⟩ =>
  ⟨a, b, h, Star.mono (fun _ _ h => Dep.conf h) hs⟩

theorem PL2.PL1 (h : H.PL2) : H.PL1 := fun h0 => h (Or.inr (Or.inr (G0.G1c h0)))

theorem PL2plus.PL2 (h : H.PL2plus) : H.PL2 := h.1

theorem PL3.PL2plus (h : H.PL3) : H.PL2plus := ⟨h.1, fun hs => h.2 (GSingle.G2 hs)⟩

theorem PL3.PL299 (h : H.PL3) : H.PL299 := h

theorem PL299.PL2 (h : H.PL299) : H.PL2 := h.1

/-- Without predicates, PL-2.99 is PL-3. -/
theorem PL299_iff_PL3 : H.PL299 ↔ H.PL3 := Iff.rfl

end History

end Adya
