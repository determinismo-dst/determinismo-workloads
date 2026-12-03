import Elle.R5.Search
import Elle.Txn

/-!
# Round 5: the fallback cycle of a timed-out search

When `util/timeout` fires, `cycle-cases-in-scc` reports `fallback-cycle` (graph.clj:490): a walk
from the SCC's first vertex along first successors until a successor is already on the path.

- `fallbackCycle_walk`: it returns nothing, or a closed walk of the graph.
-/

namespace Elle.R5

open Elle Elle.R4

theorem lookup_append_single {l : List (Nat × Nat)} {v w i : Nat} :
    (l ++ [(v, i)]).lookup w = match l.lookup w with
      | some j => some j
      | none => if w = v then some i else none := by
  induction l with
  | nil => by_cases h : w = v <;> simp [List.lookup, h]
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    by_cases h : w = a
    · subst h; simp [List.lookup]
    · simp only [List.cons_append, List.lookup, show (w == a) = false by simpa using h, ih]

/-- What the walk keeps: a nonempty walk of the graph, and `seen` the position of each vertex on it. -/
def WalkInv (g : Graph) (start : Nat) (path : List Nat) (seen : List (Nat × Nat)) : Prop :=
  path ≠ [] ∧ (∀ i, i + 1 < path.length → g.HasPair (path.getD i 0) (path.getD (i + 1) 0)) ∧
    ∀ v i, seen.lookup v = some i → i < path.length ∧ path.getD i start = v

theorem getLastD_eq {path : List Nat} (h : path ≠ []) (start : Nat) :
    path.getLastD start = path.getD (path.length - 1) 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have : path.length - 1 < path.length := by
    have := List.length_pos_iff.mpr h; omega
  simp [List.getD_eq_getElem?_getD, this]

theorem getD_default {l : List Nat} {i a b : Nat} (h : i < l.length) : l.getD i a = l.getD i b := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_drop_append {path : List Nat} {i x j : Nat} (hi : i < path.length) :
    (path.drop i ++ [x]).getD j 0 =
      if j < path.length - i then path.getD (i + j) 0 else if j = path.length - i then x else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_drop, List.getElem?_drop]
  split
  · rfl
  · rename_i hj
    by_cases hje : j = path.length - i
    · subst hje; simp
    · simp only [hje, ↓reduceIte]
      have : j - (path.length - i) ≠ 0 := by omega
      cases hk : j - (path.length - i) with
      | zero => omega
      | succ k => simp

/-- A walk closed by an edge from its last vertex back to its `i`-th. -/
theorem walk_drop_close {g : Graph} {path : List Nat} {i : Nat} (hi : i < path.length)
    (hw : ∀ j, j + 1 < path.length → g.HasPair (path.getD j 0) (path.getD (j + 1) 0))
    (he : g.HasPair (path.getD (path.length - 1) 0) (path.getD i 0)) :
    ClosedWalk g (path.drop i ++ [path.getD i 0]) := by
  have hlen : (path.drop i ++ [path.getD i 0]).length = path.length - i + 1 := by
    simp only [List.length_append, List.length_drop, List.length_singleton]
  refine ⟨by rw [hlen]; omega, ?_, ?_⟩
  · rw [List.getLast?_append, List.head?_append, List.head?_drop]
    simp [List.getD_eq_getElem?_getD, hi]
  · intro j hj
    rw [hlen] at hj
    rw [getD_drop_append hi, getD_drop_append hi]
    by_cases hjl : j + 1 < path.length - i
    · simp only [show j < path.length - i by omega, hjl, ↓reduceIte]
      have := hw (i + j) (by omega)
      rwa [show i + (j + 1) = i + j + 1 by omega]
    · simp only [show j < path.length - i by omega, ↓reduceIte, show j + 1 = path.length - i by omega,
        Nat.lt_irrefl]
      rwa [show i + j = path.length - 1 by omega]

theorem getD_concat_length (path : List Nat) (v : Nat) : (path ++ [v]).getD path.length 0 = v := by
  simp [List.getD_eq_getElem?_getD]

/-- **The fallback cycle is a cycle of the graph**, or nothing. -/
theorem fallbackCycle_walk {g : Graph} {o : Order} (hO : OrderOK o) :
    fallbackCycle g o = [] ∨ ClosedWalk g (fallbackCycle g o) := by
  unfold fallbackCycle
  simp only [Id.run, bind, pure]
  split
  · next start _ =>
    let Q : Option (List Nat) × List Nat × List (Nat × Nat) × Nat → Prop :=
      fun st => ∀ r, st.1 = some r → r = [] ∨ ClosedWalk g r
    generalize hS : forIn (m := Id) Lean.Loop.mk _ _ = S
    have key : Q S := by
      rw [← hS]
      apply loop_inv _ (fun st => st.2.2.2)
        (fun st => st.1 = none ∧ WalkInv g start st.2.1 st.2.2.1) Q
      · intro st ⟨_, hne, hw, hs⟩
        obtain ⟨r0, path, seen, fuel⟩ := st
        simp only at hne hw hs ⊢
        by_cases hf : fuel > 0
        · simp only [hf, ↓reduceIte, Id.run]
          cases hi : List.findSome? (fun x => List.lookup x seen) (g.out o (path.getLastD start)) with
          | some i =>
            simp only []
            intro r hr
            simp only [Option.some.injEq] at hr
            subst hr
            right
            obtain ⟨v, hv, hvl⟩ := findSome_some hi
            obtain ⟨hil, hpv⟩ := hs v i hvl
            have hedge := out_pair hO hv
            rw [getLastD_eq hne] at hedge
            have hpv0 : path.getD i 0 = v := by rw [getD_default hil (b := start)]; exact hpv
            have hc := walk_drop_close hil hw (by rw [hpv0]; exact hedge)
            rwa [getD_default hil (b := start)] at hc
          | none =>
            simp only []
            cases hv : List.find? (fun v => (List.lookup v seen).isNone) (g.out o (path.getLastD start)) with
            | some v =>
              simp only []
              refine ⟨⟨trivial, ?_, ?_, ?_⟩, by omega⟩
              · simp
              · intro j hj
                simp only [List.length_append, List.length_singleton] at hj
                by_cases hjl : j + 1 < path.length
                · have := hw j hjl
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < path.length by omega),
                    List.getElem?_append_left hjl] at this ⊢
                  exact this
                · have hj' : j + 1 = path.length := by omega
                  have hvo := out_pair hO (List.mem_of_find?_eq_some hv)
                  rw [getLastD_eq hne, show path.length - 1 = j by omega] at hvo
                  rw [hj', getD_concat_length]
                  have : (path ++ [v]).getD j 0 = path.getD j 0 := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < path.length by omega)]
                  rw [this]; exact hvo
              · intro w i hwi
                rw [lookup_append_single] at hwi
                split at hwi
                · next j hj =>
                  cases hwi
                  obtain ⟨h1, h2⟩ := hs w i hj
                  refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1] at h2 ⊢; exact h2
                · split at hwi
                  · next hwv => cases hwi; subst hwv; simp
                  · cases hwi
            | none =>
              simp only []
              intro r hr; simp only [Option.some.injEq] at hr; subst hr; exact Or.inl rfl
        · simp only [hf, ↓reduceIte, Id.run]
          intro r hr; cases hr
      · refine ⟨rfl, by simp, fun i hi => by simp at hi, ?_⟩
        intro v i hv
        simp only [List.lookup] at hv
        split at hv
        · next hvs => cases hv; simp only [beq_iff_eq] at hvs; subst hvs; simp
        · cases hv
    cases hS1 : S.1 with
    | none => exact Or.inl rfl
    | some r => exact key r hS1
  · exact Or.inl rfl

end Elle.R5
