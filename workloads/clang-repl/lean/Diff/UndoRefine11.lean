import Diff.UndoRefine10

/-!
# The unhook frame

`unhook node` performs two pointer stores: `prev.next = next` and `next.prev = prev`.
A load whose address does not overlap either store is unchanged. This is the head-preservation
lemma for the snoc induction: the head's `prev.next`, `prev` field and TU are away from the
stores at the *last* node's predecessor and the sentinel.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem unhook_load_frame (w : World) (node prev next : Val)
    (bNode oNode bP oP bN oN : Nat) (bQ qoff : Nat) (tQ : Ty)
    (hnodeShape : node = .ptr bNode (oNode : Int))
    (hprevShape : prev = .ptr bP (oP : Int))
    (hnextShape : next = .ptr bN (oN : Int))
    (hprev : loadOpt w (vAdd node 8) .ptr = some prev)
    (hnext : loadOpt w node .ptr = some next)
    (hprevLive : PtrLiveAt w bP oP 8)
    (hnextLive : PtrLiveAt w bN oN 16)
    (hliveQ : PtrLiveAt w bQ qoff tQ.size)
    (hbNe : bN ≠ bP)
    (hdisjP : bQ ≠ bP ∨ qoff + tQ.size ≤ oP ∨ oP + 8 ≤ qoff)
    (hdisjN : bQ ≠ bN ∨ qoff + tQ.size ≤ oN + 8 ∨ oN + 16 ≤ qoff) :
    loadOpt (Eval (unhook node) w).2 (.ptr bQ (qoff : Int)) tQ =
      loadOpt w (.ptr bQ (qoff : Int)) tQ := by
  subst hnodeShape
  subst hprevShape
  subst hnextShape
  have hvP : (match (Val.ptr bP (oP : Int)) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := by
    rcases hprevLive with ⟨_, hb, _, _, _⟩; exact val_ptr_shape hb
  have hvN : (match (Val.ptr bN (oN : Int)) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := by
    rcases hnextLive with ⟨_, hb, _, _, _⟩; exact val_ptr_shape hb
  rcases hprevLive with ⟨blP, hbP, hblP, hliveP, hboundP⟩
  have hnextLiveCopy := hnextLive
  rcases hnextLive with ⟨blN, hbN, hblN, hliveN, hboundN⟩
  have hprev' : loadOpt w (.ptr bNode ((oNode : Int) + 8)) .ptr = some (.ptr bP (oP : Int)) := by
    simpa [vAdd] using hprev
  have hnext' : loadOpt w (.ptr bNode (oNode : Int)) .ptr = some (.ptr bN (oN : Int)) := by
    simpa [vAdd] using hnext
  -- evaluate the two loads and the first store
  simp only [unhook, eval_bind, eval_ptrAdd_ptr']
  rw [eval_load_ptr_of_loadOpt w (.ptr bNode ((oNode : Int) + 8)) (.ptr bP (oP : Int)) hprev']
  dsimp only
  rw [eval_load_ptr_of_loadOpt w (.ptr bNode (oNode : Int)) (.ptr bN (oN : Int)) hnext']
  dsimp only
  -- store1: prev.next = next
  let W1 : World := { w with mem := w.mem.set! bP ({ blP with cells := Cpp.setCellsGo blP.cells oP ((List.range 8).map fun i => Cell.frag (.ptr bN (oN : Int)) i 8) } : Block) }
  have h1 : Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr bN (oN : Int))) w = (.ok (), W1) := by
    rw [eval_store_ptr_frags w bP oP blP (.ptr bN (oN : Int)) hbP hblP hliveP
      (by omega) (by omega) hvN]
  have hW1 : (Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr bN (oN : Int))) w).2 = W1 := by
    rw [h1]
  have hblN1 : W1.mem[bN]? = some blN := by
    dsimp [W1]
    rw [Array.getElem?_setIfInBounds]
    rw [if_neg (by omega : ¬ bP = bN)]
    exact hblN
  have hN1 : PtrLiveAt W1 bN oN 16 := by
    rw [← hW1]
    exact store_ptr_ptrLiveAt w bP oP blP (.ptr bN (oN : Int)) bN oN 16 hbP hblP hliveP
      (by omega) (by omega) hnextLiveCopy
  have hN1copy := hN1
  rcases hN1 with ⟨blN1, hbN1, hblN1', hliveN1, hboundN1⟩
  -- store2: next.prev = prev
  let W2 : World := { W1 with mem := W1.mem.set! bN ({ blN1 with cells := Cpp.setCellsGo blN1.cells (oN + 8) ((List.range 8).map fun i => Cell.frag (.ptr bP (oP : Int)) i 8) } : Block) }
  have h2 : Eval (Cpp.store (.ptr bN ((oN + 8 : Nat) : Int)) .ptr (.ptr bP (oP : Int))) W1 =
      (.ok (), W2) := by
    rw [eval_store_ptr_frags W1 bN (oN + 8) blN1 (.ptr bP (oP : Int)) hbN1 hblN1' hliveN1
      (by omega) (by omega) hvP]
  have hW2 : (Eval (Cpp.store (.ptr bN ((oN + 8 : Nat) : Int)) .ptr (.ptr bP (oP : Int))) W1).2 =
      W2 := by rw [h2]
  -- frame the load through store2, then store1
  have hframe2 : loadOpt W2 (.ptr bQ (qoff : Int)) tQ =
      loadOpt W1 (.ptr bQ (qoff : Int)) tQ := by
    rw [← hW2]
    by_cases hb : bQ = bN
    · subst bQ
      have hqbound : qoff + tQ.size ≤ blN1.cells.size := by
        rcases hliveQ with ⟨blQ, _, hblQ, _, hboundQ⟩
        have hblEqN : blN1 = blN := by
          rw [hblN1'] at hblN1
          exact Option.some.inj hblN1
        have hblEqQ : blQ = blN := by
          rw [hblQ] at hblN
          exact Option.some.inj hblN
        rw [hblEqN, ← hblEqQ]
        exact hboundQ
      exact loadOpt_store_ptr_frags_frame_same W1 bN (oN + 8) blN1 (.ptr bP (oP : Int))
        qoff tQ hbN1 hblN1' hliveN1 (by omega) (by omega) hvP hqbound
        (by rcases hdisjN with h | h | h
            · exact absurd rfl h
            · exact Or.inl h
            · exact Or.inr (by omega))
    · exact loadOpt_store_ptr_frags_other W1 bN (oN + 8) blN1 (.ptr bP (oP : Int))
        hbN1 hblN1' hliveN1 (by omega) (by omega) hvP bQ qoff tQ hb
  have hframe1 : loadOpt W1 (.ptr bQ (qoff : Int)) tQ =
      loadOpt w (.ptr bQ (qoff : Int)) tQ := by
    rw [← hW1]
    by_cases hb : bQ = bP
    · subst bQ
      have hqbound : qoff + tQ.size ≤ blP.cells.size := by
        rcases hliveQ with ⟨blQ, _, hblQ, _, hboundQ⟩
        have hblEq : blQ = blP := by
          rw [hblQ] at hblP
          exact Option.some.inj hblP
        rw [← hblEq]
        exact hboundQ
      exact loadOpt_store_ptr_frags_frame_same w bP oP blP (.ptr bN (oN : Int))
        qoff tQ hbP hblP hliveP (by omega) (by omega) hvN hqbound
        (by rcases hdisjP with h | h | h
            · exact absurd rfl h
            · exact Or.inl h
            · exact Or.inr (by omega))
    · exact loadOpt_store_ptr_frags_other w bP oP blP (.ptr bN (oN : Int))
        hbP hblP hliveP (by omega) (by omega) hvN bQ qoff tQ hb
  rw [h1]
  dsimp only
  simp only [eval_bind, eval_ptrAdd_ptr']
  rw [show (oN : Int) + 8 = ((oN + 8 : Nat) : Int) by omega]
  rw [h2]
  exact hframe2.trans hframe1

end Diff
