import Diff.UndoRefine7

/-!
# `_M_unhook` on the last node (base case)

The generated `_M_erase` calls the external `_M_unhook`, modeled by
`unhook node`: `prev = node.prev; next = node.next; prev.next = next; next.prev = prev`.
This file proves the base case: unhooking the only node of a one-node spine gives the empty
spine. It is the first generated-list-surgery step towards `pop_back`/`Undo`.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem unhook_singleton (w : World) (bL oL bN oN : Nat) (L n t : Val)
    (hL : PtrLiveAt w bL oL 24)
    (hLshape : L = .ptr bL (oL : Int))
    (hnShape : n = .ptr bN (oN : Int))
    (h : NodesRep w L L n [n] [t]) :
    ∃ w', Eval (unhook n) w = (.ok (), w') ∧ NodesRep w' L L L [] [] := by
  have hbL : bL ≠ 0 := by rcases hL with ⟨_, hb, _, _, _⟩; exact hb
  subst hLshape
  subst hnShape
  have hvL : (match (Val.ptr bL (oL : Int)) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := val_ptr_shape hbL
  have hLcopy := hL
  rcases h with ⟨_hLn, hnL, _htu, _hrfl, hnnext, _hLlast⟩
  have hnL' : loadOpt w (.ptr bN ((oN : Int) + 8)) .ptr = some (.ptr bL (oL : Int)) := by
    simpa [vAdd] using hnL
  have hnnext' : loadOpt w (.ptr bN (oN : Int)) .ptr = some (.ptr bL (oL : Int)) := by
    simpa [vAdd] using hnnext
  rcases hL with ⟨bl, hb0, hbl, hlive, hbound⟩
  let W1 : World := { w with mem := w.mem.set! bL ({ bl with cells := Cpp.setCellsGo bl.cells oL ((List.range 8).map fun i => Cell.frag (.ptr bL (oL : Int)) i 8) } : Block) }
  have h1 : Eval (Cpp.store (.ptr bL (oL : Int)) .ptr (.ptr bL (oL : Int))) w = (.ok (), W1) := by
    rw [eval_store_ptr_frags w bL oL bl (.ptr bL (oL : Int)) hb0 hbl hlive
      (by omega) (by omega) hvL]
  have hW1 : (Eval (Cpp.store (.ptr bL (oL : Int)) .ptr (.ptr bL (oL : Int))) w).2 = W1 := by
    rw [h1]
  have hL1 : PtrLiveAt W1 bL oL 24 := by
    rw [← hW1]
    exact store_ptr_ptrLiveAt w bL oL bl (.ptr bL (oL : Int)) bL oL 24 hb0 hbl hlive
      (by omega) (by omega) hLcopy
  have hL1copy := hL1
  rcases hL1 with ⟨bl1, hb1, hbl1, hlive1, hbound1⟩
  let W2 : World := { W1 with mem := W1.mem.set! bL ({ bl1 with cells := Cpp.setCellsGo bl1.cells (oL + 8) ((List.range 8).map fun i => Cell.frag (.ptr bL (oL : Int)) i 8) } : Block) }
  have h2 : Eval (Cpp.store (.ptr bL ((oL + 8 : Nat) : Int)) .ptr (.ptr bL (oL : Int))) W1 =
      (.ok (), W2) := by
    rw [eval_store_ptr_frags W1 bL (oL + 8) bl1 (.ptr bL (oL : Int)) hb1 hbl1 hlive1
      (by omega) (by omega) hvL]
  have hW2 : (Eval (Cpp.store (.ptr bL ((oL + 8 : Nat) : Int)) .ptr (.ptr bL (oL : Int))) W1).2 =
      W2 := by rw [h2]
  have hnext2 : loadOpt W2 (vAdd (.ptr bL (oL : Int)) 0) .ptr = some (.ptr bL (oL : Int)) := by
    have hnext1 : loadOpt W1 (vAdd (.ptr bL (oL : Int)) 0) .ptr = some (.ptr bL (oL : Int)) := by
      rw [← hW1]
      exact loadOpt_store_ptr_frags w bL oL bl (.ptr bL (oL : Int)) hb0 hbl hlive
        (by omega) (by omega) hvL
    have hq : vAdd (.ptr bL (oL : Int)) 0 = .ptr bL (oL : Int) := rfl
    rw [← hW2, hq]
    exact (loadOpt_store_ptr_frags_frame_same W1 bL (oL + 8) bl1 (.ptr bL (oL : Int)) oL .ptr
      hb1 hbl1 hlive1 (by omega) (by omega) hvL
      (by simp [Ty.size]; omega) (Or.inl (by simp [Ty.size]))).trans hnext1
  have hback2 : loadOpt W2 (vAdd (.ptr bL (oL : Int)) 8) .ptr = some (.ptr bL (oL : Int)) := by
    rw [← hW2]
    rw [show vAdd (.ptr bL (oL : Int)) 8 = .ptr bL ((oL + 8 : Nat) : Int) by
      simp only [vAdd]; congr 1]
    exact loadOpt_store_ptr_frags W1 bL (oL + 8) bl1 (.ptr bL (oL : Int)) hb1 hbl1 hlive1
      (by omega) (by omega) hvL
  refine ⟨W2, ?_, ?_⟩
  · simp only [unhook, eval_bind, eval_ptrAdd_ptr']
    rw [eval_load_ptr_of_loadOpt w (.ptr bN ((oN : Int) + 8)) (.ptr bL (oL : Int)) hnL']
    dsimp only
    rw [eval_load_ptr_of_loadOpt w (.ptr bN (oN : Int)) (.ptr bL (oL : Int)) hnnext']
    dsimp only
    rw [h1]
    dsimp only
    simp only [eval_bind, eval_ptrAdd_ptr']
    rw [show (oL : Int) + 8 = ((oL + 8 : Nat) : Int) by omega]
    rw [h2]
  · exact ⟨rfl, hnext2, hback2⟩

end Diff
