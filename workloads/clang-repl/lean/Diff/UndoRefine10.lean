import Diff.UndoRefine9

/-!
# `_M_unhook` on the last node of a snoc list

Generalizes `unhook_singleton` to an arbitrary incoming `prev`: the last node `n` may follow a
sentinel or a previous node. Unhooking it yields the empty segment rooted at that `prev`.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem unhook_single (w : World) (bL oL bP oP bN oN : Nat)
    (L prev n t : Val)
    (hL : PtrLiveAt w bL oL 24)
    (hLshape : L = .ptr bL (oL : Int))
    (hPrevShape : prev = .ptr bP (oP : Int))
    (hPrevLive : PtrLiveAt w bP oP 8)
    (hbPne : bP ≠ bL)
    (hnShape : n = .ptr bN (oN : Int))
    (h : NodesRep w L prev n [n] [t]) :
    ∃ w', Eval (unhook n) w = (.ok (), w') ∧ NodesRep w' L prev prev [] [] := by
  have hbL : bL ≠ 0 := by rcases hL with ⟨_, hb, _, _, _⟩; exact hb
  have hbP : bP ≠ 0 := by rcases hPrevLive with ⟨_, hb, _, _, _⟩; exact hb
  subst hLshape
  subst hPrevShape
  subst hnShape
  have hvL : (match (Val.ptr bL (oL : Int)) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := val_ptr_shape hbL
  have hvP : (match (Val.ptr bP (oP : Int)) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := val_ptr_shape hbP
  have hLcopy := hL
  have hPcopy := hPrevLive
  rcases hL with ⟨bl, hb0, hbl, hlive, hbound⟩
  rcases hPrevLive with ⟨blP, hbP0, hblP, hliveP, hboundP⟩
  rcases h with ⟨_hLn, hnPrev, _htu, _hrfl, hnNext, _hLlast⟩
  have hnPrev' : loadOpt w (.ptr bN ((oN : Int) + 8)) .ptr = some (.ptr bP (oP : Int)) := by
    simpa [vAdd] using hnPrev
  have hnNext' : loadOpt w (.ptr bN (oN : Int)) .ptr = some (.ptr bL (oL : Int)) := by
    simpa [vAdd] using hnNext
  -- store prev.next = L
  let W1 : World := { w with mem := w.mem.set! bP ({ blP with cells := Cpp.setCellsGo blP.cells oP ((List.range 8).map fun i => Cell.frag (.ptr bL (oL : Int)) i 8) } : Block) }
  have h1 : Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr bL (oL : Int))) w = (.ok (), W1) := by
    rw [eval_store_ptr_frags w bP oP blP (.ptr bL (oL : Int)) hbP0 hblP hliveP
      (by omega) (by omega) hvL]
  have hW1 : (Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr bL (oL : Int))) w).2 = W1 := by
    rw [h1]
  have hP1 : PtrLiveAt W1 bP oP 8 := by
    rw [← hW1]
    exact store_ptr_ptrLiveAt w bP oP blP (.ptr bL (oL : Int)) bP oP 8 hbP0 hblP hliveP
      (by omega) (by omega) hPcopy
  have hbl1 : W1.mem[bL]? = some bl := by
    dsimp [W1]
    rw [Array.getElem?_setIfInBounds]
    rw [if_neg (by omega : ¬ bP = bL)]
    exact hbl
  have hP1copy := hP1
  rcases hP1 with ⟨blP1, hbP1, hblP1, hliveP1, hboundP1⟩
  -- store L.prev = prev
  let W2 : World := { W1 with mem := W1.mem.set! bL ({ bl with cells := Cpp.setCellsGo bl.cells (oL + 8) ((List.range 8).map fun i => Cell.frag (.ptr bP (oP : Int)) i 8) } : Block) }
  have h2 : Eval (Cpp.store (.ptr bL ((oL + 8 : Nat) : Int)) .ptr (.ptr bP (oP : Int))) W1 =
      (.ok (), W2) := by
    rw [eval_store_ptr_frags W1 bL (oL + 8) bl (.ptr bP (oP : Int)) hb0 hbl1 hlive
      (by omega) (by omega) hvP]
  have hW2 : (Eval (Cpp.store (.ptr bL ((oL + 8 : Nat) : Int)) .ptr (.ptr bP (oP : Int))) W1).2 =
      W2 := by rw [h2]
  -- final empty rep: prev.next = L and L.prev = prev
  have hnext2 : loadOpt W2 (vAdd (.ptr bP (oP : Int)) 0) .ptr = some (.ptr bL (oL : Int)) := by
    have hnext1 : loadOpt W1 (vAdd (.ptr bP (oP : Int)) 0) .ptr = some (.ptr bL (oL : Int)) := by
      rw [← hW1]
      exact loadOpt_store_ptr_frags w bP oP blP (.ptr bL (oL : Int)) hbP0 hblP hliveP
        (by omega) (by omega) hvL
    have hq : vAdd (.ptr bP (oP : Int)) 0 = .ptr bP (oP : Int) := rfl
    rw [← hW2, hq]
    exact (loadOpt_store_ptr_frags_other W1 bL (oL + 8) bl (.ptr bP (oP : Int))
      hb0 hbl1 hlive (by omega) (by omega) hvP bP oP .ptr hbPne).trans hnext1
  have hback2 : loadOpt W2 (vAdd (.ptr bL (oL : Int)) 8) .ptr = some (.ptr bP (oP : Int)) := by
    rw [← hW2]
    rw [show vAdd (.ptr bL (oL : Int)) 8 = .ptr bL ((oL + 8 : Nat) : Int) by
      simp only [vAdd]; congr 1]
    exact loadOpt_store_ptr_frags W1 bL (oL + 8) bl (.ptr bP (oP : Int)) hb0 hbl1 hlive
      (by omega) (by omega) hvP
  refine ⟨W2, ?_, ?_⟩
  · simp only [unhook, eval_bind, eval_ptrAdd_ptr']
    rw [eval_load_ptr_of_loadOpt w (.ptr bN ((oN : Int) + 8)) (.ptr bP (oP : Int)) hnPrev']
    dsimp only
    rw [eval_load_ptr_of_loadOpt w (.ptr bN (oN : Int)) (.ptr bL (oL : Int)) hnNext']
    dsimp only
    rw [h1]
    dsimp only
    simp only [eval_bind, eval_ptrAdd_ptr']
    rw [show (oL : Int) + 8 = ((oL + 8 : Nat) : Int) by omega]
    rw [h2]
  · refine ⟨rfl, hnext2, hback2⟩

end Diff
