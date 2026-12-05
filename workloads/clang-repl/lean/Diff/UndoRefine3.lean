import Diff.UndoRefine2

namespace Diff
open Cpp Gen
set_option maxHeartbeats 8000000

theorem buildNodes_nil_general (w : World) (bL oL bP oP : Nat)
    (hL : PtrLiveAt w bL oL 24) (hP : PtrLiveAt w bP oP 8)
    (hsep : bL = bP → oL = oP) :
    ∃ w', Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) []) w =
        (.ok ⟨.ptr bL (oL : Int), .ptr bP (oP : Int), []⟩, w') ∧
      NodesRep w' (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) (.ptr bP (oP : Int)) [] [] ∧
      PtrLiveAt w' bL oL 24 ∧ PtrLiveAt w' bP oP 8 := by
  have hLcopy := hL
  have hPcopy := hP
  rcases hL with ⟨blL, hbL, hblL, hliveL, hboundL⟩
  rcases hP with ⟨blP, hbP, hblP, hliveP, hboundP⟩
  have hvL : (match (Val.ptr bL (oL : Int)) with | .ptr 0 _ => False | .int _ => False | _ => True) := by
    simp [hbL]
  have hvP : (match (Val.ptr bP (oP : Int)) with | .ptr 0 _ => False | .int _ => False | _ => True) := by
    simp [hbP]
  let W1 : World := { w with mem := w.mem.set! bP ({ blP with cells := Cpp.setCellsGo blP.cells oP ((List.range 8).map fun i => Cell.frag (.ptr bL (oL : Int)) i 8) } : Block) }
  have h1 : Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr bL (oL : Int))) w = (.ok (), W1) := by
    rw [eval_store_ptr_frags w bP oP blP (.ptr bL (oL : Int)) hbP hblP hliveP (by omega) hboundP hvL]
  have hW1 : (Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr bL (oL : Int))) w).2 = W1 := by
    rw [h1]
  have hL1 : PtrLiveAt W1 bL oL 24 := by
    rw [← hW1]
    exact store_ptr_ptrLiveAt w bP oP blP (.ptr bL (oL : Int)) bL oL 24 hbP hblP hliveP (by omega) hboundP hLcopy
  have hP1 : PtrLiveAt W1 bP oP 8 := by
    rw [← hW1]
    exact store_ptr_ptrLiveAt w bP oP blP (.ptr bL (oL : Int)) bP oP 8 hbP hblP hliveP (by omega) hboundP hPcopy
  have hL1copy := hL1
  rcases hL1 with ⟨blL1, hbL1, hblL1, hliveL1, hboundL1⟩
  let W2 : World := { W1 with mem := W1.mem.set! bL ({ blL1 with cells := Cpp.setCellsGo blL1.cells (oL + 8) ((List.range 8).map fun i => Cell.frag (.ptr bP (oP : Int)) i 8) } : Block) }
  have h2 : Eval (Cpp.store (.ptr bL ((oL + 8 : Nat) : Int)) .ptr (.ptr bP (oP : Int))) W1 = (.ok (), W2) := by
    rw [eval_store_ptr_frags W1 bL (oL + 8) blL1 (.ptr bP (oP : Int)) hbL1 hblL1 hliveL1 (by omega) (by omega) hvP]
  have hW2 : (Eval (Cpp.store (.ptr bL ((oL + 8 : Nat) : Int)) .ptr (.ptr bP (oP : Int))) W1).2 = W2 := by
    rw [h2]
  have hnext1 : loadOpt W1 (.ptr bP (oP : Int)) .ptr = some (.ptr bL (oL : Int)) := by
    rw [← hW1]
    exact loadOpt_store_ptr_frags w bP oP blP (.ptr bL (oL : Int)) hbP hblP hliveP (by omega) hboundP hvL
  have hback2 : loadOpt W2 (.ptr bL ((oL + 8 : Nat) : Int)) .ptr = some (.ptr bP (oP : Int)) := by
    rw [← hW2]
    exact loadOpt_store_ptr_frags W1 bL (oL + 8) blL1 (.ptr bP (oP : Int)) hbL1 hblL1 hliveL1 (by omega) (by omega) hvP
  have hnext2 : loadOpt W2 (.ptr bP (oP : Int)) .ptr = some (.ptr bL (oL : Int)) := by
    by_cases hbp : bL = bP
    · subst bP
      have hoff := hsep rfl
      subst oP
      have hqb : oL + 8 ≤ blL1.cells.size := by omega
      have hframe := loadOpt_store_ptr_frags_frame_same W1 bL (oL + 8) blL1 (.ptr bL (oL : Int)) oL .ptr
        hbL1 hblL1 hliveL1 (by omega) (by omega) hvP (by simpa [Ty.size] using hqb) (Or.inl (by simp [Ty.size]))
      rw [← hW2]
      exact hframe.trans hnext1
    · rw [← hW2]
      exact (loadOpt_store_ptr_frags_other W1 bL (oL + 8) blL1 (.ptr bP (oP : Int))
        hbL1 hblL1 hliveL1 (by omega) (by omega) hvP bP oP .ptr (by omega)).trans hnext1
  have hL2 : PtrLiveAt W2 bL oL 24 := by
    rw [← hW2]
    exact store_ptr_ptrLiveAt W1 bL (oL + 8) blL1 (.ptr bP (oP : Int)) bL oL 24 hbL1 hblL1 hliveL1 (by omega) (by omega) hL1copy
  have hP2 : PtrLiveAt W2 bP oP 8 := by
    rw [← hW2]
    exact store_ptr_ptrLiveAt W1 bL (oL + 8) blL1 (.ptr bP (oP : Int)) bP oP 8 hbL1 hblL1 hliveL1 (by omega) (by omega) hP1
  refine ⟨W2, ?_, ?_, hL2, hP2⟩
  · simp only [buildNodes, eval_bind, eval_ptrAdd_ptr']
    simp only [show (oP : Int) + 0 = (oP : Int) by omega]
    rw [h1]
    dsimp only
    simp only [show (oL : Int) + 8 = ((oL + 8 : Nat) : Int) by omega]
    rw [h2]
    rfl
  · exact NodesRep.empty hnext2 hback2

end Diff
