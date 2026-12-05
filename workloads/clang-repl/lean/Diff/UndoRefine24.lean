import Diff.UndoRefine23

namespace Diff
open Cpp Gen

set_option maxHeartbeats 32000000

theorem unhook_PtrLiveAt_other (w : World) (node prev next : Val)
    (bNode oNode bP oP bN oN : Nat)
    (hnodeShape : node = .ptr bNode (oNode : Int))
    (hprevShape : prev = .ptr bP (oP : Int))
    (hnextShape : next = .ptr bN (oN : Int))
    (hprev : loadOpt w (vAdd node 8) .ptr = some prev)
    (hnext : loadOpt w node .ptr = some next)
    (hprevLive : PtrLiveAt w bP oP 8)
    (hnextLive : PtrLiveAt w bN oN 16)
    (b : Nat) (hbP : b ≠ bP) (hbN : b ≠ bN)
    (h : PtrLiveAt w b 0 32) :
    PtrLiveAt (Eval (unhook node) w).2 b 0 32 := by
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
  simp only [unhook, eval_bind, eval_ptrAdd_ptr']
  rw [eval_load_ptr_of_loadOpt w (.ptr bNode ((oNode : Int) + 8)) (.ptr bP (oP : Int)) hprev']
  dsimp only
  rw [eval_load_ptr_of_loadOpt w (.ptr bNode (oNode : Int)) (.ptr bN (oN : Int)) hnext']
  dsimp only
  let W1 : World := { w with mem := w.mem.set! bP ({ blP with cells := Cpp.setCellsGo blP.cells oP ((List.range 8).map fun i => Cell.frag (.ptr bN (oN : Int)) i 8) } : Block) }
  have h1 : Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr bN (oN : Int))) w = (.ok (), W1) := by
    rw [eval_store_ptr_frags w bP oP blP (.ptr bN (oN : Int)) hbP hblP hliveP
      (by omega) (by omega) hvN]
  have hW1 : (Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr bN (oN : Int))) w).2 = W1 := by
    rw [h1]
  have hlive1 : PtrLiveAt W1 b 0 32 := by
    rw [← hW1]
    exact store_ptr_ptrLiveAt w bP oP blP (.ptr bN (oN : Int)) b 0 32 hbP hblP hliveP
      (by omega) (by omega) h
  have hN1 : PtrLiveAt W1 bN oN 16 := by
    rw [← hW1]
    exact store_ptr_ptrLiveAt w bP oP blP (.ptr bN (oN : Int)) bN oN 16 hbP hblP hliveP
      (by omega) (by omega) hnextLiveCopy
  rcases hN1 with ⟨blN1, hbN1, hblN1, hliveN1, hboundN1⟩
  let W2 : World := { W1 with mem := W1.mem.set! bN ({ blN1 with cells := Cpp.setCellsGo blN1.cells (oN + 8) ((List.range 8).map fun i => Cell.frag (.ptr bP (oP : Int)) i 8) } : Block) }
  have h2 : Eval (Cpp.store (.ptr bN ((oN + 8 : Nat) : Int)) .ptr (.ptr bP (oP : Int))) W1 =
      (.ok (), W2) := by
    rw [eval_store_ptr_frags W1 bN (oN + 8) blN1 (.ptr bP (oP : Int)) hbN1 hblN1 hliveN1
      (by omega) (by omega) hvP]
  have hW2 : (Eval (Cpp.store (.ptr bN ((oN + 8 : Nat) : Int)) .ptr (.ptr bP (oP : Int))) W1).2 =
      W2 := by rw [h2]
  have hlive2 : PtrLiveAt W2 b 0 32 := by
    rw [← hW2]
    exact store_ptr_ptrLiveAt W1 bN (oN + 8) blN1 (.ptr bP (oP : Int)) b 0 32 hbN1 hblN1 hliveN1
      (by omega) (by omega) hlive1
  rw [h1]
  dsimp only
  simp only [eval_bind, eval_ptrAdd_ptr']
  rw [show (oN : Int) + 8 = ((oN + 8 : Nat) : Int) by omega]
  rw [h2]
  exact hlive2

end Diff
