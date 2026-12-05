import Diff.UndoRefine6

/-!
# `buildList` links: sentinel stores + `buildNodes` produce a spine

`buildList` is: `lst.next = lst`, `lst.prev = lst`, `buildNodes lst lst tus`, then the size at
`+16`. This file proves the link part (everything except the final integer size store) using
`buildNodes_spine`. The size store is a `NodesRep` frame at `lst+16`.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem buildList_links_spine (w : World) (bL oL : Nat) (tus : List Val)
    (hL : PtrLiveAt w bL oL 24)
    (htus : ∀ t ∈ tus, ∃ b o : Nat, t = .ptr b (o : Int) ∧ b ≠ 0) :
    ∃ w' last nodes,
      Eval (do
        store (.ptr bL (oL : Int)) .ptr (.ptr bL (oL : Int))
        store (← ptrAdd (.ptr bL (oL : Int)) 8) .ptr (.ptr bL (oL : Int))
        let _ ← buildNodes (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) tus
        pure ()) w = (.ok (), w') ∧
      Spine w' bL oL bL oL last nodes tus := by
  have hbL : bL ≠ 0 := by rcases hL with ⟨_, hb, _, _, _⟩; exact hb
  have hvL : (match (Val.ptr bL (oL : Int)) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := by simp [hbL]
  have hLcopy := hL
  rcases hL with ⟨bl0, hb0, hbl0, hlive0, hbound0⟩
  let W1 : World := { w with mem := w.mem.set! bL ({ bl0 with cells := Cpp.setCellsGo bl0.cells oL ((List.range 8).map fun i => Cell.frag (.ptr bL (oL : Int)) i 8) } : Block) }
  have h1 : Eval (Cpp.store (.ptr bL (oL : Int)) .ptr (.ptr bL (oL : Int))) w = (.ok (), W1) := by
    rw [eval_store_ptr_frags w bL oL bl0 (.ptr bL (oL : Int)) hbL hbl0 hlive0
      (by omega) (by omega) hvL]
  have hW1 : (Eval (Cpp.store (.ptr bL (oL : Int)) .ptr (.ptr bL (oL : Int))) w).2 = W1 := by
    rw [h1]
  have hL1 : PtrLiveAt W1 bL oL 24 := by
    rw [← hW1]
    exact store_ptr_ptrLiveAt w bL oL bl0 (.ptr bL (oL : Int)) bL oL 24 hbL hbl0 hlive0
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
  have hL2 : PtrLiveAt W2 bL oL 24 := by
    rw [← hW2]
    exact store_ptr_ptrLiveAt W1 bL (oL + 8) bl1 (.ptr bL (oL : Int)) bL oL 24 hb1 hbl1 hlive1
      (by omega) (by omega) hL1copy
  have hL2_8 : PtrLiveAt W2 bL oL 8 := by
    rcases hL2 with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  obtain ⟨w', first, last, nodes, hbuild, _hfirst, spine⟩ :=
    buildNodes_spine W2 bL oL bL oL (fun _ => rfl) hL2 hL2_8 tus htus
  refine ⟨w', last, nodes, ?_, spine⟩
  simp only [eval_bind, eval_ptrAdd_ptr']
  rw [h1]
  dsimp only
  rw [show (oL : Int) + 8 = ((oL + 8 : Nat) : Int) by omega]
  rw [h2]
  dsimp only
  rw [hbuild]
  simp

end Diff
