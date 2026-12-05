import Diff.UndoRefine15

/-!
# The last node's two unhook loads

`unhook lastNode` reads `lastNode.prev` and `lastNode.next`. For a nonempty spine these are the
predecessor `P` (with its membership fact) and the sentinel `L`. This packages `lastPrev` and
`lastNext` as the single interface used by the snoc induction.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem NodesRep.lastLinks (w : World) (L prev last : Val) (nodes tus : List Val)
    (bP0 oP0 : Nat)
    (h : NodesRep w L prev last nodes tus) (hne : nodes ≠ [])
    (hprevShape : prev = .ptr bP0 (oP0 : Int))
    (hprevLive : PtrLiveAt w bP0 oP0 8)
    (hnodesLive : ∀ n ∈ nodes, ∃ b, n = .ptr b 0 ∧ PtrLiveAt w b 0 32) :
    ∃ (P : Val) (bP oP : Nat), P = .ptr bP (oP : Int) ∧
      loadOpt w (vAdd last 8) .ptr = some P ∧ PtrLiveAt w bP oP 8 ∧
      loadOpt w (vAdd last 0) .ptr = some L ∧
      (P = prev ∨ P ∈ nodes) := by
  obtain ⟨P, bP, oP, hP, hprev, hlive, hmem⟩ :=
    NodesRep.lastPrev w L prev last nodes tus bP0 oP0 h hne hprevShape hprevLive hnodesLive
  exact ⟨P, bP, oP, hP, hprev, hlive, NodesRep.lastNext w L prev last nodes tus h hne, hmem⟩

end Diff
