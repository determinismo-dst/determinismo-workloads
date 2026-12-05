import Diff.UndoRefine15

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem NodesRep.lastLinks (w : World) (L prev last : Val) (nodes tus : List Val)
    (bP0 : Nat)
    (h : NodesRep w L prev last nodes tus) (hne : nodes ≠ [])
    (hprevShape : prev = .ptr bP0 0)
    (hprevLive : PtrLiveAt w bP0 0 8)
    (hnodesLive : ∀ n ∈ nodes, ∃ b, n = .ptr b 0 ∧ PtrLiveAt w b 0 32) :
    ∃ (P : Val) (bP : Nat), P = .ptr bP 0 ∧
      loadOpt w (vAdd last 8) .ptr = some P ∧ PtrLiveAt w bP 0 8 ∧
      loadOpt w (vAdd last 0) .ptr = some L ∧
      (P = prev ∨ P ∈ nodes.dropLast) := by
  obtain ⟨P, bP, hP, hprev, hlive, hmem⟩ :=
    NodesRep.lastPrev w L prev last nodes tus bP0 h hne hprevShape hprevLive hnodesLive
  exact ⟨P, bP, hP, hprev, hlive, NodesRep.lastNext w L prev last nodes tus h hne, hmem⟩

end Diff
