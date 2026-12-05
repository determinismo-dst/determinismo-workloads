import Diff.UndoRefine20

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

/-- The size field store at `lst+16` (as in `_M_dec_size`) preserves the list spine. -/
theorem NodesRep_size_store (w : World) (bL oL : Nat) (bl : Block) (n : Int)
    (hbL : bL ≠ 0) (hbl : w.mem[bL]? = some bl) (hlive : bl.live = true)
    (hbound : oL + 24 ≤ bl.cells.size)
    {last : Val} {nodes tus : List Val}
    (h : NodesRep w (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) last nodes tus)
    (hnodes : ∀ m ∈ nodes, ∃ b, m = .ptr b 0 ∧ PtrLiveAt w b 0 32 ∧ b ≠ bL) :
    NodesRep (Eval (Cpp.store (.ptr bL ((oL + 16 : Nat) : Int)) (.int 8 false)
      (.int n)) w).2 (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) last nodes tus := by
  refine NodesRep_frame_size w bL oL bl n hbL hbl hlive hbound h
    ⟨bL, oL, rfl⟩ ?_ ?_ hnodes
  · intro bP oP hp
    injection hp with hb ho
    subst hb
    have ho' : oP = oL := by omega
    subst ho'
    exact Or.inr (Or.inl (by omega))
  · intro bP oP hp
    injection hp with hb ho
    have ho' : oP = oL := by omega
    subst ho'
    omega

end Diff
