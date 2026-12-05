import Diff.UndoRefine19

namespace Diff
open Cpp Gen

set_option maxHeartbeats 32000000

theorem undoExt_unhook_sentinel (call : String → List Val → M Val)
    (w : World) (bL oL : Nat) (L : Val)
    (hL : PtrLiveAt w bL oL 24) (hLshape : L = .ptr bL (oL : Int))
    (lastNode : Val) (bN : Nat) (hnShape : lastNode = .ptr bN 0)
    (hLastLive : PtrLiveAt w bN 0 32) (t : Val)
    (pre ts : List Val)
    (hpreLive : ∀ x ∈ pre, ∃ b, x = .ptr b 0 ∧ PtrLiveAt w b 0 32 ∧ b ≠ bL)
    (hnodup : pre.Nodup)
    (h : NodesRep w L L lastNode (pre ++ [lastNode]) (ts ++ [t])) :
    ∃ w', Eval (undoExt call "_ZNSt8__detail15_List_node_base9_M_unhookEv" [lastNode]) w =
        (.ok .unit, w') ∧
      NodesRep w' L L (lastOr L pre) pre ts := by
  let wr : World := (Eval (recordExt "_ZNSt8__detail15_List_node_base9_M_unhookEv") w).2
  have hmem : wr.mem = w.mem := by simp [wr, recordExt]
  have hLr : PtrLiveAt wr bL oL 24 := PtrLiveAt_mem_congr w wr bL oL 24 hL hmem
  have hLastr : PtrLiveAt wr bN 0 32 := PtrLiveAt_mem_congr w wr bN 0 32 hLastLive hmem
  have hprer : ∀ x ∈ pre, ∃ b, x = .ptr b 0 ∧ PtrLiveAt wr b 0 32 ∧ b ≠ bL := by
    intro x hx
    obtain ⟨b, hb, hlive, hbne⟩ := hpreLive x hx
    exact ⟨b, hb, PtrLiveAt_mem_congr w wr b 0 32 hlive hmem, hbne⟩
  have hr : NodesRep wr L L lastNode (pre ++ [lastNode]) (ts ++ [t]) :=
    NodesRep_mem_congr w wr L L lastNode (pre ++ [lastNode]) (ts ++ [t]) h hmem
  obtain ⟨w', he, hrep⟩ :=
    unhook_snoc_sentinel wr bL oL L hLr hLshape lastNode bN hnShape hLastr t
      pre ts hprer hnodup hr
  refine ⟨w', ?_, hrep⟩
  change Eval (do unhook lastNode; pure (Val.unit)) wr = (.ok (Val.unit), w')
  rw [eval_bind, he]
  rfl

end Diff