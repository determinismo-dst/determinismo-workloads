import Diff.UndoRefine26

namespace Diff
open Cpp Gen

set_option maxHeartbeats 32000000

theorem erase_sem (w : World) (bL oL bN : Nat) (L : Val)
    (hL : PtrLiveAt w bL oL 24) (hLshape : L = .ptr bL (oL : Int))
    (lastNode : Val) (hnShape : lastNode = .ptr bN 0)
    (hLastLive : PtrLiveAt w bN 0 32) (hNneL : bN ≠ bL) (t : Val) (n : Int)
    (pre ts : List Val)
    (hpreLive : ∀ x ∈ pre, ∃ b, x = .ptr b 0 ∧ PtrLiveAt w b 0 32 ∧ b ≠ bL)
    (hnodup : pre.Nodup)
    (hLastNePre : ∀ x ∈ pre, ∀ b, x = .ptr b 0 → b ≠ bN)
    (h : NodesRep w L L lastNode (pre ++ [lastNode]) (ts ++ [t])) :
    ∃ w', Eval (do
        store (← ptrAdd L 16) (.int 8 false) (.int n)
        unhook lastNode
        free (.ptr bN 0)) w = (.ok (), w') ∧
      NodesRep w' L L (lastOr L pre) pre ts := by
  have hLcopy := hL
  subst hLshape
  obtain ⟨w2, he, hrep2, hLast2⟩ :=
    erase_unhook_sem_live w bL oL bN (.ptr bL (oL : Int)) hLcopy rfl lastNode hnShape
      hLastLive hNneL t n pre ts hpreLive hnodup hLastNePre h
  rcases hLast2 with ⟨bl2, hbN2, hbl2, hlive2, hbound2⟩
  let w3 : World := { w2 with mem := w2.mem.set! bN { bl2 with live := false } }
  have hfree : Eval (free (.ptr bN 0)) w2 = (.ok (), w3) := by
    rw [eval_free_ptr w2 bN bl2 hbN2 hbl2 hlive2]
  have hother : ∀ p, (p = (.ptr bL (oL : Int)) ∨ p = (.ptr bL (oL : Int)) ∨ p ∈ pre) →
      ∀ bp op, p = .ptr bp (op : Int) → bp ≠ bN := by
    intro p hp bp op hshape
    rcases hp with hp | hp | hp
    · subst hp
      injection hshape with hb _
      subst hb
      exact Ne.symm hNneL
    · subst hp
      injection hshape with hb _
      subst hb
      exact Ne.symm hNneL
    · obtain ⟨b, hb, _, _⟩ := hpreLive p hp
      rw [hb] at hshape
      injection hshape with hb' _
      subst hb'
      exact hLastNePre p hp b hb
  have hrep3raw : NodesRep (Eval (free (.ptr bN 0)) w2).2 (.ptr bL (oL : Int))
      (.ptr bL (oL : Int)) (lastOr (.ptr bL (oL : Int)) pre) pre ts :=
    NodesRep_free_other w2 bN bl2 hbN2 hbl2 hlive2 hrep2 hother
  have hw3 : (Eval (free (.ptr bN 0)) w2).2 = w3 := by rw [hfree]
  have hrep3 : NodesRep w3 (.ptr bL (oL : Int)) (.ptr bL (oL : Int))
      (lastOr (.ptr bL (oL : Int)) pre) pre ts := by
    rw [hw3] at hrep3raw
    exact hrep3raw
  refine ⟨w3, ?_, hrep3⟩
  have hdo : (do
      store (← ptrAdd (.ptr bL (oL : Int)) 16) (.int 8 false) (.int n)
      unhook lastNode
      free (.ptr bN 0)) =
      ((do
        store (← ptrAdd (.ptr bL (oL : Int)) 16) (.int 8 false) (.int n)
        unhook lastNode) >>= fun _ => free (.ptr bN 0)) := by
    simp only [bind_assoc]
  rw [hdo]
  rw [eval_bind, he]
  dsimp only
  rw [hfree]

end Diff
