import Diff.UndoRefine25

namespace Diff
open Cpp Gen

set_option maxHeartbeats 32000000

theorem erase_unhook_sem_live (w : World) (bL oL bN : Nat) (L : Val)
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
        unhook lastNode) w = (.ok (), w') ∧
      NodesRep w' (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) (lastOr (.ptr bL (oL : Int)) pre) pre ts ∧
      PtrLiveAt w' bN 0 32 := by
  have hLcopy := hL
  subst hLshape
  rcases hL with ⟨bl, hbL, hbl, hlive, hbound⟩
  let w1 : World := { w with mem := w.mem.set! bL ({ bl with cells := Cpp.setCellsGo bl.cells (oL + 16) (Cpp.bytesOf 8 n) } : Block) }
  have hsize : Eval (Cpp.store (.ptr bL ((oL + 16 : Nat) : Int)) (.int 8 false)
      (.int n)) w = (.ok (), w1) := by
    rw [eval_store_int w bL (oL + 16) bl 8 false n hbL hbl hlive (by omega) (by omega)]
  have hW1 : (Eval (Cpp.store (.ptr bL ((oL + 16 : Nat) : Int)) (.int 8 false)
      (.int n)) w).2 = w1 := by rw [hsize]
  have hL1 : PtrLiveAt w1 bL oL 24 := by
    rw [← hW1]
    exact store_int_ptrLiveAt w bL (oL + 16) bl 8 false n hbL hbl hlive
      (by omega) (by omega) bL oL 24 hLcopy
  have hLast1 : PtrLiveAt w1 bN 0 32 := by
    rw [← hW1]
    exact store_int_ptrLiveAt w bL (oL + 16) bl 8 false n hbL hbl hlive
      (by omega) (by omega) bN 0 32 hLastLive
  have hpreLive1 : ∀ x ∈ pre, ∃ b, x = .ptr b 0 ∧ PtrLiveAt w1 b 0 32 ∧ b ≠ bL := by
    intro x hx
    obtain ⟨b, hb, hlivex, hbne⟩ := hpreLive x hx
    exact ⟨b, hb, by
      rw [← hW1]
      exact store_int_ptrLiveAt w bL (oL + 16) bl 8 false n hbL hbl hlive
        (by omega) (by omega) b 0 32 hlivex, hbne⟩
  have hrep1 : NodesRep w1 (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) lastNode (pre ++ [lastNode]) (ts ++ [t]) := by
    rw [← hW1]
    exact NodesRep_size_store w bL oL bl n hbL hbl hlive hbound h (fun m hm => by
      rcases List.mem_append.mp hm with hm' | hm'
      · exact hpreLive m hm'
      · have hmLast : m = lastNode := by simpa using hm'
        subst hmLast
        exact ⟨bN, hnShape, hLastLive, hNneL⟩)
  obtain ⟨w', he, hrep⟩ :=
    unhook_snoc_sentinel w1 bL oL (.ptr bL (oL : Int)) hL1 rfl lastNode bN hnShape hLast1 t
      pre ts hpreLive1 hnodup hrep1
  have hL1_8 : PtrLiveAt w1 bL oL 8 := by
    rcases hL1 with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  have hL1_16 : PtrLiveAt w1 bL oL 16 := by
    rcases hL1 with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  obtain ⟨P, bP', oP', hPshape, hPload, hPlive, hPnext, hPmem⟩ :=
    NodesRep.lastLinks_any w1 (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) lastNode
      (pre ++ [lastNode]) (ts ++ [t]) bL oL hrep1 (by simp) rfl (by omega) hL1_8
      (fun x hx => by
        rcases List.mem_append.mp hx with hx' | hx'
        · obtain ⟨b, hb, hlivex, _⟩ := hpreLive1 x hx'
          exact ⟨b, hb, hlivex⟩
        · have hxlast : x = lastNode := by simpa using hx'
          subst hxlast
          exact ⟨bN, hnShape, hLast1⟩)
  rw [dropLast_append_singleton] at hPmem
  have hOffP : 0 ≤ oP' := by
    rcases hPmem with hPprev | hPmem
    · rw [hPprev] at hPshape
      injection hPshape with _ ho
      omega
    · obtain ⟨b, hb, _, _⟩ := hpreLive1 P hPmem
      rw [hPshape] at hb
      injection hb with _ ho
      rw [ho]; omega
  have hPneN : bP' ≠ bN := by
    rcases hPmem with hPprev | hPmem
    · rw [hPprev] at hPshape
      injection hPshape with hb _
      subst hb
      exact Ne.symm hNneL
    · obtain ⟨b, hb, _, _⟩ := hpreLive1 P hPmem
      have hb0 : P = .ptr b 0 := hb
      rw [hPshape] at hb
      injection hb with hb' _
      rw [hb']
      exact hLastNePre P hPmem b hb0
  have hcast : (oP'.toNat : Int) = oP' := by omega
  have hPshapeNat : P = .ptr bP' ((oP'.toNat : Int)) := by
    rw [hPshape, hcast]
  have hLast2 : PtrLiveAt w' bN 0 32 := by
    have hframe := unhook_PtrLiveAt_other w1 lastNode P (.ptr bL (oL : Int))
      bN 0 bP' oP'.toNat bL oL hnShape hPshapeNat rfl hPload
      (by simpa [vAdd, hnShape] using hPnext) hPlive hL1_16 bN
      (Ne.symm hPneN) hNneL hLast1
    have hw' : w' = (Eval (unhook lastNode) w1).2 := by rw [he]
    rw [hw']
    exact hframe
  refine ⟨w', ?_, hrep, hLast2⟩
  simp only [eval_bind, eval_ptrAdd_ptr', vAdd]
  rw [show (oL : Int) + 16 = ((oL + 16 : Nat) : Int) by omega]
  rw [hsize]
  dsimp only
  exact he

theorem lastOr_mem_or (d : Val) (l : List Val) : lastOr d l = d ∨ lastOr d l ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    cases xs with
    | nil => exact Or.inr (by simp [lastOr])
    | cons y ys =>
      change lastOr d (y :: ys) = d ∨ lastOr d (y :: ys) ∈ x :: y :: ys
      rcases ih with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem x h)

end Diff