import Diff.UndoRefine3

/-!
# The one-node `buildNodes` specification

`buildNodes_nil_general` (part 3) covers the empty tail. This file adds the smallest cons step:
`buildNodes lst prev [t]`. It is the empty tail followed by one allocation and the five stores
(head `next`/`prev`/TU, the old first node's `prev`, and `prev.next`), so it establishes the
head-insertion shape that the general cons case repeats.

The tail's first node is `lst` (the empty representation), so the two link stores are at `lst+8`
and `prev+0`. All proofs are kernel checked; no `sorry`, `admit` or `native_decide`.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

/-- One unfolding step of `buildNodes`, keeping the recursive tail call intact. -/
theorem buildNodes_cons_eq (lst prev : Val) (t : Val) (ts : List Val) :
    buildNodes lst prev (t :: ts) = (do
      let tail ← buildNodes lst prev ts
      let node ← alloc 32 "PTU node"
      store (← ptrAdd node 0) .ptr tail.first
      store (← ptrAdd node 8) .ptr prev
      store (← ptrAdd node 16) .ptr t
      store (← ptrAdd tail.first 8) .ptr node
      store (← ptrAdd prev 0) .ptr node
      pure ⟨node, if tail.nodes.isEmpty then node else tail.last, node :: tail.nodes⟩) := rfl

theorem buildNodes_singleton_general (w : World) (bL oL bP oP bT oT : Nat)
    (hL : PtrLiveAt w bL oL 24) (hP : PtrLiveAt w bP oP 8)
    (hsep : bL = bP → oL = oP) (hbT : bT ≠ 0) :
    ∃ w' n, Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) [.ptr bT oT]) w =
        (.ok ⟨.ptr n 0, .ptr n 0, [.ptr n 0]⟩, w') ∧
      NodesRep w' (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) (.ptr n 0) [.ptr n 0] [.ptr bT oT] ∧
      PtrLiveAt w' bL oL 24 ∧ PtrLiveAt w' bP oP 8 ∧ PtrLiveAt w' n 0 32 ∧
      n ≠ bL ∧ n ≠ bP := by
  have hbL : bL ≠ 0 := by rcases hL with ⟨_, hb, _, _, _⟩; exact hb
  have hbP : bP ≠ 0 := by rcases hP with ⟨_, hb, _, _, _⟩; exact hb
  have hvL : (match (Val.ptr bL (oL : Int)) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := by simp [hbL]
  have hvP : (match (Val.ptr bP (oP : Int)) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := by simp [hbP]
  have hvT : (match (Val.ptr bT oT) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := by simp [hbT]
  obtain ⟨w1, htail, _hrep1, hL1, hP1⟩ :=
    buildNodes_nil_general w bL oL bP oP hL hP hsep
  have hL1copy := hL1
  have hP1copy := hP1
  rcases hL1 with ⟨blL1, hbL1, hblL1, hliveL1, hboundL1⟩
  rcases hP1 with ⟨blP1, hbP1, hblP1, hliveP1, hboundP1⟩
  have hbLlt : bL < w1.mem.size := by
    rcases Array.getElem?_eq_some_iff.mp hblL1 with ⟨h, _⟩; exact h
  have hbPlt : bP < w1.mem.size := by
    rcases Array.getElem?_eq_some_iff.mp hblP1 with ⟨h, _⟩; exact h
  let n := w1.mem.size
  have hn0 : n ≠ 0 := by omega
  have hbLn : bL ≠ n := by omega
  have hbPn : bP ≠ n := by omega
  have hvN : (match (Val.ptr n 0) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := by simp [hn0]
  -- alloc the node
  let blN : Block := { cells := Array.replicate 32 .undef, live := true, what := "PTU node" }
  let W2 : World := { w1 with mem := w1.mem.push blN }
  have h2 : Eval (Cpp.alloc 32 "PTU node") w1 = (.ok (.ptr n 0), W2) := by
    rw [eval_alloc]
  have hblN2 : W2.mem[n]? = some blN := by simp [W2, n, blN]
  have hN2 : PtrLiveAt W2 n 0 32 := ⟨blN, hn0, hblN2, rfl, by simp [blN]⟩
  -- store node.next = lst
  let W3 : World := { W2 with mem := W2.mem.set! n ({ blN with cells := Cpp.setCellsGo blN.cells 0 ((List.range 8).map fun i => Cell.frag (.ptr bL (oL : Int)) i 8) } : Block) }
  have h3 : Eval (Cpp.store (.ptr n 0) .ptr (.ptr bL (oL : Int))) W2 = (.ok (), W3) := by
    change Eval (Cpp.store (.ptr n ((0 : Nat) : Int)) .ptr (.ptr bL (oL : Int))) W2 = (.ok (), W3)
    rw [eval_store_ptr_frags W2 n 0 blN (.ptr bL (oL : Int)) hn0 hblN2 rfl
      (by omega) (by simp [blN]) hvL]
  have hW3 : (Eval (Cpp.store (.ptr n 0) .ptr (.ptr bL (oL : Int))) W2).2 = W3 := by rw [h3]
  have hW2 : (Eval (Cpp.alloc 32 "PTU node") w1).2 = W2 := by rw [h2]
  have hL2 : PtrLiveAt W2 bL oL 24 := by
    rw [← hW2]
    exact PtrLiveAt_alloc w1 32 "PTU node" bL oL 24 hbLlt hL1copy
  have hP2 : PtrLiveAt W2 bP oP 8 := by
    rw [← hW2]
    exact PtrLiveAt_alloc w1 32 "PTU node" bP oP 8 hbPlt hP1copy
  have hN3 : PtrLiveAt W3 n 0 32 := by
    rw [← hW3]
    exact store_ptr_ptrLiveAt W2 n 0 blN (.ptr bL (oL : Int)) n 0 32 hn0 hblN2 rfl
      (by omega) (by simp [blN]) hN2
  have hN3copy := hN3
  rcases hN3 with ⟨blN3, hbN3, hblN3, hliveN3, hboundN3⟩
  have hL3 : PtrLiveAt W3 bL oL 24 := by
    rw [← hW3]
    exact store_ptr_ptrLiveAt W2 n 0 blN (.ptr bL (oL : Int)) bL oL 24 hn0 hblN2 rfl
      (by omega) (by simp [blN]) hL2
  have hP3 : PtrLiveAt W3 bP oP 8 := by
    rw [← hW3]
    exact store_ptr_ptrLiveAt W2 n 0 blN (.ptr bL (oL : Int)) bP oP 8 hn0 hblN2 rfl
      (by omega) (by simp [blN]) hP2
  -- store node.prev = prev
  let W4 : World := { W3 with mem := W3.mem.set! n ({ blN3 with cells := Cpp.setCellsGo blN3.cells 8 ((List.range 8).map fun i => Cell.frag (.ptr bP (oP : Int)) i 8) } : Block) }
  have h4 : Eval (Cpp.store (.ptr n 8) .ptr (.ptr bP (oP : Int))) W3 = (.ok (), W4) := by
    change Eval (Cpp.store (.ptr n ((8 : Nat) : Int)) .ptr (.ptr bP (oP : Int))) W3 = (.ok (), W4)
    rw [eval_store_ptr_frags W3 n 8 blN3 (.ptr bP (oP : Int)) hbN3 hblN3 hliveN3
      (by omega) (by omega) hvP]
  have hW4 : (Eval (Cpp.store (.ptr n 8) .ptr (.ptr bP (oP : Int))) W3).2 = W4 := by rw [h4]
  have hN4 : PtrLiveAt W4 n 0 32 := by
    rw [← hW4]
    exact store_ptr_ptrLiveAt W3 n 8 blN3 (.ptr bP (oP : Int)) n 0 32 hbN3 hblN3 hliveN3
      (by omega) (by omega) hN3copy
  have hL4 : PtrLiveAt W4 bL oL 24 := by
    rw [← hW4]
    exact store_ptr_ptrLiveAt W3 n 8 blN3 (.ptr bP (oP : Int)) bL oL 24 hbN3 hblN3 hliveN3
      (by omega) (by omega) hL3
  have hP4 : PtrLiveAt W4 bP oP 8 := by
    rw [← hW4]
    exact store_ptr_ptrLiveAt W3 n 8 blN3 (.ptr bP (oP : Int)) bP oP 8 hbN3 hblN3 hliveN3
      (by omega) (by omega) hP3
  have hN4copy := hN4
  rcases hN4 with ⟨blN4, hbN4, hblN4, hliveN4, hboundN4⟩
  -- store node.TU = t
  let W5 : World := { W4 with mem := W4.mem.set! n ({ blN4 with cells := Cpp.setCellsGo blN4.cells 16 ((List.range 8).map fun i => Cell.frag (.ptr bT oT) i 8) } : Block) }
  have h5 : Eval (Cpp.store (.ptr n 16) .ptr (.ptr bT oT)) W4 = (.ok (), W5) := by
    change Eval (Cpp.store (.ptr n ((16 : Nat) : Int)) .ptr (.ptr bT oT)) W4 = (.ok (), W5)
    rw [eval_store_ptr_frags W4 n 16 blN4 (.ptr bT oT) hbN4 hblN4 hliveN4
      (by omega) (by omega) hvT]
  have hW5 : (Eval (Cpp.store (.ptr n 16) .ptr (.ptr bT oT)) W4).2 = W5 := by rw [h5]
  have hN5 : PtrLiveAt W5 n 0 32 := by
    rw [← hW5]
    exact store_ptr_ptrLiveAt W4 n 16 blN4 (.ptr bT oT) n 0 32 hbN4 hblN4 hliveN4
      (by omega) (by omega) hN4copy
  have hL5 : PtrLiveAt W5 bL oL 24 := by
    rw [← hW5]
    exact store_ptr_ptrLiveAt W4 n 16 blN4 (.ptr bT oT) bL oL 24 hbN4 hblN4 hliveN4
      (by omega) (by omega) hL4
  have hP5 : PtrLiveAt W5 bP oP 8 := by
    rw [← hW5]
    exact store_ptr_ptrLiveAt W4 n 16 blN4 (.ptr bT oT) bP oP 8 hbN4 hblN4 hliveN4
      (by omega) (by omega) hP4
  have hL5copy := hL5
  rcases hL5 with ⟨blL5, hbL5, hblL5, hliveL5, hboundL5⟩
  -- the old first node's prev = node (here the old first is the sentinel `lst`)
  let W6 : World := { W5 with mem := W5.mem.set! bL ({ blL5 with cells := Cpp.setCellsGo blL5.cells (oL + 8) ((List.range 8).map fun i => Cell.frag (.ptr n 0) i 8) } : Block) }
  have h6 : Eval (Cpp.store (.ptr bL ((oL + 8 : Nat) : Int)) .ptr (.ptr n 0)) W5 =
      (.ok (), W6) := by
    rw [eval_store_ptr_frags W5 bL (oL + 8) blL5 (.ptr n 0) hbL5 hblL5 hliveL5
      (by omega) (by omega) hvN]
  have hW6 : (Eval (Cpp.store (.ptr bL ((oL + 8 : Nat) : Int)) .ptr (.ptr n 0)) W5).2 = W6 := by
    rw [h6]
  have hN6 : PtrLiveAt W6 n 0 32 := by
    rw [← hW6]
    exact store_ptr_ptrLiveAt W5 bL (oL + 8) blL5 (.ptr n 0) n 0 32 hbL5 hblL5 hliveL5
      (by omega) (by omega) hN5
  have hL6 : PtrLiveAt W6 bL oL 24 := by
    rw [← hW6]
    exact store_ptr_ptrLiveAt W5 bL (oL + 8) blL5 (.ptr n 0) bL oL 24 hbL5 hblL5 hliveL5
      (by omega) (by omega) hL5copy
  have hP6 : PtrLiveAt W6 bP oP 8 := by
    rw [← hW6]
    exact store_ptr_ptrLiveAt W5 bL (oL + 8) blL5 (.ptr n 0) bP oP 8 hbL5 hblL5 hliveL5
      (by omega) (by omega) hP5
  have hL6copy := hL6
  have hP6copy := hP6
  rcases hL6 with ⟨blL6, hbL6, hblL6, hliveL6, hboundL6⟩
  rcases hP6 with ⟨blP6, hbP6, hblP6, hliveP6, hboundP6⟩
  -- prev.next = node
  let W7 : World := { W6 with mem := W6.mem.set! bP ({ blP6 with cells := Cpp.setCellsGo blP6.cells oP ((List.range 8).map fun i => Cell.frag (.ptr n 0) i 8) } : Block) }
  have h7 : Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr n 0)) W6 = (.ok (), W7) := by
    rw [eval_store_ptr_frags W6 bP oP blP6 (.ptr n 0) hbP6 hblP6 hliveP6
      (by omega) hboundP6 hvN]
  have hW7 : (Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr n 0)) W6).2 = W7 := by rw [h7]
  have hN7 : PtrLiveAt W7 n 0 32 := by
    rw [← hW7]
    exact store_ptr_ptrLiveAt W6 bP oP blP6 (.ptr n 0) n 0 32 hbP6 hblP6 hliveP6
      (by omega) hboundP6 hN6
  have hL7 : PtrLiveAt W7 bL oL 24 := by
    rw [← hW7]
    exact store_ptr_ptrLiveAt W6 bP oP blP6 (.ptr n 0) bL oL 24 hbP6 hblP6 hliveP6
      (by omega) hboundP6 hL6copy
  have hP7 : PtrLiveAt W7 bP oP 8 := by
    rw [← hW7]
    exact store_ptr_ptrLiveAt W6 bP oP blP6 (.ptr n 0) bP oP 8 hbP6 hblP6 hliveP6
      (by omega) hboundP6 hP6copy
  -- the five loads of the one-node representation
  have hnext3 : loadOpt W3 (.ptr n 0) .ptr = some (.ptr bL (oL : Int)) := by
    rw [← hW3]
    exact loadOpt_store_ptr_frags W2 n 0 blN (.ptr bL (oL : Int)) hn0 hblN2 rfl
      (by omega) (by simp [blN]) hvL
  have hnext4 : loadOpt W4 (.ptr n 0) .ptr = some (.ptr bL (oL : Int)) := by
    rw [← hW4]
    exact loadOpt_store_ptr_frags_frame_same W3 n 8 blN3 (.ptr bP (oP : Int)) 0 .ptr
      hbN3 hblN3 hliveN3 (by omega) (by omega) hvP
      (by have h := hboundN3; simp [Ty.size] at h ⊢; omega) (Or.inl (by simp [Ty.size])) |>.trans hnext3
  have hnext5 : loadOpt W5 (.ptr n 0) .ptr = some (.ptr bL (oL : Int)) := by
    rw [← hW5]
    exact loadOpt_store_ptr_frags_frame_same W4 n 16 blN4 (.ptr bT oT) 0 .ptr
      hbN4 hblN4 hliveN4 (by omega) (by omega) hvT
      (by have h := hboundN4; simp [Ty.size] at h ⊢; omega) (Or.inl (by simp [Ty.size])) |>.trans hnext4
  have hnext6 : loadOpt W6 (.ptr n 0) .ptr = some (.ptr bL (oL : Int)) := by
    rw [← hW6]
    exact loadOpt_store_ptr_frags_other W5 bL (oL + 8) blL5 (.ptr n 0)
      hbL5 hblL5 hliveL5 (by omega) (by omega) hvN n 0 .ptr (Ne.symm hbLn) |>.trans hnext5
  have hnext7 : loadOpt W7 (.ptr n 0) .ptr = some (.ptr bL (oL : Int)) := by
    rw [← hW7]
    exact loadOpt_store_ptr_frags_other W6 bP oP blP6 (.ptr n 0)
      hbP6 hblP6 hliveP6 (by omega) hboundP6 hvN n 0 .ptr (Ne.symm hbPn) |>.trans hnext6
  have hn4 : loadOpt W4 (.ptr n 8) .ptr = some (.ptr bP (oP : Int)) := by
    rw [← hW4]
    exact loadOpt_store_ptr_frags W3 n 8 blN3 (.ptr bP (oP : Int)) hbN3 hblN3 hliveN3
      (by omega) (by omega) hvP
  have hn5 : loadOpt W5 (.ptr n 8) .ptr = some (.ptr bP (oP : Int)) := by
    rw [← hW5]
    exact loadOpt_store_ptr_frags_frame_same W4 n 16 blN4 (.ptr bT oT) 8 .ptr
      hbN4 hblN4 hliveN4 (by omega) (by omega) hvT
      (by have h := hboundN4; simp [Ty.size] at h ⊢; omega) (Or.inl (by simp [Ty.size])) |>.trans hn4
  have hn6 : loadOpt W6 (.ptr n 8) .ptr = some (.ptr bP (oP : Int)) := by
    rw [← hW6]
    exact loadOpt_store_ptr_frags_other W5 bL (oL + 8) blL5 (.ptr n 0)
      hbL5 hblL5 hliveL5 (by omega) (by omega) hvN n 8 .ptr (Ne.symm hbLn) |>.trans hn5
  have hn7 : loadOpt W7 (.ptr n 8) .ptr = some (.ptr bP (oP : Int)) := by
    rw [← hW7]
    exact loadOpt_store_ptr_frags_other W6 bP oP blP6 (.ptr n 0)
      hbP6 hblP6 hliveP6 (by omega) hboundP6 hvN n 8 .ptr (Ne.symm hbPn) |>.trans hn6
  have htu5 : loadOpt W5 (.ptr n 16) .ptr = some (.ptr bT oT) := by
    rw [← hW5]
    exact loadOpt_store_ptr_frags W4 n 16 blN4 (.ptr bT oT) hbN4 hblN4 hliveN4
      (by omega) (by omega) hvT
  have htu6 : loadOpt W6 (.ptr n 16) .ptr = some (.ptr bT oT) := by
    rw [← hW6]
    exact loadOpt_store_ptr_frags_other W5 bL (oL + 8) blL5 (.ptr n 0)
      hbL5 hblL5 hliveL5 (by omega) (by omega) hvN n 16 .ptr (Ne.symm hbLn) |>.trans htu5
  have htu7 : loadOpt W7 (.ptr n 16) .ptr = some (normPtr (.ptr bT oT)) := by
    rw [← hW7]
    have h := (loadOpt_store_ptr_frags_other W6 bP oP blP6 (.ptr n 0)
      hbP6 hblP6 hliveP6 (by omega) hboundP6 hvN n 16 .ptr (Ne.symm hbPn)).trans htu6
    simpa [normPtr, hbT] using h
  have hback6 : loadOpt W6 (vAdd (.ptr bL (oL : Int)) 8) .ptr = some (.ptr n 0) := by
    have hq : vAdd (.ptr bL (oL : Int)) 8 = .ptr bL ((oL + 8 : Nat) : Int) := by
      simp only [vAdd]; congr 1
    rw [hq, ← hW6]
    exact loadOpt_store_ptr_frags W5 bL (oL + 8) blL5 (.ptr n 0) hbL5 hblL5 hliveL5
      (by omega) (by omega) hvN
  have hback7 : loadOpt W7 (vAdd (.ptr bL (oL : Int)) 8) .ptr = some (.ptr n 0) := by
    by_cases hbp : bL = bP
    · subst bP
      have hoff : oL = oP := hsep rfl
      subst oP
      have hqb : (oL + 8) + 8 ≤ blP6.cells.size := by
        have hblEq : blP6 = blL6 := by
          rw [hblP6] at hblL6
          exact Option.some.inj hblL6
        rw [hblEq]
        omega
      have hdisj : (oL + 8) + Ty.ptr.size ≤ oL ∨ oL + 8 ≤ oL + 8 := Or.inr (by simp [Ty.size])
      rw [← hW7]
      exact (loadOpt_store_ptr_frags_frame_same W6 bL oL blP6 (.ptr n 0) (oL + 8) .ptr
        hbP6 hblP6 hliveP6 (by omega) hboundP6 hvN hqb hdisj).trans hback6
    · rw [← hW7]
      exact (loadOpt_store_ptr_frags_other W6 bP oP blP6 (.ptr n 0)
        hbP6 hblP6 hliveP6 (by omega) hboundP6 hvN bL (oL + 8) .ptr (by omega)).trans hback6
  have hprev7 : loadOpt W7 (vAdd (.ptr bP (oP : Int)) 0) .ptr = some (.ptr n 0) := by
    rw [← hW7]
    exact loadOpt_store_ptr_frags W6 bP oP blP6 (.ptr n 0) hbP6 hblP6 hliveP6
      (by omega) hboundP6 hvN
  refine ⟨W7, n, ?_, ?_, hL7, hP7, hN7, Ne.symm hbLn, Ne.symm hbPn⟩
  · rw [buildNodes_cons_eq]
    simp only [eval_bind, eval_ptrAdd_ptr']
    rw [htail]
    dsimp only
    rw [h2]
    dsimp only
    simp only [eval_bind, eval_ptrAdd_ptr', Int.zero_add]
    rw [h3]
    dsimp only
    rw [h4]
    dsimp only
    rw [h5]
    dsimp only
    rw [show (oL : Int) + 8 = ((oL + 8 : Nat) : Int) by omega]
    rw [h6]
    dsimp only
    rw [show (oP : Int) + 0 = (oP : Int) by omega]
    rw [h7]
    simp
  · exact NodesRep.singleton hprev7 hn7 htu7 hnext7 hback7

end Diff
