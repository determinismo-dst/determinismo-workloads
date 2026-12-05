import Diff.UndoRefine4

/-!
# Head insertion over a nonempty tail

`buildNodes_singleton_general` covers an empty tail. This file inserts a new head before an
already built, nonempty tail: given `NodesRep w lst prev last ((.ptr bN 0) :: ns) (t0 :: ts)` and that the
tail spine is live and block-distinct, allocate a node, store its three fields, link it before
`(.ptr bN 0)`, and relink `prev.next`. The result is
`NodesRep w' lst prev node (node :: (.ptr bN 0) :: ns) ((.ptr bT oT) :: t0 :: ts)`.

The tail representation is rebuilt rather than framed through the relink: `(.ptr bN 0)`'s `prev` changes
from `prev` to `node`, and `prev.next` changes to `node`, exactly the two links of the new head.
All proofs are kernel checked; no `sorry`, `admit` or `native_decide`.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

/-- The insertion continuation of `buildNodes` (the body after the tail call). -/
def insertHead (N P t : Val) (last : Val) (ns : List Val) : M Built := do
  let node ← alloc 32 "PTU node"
  store (← ptrAdd node 0) .ptr N
  store (← ptrAdd node 8) .ptr P
  store (← ptrAdd node 16) .ptr t
  store (← ptrAdd N 8) .ptr node
  store (← ptrAdd P 0) .ptr node
  pure ⟨node, last, node :: N :: ns⟩

theorem val_ptr_shape {b o : Nat} (hb : b ≠ 0) :
    (match (Val.ptr b o) with | .ptr 0 _ => False | .int _ => False | _ => True) := by
  simp [hb]

theorem NodesRep.cons {w : World} {lst prev last n t : Val} {ns ts : List Val}
    (hprev : loadOpt w (vAdd prev 0) .ptr = some n)
    (hn : loadOpt w (vAdd n 8) .ptr = some prev)
    (htu : loadOpt w (vAdd n 16) .ptr = some (normPtr t))
    (htail : NodesRep w lst n last ns ts) :
    NodesRep w lst prev last (n :: ns) (t :: ts) :=
  ⟨hprev, hn, htu, htail⟩

theorem buildNodes_head_nonempty
    (w : World) (bL oL bP oP bN : Nat)
    (last : Val) (ns ts : List Val) (bT oT : Nat) (t0 : Val)
    (hbT : bT ≠ 0)
    (hrep : NodesRep w (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) last
      ((.ptr bN 0) :: ns) (t0 :: ts))
    (hL : PtrLiveAt w bL oL 24)
    (hP : PtrLiveAt w bP oP 8)
    (hNlive : PtrLiveAt w bN 0 32)
    (hLN : bL ≠ bN) (hPN : bP ≠ bN)
    (haddr : bP = bL → oP = oL)
    (hns : ∀ x ∈ ns, ∃ b, x = .ptr b 0 ∧ PtrLiveAt w b 0 32 ∧
      b ≠ bL ∧ b ≠ bP ∧ b ≠ bN) :
    ∃ w' m, Eval (insertHead (.ptr bN 0) (.ptr bP (oP : Int)) (.ptr bT oT) last ns) w =
        (.ok ⟨.ptr m 0, last, .ptr m 0 :: (.ptr bN 0) :: ns⟩, w') ∧
      NodesRep w' (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) last
        (.ptr m 0 :: (.ptr bN 0) :: ns) ((.ptr bT oT) :: t0 :: ts) ∧
      PtrLiveAt w' bL oL 24 ∧ PtrLiveAt w' bP oP 8 ∧
      PtrLiveAt w' bN 0 32 ∧ PtrLiveAt w' m 0 32 ∧
      m ≠ bL ∧ m ≠ bP ∧ m = w.mem.size ∧
      (∀ x ∈ ns, ∃ b, x = .ptr b 0 ∧ PtrLiveAt w' b 0 32) := by
  have hvN : (match (Val.ptr bN 0) with | .ptr 0 _ => False | .int _ => False | _ => True) := by
    rcases hNlive with ⟨_, hbN, _, _, _⟩
    exact val_ptr_shape (b := bN) (o := 0) hbN
  have hvT : (match (Val.ptr bT oT) with | .ptr 0 _ => False | .int _ => False | _ => True) := by
    exact val_ptr_shape (b := bT) (o := oT) hbT
  have hvP : (match (Val.ptr bP (oP : Int)) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := by
    rcases hP with ⟨_, hbP, _, _, _⟩; simp [hbP]
  have hLcopy := hL
  have hPcopy := hP
  have hNcopy := hNlive
  rcases hL with ⟨blL, hbL, hblL, hliveL, hboundL⟩
  rcases hP with ⟨blP, hbP, hblP, hliveP, hboundP⟩
  rcases hNlive with ⟨blN, hbN, hblN, hliveN, hboundN⟩
  have hbLlt : bL < w.mem.size := by
    rcases Array.getElem?_eq_some_iff.mp hblL with ⟨h, _⟩; exact h
  have hbPlt : bP < w.mem.size := by
    rcases Array.getElem?_eq_some_iff.mp hblP with ⟨h, _⟩; exact h
  have hbNlt : bN < w.mem.size := by
    rcases Array.getElem?_eq_some_iff.mp hblN with ⟨h, _⟩; exact h
  let m := w.mem.size
  have hm0 : m ≠ 0 := by omega
  have hmL : m ≠ bL := by omega
  have hmP : m ≠ bP := by omega
  have hmN : m ≠ bN := by omega
  have hvM : (match (Val.ptr m 0) with
      | .ptr 0 _ => False | .int _ => False | _ => True) := by simp [hm0]
  -- allocate the new head
  let blM : Block := { cells := Array.replicate 32 .undef, live := true, what := "PTU node" }
  let W2 : World := { w with mem := w.mem.push blM }
  have h2 : Eval (Cpp.alloc 32 "PTU node") w = (.ok (.ptr m 0), W2) := by
    rw [eval_alloc]
  have hblM2 : W2.mem[m]? = some blM := by simp [W2, m, blM]
  have hliveM : blM.live = true := rfl
  have hM2 : PtrLiveAt W2 m 0 32 := ⟨blM, hm0, hblM2, hliveM, by simp [blM]⟩
  have hW2 : (Eval (Cpp.alloc 32 "PTU node") w).2 = W2 := by rw [h2]
  have hL2 : PtrLiveAt W2 bL oL 24 := by
    rw [← hW2]; exact PtrLiveAt_alloc w 32 "PTU node" bL oL 24 hbLlt hLcopy
  have hP2 : PtrLiveAt W2 bP oP 8 := by
    rw [← hW2]; exact PtrLiveAt_alloc w 32 "PTU node" bP oP 8 hbPlt hPcopy
  have hN2 : PtrLiveAt W2 bN 0 32 := by
    rw [← hW2]; exact PtrLiveAt_alloc w 32 "PTU node" bN 0 32 hbNlt hNcopy
  -- node.next = (.ptr bN 0)
  let W3 : World := { W2 with mem := W2.mem.set! m ({ blM with cells := Cpp.setCellsGo blM.cells 0 ((List.range 8).map fun i => Cell.frag (.ptr bN 0) i 8) } : Block) }
  have h3 : Eval (Cpp.store (.ptr m 0) .ptr (.ptr bN 0)) W2 = (.ok (), W3) := by
    change Eval (Cpp.store (.ptr m ((0 : Nat) : Int)) .ptr (.ptr bN 0)) W2 = (.ok (), W3)
    rw [eval_store_ptr_frags W2 m 0 blM (.ptr bN 0) hm0 hblM2 hliveM (by omega) (by simp [blM]) hvN]
  have hW3 : (Eval (Cpp.store (.ptr m 0) .ptr (.ptr bN 0)) W2).2 = W3 := by rw [h3]
  have hM3 : PtrLiveAt W3 m 0 32 := by
    rw [← hW3]
    exact store_ptr_ptrLiveAt W2 m 0 blM (.ptr bN 0) m 0 32 hm0 hblM2 hliveM
      (by omega) (by simp [blM]) hM2
  have hL3 : PtrLiveAt W3 bL oL 24 := by
    rw [← hW3]
    exact store_ptr_ptrLiveAt W2 m 0 blM (.ptr bN 0) bL oL 24 hm0 hblM2 hliveM
      (by omega) (by simp [blM]) hL2
  have hP3 : PtrLiveAt W3 bP oP 8 := by
    rw [← hW3]
    exact store_ptr_ptrLiveAt W2 m 0 blM (.ptr bN 0) bP oP 8 hm0 hblM2 hliveM
      (by omega) (by simp [blM]) hP2
  have hN3 : PtrLiveAt W3 bN 0 32 := by
    rw [← hW3]
    exact store_ptr_ptrLiveAt W2 m 0 blM (.ptr bN 0) bN 0 32 hm0 hblM2 hliveM
      (by omega) (by simp [blM]) hN2
  have hM3copy := hM3
  rcases hM3 with ⟨blM3, hbM3, hblM3, hliveM3, hboundM3⟩
  -- node.prev = P
  let W4 : World := { W3 with mem := W3.mem.set! m ({ blM3 with cells := Cpp.setCellsGo blM3.cells 8 ((List.range 8).map fun i => Cell.frag (.ptr bP (oP : Int)) i 8) } : Block) }
  have h4 : Eval (Cpp.store (.ptr m 8) .ptr (.ptr bP (oP : Int))) W3 = (.ok (), W4) := by
    change Eval (Cpp.store (.ptr m ((8 : Nat) : Int)) .ptr (.ptr bP (oP : Int))) W3 = (.ok (), W4)
    rw [eval_store_ptr_frags W3 m 8 blM3 (.ptr bP (oP : Int)) hbM3 hblM3 hliveM3
      (by omega) (by omega) hvP]
  have hW4 : (Eval (Cpp.store (.ptr m 8) .ptr (.ptr bP (oP : Int))) W3).2 = W4 := by rw [h4]
  have hM4 : PtrLiveAt W4 m 0 32 := by
    rw [← hW4]
    exact store_ptr_ptrLiveAt W3 m 8 blM3 (.ptr bP (oP : Int)) m 0 32 hbM3 hblM3 hliveM3
      (by omega) (by omega) hM3copy
  have hL4 : PtrLiveAt W4 bL oL 24 := by
    rw [← hW4]
    exact store_ptr_ptrLiveAt W3 m 8 blM3 (.ptr bP (oP : Int)) bL oL 24 hbM3 hblM3 hliveM3
      (by omega) (by omega) hL3
  have hP4 : PtrLiveAt W4 bP oP 8 := by
    rw [← hW4]
    exact store_ptr_ptrLiveAt W3 m 8 blM3 (.ptr bP (oP : Int)) bP oP 8 hbM3 hblM3 hliveM3
      (by omega) (by omega) hP3
  have hN4 : PtrLiveAt W4 bN 0 32 := by
    rw [← hW4]
    exact store_ptr_ptrLiveAt W3 m 8 blM3 (.ptr bP (oP : Int)) bN 0 32 hbM3 hblM3 hliveM3
      (by omega) (by omega) hN3
  have hM4copy := hM4
  rcases hM4 with ⟨blM4, hbM4, hblM4, hliveM4, hboundM4⟩
  -- node.TU = (.ptr bT oT)
  let W5 : World := { W4 with mem := W4.mem.set! m ({ blM4 with cells := Cpp.setCellsGo blM4.cells 16 ((List.range 8).map fun i => Cell.frag (.ptr bT oT) i 8) } : Block) }
  have h5 : Eval (Cpp.store (.ptr m 16) .ptr (.ptr bT oT)) W4 = (.ok (), W5) := by
    change Eval (Cpp.store (.ptr m ((16 : Nat) : Int)) .ptr (.ptr bT oT)) W4 = (.ok (), W5)
    rw [eval_store_ptr_frags W4 m 16 blM4 (.ptr bT oT) hbM4 hblM4 hliveM4
      (by omega) (by omega) hvT]
  have hW5 : (Eval (Cpp.store (.ptr m 16) .ptr (.ptr bT oT)) W4).2 = W5 := by rw [h5]
  have hM5 : PtrLiveAt W5 m 0 32 := by
    rw [← hW5]
    exact store_ptr_ptrLiveAt W4 m 16 blM4 (.ptr bT oT) m 0 32 hbM4 hblM4 hliveM4
      (by omega) (by omega) hM4copy
  have hL5 : PtrLiveAt W5 bL oL 24 := by
    rw [← hW5]
    exact store_ptr_ptrLiveAt W4 m 16 blM4 (.ptr bT oT) bL oL 24 hbM4 hblM4 hliveM4
      (by omega) (by omega) hL4
  have hP5 : PtrLiveAt W5 bP oP 8 := by
    rw [← hW5]
    exact store_ptr_ptrLiveAt W4 m 16 blM4 (.ptr bT oT) bP oP 8 hbM4 hblM4 hliveM4
      (by omega) (by omega) hP4
  have hN5 : PtrLiveAt W5 bN 0 32 := by
    rw [← hW5]
    exact store_ptr_ptrLiveAt W4 m 16 blM4 (.ptr bT oT) bN 0 32 hbM4 hblM4 hliveM4
      (by omega) (by omega) hN4
  have hN5copy := hN5
  rcases hN5 with ⟨blN5, hbN5, hblN5, hliveN5, hboundN5⟩
  -- (.ptr bN 0).prev = node
  let W6 : World := { W5 with mem := W5.mem.set! bN ({ blN5 with cells := Cpp.setCellsGo blN5.cells 8 ((List.range 8).map fun i => Cell.frag (.ptr m 0) i 8) } : Block) }
  have h6 : Eval (Cpp.store (.ptr bN 8) .ptr (.ptr m 0)) W5 = (.ok (), W6) := by
    change Eval (Cpp.store (.ptr bN ((8 : Nat) : Int)) .ptr (.ptr m 0)) W5 = (.ok (), W6)
    rw [eval_store_ptr_frags W5 bN 8 blN5 (.ptr m 0) hbN5 hblN5 hliveN5
      (by omega) (by omega) hvM]
  have hW6 : (Eval (Cpp.store (.ptr bN 8) .ptr (.ptr m 0)) W5).2 = W6 := by rw [h6]
  have hM6 : PtrLiveAt W6 m 0 32 := by
    rw [← hW6]
    exact store_ptr_ptrLiveAt W5 bN 8 blN5 (.ptr m 0) m 0 32 hbN5 hblN5 hliveN5
      (by omega) (by omega) hM5
  have hL6 : PtrLiveAt W6 bL oL 24 := by
    rw [← hW6]
    exact store_ptr_ptrLiveAt W5 bN 8 blN5 (.ptr m 0) bL oL 24 hbN5 hblN5 hliveN5
      (by omega) (by omega) hL5
  have hL6copy := hL6
  rcases hL6 with ⟨blL6, hbL6, hblL6, hliveL6, hboundL6⟩
  have hP6 : PtrLiveAt W6 bP oP 8 := by
    rw [← hW6]
    exact store_ptr_ptrLiveAt W5 bN 8 blN5 (.ptr m 0) bP oP 8 hbN5 hblN5 hliveN5
      (by omega) (by omega) hP5
  have hP6copy := hP6
  rcases hP6 with ⟨blP6, hbP6, hblP6, hliveP6, hboundP6⟩
  have hN6 : PtrLiveAt W6 bN 0 32 := by
    rw [← hW6]
    exact store_ptr_ptrLiveAt W5 bN 8 blN5 (.ptr m 0) bN 0 32 hbN5 hblN5 hliveN5
      (by omega) (by omega) hN5copy
  have hM6copy := hM6
  rcases hM6 with ⟨blM6, hbM6, hblM6, hliveM6, hboundM6⟩
  -- P.next = node
  let W7 : World := { W6 with mem := W6.mem.set! bP ({ blP6 with cells := Cpp.setCellsGo blP6.cells oP ((List.range 8).map fun i => Cell.frag (.ptr m 0) i 8) } : Block) }
  have h7 : Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr m 0)) W6 = (.ok (), W7) := by
    rw [eval_store_ptr_frags W6 bP oP blP6 (.ptr m 0) hbP6 hblP6 hliveP6
      (by omega) (by omega) hvM]
  have hW7 : (Eval (Cpp.store (.ptr bP (oP : Int)) .ptr (.ptr m 0)) W6).2 = W7 := by rw [h7]
  have hM7 : PtrLiveAt W7 m 0 32 := by
    rw [← hW7]
    exact store_ptr_ptrLiveAt W6 bP oP blP6 (.ptr m 0) m 0 32 hbP6 hblP6 hliveP6
      (by omega) (by omega) hM6copy
  have hL7 : PtrLiveAt W7 bL oL 24 := by
    rw [← hW7]
    exact store_ptr_ptrLiveAt W6 bP oP blP6 (.ptr m 0) bL oL 24 hbP6 hblP6 hliveP6
      (by omega) (by omega) hL6copy
  have hP7 : PtrLiveAt W7 bP oP 8 := by
    rw [← hW7]
    exact store_ptr_ptrLiveAt W6 bP oP blP6 (.ptr m 0) bP oP 8 hbP6 hblP6 hliveP6
      (by omega) (by omega) hP6copy
  have hN7 : PtrLiveAt W7 bN 0 32 := by
    rw [← hW7]
    exact store_ptr_ptrLiveAt W6 bP oP blP6 (.ptr m 0) bN 0 32 hbP6 hblP6 hliveP6
      (by omega) (by omega) hN6
  -- loads of the new head
  have hPnext : loadOpt W7 (vAdd (.ptr bP (oP : Int)) 0) .ptr = some (.ptr m 0) := by
    rw [← hW7]
    exact loadOpt_store_ptr_frags W6 bP oP blP6 (.ptr m 0) hbP6 hblP6 hliveP6
      (by omega) (by omega) hvM
  have hMnext3 : loadOpt W3 (.ptr m 0) .ptr = some (.ptr bN 0) := by
    rw [← hW3]
    exact loadOpt_store_ptr_frags W2 m 0 blM (.ptr bN 0) hm0 hblM2 hliveM (by omega) (by simp [blM]) hvN
  have hMnext4 : loadOpt W4 (.ptr m 0) .ptr = some (.ptr bN 0) := by
    rw [← hW4]
    exact loadOpt_store_ptr_frags_frame_same W3 m 8 blM3 (.ptr bP (oP : Int)) 0 .ptr
      hbM3 hblM3 hliveM3 (by omega) (by omega) hvP
      (by have h := hboundM3; simp [Ty.size] at h ⊢; omega) (Or.inl (by simp [Ty.size])) |>.trans hMnext3
  have hMnext5 : loadOpt W5 (.ptr m 0) .ptr = some (.ptr bN 0) := by
    rw [← hW5]
    exact loadOpt_store_ptr_frags_frame_same W4 m 16 blM4 (.ptr bT oT) 0 .ptr
      hbM4 hblM4 hliveM4 (by omega) (by omega) hvT
      (by have h := hboundM4; simp [Ty.size] at h ⊢; omega) (Or.inl (by simp [Ty.size])) |>.trans hMnext4
  have hMnext6 : loadOpt W6 (.ptr m 0) .ptr = some (.ptr bN 0) := by
    rw [← hW6]
    exact loadOpt_store_ptr_frags_other W5 bN 8 blN5 (.ptr m 0)
      hbN5 hblN5 hliveN5 (by omega) (by omega) hvM m 0 .ptr (hmN) |>.trans hMnext5
  have hMnext7 : loadOpt W7 (.ptr m 0) .ptr = some (.ptr bN 0) := by
    rw [← hW7]
    exact loadOpt_store_ptr_frags_other W6 bP oP blP6 (.ptr m 0)
      hbP6 hblP6 hliveP6 (by omega) (by omega) hvM m 0 .ptr (hmP) |>.trans hMnext6
  have hMprev4 : loadOpt W4 (.ptr m 8) .ptr = some (.ptr bP (oP : Int)) := by
    rw [← hW4]
    exact loadOpt_store_ptr_frags W3 m 8 blM3 (.ptr bP (oP : Int)) hbM3 hblM3 hliveM3
      (by omega) (by omega) hvP
  have hMprev5 : loadOpt W5 (.ptr m 8) .ptr = some (.ptr bP (oP : Int)) := by
    rw [← hW5]
    exact loadOpt_store_ptr_frags_frame_same W4 m 16 blM4 (.ptr bT oT) 8 .ptr
      hbM4 hblM4 hliveM4 (by omega) (by omega) hvT
      (by have h := hboundM4; simp [Ty.size] at h ⊢; omega) (Or.inl (by simp [Ty.size])) |>.trans hMprev4
  have hMprev6 : loadOpt W6 (.ptr m 8) .ptr = some (.ptr bP (oP : Int)) := by
    rw [← hW6]
    exact loadOpt_store_ptr_frags_other W5 bN 8 blN5 (.ptr m 0)
      hbN5 hblN5 hliveN5 (by omega) (by omega) hvM m 8 .ptr (hmN) |>.trans hMprev5
  have hMprev7 : loadOpt W7 (.ptr m 8) .ptr = some (.ptr bP (oP : Int)) := by
    rw [← hW7]
    exact loadOpt_store_ptr_frags_other W6 bP oP blP6 (.ptr m 0)
      hbP6 hblP6 hliveP6 (by omega) (by omega) hvM m 8 .ptr (hmP) |>.trans hMprev6
  have hMtu5 : loadOpt W5 (.ptr m 16) .ptr = some (.ptr bT oT) := by
    rw [← hW5]
    exact loadOpt_store_ptr_frags W4 m 16 blM4 (.ptr bT oT) hbM4 hblM4 hliveM4
      (by omega) (by omega) hvT
  have hMtu6 : loadOpt W6 (.ptr m 16) .ptr = some (.ptr bT oT) := by
    rw [← hW6]
    exact loadOpt_store_ptr_frags_other W5 bN 8 blN5 (.ptr m 0)
      hbN5 hblN5 hliveN5 (by omega) (by omega) hvM m 16 .ptr (hmN) |>.trans hMtu5
  have hMtu7 : loadOpt W7 (.ptr m 16) .ptr = some (.ptr bT oT) := by
    rw [← hW7]
    exact loadOpt_store_ptr_frags_other W6 bP oP blP6 (.ptr m 0)
      hbP6 hblP6 hliveP6 (by omega) (by omega) hvM m 16 .ptr (hmP) |>.trans hMtu6
  -- the relinked first node (.ptr bN 0)
  have hrepTail : NodesRep w (.ptr bL (oL : Int)) (.ptr bN 0) last ns ts := hrep.2.2.2
  have hrepTailAlloc : NodesRep W2 (.ptr bL (oL : Int)) (.ptr bN 0) last ns ts := by
    rw [← hW2]
    refine NodesRep_alloc w 32 "PTU node" hrepTail ⟨bL, oL, rfl⟩
      (fun b o h => by simp only [Val.ptr.injEq] at h; omega)
      ⟨bN, 0, rfl⟩
      (fun b o h => by
        simp only [Val.ptr.injEq] at h; omega)
      (fun x hx => by
        obtain ⟨b, hb, hlive, _, _, _⟩ := hns x hx
        exact ⟨b, hb, by
          rcases hlive with ⟨bl, _, hbl, _, _⟩
          rcases Array.getElem?_eq_some_iff.mp hbl with ⟨hlt, _⟩
          exact hlt⟩)
  have hrepTail3 : NodesRep W3 (.ptr bL (oL : Int)) (.ptr bN 0) last ns ts := by
    rw [← hW3]
    exact NodesRep_frame_store_at W2 m 0 blM (.ptr bN 0) hm0 hblM2 hliveM
      (by omega) (by simp [blM]) hvN hrepTailAlloc ⟨bL, oL, rfl⟩
      (fun b o h => by simp only [Val.ptr.injEq] at h; omega)
      ⟨bN, rfl⟩ (fun b h => by simp only [Val.ptr.injEq] at h; omega)
      (fun x hx => by
        obtain ⟨b, hb, hlive, hbL, _, _⟩ := hns x hx
        exact ⟨b, hb, by
          rcases hlive with ⟨bl, _, hbl, _, _⟩
          rcases Array.getElem?_eq_some_iff.mp hbl with ⟨hlt, _⟩
          omega⟩)
  have hrepTail4 : NodesRep W4 (.ptr bL (oL : Int)) (.ptr bN 0) last ns ts := by
    rw [← hW4]
    exact NodesRep_frame_store_at W3 m 8 blM3 (.ptr bP (oP : Int)) hbM3 hblM3 hliveM3
      (by omega) (by omega) hvP hrepTail3 ⟨bL, oL, rfl⟩
      (fun b o h => by simp only [Val.ptr.injEq] at h; omega)
      ⟨bN, rfl⟩ (fun b h => by simp only [Val.ptr.injEq] at h; omega)
      (fun x hx => by
        obtain ⟨b, hb, hlive, hbL, _, _⟩ := hns x hx
        exact ⟨b, hb, by
          rcases hlive with ⟨bl, _, hbl, _, _⟩
          rcases Array.getElem?_eq_some_iff.mp hbl with ⟨hlt, _⟩
          omega⟩)
  have hrepTail5 : NodesRep W5 (.ptr bL (oL : Int)) (.ptr bN 0) last ns ts := by
    rw [← hW5]
    exact NodesRep_frame_store_at W4 m 16 blM4 (.ptr bT oT) hbM4 hblM4 hliveM4
      (by omega) (by omega) hvT hrepTail4 ⟨bL, oL, rfl⟩
      (fun b o h => by simp only [Val.ptr.injEq] at h; omega)
      ⟨bN, rfl⟩ (fun b h => by simp only [Val.ptr.injEq] at h; omega)
      (fun x hx => by
        obtain ⟨b, hb, hlive, hbL, _, _⟩ := hns x hx
        exact ⟨b, hb, by
          rcases hlive with ⟨bl, _, hbl, _, _⟩
          rcases Array.getElem?_eq_some_iff.mp hbl with ⟨hlt, _⟩
          omega⟩)
  have hrepTail6 : NodesRep W6 (.ptr bL (oL : Int)) (.ptr bN 0) last ns ts := by
    rw [← hW6]
    exact NodesRep_frame_store_at W5 bN 8 blN5 (.ptr m 0) hbN5 hblN5 hliveN5
      (by omega) (by omega) hvM hrepTail5 ⟨bL, oL, rfl⟩
      (fun b o h => by simp only [Val.ptr.injEq] at h; omega)
      ⟨bN, rfl⟩ (fun b h => Or.inr (Or.inr (by omega)))
      (fun x hx => by
        obtain ⟨b, hb, hlive, _, _, hbN'⟩ := hns x hx
        exact ⟨b, hb, by omega⟩)
  have hrepTail7 : NodesRep W7 (.ptr bL (oL : Int)) (.ptr bN 0) last ns ts := by
    by_cases hbp : bP = bL
    · subst bP
      have hoff : oP = oL := haddr rfl
      subst oP
      rw [← hW7]
      exact NodesRep_frame_header_next W6 bL oL blL6 (.ptr m 0) hbL6 hblL6 hliveL6 hboundL6 hvM
        hrepTail6 rfl ⟨bN, rfl⟩ (fun b h => by
          intro hb
          have hbN : bN = b := by injection h
          exact hLN (hbN.trans hb).symm)
        (fun x hx => by
          obtain ⟨b, hb, hlive, hbL', _, _⟩ := hns x hx
          exact ⟨b, hb, by omega⟩)
    · rw [← hW7]
      exact NodesRep_frame_store_at W6 bP oP blP6 (.ptr m 0) hbP6 hblP6 hliveP6
        (by omega) (by omega) hvM hrepTail6 ⟨bL, oL, rfl⟩
        (fun b o h => by simp only [Val.ptr.injEq] at h; omega)
        ⟨bN, rfl⟩ (fun b h => Or.inl (by
          intro hb
          have hbN : bN = b := by injection h
          exact hPN (hbN.trans hb).symm))
        (fun x hx => by
          obtain ⟨b, hb, hlive, _, hbP, _⟩ := hns x hx
          exact ⟨b, hb, by omega⟩)
  have hNprev6 : loadOpt W6 (.ptr bN 8) .ptr = some (.ptr m 0) := by
    rw [← hW6]
    exact loadOpt_store_ptr_frags W5 bN 8 blN5 (.ptr m 0) hbN5 hblN5 hliveN5
      (by omega) (by omega) hvM
  have hNprev7 : loadOpt W7 (.ptr bN 8) .ptr = some (.ptr m 0) := by
    rw [← hW7]
    exact loadOpt_store_ptr_frags_other W6 bP oP blP6 (.ptr m 0)
      hbP6 hblP6 hliveP6 (by omega) (by omega) hvM bN 8 .ptr (by omega)
      |>.trans hNprev6
  have hNtu0 : loadOpt w (.ptr bN 16) .ptr = some (normPtr t0) := by
    simpa [vAdd] using hrep.2.2.1
  have hNtu2 : loadOpt W2 (.ptr bN 16) .ptr = some (normPtr t0) := by
    rw [← hW2]
    exact (loadOpt_alloc_old w 32 "PTU node" bN 16 .ptr hbNlt).trans hNtu0
  have hNtu3 : loadOpt W3 (.ptr bN 16) .ptr = some (normPtr t0) := by
    rw [← hW3]
    exact loadOpt_store_ptr_frags_other W2 m 0 blM (.ptr bN 0) hm0 hblM2 hliveM
      (by omega) (by simp [blM]) hvN bN 16 .ptr (by omega) |>.trans hNtu2
  have hNtu4 : loadOpt W4 (.ptr bN 16) .ptr = some (normPtr t0) := by
    rw [← hW4]
    exact loadOpt_store_ptr_frags_other W3 m 8 blM3 (.ptr bP (oP : Int))
      hbM3 hblM3 hliveM3 (by omega) (by omega) hvP bN 16 .ptr (Ne.symm hmN) |>.trans hNtu3
  have hNtu5 : loadOpt W5 (.ptr bN 16) .ptr = some (normPtr t0) := by
    rw [← hW5]
    exact loadOpt_store_ptr_frags_other W4 m 16 blM4 (.ptr bT oT)
      hbM4 hblM4 hliveM4 (by omega) (by omega) hvT bN 16 .ptr (Ne.symm hmN) |>.trans hNtu4
  have hNtu6 : loadOpt W6 (.ptr bN 16) .ptr = some (normPtr t0) := by
    rw [← hW6]
    exact loadOpt_store_ptr_frags_frame_same W5 bN 8 blN5 (.ptr m 0) 16 .ptr
      hbN5 hblN5 hliveN5 (by omega) (by omega) hvM
      (by have h := hboundN5; simp [Ty.size] at h ⊢; omega) (Or.inr (by simp [Ty.size])) |>.trans hNtu5
  have hNtu7 : loadOpt W7 (.ptr bN 16) .ptr = some (normPtr t0) := by
    rw [← hW7]
    exact loadOpt_store_ptr_frags_other W6 bP oP blP6 (.ptr m 0)
      hbP6 hblP6 hliveP6 (by omega) (by omega) hvM bN 16 .ptr (Ne.symm hPN)
      |>.trans hNtu6
  have hns7 : ∀ x ∈ ns, ∃ b, x = .ptr b 0 ∧ PtrLiveAt W7 b 0 32 := by
    intro x hx
    obtain ⟨b, rfl, hlive, _, _, _⟩ := hns x hx
    have hblt : b < w.mem.size := by
      rcases hlive with ⟨bl, _, hbl, _, _⟩
      exact (Array.getElem?_eq_some_iff.mp hbl).1
    have h2b : PtrLiveAt W2 b 0 32 := by
      rw [← hW2]; exact PtrLiveAt_alloc w 32 "PTU node" b 0 32 hblt hlive
    have h3b : PtrLiveAt W3 b 0 32 := by
      rw [← hW3]
      exact store_ptr_ptrLiveAt W2 m 0 blM (.ptr bN 0) b 0 32 hm0 hblM2 hliveM
        (by omega) (by simp [blM]) h2b
    have h4b : PtrLiveAt W4 b 0 32 := by
      rw [← hW4]
      exact store_ptr_ptrLiveAt W3 m 8 blM3 (.ptr bP (oP : Int)) b 0 32 hbM3 hblM3 hliveM3
        (by omega) (by omega) h3b
    have h5b : PtrLiveAt W5 b 0 32 := by
      rw [← hW5]
      exact store_ptr_ptrLiveAt W4 m 16 blM4 (.ptr bT oT) b 0 32 hbM4 hblM4 hliveM4
        (by omega) (by omega) h4b
    have h6b : PtrLiveAt W6 b 0 32 := by
      rw [← hW6]
      exact store_ptr_ptrLiveAt W5 bN 8 blN5 (.ptr m 0) b 0 32 hbN5 hblN5 hliveN5
        (by omega) (by omega) h5b
    have h7b : PtrLiveAt W7 b 0 32 := by
      rw [← hW7]
      exact store_ptr_ptrLiveAt W6 bP oP blP6 (.ptr m 0) b 0 32 hbP6 hblP6 hliveP6
        (by omega) (by omega) h6b
    exact ⟨b, rfl, h7b⟩
  refine ⟨W7, m, ?_, ?_, hL7, hP7, hN7, hM7, hmL, hmP, rfl, hns7⟩
  · simp only [insertHead, eval_bind, eval_ptrAdd_ptr', Int.zero_add]
    rw [h2]
    dsimp only
    simp only [eval_bind, eval_ptrAdd_ptr', Int.zero_add]
    rw [h3]
    dsimp only
    rw [h4]
    dsimp only
    rw [h5]
    dsimp only
    rw [h6]
    dsimp only
    rw [show (oP : Int) + 0 = (oP : Int) by omega]
    rw [h7]
    simp
  · refine ⟨hPnext, hMprev7, ?_, ?_⟩
    · simpa [normPtr, hbT, vAdd] using hMtu7
    · exact ⟨hMnext7, hNprev7, hNtu7, hrepTail7⟩

/-- The general cons step, given the tail run: `buildNodes lst prev (t :: t0 :: ts)` evaluates
the tail, then inserts the head. This is the induction step over the list. -/
theorem buildNodes_cons_spec_of_tail
    (w w1 : World) (bL oL bP oP bN : Nat)
    (last : Val) (ns ts : List Val) (bT oT : Nat) (t0 : Val)
    (hbT : bT ≠ 0)
    (htail : Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) (t0 :: ts)) w =
      (.ok ⟨.ptr bN 0, last, (.ptr bN 0) :: ns⟩, w1))
    (hrep : NodesRep w1 (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) last
      ((.ptr bN 0) :: ns) (t0 :: ts))
    (hL : PtrLiveAt w1 bL oL 24)
    (hP : PtrLiveAt w1 bP oP 8)
    (hN : PtrLiveAt w1 bN 0 32)
    (hLN : bL ≠ bN) (hPN : bP ≠ bN)
    (haddr : bP = bL → oP = oL)
    (hns : ∀ x ∈ ns, ∃ b, x = .ptr b 0 ∧ PtrLiveAt w1 b 0 32 ∧
      b ≠ bL ∧ b ≠ bP ∧ b ≠ bN) :
    ∃ w' m, Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bP (oP : Int))
        ((.ptr bT oT) :: t0 :: ts)) w =
      (.ok ⟨.ptr m 0, last, .ptr m 0 :: (.ptr bN 0) :: ns⟩, w') ∧
      NodesRep w' (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) last
        ((.ptr m 0) :: (.ptr bN 0) :: ns) ((.ptr bT oT) :: t0 :: ts) := by
  obtain ⟨w', m, hinsert, hrep', _⟩ :=
    buildNodes_head_nonempty w1 bL oL bP oP bN last ns ts bT oT t0 hbT
      hrep hL hP hN hLN hPN haddr hns
  refine ⟨w', m, ?_, ?_⟩
  · rw [buildNodes_cons_eq]
    simp only [eval_bind, eval_ptrAdd_ptr']
    rw [htail]
    dsimp only
    simpa [insertHead] using hinsert
  · simpa using hrep'

end Diff