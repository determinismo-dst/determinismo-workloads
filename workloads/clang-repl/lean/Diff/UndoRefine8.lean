import Diff.UndoRefine7

/-!
# `readList` over a list spine

`readList start k` loads `start.next`, stops if it equals `start`, otherwise reads the node's TU
and recurses with `k-1`. On a spine with distinct pointer nodes, `prev` not among them, and
`normPtr`-stable TUs, `k = tus.length` reads exactly `tus`.
-/

namespace Diff
open Cpp Gen

theorem eval_valEq_ptr_false (w : World) (b o c r : Nat) (h : b ≠ c ∨ o ≠ r) :
    Eval (Cpp.valEq (.ptr b (o : Int)) (.ptr c (r : Int))) w = (.ok false, w) := by
  simp only [Cpp.valEq, eval_pure]
  rcases h with hb | ho
  · have hbc : (b == c) = false := beq_eq_false_iff_ne.mpr hb
    simp [hbc]
  · have hor : ((o : Int) == (r : Int)) = false :=
      beq_eq_false_iff_ne.mpr (fun hh => ho (Int.ofNat.inj hh))
    simp [hor]

theorem eval_valEq_ptr_zero_false (w : World) (b c r : Nat) (h : b ≠ c ∨ 0 ≠ r) :
    Eval (Cpp.valEq (.ptr b (0 : Int)) (.ptr c (r : Int))) w = (.ok false, w) := by
  simpa using eval_valEq_ptr_false w b 0 c r h

theorem readList_succ (lst : Val) (k : Nat) :
    readList lst (k + 1) = (do
      let node ← load lst .ptr
      if ← valEq node lst then pure []
      else do
        let tu ← load (← ptrAdd node 16) .ptr
        let rest ← readList node k
        pure (tu :: rest)) := rfl

theorem readList_NodesRep (w : World) (L prev last : Val) (nodes tus : List Val)
    (h : NodesRep w L prev last nodes tus)
    (hprevPtr : ∃ c r : Nat, prev = .ptr c (r : Int))
    (hnodesPtr : ∀ m ∈ nodes, ∃ b : Nat, m = .ptr b 0)
    (hnodup : nodes.Nodup)
    (hprevNot : ∀ n ∈ nodes, n ≠ prev)
    (hTusNorm : ∀ t ∈ tus, normPtr t = t)
    (k : Nat) (hk : k = tus.length) :
    Eval (readList prev k) w = (.ok tus, w) := by
  induction nodes generalizing prev last tus k with
  | nil =>
    cases tus with
    | nil =>
      subst hk
      simp [readList]
    | cons t ts => cases h
  | cons n ns ih =>
    cases tus with
    | nil => cases h
    | cons t ts =>
      rcases h with ⟨hnext, _hprevLink, htu, htail⟩
      obtain ⟨bN, hnEq⟩ := hnodesPtr n (by simp)
      subst hnEq
      obtain ⟨c, r, hprevEq⟩ := hprevPtr
      subst hprevEq
      have hk' : k = ts.length + 1 := by rw [hk]; simp
      have hnodeNe : (Val.ptr bN 0) ≠ (Val.ptr c (r : Int)) := hprevNot _ (by simp)
      have hb : bN ≠ c ∨ 0 ≠ r := by
        by_cases hbc : bN = c
        · right
          intro hr
          apply hnodeNe
          rw [hbc]
          cases hr
          rfl
        · exact Or.inl hbc
      have hnNot : (Val.ptr bN 0) ∉ ns := (List.nodup_cons.mp hnodup).1
      have hnsNodup : ns.Nodup := (List.nodup_cons.mp hnodup).2
      have hprevTail : ∀ x ∈ ns, x ≠ (Val.ptr bN 0) := by
        intro x hx hxn
        exact hnNot (hxn ▸ hx)
      have hTusTail : ∀ x ∈ ts, normPtr x = x := by
        intro x hx
        exact hTusNorm x (List.mem_cons_of_mem t hx)
      have htuEq : normPtr t = t := hTusNorm t (by simp)
      have hnext' : loadOpt w (Val.ptr c (r : Int)) .ptr = some (Val.ptr bN 0) := by
        simpa [vAdd] using hnext
      rw [hk', readList_succ]
      simp only [eval_bind]
      rw [eval_load_ptr_of_loadOpt w (Val.ptr c (r : Int)) (Val.ptr bN 0) hnext']
      dsimp only
      rw [eval_valEq_ptr_zero_false w bN c r hb]
      simp only [Bool.false_eq_true, ite_false, eval_bind, eval_ptrAdd_ptr', Int.zero_add]
      have htu' : loadOpt w (Val.ptr bN (16 : Int)) .ptr = some t := by
        simpa [vAdd, htuEq] using htu
      rw [eval_load_ptr_of_loadOpt w (Val.ptr bN (16 : Int)) t htu']
      dsimp only
      rw [ih (Val.ptr bN 0) last ts htail ⟨bN, 0, rfl⟩
        (fun m hm => hnodesPtr m (List.mem_cons_of_mem (Val.ptr bN 0) hm))
        hnsNodup hprevTail hTusTail ts.length rfl]
      simp

/-- `readList` over a full `Spine`: with `k = tus.length` it returns exactly `tus`. -/
theorem readList_spine (w : World) (bL oL : Nat) (last : Val) (nodes tus : List Val)
    (s : Spine w bL oL bL oL last nodes tus)
    (hTusNorm : ∀ t ∈ tus, normPtr t = t) :
    Eval (readList (.ptr bL (oL : Int)) tus.length) w = (.ok tus, w) := by
  have hnodesPtr : ∀ m ∈ nodes, ∃ b : Nat, m = .ptr b 0 := by
    intro m hm
    obtain ⟨b, hb, _⟩ := s.liveNodes m hm
    exact ⟨b, hb⟩
  have hprevNot : ∀ m ∈ nodes, m ≠ (.ptr bL (oL : Int)) := by
    intro m hm hEq
    obtain ⟨b, hb, _⟩ := s.liveNodes m hm
    have hbne : b ≠ bL := s.neL m hm b hb
    apply hbne
    rw [hEq] at hb
    injection hb with hbl _
    exact hbl.symm
  exact readList_NodesRep w (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) last nodes tus
    s.rep ⟨bL, oL, rfl⟩ hnodesPtr s.nodupV hprevNot hTusNorm tus.length rfl

/-- Build the list, then read it back: the TUs are exactly the input list. -/
theorem buildList_readList (w : World) (bL oL : Nat) (tus : List Val)
    (hL : PtrLiveAt w bL oL 24)
    (htus : ∀ t ∈ tus, ∃ b o : Nat, t = .ptr b (o : Int) ∧ b ≠ 0)
    (hTusNorm : ∀ t ∈ tus, normPtr t = t) :
    ∃ w' last nodes,
      Eval (buildList (.ptr bL (oL : Int)) tus) w = (.ok (), w') ∧
      Eval (readList (.ptr bL (oL : Int)) tus.length) w' = (.ok tus, w') ∧
      NodesRep w' (.ptr bL (oL : Int)) (.ptr bL (oL : Int)) last nodes tus := by
  obtain ⟨w', last, nodes, hbuild, spine⟩ := buildList_spec w bL oL tus hL htus
  exact ⟨w', last, nodes, hbuild,
    readList_spine w' bL oL last nodes tus spine hTusNorm, spine.rep⟩

end Diff
