import Diff.UndoRefine5

/-!
# The list-spine invariant for `buildNodes`

`Spine` packages exactly what the head insertion needs: the `NodesRep` shape, liveness of the
sentinel/incoming pointers and of every node, distinctness of the node values (all nodes are
`.ptr b 0`, so value-nodup is block-nodup), and the sentinel/prev address agreement.

This file proves the empty and one-node cases and the cons step. The cons step calls the head
lemma directly, so it returns a full `Spine` for `node :: N :: ns`.
-/

namespace Diff
open Cpp Gen

structure Spine (w : World) (bL oL bP oP : Nat) (last : Val)
    (nodes tus : List Val) : Prop where
  rep : NodesRep w (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) last nodes tus
  liveL : PtrLiveAt w bL oL 24
  liveP : PtrLiveAt w bP oP 8
  liveNodes : ∀ x ∈ nodes, ∃ b, x = .ptr b 0 ∧ PtrLiveAt w b 0 32
  neL : ∀ x ∈ nodes, ∀ b, x = .ptr b 0 → b ≠ bL
  neP : ∀ x ∈ nodes, ∀ b, x = .ptr b 0 → b ≠ bP
  nodupV : nodes.Nodup
  addr : bP = bL → oP = oL

private theorem PtrLiveAt.lt {w : World} {b : Nat} {o n : Nat}
    (h : PtrLiveAt w b o n) : b < w.mem.size := by
  rcases h with ⟨bl, _, hbl, _, _⟩
  exact (Array.getElem?_eq_some_iff.mp hbl).1

theorem spine_nil (w : World) (bL oL bP oP : Nat)
    (haddr : bP = bL → oP = oL)
    (hL : PtrLiveAt w bL oL 24) (hP : PtrLiveAt w bP oP 8) :
    ∃ w', Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) []) w =
        (.ok ⟨.ptr bL (oL : Int), .ptr bP (oP : Int), []⟩, w') ∧
      Spine w' bL oL bP oP (.ptr bP (oP : Int)) [] [] := by
  have hsep : bL = bP → oL = oP := fun h => (haddr h.symm).symm
  obtain ⟨w', he, hrep, hL', hP'⟩ := buildNodes_nil_general w bL oL bP oP hL hP hsep
  refine ⟨w', he, ?_⟩
  exact {
    rep := hrep
    liveL := hL'
    liveP := hP'
    liveNodes := by intro x hx; simp at hx
    neL := by intro x hx; simp at hx
    neP := by intro x hx; simp at hx
    nodupV := by simp
    addr := haddr }

theorem spine_singleton (w : World) (bL oL bP oP bT oT : Nat)
    (haddr : bP = bL → oP = oL)
    (hL : PtrLiveAt w bL oL 24) (hP : PtrLiveAt w bP oP 8) (hbT : bT ≠ 0) :
    ∃ w' n, Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bP (oP : Int))
        [.ptr bT oT]) w =
        (.ok ⟨.ptr n 0, .ptr n 0, [.ptr n 0]⟩, w') ∧
      Spine w' bL oL bP oP (.ptr n 0) [.ptr n 0] [.ptr bT oT] := by
  have hsep : bL = bP → oL = oP := fun h => (haddr h.symm).symm
  obtain ⟨w', n, he, hrep, hL', hP', hN, hnL, hnP⟩ :=
    buildNodes_singleton_general w bL oL bP oP bT oT hL hP hsep hbT
  refine ⟨w', n, he, ?_⟩
  exact {
    rep := hrep
    liveL := hL'
    liveP := hP'
    liveNodes := by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨n, rfl, hN⟩
    neL := by
      intro x hx b hb
      simp only [List.mem_singleton] at hx
      subst hx
      injection hb with hbn _
      subst hbn
      exact hnL
    neP := by
      intro x hx b hb
      simp only [List.mem_singleton] at hx
      subst hx
      injection hb with hbn _
      subst hbn
      exact hnP
    nodupV := by simp
    addr := haddr }

theorem spine_cons_of_tail
    (w w1 : World) (bL oL bP oP bN : Nat)
    (last : Val) (ns ts : List Val) (bT oT : Nat) (t0 : Val)
    (hbT : bT ≠ 0)
    (htail : Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) (t0 :: ts)) w =
      (.ok ⟨.ptr bN 0, last, (.ptr bN 0) :: ns⟩, w1))
    (s : Spine w1 bL oL bP oP last ((.ptr bN 0) :: ns) (t0 :: ts)) :
    ∃ w' m, Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bP (oP : Int))
        ((.ptr bT oT) :: t0 :: ts)) w =
        (.ok ⟨.ptr m 0, last, .ptr m 0 :: (.ptr bN 0) :: ns⟩, w') ∧
      Spine w' bL oL bP oP last (.ptr m 0 :: (.ptr bN 0) :: ns) ((.ptr bT oT) :: t0 :: ts) := by
  have hNlive : PtrLiveAt w1 bN 0 32 := by
    obtain ⟨b, hb, hlive⟩ := s.liveNodes (.ptr bN 0) (by simp)
    injection hb with hbn _
    subst hbn
    exact hlive
  have hbNlt : bN < w1.mem.size := PtrLiveAt.lt hNlive
  have hLN : bL ≠ bN := by
    have := s.neL (.ptr bN 0) (by simp) bN rfl
    exact Ne.symm this
  have hPN : bP ≠ bN := by
    have := s.neP (.ptr bN 0) (by simp) bN rfl
    exact Ne.symm this
  have hnsArg : ∀ x ∈ ns, ∃ b, x = .ptr b 0 ∧ PtrLiveAt w1 b 0 32 ∧
      b ≠ bL ∧ b ≠ bP ∧ b ≠ bN := by
    intro x hx
    obtain ⟨b, hb, hlive⟩ := s.liveNodes x (List.mem_cons_of_mem _ hx)
    have hbL : b ≠ bL := s.neL x (List.mem_cons_of_mem _ hx) b hb
    have hbP : b ≠ bP := s.neP x (List.mem_cons_of_mem _ hx) b hb
    have hxN : x ≠ (.ptr bN 0) := by
      intro h
      exact (List.nodup_cons.mp s.nodupV).1 (h ▸ hx)
    have hbN : b ≠ bN := by
      intro hbb
      apply hxN
      rw [hb]
      exact congrArg (fun z => Val.ptr z 0) hbb
    exact ⟨b, hb, hlive, hbL, hbP, hbN⟩
  obtain ⟨w', m, hinsert, hrep', hL', hP', hN', hM', hmL, hmP, hmSize, hns'⟩ :=
    buildNodes_head_nonempty w1 bL oL bP oP bN last ns ts bT oT t0 hbT
      s.rep s.liveL s.liveP hNlive hLN hPN s.addr hnsArg
  have hmN : m ≠ bN := by omega
  have hbN' : bN ≠ m := Ne.symm hmN
  have heval : Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bP (oP : Int))
      ((.ptr bT oT) :: t0 :: ts)) w =
      (.ok ⟨.ptr m 0, last, .ptr m 0 :: (.ptr bN 0) :: ns⟩, w') := by
    rw [buildNodes_cons_eq]
    simp only [eval_bind, eval_ptrAdd_ptr']
    rw [htail]
    dsimp only
    simpa [insertHead] using hinsert
  refine ⟨w', m, heval, ?_⟩
  exact {
    rep := hrep',
    liveL := hL',
    liveP := hP',
    liveNodes := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨m, rfl, hM'⟩
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact ⟨bN, rfl, hN'⟩
        · exact hns' x hx'',
    neL := by
      intro x hx b hb
      rcases List.mem_cons.mp hx with rfl | hx'
      · injection hb with hmb _
        subst hmb
        exact hmL
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · injection hb with hbn _
          subst hbn
          exact Ne.symm hLN
        · exact s.neL x (List.mem_cons_of_mem _ hx'') b hb,
    neP := by
      intro x hx b hb
      rcases List.mem_cons.mp hx with rfl | hx'
      · injection hb with hmb _
        subst hmb
        exact hmP
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · injection hb with hbn _
          subst hbn
          exact Ne.symm hPN
        · exact s.neP x (List.mem_cons_of_mem _ hx'') b hb,
    nodupV := by
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with hMN | hnsMem
        · have hmb : m = bN := by injection hMN
          omega
        · let h := s.liveNodes (.ptr m 0) (List.mem_cons_of_mem (.ptr bN 0) hnsMem)
          let b := h.choose
          have hb : (Val.ptr m 0) = Val.ptr b 0 := h.choose_spec.1
          have hlive : PtrLiveAt w1 b 0 32 := h.choose_spec.2
          have hmb : m = b := by injection hb
          have hblt : b < w1.mem.size := PtrLiveAt.lt hlive
          omega
      · rw [List.nodup_cons]
        exact ⟨(List.nodup_cons.mp s.nodupV).1, (List.nodup_cons.mp s.nodupV).2⟩,
    addr := s.addr }

theorem buildNodes_spine (w : World) (bL oL bP oP : Nat)
    (haddr : bP = bL → oP = oL)
    (hL : PtrLiveAt w bL oL 24) (hP : PtrLiveAt w bP oP 8)
    (tus : List Val)
    (htus : ∀ t ∈ tus, ∃ b o : Nat, t = .ptr b (o : Int) ∧ b ≠ 0) :
    ∃ w' first last nodes,
      Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bP (oP : Int)) tus) w =
        (.ok ⟨first, last, nodes⟩, w') ∧
      first = nodes.headD (.ptr bL (oL : Int)) ∧
      Spine w' bL oL bP oP last nodes tus := by
  induction tus with
  | nil =>
    obtain ⟨w', he, s⟩ := spine_nil w bL oL bP oP haddr hL hP
    exact ⟨w', .ptr bL (oL : Int), .ptr bP (oP : Int), [], he, rfl, s⟩
  | cons t ts ih =>
    cases ts with
    | nil =>
      obtain ⟨bT, oT, ht, hbT⟩ := htus t (by simp)
      obtain ⟨w', n, he, s⟩ := spine_singleton w bL oL bP oP bT oT haddr hL hP hbT
      refine ⟨w', .ptr n 0, .ptr n 0, [.ptr n 0], ?_, rfl, ?_⟩
      · simpa [ht] using he
      · simpa [ht] using s
    | cons t0 ts' =>
      have htus' : ∀ x ∈ t0 :: ts', ∃ b o : Nat, x = .ptr b (o : Int) ∧ b ≠ 0 := by
        intro x hx
        exact htus x (List.mem_cons_of_mem t hx)
      obtain ⟨w1, first, last, nodes, htailEval, hfirst, sTail⟩ := ih htus'
      cases nodes with
      | nil => cases sTail.rep
      | cons N ns =>
        have hfirstN : first = N := by simpa using hfirst
        have htailEvalN : Eval (buildNodes (.ptr bL (oL : Int)) (.ptr bP (oP : Int))
            (t0 :: ts')) w = (.ok ⟨N, last, N :: ns⟩, w1) := by
          simpa [hfirstN] using htailEval
        obtain ⟨bN, hNshape, _⟩ := sTail.liveNodes N (by simp)
        subst hNshape
        obtain ⟨bT, oT, ht, hbT⟩ := htus t (by simp)
        obtain ⟨w', m, he, s'⟩ :=
          spine_cons_of_tail w w1 bL oL bP oP bN last ns ts' bT oT t0 hbT htailEvalN sTail
        refine ⟨w', .ptr m 0, last, .ptr m 0 :: .ptr bN 0 :: ns, ?_, rfl, ?_⟩
        · simpa [ht] using he
        · simpa [ht] using s' 

end Diff
