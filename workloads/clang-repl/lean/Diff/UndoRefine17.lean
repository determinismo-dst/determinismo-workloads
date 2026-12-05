import Diff.UndoRefine16

namespace Diff
open Cpp Gen

theorem lastOr_cons_eq (d x : Val) (xs : List Val) :
    lastOr d (x :: xs) = lastOr x xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    rw [lastOr_cons_nonempty d x (y :: ys) (by simp)]
    exact lastOr_default_irrel d x (y :: ys) (by simp)

theorem dropLast_append_singleton (l : List Val) (x : Val) : (l ++ [x]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs =>
      show y :: (((z :: zs) ++ [x]).dropLast) = y :: (z :: zs)
      rw [ih]

set_option maxHeartbeats 32000000

theorem unhook_snoc_node
    (w : World) (bL oL : Nat) (L : Val)
    (hL : PtrLiveAt w bL oL 24) (hLshape : L = .ptr bL (oL : Int))
    (lastNode : Val) (bN : Nat) (hnShape : lastNode = .ptr bN 0)
    (hLastLive : PtrLiveAt w bN 0 32) (t : Val) :
    ∀ (prev : Val) (bP : Nat), prev = .ptr bP 0 →
      PtrLiveAt w bP 0 8 → bP ≠ bL →
      ∀ (pre ts : List Val),
        (∀ x ∈ pre, ∃ b, x = .ptr b 0 ∧ PtrLiveAt w b 0 32 ∧ b ≠ bL) →
        pre.Nodup →
        (∀ x ∈ pre, ∀ b, x = .ptr b 0 → b ≠ bP) →
        NodesRep w L prev lastNode (pre ++ [lastNode]) (ts ++ [t]) →
        ∃ w', Eval (unhook lastNode) w = (.ok (), w') ∧
          NodesRep w' L prev (lastOr prev pre) pre ts := by
  intro prev bP hPrevShape hPrevLive hbPne pre ts hpreLive hnodup hprevNe h
  revert prev bP hPrevShape hPrevLive hbPne ts hpreLive hnodup hprevNe h
  induction pre with
  | nil =>
    intro prev bP hPrevShape hPrevLive hbPne ts hpreLive hnodup hprevNe h
    cases ts with
    | nil =>
      exact unhook_single w bL oL bP 0 bN 0 L prev lastNode t hL hLshape hPrevShape
        hPrevLive hbPne hnShape h
    | cons t' ts' =>
      rcases h with ⟨_, _, _, htail⟩
      cases ts' with
      | nil => cases htail
      | cons t'' ts'' => cases htail
  | cons m ms ih =>
    intro prev bP hPrevShape hPrevLive hbPne ts hpreLive hnodup hprevNe h
    cases ts with
    | nil =>
      rcases h with ⟨_, _, _, htail⟩
      cases ms with
      | nil => cases htail
      | cons m2 ms' => cases htail
    | cons t0 ts' =>
      rcases h with ⟨hnext, hmPrev, hmTu, htail⟩
      obtain ⟨bM, hmEq, hMlive, hMneL⟩ := hpreLive m (by simp)
      subst hmEq
      have hMlive8 : PtrLiveAt w bM 0 8 := by
        rcases hMlive with ⟨bl, hb, hbl, hlive, hbound⟩
        exact ⟨bl, hb, hbl, hlive, by omega⟩
      have hm8 : PtrLiveAt w bM 8 8 := by
        rcases hMlive with ⟨bl, hb, hbl, hlive, hbound⟩
        exact ⟨bl, hb, hbl, hlive, by omega⟩
      have hm16 : PtrLiveAt w bM 16 8 := by
        rcases hMlive with ⟨bl, hb, hbl, hlive, hbound⟩
        exact ⟨bl, hb, hbl, hlive, by omega⟩
      have hmNeP : bM ≠ bP := hprevNe (.ptr bM 0) (by simp) bM rfl
      have hnodupTail : ms.Nodup := (List.nodup_cons.mp hnodup).2
      have hmNotMs : (Val.ptr bM 0) ∉ ms := (List.nodup_cons.mp hnodup).1
      have hprevNeTail : ∀ x ∈ ms, ∀ b, x = .ptr b 0 → b ≠ bM := by
        intro x hx b hxb hb
        apply hmNotMs
        rw [← hb, ← hxb]
        exact hx
      have hpreLiveTail : ∀ x ∈ ms, ∃ b, x = .ptr b 0 ∧ PtrLiveAt w b 0 32 ∧ b ≠ bL := by
        intro x hx
        exact hpreLive x (List.mem_cons_of_mem (.ptr bM 0) hx)
      obtain ⟨w', he, htailRep⟩ :=
        ih (Val.ptr bM 0) bM rfl hMlive8 hMneL ts' hpreLiveTail hnodupTail hprevNeTail htail
      have hw' : w' = (Eval (unhook lastNode) w).2 := by rw [he]
      have hnodesLiveTail : ∀ x ∈ ms ++ [lastNode], ∃ b, x = .ptr b 0 ∧ PtrLiveAt w b 0 32 := by
        intro x hx
        rcases List.mem_append.mp hx with hx' | hx'
        · obtain ⟨b, hb, hlive, _⟩ := hpreLiveTail x hx'
          exact ⟨b, hb, hlive⟩
        · have hxlast : x = lastNode := by simpa using hx'
          subst hxlast
          exact ⟨bN, hnShape, hLastLive⟩
      obtain ⟨P, bP', hPshape, hPload, hPlive, hPnext, hPmem⟩ :=
        NodesRep.lastLinks w L (Val.ptr bM 0) lastNode (ms ++ [lastNode]) (ts' ++ [t])
          bM htail (by simp) rfl hMlive8 hnodesLiveTail
      have hPnext' : loadOpt w (.ptr bN 0) .ptr = some (Val.ptr bL (oL : Int)) := by
        simpa [vAdd, hnShape, hLshape] using hPnext
      have hPmem' : P = (Val.ptr bM 0) ∨ P ∈ ms := by
        rw [dropLast_append_singleton] at hPmem
        exact hPmem
      have hPneL : bP' ≠ bL := by
        rcases hPmem' with hPprev | hPmem
        · rw [hPprev] at hPshape
          injection hPshape with hb
          subst hb
          exact hMneL
        · obtain ⟨b, hb, _, hbne⟩ := hpreLiveTail P hPmem
          rw [hPshape] at hb
          injection hb with hb'
          subst hb'
          exact hbne
      have hprevNeP : bP ≠ bP' := by
        rcases hPmem' with hPprev | hPmem
        · rw [hPprev] at hPshape
          injection hPshape with hb
          subst hb
          exact Ne.symm hmNeP
        · exact Ne.symm (hprevNe P (List.mem_cons_of_mem (.ptr bM 0) hPmem) bP' hPshape)
      have framePrev : loadOpt w' (vAdd (.ptr bP 0) 0) .ptr = some (.ptr bM 0) := by
        rw [hw']
        exact (unhook_load_frame w lastNode P (.ptr bL (oL : Int))
          bN 0 bP' 0 bL oL bP 0 .ptr hnShape hPshape rfl hPload (by simpa [hnShape] using hPnext') hPlive
          (by rcases hL with ⟨bl, hb, hbl, hlive, hbound⟩
              exact ⟨bl, hb, hbl, hlive, by omega⟩)
          hPrevLive (Ne.symm hPneL) (Or.inl hprevNeP) (Or.inl hbPne)).trans (by simpa [vAdd, hPrevShape] using hnext)
      have framePrevField : loadOpt w' (vAdd (.ptr bM 0) 8) .ptr = some (.ptr bP 0) := by
        rw [hw']
        by_cases hPm : P = (Val.ptr bM 0)
        · subst hPm
          have hbPM : bP' = bM := by
            injection hPshape with hb
            exact hb.symm
          rw [hbPM] at hPlive
          exact (unhook_load_frame w lastNode (.ptr bM 0) (.ptr bL (oL : Int))
            bN 0 bM 0 bL oL bM 8 .ptr hnShape rfl rfl
            (by simpa [vAdd] using hPload) (by simpa [hnShape] using hPnext') hPlive
            (by rcases hL with ⟨bl, hb, hbl, hlive, hbound⟩
                exact ⟨bl, hb, hbl, hlive, by omega⟩)
            hm8 (Ne.symm hMneL) (Or.inr (Or.inr (by omega))) (Or.inl hMneL)).trans (by simpa [vAdd, hPrevShape] using hmPrev)
        · have hbne : bP' ≠ bM := by
            intro hb
            apply hPm
            rw [hPshape]
            cases hb
            rfl
          exact (unhook_load_frame w lastNode P (.ptr bL (oL : Int))
            bN 0 bP' 0 bL oL bM 8 .ptr hnShape hPshape rfl hPload (by simpa [hnShape] using hPnext') hPlive
            (by rcases hL with ⟨bl, hb, hbl, hlive, hbound⟩
                exact ⟨bl, hb, hbl, hlive, by omega⟩)
            hm8 (Ne.symm hPneL) (Or.inl (Ne.symm hbne)) (Or.inl hMneL)).trans (by simpa [vAdd, hPrevShape] using hmPrev)
      have frameTu : loadOpt w' (vAdd (.ptr bM 0) 16) .ptr = some (normPtr t0) := by
        rw [hw']
        by_cases hPm : P = (Val.ptr bM 0)
        · subst hPm
          have hbPM : bP' = bM := by
            injection hPshape with hb
            exact hb.symm
          rw [hbPM] at hPlive
          exact (unhook_load_frame w lastNode (.ptr bM 0) (.ptr bL (oL : Int))
            bN 0 bM 0 bL oL bM 16 .ptr hnShape rfl rfl
            (by simpa [vAdd] using hPload) (by simpa [hnShape] using hPnext') hPlive
            (by rcases hL with ⟨bl, hb, hbl, hlive, hbound⟩
                exact ⟨bl, hb, hbl, hlive, by omega⟩)
            hm16 (Ne.symm hMneL) (Or.inr (Or.inr (by omega))) (Or.inl hMneL)).trans (by simpa [vAdd] using hmTu)
        · have hbne : bP' ≠ bM := by
            intro hb
            apply hPm
            rw [hPshape]
            cases hb
            rfl
          exact (unhook_load_frame w lastNode P (.ptr bL (oL : Int))
            bN 0 bP' 0 bL oL bM 16 .ptr hnShape hPshape rfl hPload (by simpa [hnShape] using hPnext') hPlive
            (by rcases hL with ⟨bl, hb, hbl, hlive, hbound⟩
                exact ⟨bl, hb, hbl, hlive, by omega⟩)
            hm16 (Ne.symm hPneL) (Or.inl (Ne.symm hbne)) (Or.inl hMneL)).trans (by simpa [vAdd] using hmTu)
      refine ⟨w', he, ?_⟩
      rw [lastOr_cons_eq prev (Val.ptr bM 0) ms]
      exact NodesRep.cons (by simpa [hPrevShape] using framePrev) (by simpa [hPrevShape] using framePrevField) frameTu htailRep

end Diff
