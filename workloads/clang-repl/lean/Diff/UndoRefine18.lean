import Diff.UndoRefine17

namespace Diff
open Cpp Gen

set_option maxHeartbeats 32000000

theorem unhook_snoc_sentinel
    (w : World) (bL oL : Nat) (L : Val)
    (hL : PtrLiveAt w bL oL 24) (hLshape : L = .ptr bL (oL : Int))
    (lastNode : Val) (bN : Nat) (hnShape : lastNode = .ptr bN 0)
    (hLastLive : PtrLiveAt w bN 0 32) (t : Val) :
    ∀ (pre ts : List Val),
      (∀ x ∈ pre, ∃ b, x = .ptr b 0 ∧ PtrLiveAt w b 0 32 ∧ b ≠ bL) →
      pre.Nodup →
      NodesRep w L L lastNode (pre ++ [lastNode]) (ts ++ [t]) →
      ∃ w', Eval (unhook lastNode) w = (.ok (), w') ∧
        NodesRep w' L L (lastOr L pre) pre ts := by
  intro pre ts hpreLive hnodup h
  cases pre with
  | nil =>
    cases ts with
    | nil =>
      exact unhook_singleton w bL oL bN 0 L lastNode t hL hLshape hnShape h
    | cons t' ts' =>
      rcases h with ⟨_, _, _, htail⟩
      cases ts' with
      | nil => cases htail
      | cons t'' ts'' => cases htail
  | cons m ms =>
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
        unhook_snoc_node w bL oL L hL hLshape lastNode bN hnShape hLastLive t
          (Val.ptr bM 0) bM rfl hMlive8 hMneL ms ts' hpreLiveTail hnodupTail hprevNeTail htail
      have hw' : w' = (Eval (unhook lastNode) w).2 := by rw [he]
      obtain ⟨P, bP', hPshape, hPload, hPlive, hPnext, hPmem⟩ :=
        NodesRep.lastLinks w L (Val.ptr bM 0) lastNode (ms ++ [lastNode]) (ts' ++ [t])
          bM htail (by simp) rfl hMlive8
          (by
            intro x hx
            rcases List.mem_append.mp hx with hx' | hx'
            · obtain ⟨b, hb, hlive, _⟩ := hpreLiveTail x hx'
              exact ⟨b, hb, hlive⟩
            · have hxlast : x = lastNode := by simpa using hx'
              subst hxlast
              exact ⟨bN, hnShape, hLastLive⟩)
      have hPnext' : loadOpt w lastNode .ptr = some (.ptr bL (oL : Int)) := by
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
      have hL16 : PtrLiveAt w bL oL 16 := by
        rcases hL with ⟨bl, hb, hbl, hlive, hbound⟩
        exact ⟨bl, hb, hbl, hlive, by omega⟩
      have hL8 : PtrLiveAt w bL oL 8 := by
        rcases hL with ⟨bl, hb, hbl, hlive, hbound⟩
        exact ⟨bl, hb, hbl, hlive, by omega⟩
      have frameLn : loadOpt w' (vAdd (.ptr bL (oL : Int)) 0) .ptr = some (.ptr bM 0) := by
        rw [hw']
        exact (unhook_load_frame w lastNode P (.ptr bL (oL : Int))
          bN 0 bP' 0 bL oL bL oL .ptr hnShape hPshape rfl hPload
          (by simpa [hnShape] using hPnext') hPlive hL16 hL8
          (Ne.symm hPneL) (Or.inl (Ne.symm hPneL))
          (Or.inr (Or.inl (by simp [Ty.size])))).trans (by simpa [vAdd, hLshape] using hnext)
      have framePrevField : loadOpt w' (vAdd (.ptr bM 0) 8) .ptr = some L := by
        rw [hw']
        by_cases hPm : P = (Val.ptr bM 0)
        · subst hPm
          have hbPM : bP' = bM := by
            injection hPshape with hb
            exact hb.symm
          rw [hbPM] at hPlive
          exact (unhook_load_frame w lastNode (.ptr bM 0) (.ptr bL (oL : Int))
            bN 0 bM 0 bL oL bM 8 .ptr hnShape rfl rfl
            (by simpa [vAdd] using hPload) (by simpa [hnShape] using hPnext') hPlive hL16 hm8
            (Ne.symm hMneL) (Or.inr (Or.inr (by omega))) (Or.inl hMneL)).trans
            (by simpa [vAdd] using hmPrev)
        · have hbne : bP' ≠ bM := by
            intro hb
            apply hPm
            rw [hPshape]
            cases hb
            rfl
          exact (unhook_load_frame w lastNode P (.ptr bL (oL : Int))
            bN 0 bP' 0 bL oL bM 8 .ptr hnShape hPshape rfl hPload
            (by simpa [hnShape] using hPnext') hPlive hL16 hm8
            (Ne.symm hPneL) (Or.inl (Ne.symm hbne)) (Or.inl hMneL)).trans
            (by simpa [vAdd] using hmPrev)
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
            (by simpa [vAdd] using hPload) (by simpa [hnShape] using hPnext') hPlive hL16 hm16
            (Ne.symm hMneL) (Or.inr (Or.inr (by omega))) (Or.inl hMneL)).trans
            (by simpa [vAdd] using hmTu)
        · have hbne : bP' ≠ bM := by
            intro hb
            apply hPm
            rw [hPshape]
            cases hb
            rfl
          exact (unhook_load_frame w lastNode P (.ptr bL (oL : Int))
            bN 0 bP' 0 bL oL bM 16 .ptr hnShape hPshape rfl hPload
            (by simpa [hnShape] using hPnext') hPlive hL16 hm16
            (Ne.symm hPneL) (Or.inl (Ne.symm hbne)) (Or.inl hMneL)).trans
            (by simpa [vAdd] using hmTu)
      refine ⟨w', he, ?_⟩
      rw [lastOr_cons_eq L (Val.ptr bM 0) ms]
      exact NodesRep.cons (by simpa [hLshape] using frameLn) framePrevField frameTu htailRep

end Diff
