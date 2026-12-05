import Diff.UndoRefine24

namespace Diff
open Cpp Gen

set_option maxHeartbeats 32000000

theorem NodesRep.lastLinks_any (w : World) (L prev last : Val) (nodes tus : List Val)
    (bP0 : Nat) (oP0 : Int)
    (h : NodesRep w L prev last nodes tus) (hne : nodes ≠ [])
    (hprevShape : prev = .ptr bP0 oP0)
    (hOff : 0 ≤ oP0)
    (hprevLive : PtrLiveAt w bP0 oP0.toNat 8)
    (hnodesLive : ∀ n ∈ nodes, ∃ b, n = .ptr b 0 ∧ PtrLiveAt w b 0 32) :
    ∃ (P : Val) (bP : Nat) (oP : Int), P = .ptr bP oP ∧
      loadOpt w (vAdd last 8) .ptr = some P ∧ PtrLiveAt w bP oP.toNat 8 ∧
      loadOpt w (vAdd last 0) .ptr = some L ∧
      (P = prev ∨ P ∈ nodes.dropLast) := by
  induction nodes generalizing prev last tus bP0 oP0 with
  | nil => exact absurd rfl hne
  | cons n ns ih =>
    cases tus with
    | nil => cases h
    | cons t ts =>
      have hcopy := h
      rcases h with ⟨_hnext, hnPrev, _htu, htail⟩
      cases ns with
      | nil =>
        cases ts with
        | nil =>
          rcases htail with ⟨hlast, _hnextL, _hback⟩
          subst hlast
          refine ⟨prev, bP0, oP0, hprevShape, ?_, hprevLive,
            NodesRep.lastNext w L prev n [n] [t] hcopy (by simp), Or.inl rfl⟩
          simpa [vAdd] using hnPrev
        | cons t' ts' => cases htail
      | cons m ms =>
        obtain ⟨bN, hnEq, hNlive⟩ := hnodesLive n (by simp)
        subst hnEq
        have hNlive8 : PtrLiveAt w bN 0 8 := by
          rcases hNlive with ⟨bl, hb, hbl, hlive, hbound⟩
          exact ⟨bl, hb, hbl, hlive, by omega⟩
        obtain ⟨P, bP, oP, hP, hload, hlive, _hnextL, hmem⟩ :=
          ih (Val.ptr bN 0) last ts bN 0 htail (by simp) rfl (by omega) hNlive8
            (fun x hx => hnodesLive x (List.mem_cons_of_mem (Val.ptr bN 0) hx))
        refine ⟨P, bP, oP, hP, hload, hlive, ?_, ?_⟩
        · exact NodesRep.lastNext w L prev last (Val.ptr bN 0 :: m :: ms) (t :: ts)
            hcopy (by simp)
        · refine Or.inr ?_
          rw [show (Val.ptr bN 0 :: m :: ms).dropLast =
            Val.ptr bN 0 :: (m :: ms).dropLast from rfl]
          rcases hmem with hPprev | hPmem
          · rw [hPprev]; simp
          · exact List.mem_cons_of_mem _ hPmem

end Diff
