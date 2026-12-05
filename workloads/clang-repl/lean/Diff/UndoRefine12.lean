import Diff.UndoRefine11

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem NodesRep.lastPrev (w : World) (L prev last : Val) (nodes tus : List Val)
    (bP0 : Nat)
    (h : NodesRep w L prev last nodes tus) (hne : nodes ≠ [])
    (hprevShape : prev = .ptr bP0 0)
    (hprevLive : PtrLiveAt w bP0 0 8)
    (hnodesLive : ∀ n ∈ nodes, ∃ b, n = .ptr b 0 ∧ PtrLiveAt w b 0 32) :
    ∃ (P : Val) (bP : Nat), P = .ptr bP 0 ∧
      loadOpt w (vAdd last 8) .ptr = some P ∧ PtrLiveAt w bP 0 8 ∧
      (P = prev ∨ P ∈ nodes.dropLast) := by
  induction nodes generalizing prev last tus bP0 with
  | nil => exact absurd rfl hne
  | cons n ns ih =>
    cases tus with
    | nil => cases h
    | cons t ts =>
      rcases h with ⟨_hnext, hnPrev, _htu, htail⟩
      cases ns with
      | nil =>
        cases ts with
        | nil =>
          rcases htail with ⟨hlast, _hnextL, _hback⟩
          subst hlast
          refine ⟨prev, bP0, hprevShape, ?_, hprevLive, Or.inl rfl⟩
          simpa [vAdd] using hnPrev
        | cons t' ts' => cases htail
      | cons m ms =>
        obtain ⟨bN, hnEq, hNlive⟩ := hnodesLive n (by simp)
        subst hnEq
        have hNlive8 : PtrLiveAt w bN 0 8 := by
          rcases hNlive with ⟨bl, hb, hbl, hlive, hbound⟩
          exact ⟨bl, hb, hbl, hlive, by omega⟩
        obtain ⟨P, bP, hP, hload, hlive, hmem⟩ :=
          ih (Val.ptr bN 0) last ts bN htail (by simp) rfl hNlive8
            (fun x hx => hnodesLive x (List.mem_cons_of_mem (Val.ptr bN 0) hx))
        refine ⟨P, bP, hP, hload, hlive, ?_⟩
        refine Or.inr ?_
        rw [show (Val.ptr bN 0 :: m :: ms).dropLast =
          Val.ptr bN 0 :: (m :: ms).dropLast from rfl]
        rcases hmem with hPprev | hPmem
        · rw [hPprev]; simp
        · exact List.mem_cons_of_mem _ hPmem

end Diff
