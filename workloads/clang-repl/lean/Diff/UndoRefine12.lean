import Diff.UndoRefine11

/-!
# The last node's predecessor

For a nonempty spine, the last node's `prev` field points at the incoming `prev` (singleton) or
the penultimate node. This file extracts that value together with its `PtrLiveAt`, which is the
extra input the snoc induction needs for `unhook_load_frame`.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem NodesRep.lastPrev (w : World) (L prev last : Val) (nodes tus : List Val)
    (bP0 oP0 : Nat)
    (h : NodesRep w L prev last nodes tus) (hne : nodes ≠ [])
    (hprevShape : prev = .ptr bP0 (oP0 : Int))
    (hprevLive : PtrLiveAt w bP0 oP0 8)
    (hnodesLive : ∀ n ∈ nodes, ∃ b, n = .ptr b 0 ∧ PtrLiveAt w b 0 32) :
    ∃ (P : Val) (bP oP : Nat), P = .ptr bP (oP : Int) ∧
      loadOpt w (vAdd last 8) .ptr = some P ∧ PtrLiveAt w bP oP 8 ∧
      (P = prev ∨ P ∈ nodes) := by
  induction nodes generalizing prev last tus bP0 oP0 with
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
          refine ⟨prev, bP0, oP0, hprevShape, ?_, hprevLive, Or.inl rfl⟩
          simpa [vAdd] using hnPrev
        | cons t' ts' => cases htail
      | cons m ms =>
        obtain ⟨bN, hnEq, hNlive⟩ := hnodesLive n (by simp)
        subst hnEq
        have hNlive8 : PtrLiveAt w bN 0 8 := by
          rcases hNlive with ⟨bl, hb, hbl, hlive, hbound⟩
          exact ⟨bl, hb, hbl, hlive, by omega⟩
        obtain ⟨P, bP, oP, hP, hload, hlive, hmem⟩ :=
          ih (Val.ptr bN 0) last ts bN 0 htail (by simp) rfl hNlive8
            (fun x hx => hnodesLive x (List.mem_cons_of_mem (Val.ptr bN 0) hx))
        refine ⟨P, bP, oP, hP, hload, hlive, ?_⟩
        rcases hmem with hPprev | hPmem
        · exact Or.inr (by rw [hPprev]; simp)
        · exact Or.inr (List.mem_cons_of_mem (Val.ptr bN 0) hPmem)

end Diff