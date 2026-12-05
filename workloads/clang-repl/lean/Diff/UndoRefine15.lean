import Diff.UndoRefine14

/-!
# Unhooking the last node of a three-node list

The deeper snoc case in miniature: `prefix = [m, m2]`, so the last node `n` follows `m2`.
The unhook stores at `m2.next` (`m2+0`) and `L.prev` (`L+8`); the head `m` is entirely in other
blocks, while `m2`'s fields are disjoint from `m2+0`. The result is the two-node list `[m, m2]`.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem unhook_three (w : World) (bL oL bM bM2 bN oN : Nat)
    (L m m2 n t0 t1 t : Val)
    (hL : PtrLiveAt w bL oL 24)
    (hLshape : L = .ptr bL (oL : Int))
    (hmShape : m = .ptr bM 0)
    (hmLive : PtrLiveAt w bM 0 32)
    (hmNeL : bM ≠ bL)
    (hmNeM2 : bM ≠ bM2)
    (hm2Shape : m2 = .ptr bM2 0)
    (hm2Live : PtrLiveAt w bM2 0 32)
    (hm2NeL : bM2 ≠ bL)
    (hnShape : n = .ptr bN (oN : Int))
    (h : NodesRep w L L n [m, m2, n] [t0, t1, t]) :
    ∃ w', Eval (unhook n) w = (.ok (), w') ∧ NodesRep w' L L m2 [m, m2] [t0, t1] := by
  subst hmShape
  subst hm2Shape
  subst hnShape
  subst hLshape
  -- m head
  rcases h with ⟨hLn, hmPrev, hmTu, htail⟩
  -- m2 head; tail singleton n
  rcases htail with ⟨hmNext, hm2Prev, hm2Tu, htail2⟩
  -- n singleton
  rcases htail2 with ⟨hm2Next, hnPrev, hnTu, _hrfl, hnNext, hLPrev⟩
  have hm2Live8 : PtrLiveAt w bM2 0 8 := by
    rcases hm2Live with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  obtain ⟨w', he, hrepEmpty⟩ :=
    unhook_single w bL oL bM2 0 bN oN (.ptr bL (oL : Int)) (.ptr bM2 0) (.ptr bN (oN : Int)) t
      hL rfl rfl hm2Live8 hm2NeL rfl ⟨hm2Next, hnPrev, hnTu, rfl, hnNext, hLPrev⟩
  have hw' : w' = (Eval (unhook (Val.ptr bN (oN : Int))) w).2 := by rw [he]
  have hnNext' : loadOpt w (Val.ptr bN (oN : Int)) .ptr = some (Val.ptr bL (oL : Int)) := hnNext
  have hL16 : PtrLiveAt w bL oL 16 := by
    rcases hL with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  have hL8 : PtrLiveAt w bL oL 8 := by
    rcases hL with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  have hm8 : PtrLiveAt w bM 8 8 := by
    rcases hmLive with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  have hm16 : PtrLiveAt w bM 16 8 := by
    rcases hmLive with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  have hm0 : PtrLiveAt w bM 0 8 := by
    rcases hmLive with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  have hm28 : PtrLiveAt w bM2 8 8 := by
    rcases hm2Live with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  have hm216 : PtrLiveAt w bM2 16 8 := by
    rcases hm2Live with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
  -- The six head loads.
  have hLn' : loadOpt w' (vAdd (.ptr bL (oL : Int)) 0) .ptr = some (.ptr bM 0) := by
    rw [hw']
    exact (unhook_load_frame w (.ptr bN (oN : Int)) (.ptr bM2 0) (.ptr bL (oL : Int))
      bN oN bM2 0 bL oL bL oL .ptr rfl rfl rfl hnPrev hnNext' hm2Live8 hL16 hL8
      (Ne.symm hm2NeL) (Or.inl (by omega))
      (Or.inr (Or.inl (by simp [Ty.size])))).trans hLn
  have hmPrev' : loadOpt w' (vAdd (.ptr bM 0) 8) .ptr = some (.ptr bL (oL : Int)) := by
    rw [hw']
    exact (unhook_load_frame w (.ptr bN (oN : Int)) (.ptr bM2 0) (.ptr bL (oL : Int))
      bN oN bM2 0 bL oL bM 8 .ptr rfl rfl rfl hnPrev hnNext' hm2Live8 hL16 hm8
      (Ne.symm hm2NeL) (Or.inl hmNeM2) (Or.inl hmNeL)).trans hmPrev
  have hmTu' : loadOpt w' (vAdd (.ptr bM 0) 16) .ptr = some (normPtr t0) := by
    rw [hw']
    exact (unhook_load_frame w (.ptr bN (oN : Int)) (.ptr bM2 0) (.ptr bL (oL : Int))
      bN oN bM2 0 bL oL bM 16 .ptr rfl rfl rfl hnPrev hnNext' hm2Live8 hL16 hm16
      (Ne.symm hm2NeL) (Or.inl hmNeM2) (Or.inl hmNeL)).trans hmTu
  have hmNext' : loadOpt w' (vAdd (.ptr bM 0) 0) .ptr = some (.ptr bM2 0) := by
    rw [hw']
    exact (unhook_load_frame w (.ptr bN (oN : Int)) (.ptr bM2 0) (.ptr bL (oL : Int))
      bN oN bM2 0 bL oL bM 0 .ptr rfl rfl rfl hnPrev hnNext' hm2Live8 hL16 hm0
      (Ne.symm hm2NeL) (Or.inl hmNeM2) (Or.inl hmNeL)).trans hmNext
  have hm2Prev' : loadOpt w' (vAdd (.ptr bM2 0) 8) .ptr = some (.ptr bM 0) := by
    rw [hw']
    exact (unhook_load_frame w (.ptr bN (oN : Int)) (.ptr bM2 0) (.ptr bL (oL : Int))
      bN oN bM2 0 bL oL bM2 8 .ptr rfl rfl rfl hnPrev hnNext' hm2Live8 hL16 hm28
      (Ne.symm hm2NeL) (Or.inr (Or.inr (by omega))) (Or.inl hm2NeL)).trans hm2Prev
  have hm2Tu' : loadOpt w' (vAdd (.ptr bM2 0) 16) .ptr = some (normPtr t1) := by
    rw [hw']
    exact (unhook_load_frame w (.ptr bN (oN : Int)) (.ptr bM2 0) (.ptr bL (oL : Int))
      bN oN bM2 0 bL oL bM2 16 .ptr rfl rfl rfl hnPrev hnNext' hm2Live8 hL16 hm216
      (Ne.symm hm2NeL) (Or.inr (Or.inr (by omega))) (Or.inl hm2NeL)).trans hm2Tu
  refine ⟨w', he, ?_⟩
  refine NodesRep.cons hLn' hmPrev' hmTu' ?_
  exact NodesRep.cons hmNext' hm2Prev' hm2Tu' hrepEmpty

end Diff
