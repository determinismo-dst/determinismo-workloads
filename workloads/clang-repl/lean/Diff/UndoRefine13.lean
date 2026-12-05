import Diff.UndoRefine12

/-!
# Unhooking the last node of a two-node list

The `prefix = [m]` snoc case: the last node `n` follows `m`, and unhooking `n` leaves the
one-node list `[m]`. This is the same-block case of the snoc induction: the store at `m.next`
(`m+0`) is disjoint from the head fields at `m+8`/`m+16`, and the sentinel store is in another
block.
-/

namespace Diff
open Cpp Gen

set_option maxHeartbeats 16000000

theorem unhook_two (w : World) (bL oL bM bN oN : Nat)
    (L m n t0 t : Val)
    (hL : PtrLiveAt w bL oL 24)
    (hLshape : L = .ptr bL (oL : Int))
    (hmShape : m = .ptr bM 0)
    (hmLive : PtrLiveAt w bM 0 32)
    (hmNeL : bM ≠ bL)
    (hnShape : n = .ptr bN (oN : Int))
    (h : NodesRep w L L n [m, n] [t0, t]) :
    ∃ w', Eval (unhook n) w = (.ok (), w') ∧ NodesRep w' L L m [m] [t0] := by
  subst hmShape
  subst hnShape
  subst hLshape
  -- head: L.next = m, m.prev = L, m.tu, tail singleton (m, n)
  rcases h with ⟨hLn, hmPrev, hmTu, htail⟩
  -- tail: m.next = n, n.prev = m, n.tu, n.next = L, L.prev = n
  rcases htail with ⟨hmNext, hnPrev, hnTu, _hrfl, hnNext, hLPrev⟩
  have hmLive8 : PtrLiveAt w bM 0 8 := by
    rcases hmLive with ⟨bl, hb, hbl, hlive, hbound⟩
    exact ⟨bl, hb, hbl, hlive, by omega⟩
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
  -- unhook the tail singleton
  obtain ⟨w', he, hrepEmpty⟩ :=
    unhook_single w bL oL bM 0 bN oN (.ptr bL (oL : Int)) (.ptr bM 0) (.ptr bN (oN : Int)) t
      hL rfl rfl hmLive8 hmNeL rfl ⟨hmNext, hnPrev, hnTu, rfl, hnNext, hLPrev⟩
  have hw' : w' = (Eval (unhook (Val.ptr bN (oN : Int))) w).2 := by rw [he]
  have hnNext' : loadOpt w (Val.ptr bN (oN : Int)) .ptr = some (Val.ptr bL (oL : Int)) := hnNext
  -- frame the head fields through the unhook stores
  have hframeNext : loadOpt w' (vAdd (.ptr bL (oL : Int)) 0) .ptr = some (.ptr bM 0) := by
    have hq : loadOpt w (vAdd (.ptr bL (oL : Int)) 0) .ptr = some (.ptr bM 0) := hLn
    -- load at L.next, store1 at m, store2 at L+8
    rw [hw']
    exact (unhook_load_frame w (.ptr bN (oN : Int)) (.ptr bM 0) (.ptr bL (oL : Int))
      bN oN bM 0 bL oL bL oL .ptr rfl rfl rfl hnPrev hnNext' hmLive8 hL16 hL8
      (Ne.symm hmNeL)
      (Or.inl (by omega))
      (Or.inr (Or.inl (by simp [Ty.size])))).trans hq
  have hframePrev : loadOpt w' (vAdd (.ptr bM 0) 8) .ptr = some (.ptr bL (oL : Int)) := by
    have hq : loadOpt w (vAdd (.ptr bM 0) 8) .ptr = some (.ptr bL (oL : Int)) := hmPrev
    rw [hw']
    exact (unhook_load_frame w (.ptr bN (oN : Int)) (.ptr bM 0) (.ptr bL (oL : Int))
      bN oN bM 0 bL oL bM 8 .ptr rfl rfl rfl hnPrev hnNext' hmLive8 hL16 hm8
      (Ne.symm hmNeL)
      (Or.inr (Or.inr (by omega)))
      (Or.inl (by omega))).trans hq
  have hframeTu : loadOpt w' (vAdd (.ptr bM 0) 16) .ptr = some (normPtr t0) := by
    have hq : loadOpt w (vAdd (.ptr bM 0) 16) .ptr = some (normPtr t0) := hmTu
    rw [hw']
    exact (unhook_load_frame w (.ptr bN (oN : Int)) (.ptr bM 0) (.ptr bL (oL : Int))
      bN oN bM 0 bL oL bM 16 .ptr rfl rfl rfl hnPrev hnNext' hmLive8 hL16 hm16
      (Ne.symm hmNeL)
      (Or.inr (Or.inr (by omega)))
      (Or.inl (by omega))).trans hq
  refine ⟨w', he, ?_⟩
  exact NodesRep.cons hframeNext hframePrev hframeTu hrepEmpty

end Diff
