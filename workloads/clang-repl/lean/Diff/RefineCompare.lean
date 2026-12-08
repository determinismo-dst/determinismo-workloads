import Diff.RefineConstruct

/-!
# The comparison finds no difference
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Diff.Sim

open Cpp Gen Diff

attribute [local irreducible] Gen.Fn.ofName

theorem idxOf_inc (st : Array Nat) (hinc : ∀ k1 k2, k1 < k2 → k2 < st.size → st[k1]! < st[k2]!) (k : Nat)
    (hk : k < st.size) : st.idxOf? st[k]! = some k := by
  have h1 : st.idxOf? st[k]! = List.idxOf? st[k]! st.toList := by
    rw [← List.idxOf?_toArray, Array.toArray_toList]
  rw [h1, List.idxOf?_eq_some_iff]
  refine ⟨by simpa using hk, by simp [getElem!_pos st k hk], fun j hj => ?_⟩
  have := hinc j k hj hk
  simp only [Array.getElem_toList] at *
  rw [getElem!_pos st j (by omega)] at this
  omega

theorem firstDiff_none (xs : List (M (Option String))) (w : World) (h : ∀ x ∈ xs, exec x w = (.ok none, w)) :
    exec (firstDiff xs) w = (.ok none, w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [firstDiff, exec_bind', h x (by simp), kBind_ok]
    exact ih (fun y hy => h y (by simp [hy]))

theorem compareSlot_ok (E base n : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (i : Nat)
    (hi : i < m.slots.length) : exec (compareSlot (n + 1) m c i) w = (.ok none, w) := by
  unfold compareSlot
  cases hs : ClangRepl.Value.slot m i with
  | none =>
    obtain ⟨_, hli, -⟩ := R_slot_none E base c m w hR i hi hs
    simp only [hli]; rfl
  | some hv =>
    obtain ⟨hai, hli, hi0, hilt, hil, vi, hci, hoki, kk, hk32, hkind, hman, hptr⟩ := R_slot_some E base c m w hR i hi hv hs
    simp only [hli, hai, callN, mIsManual, mGetPtr, exec_bind']
    cases hm : hv.manual with
    | false =>
      simp only [hm, Bool.false_eq_true, ite_false] at hman
      have hman0 : decode (cellsAt (blk w.mem (base + i)).cells 36 1) = some 0 := by rw [hci, vc_get_manual _ hoki, hman]; rfl
      have hz : 48 ≤ (blk w.mem (base + i)).cells.size := by simp [hci, vc_size _ hoki]
      xrun [spec_isManuallyAlloc]
    | true =>
      obtain ⟨rfl, hpl, hdata⟩ := hptr hm
      simp only [hm, ite_true] at hman
      have hman1 : decode (cellsAt (blk w.mem (base + i)).cells 36 1) = some 1 := by rw [hci, vc_get_manual _ hoki, hman]; rfl
      have hk17 : decode (cellsAt (blk w.mem (base + i)).cells 32 4) = some 17 := by rw [hci, vc_get_kind _ hoki, hkind]; rfl
      have hdat : cellsAt (blk w.mem (base + i)).cells 16 8 = ptrCells (.ptr c.storages[hv.ptr]! 32) := by
        rw [hci, vc_get_data8 _ hoki, hdata]
      have hpl' : hv.ptr < m.heap.length := by rw [← hR.nst]; exact hpl
      obtain ⟨-, -, hS0⟩ := R_store_ne E base c m w hR hv.ptr hpl'
      have hz : 48 ≤ (blk w.mem (base + i)).cells.size := by simp [hci, vc_size _ hoki]
      have hidx := idxOf_inc c.storages (fun k1 k2 h12 h2 => hR.stInc k1 k2 h12 (by rw [← hR.nst]; exact h2)) hv.ptr hpl
      xrun [spec_isManuallyAlloc, spec_getPtr]
      simp [blockOf, hidx]

theorem compareStorage_ok (E base : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w)
    (hI : ClangRepl.Value.Inv m) (hsl : m.slots.length < 2 ^ 31) (k : Nat) (hk : k < m.heap.length) :
    exec (compareStorage m c w k) w = (.ok none, w) := by
  unfold compareStorage
  obtain ⟨-, hst⟩ := hR.store k hk
  obtain ⟨hS1, hS2, hS0⟩ := R_store_ne E base c m w hR k hk
  have hget : w.mem[c.storages[k]!]? = some (blk w.mem c.storages[k]!) := by
    simp [blk, Array.getElem?_eq_getElem hS2]
  have hget2 := getElem?_of_lt' _ _ hk
  generalize hhb : m.heap[k]! = hb at hst hget2
  generalize hS : c.storages[k]! = S at hS0 hS1 hS2 hst hget
  cases hf : hb.freed with
  | true =>
    simp only [hf, ite_true] at hst
    simp only [hget, Option.map_some, Option.getD_some, hst, hf]
    rfl
  | false =>
    simp only [hf, Bool.false_eq_true, ite_false] at hst
    obtain ⟨hl, s, hcells, hso, hsrc, -⟩ := hst
    have hrc : hb.refCnt < 2 ^ 32 := by
      have h1 := hI.live k hb hget2 hf
      have h2 : ClangRepl.Value.owners m k ≤ m.slots.length := List.countP_le_length
      omega
    have hz : 4 ≤ (blk w.mem S).cells.size := by rw [hcells, sc_size _ hso]; omega
    have hd : decode (cellsAt (blk w.mem S).cells 0 4) = some (hb.refCnt : Int) := by
      rw [hcells, sc_get_rc _ hso, hsrc, decode_rc _ hrc]
    simp only [hget, Option.map_some, Option.getD_some, hl, hf]
    simp only [show (true == false) = false by rfl, Bool.false_eq_true, ite_false, ite_true, exec_bind']
    rw [exec_load_int w _ 0 4 false hS0 hS2 hl (by omega) (by simpa using hz) (by simp [hd])]
    have hm : (hb.refCnt : Int) % 4294967296 = hb.refCnt := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [wrap_eq, Bool.false_and, Bool.false_eq_true, ite_false, kBind_ok, exec_toInt, Int.toNat_zero]
    rw [hd]
    simp [hm]

theorem filterMap_congr' {α β : Type} (f g : α → Option β) (l : List α) (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x (by simp)]
    rw [ih (fun y hy => h y (by simp [hy]))]

theorem genDtors_eq (E base : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) :
    genDtors w c = handDtors m := by
  unfold genDtors handDtors
  rw [hR.ev, List.toList_toArray, List.filterMap_map]
  apply filterMap_congr'
  intro e he
  cases e with
  | dtorCall d k off =>
    have hk := hR.evb d k off he
    have hidx := idxOf_inc c.storages (fun k1 k2 h12 h2 => hR.stInc k1 k2 h12 (by rw [← hR.nst]; exact h2)) k
      (by rw [hR.nst]; exact hk)
    simp [encode, hidx, payloadOffset]
    omega
  | useAfterFree b => rfl

theorem compare_ok (E base n : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w)
    (hI : ClangRepl.Value.Inv m) (hsl : m.slots.length < 2 ^ 31) :
    exec (compare (n + 1) m c) w = (.ok none, w) := by
  unfold compare
  have h1 := firstDiff_none ((List.range c.slots.size).map (compareSlot (n + 1) m c)) w (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact compareSlot_ok E base n c m w hR i (by rw [← hR.nsl]; simpa using hi))
  have h2 := firstDiff_none ((List.range c.storages.size).map (compareStorage m c w)) w (by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact compareStorage_ok E base c m w hR hI hsl k (by rw [← hR.nst]; simpa using hk))
  have h3 : (c.storages.size != m.heap.length) = false := by simp [hR.nst]
  have h4 : (genDtors w c != handDtors m) = false := by simp [genDtors_eq E base c m w hR]
  simp only [exec_bind', exec_get, kBind_ok, h1, h2, h3, h4, Bool.false_eq_true, ite_false, exec_pure]

end Diff.Sim
