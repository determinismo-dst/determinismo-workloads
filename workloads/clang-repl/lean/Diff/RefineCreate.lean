import Diff.RefineAssign

/-!
# `create`: a new `Value`, with or without storage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Diff.Sim

open Cpp Gen Diff

attribute [local irreducible] Gen.Fn.ofName

theorem exec_memset (w : World) (d : Nat) (od : Int) (c : Int) (n : Nat) (hn : n ≠ 0)
    (hd0 : d ≠ 0) (hd : d < w.mem.size) (hdl : (blk w.mem d).live = true) (hod : 0 ≤ od)
    (hds : od.toNat + n ≤ (blk w.mem d).cells.size) :
    exec (memset (.ptr d od) c n) w =
      (.ok ⟨⟩, { w with mem := w.mem.set! d { blk w.mem d with
        cells := setMany (blk w.mem d).cells od.toNat (List.replicate n (.byte (UInt8.ofNat (c % 256).toNat))) } }) := by
  unfold memset
  have : (n == 0) = false := by simp [hn]
  simp only [this, Bool.false_eq_true, ↓reduceIte, exec_bind]
  rw [exec_block w d od n _ hd0 hd hdl hod hds]
  exact exec_setCells w d od.toNat _ hd

theorem memset0 : (List.replicate 48 (Cell.byte (UInt8.ofNat 0))).toArray = VC.zero.arr := nrfl rfl

@[sx] theorem vc_zero_manual : VC.zero.manual = bytesOf 1 0 := nrfl rfl
@[sx] theorem vc_zero_kind : VC.zero.kind = bytesOf 4 0 := nrfl rfl
@[sx] theorem vc_zero_interp : VC.zero.interp = bytesOf 8 0 := nrfl rfl
@[sx] theorem vc_zero_opq : VC.zero.opq = bytesOf 8 0 := nrfl rfl
@[sx] theorem vc_zero_data : VC.zero.data = bytesOf 16 0 := nrfl rfl
@[sx] theorem vc_zero_pad : VC.zero.pad = bytesOf 11 0 := nrfl rfl

theorem getElem!_append_lt (l : List HB) (x : HB) (k : Nat) (h : k < l.length) : (l ++ [x])[k]! = l[k]! := by
  simp [getElem!_def, List.getElem?_append_left h]

theorem getElem!_append_eq (l : List HB) (x : HB) : (l ++ [x])[l.length]! = x := by
  simp [getElem!_def]

theorem st_push_lt (st : Array Nat) (S k : Nat) (h : k < st.size) : (st.push S)[k]! = st[k]! := by
  simp [getElem!_def, Array.getElem?_push, Nat.ne_of_lt h]

theorem st_push_eq (st : Array Nat) (S : Nat) : (st.push S)[st.size]! = S := by
  simp [getElem!_def, Array.getElem?_push]

theorem encode_push (st : Array Nat) (S : Nat) (e : ClangRepl.Value.Event)
    (he : ∀ d k off, e = .dtorCall d k off → k < st.size) : encode (st.push S) e = encode st e := by
  cases e with
  | dtorCall d k off => simp [encode, st_push_lt st S k (he d k off rfl)]
  | useAfterFree b => rfl

theorem slotRel_push (st : Array Nat) (S : Nat) (o : Option HV) (lv : Bool) (b : Block) (h : SlotRel st o lv b) :
    SlotRel (st.push S) o lv b := by
  obtain ⟨hl, v, hc, hok, hr⟩ := h
  refine ⟨hl, v, hc, hok, ?_⟩
  cases o with
  | none => exact hr
  | some hv =>
    obtain ⟨hlv, k, hk, hkind, hman, hp⟩ := hr
    refine ⟨hlv, k, hk, hkind, hman, fun hm => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hp hm
    exact ⟨h1, by simp; omega, by rw [st_push_lt _ _ _ h2]; exact h3⟩

/-- `R` after a `Value` gets a new storage: the storage pushed, block `S` (past the old heap). -/
theorem R_create (E base : Nat) (c : CSide) (m : HM) (w w' : World) (hR : R E base c m w) (i : Nat)
    (hi : i < m.slots.length) (hb : HB) (S : Nat) (hS : w.mem.size ≤ S) (hSw : S < w'.mem.size)
    (hG : w'.globals = w.globals) (hsz : w.mem.size ≤ w'.mem.size)
    (hfr : ∀ b < w.mem.size, b ≠ base + i → blk w'.mem b = blk w.mem b) (hev : w'.events = w.events)
    (hst : StoreRel E hb (blk w'.mem S))
    (hslot : SlotRel (c.storages.push S) (some { manual := true, ptr := m.heap.length }) true (blk w'.mem (base + i))) :
    R E base { c with live := c.live.set! i true, storages := c.storages.push S }
      (ClangRepl.Value.setSlot { m with heap := m.heap ++ [hb] } i (some { manual := true, ptr := m.heap.length })) w' := by
  have hb3 : 3 < base := by have := hR.base4; omega
  have h3 : 3 ≠ base + i := by omega
  have hsl := hR.slotIn
  have hns := hR.nst
  constructor
  · rw [hG]; exact hR.glob
  · have := hR.b3; omega
  · rw [hfr 3 hR.b3 h3]; exact hR.b3l
  · rw [hfr 3 hR.b3 h3]; exact hR.b3z
  · rw [hfr 3 hR.b3 h3]; exact hR.b3c
  · exact hR.base4
  · simp; exact hR.nsl
  · simp [ClangRepl.Value.setSlot]; exact hR.nlv
  · simp only [ClangRepl.Value.setSlot_slots_length]; exact hR.slotAt
  · simp only [ClangRepl.Value.setSlot_slots_length]; omega
  · intro j hj
    simp only [ClangRepl.Value.setSlot_slots_length] at hj
    rw [ClangRepl.Value.slot_setSlot _ i j _ (by simpa using hi)]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; rw [live_set_eq _ _ _ (by rw [hR.nlv]; exact hi)]; exact hslot
    · simp only [hij, ite_false]
      rw [live_set_ne _ _ _ _ (Ne.symm hij), hfr _ (by omega) (by omega)]
      have := hR.slot j hj
      simp only [ClangRepl.Value.slot] at this ⊢
      exact slotRel_push _ _ _ _ _ this
  · simp [ClangRepl.Value.setSlot]; exact hR.nst
  · intro k hk
    simp [ClangRepl.Value.setSlot] at hk ⊢
    rcases Nat.lt_or_ge k m.heap.length with h | h
    · rw [st_push_lt _ _ _ (by omega)]; have := hR.stIn k h; omega
    · have hk' : k = c.storages.size := by omega
      rw [hk', st_push_eq]; omega
  · intro k1 k2 h12 h2
    simp [ClangRepl.Value.setSlot] at h2
    rw [st_push_lt _ _ _ (by omega)]
    rcases Nat.lt_or_ge k2 m.heap.length with h | h
    · rw [st_push_lt _ _ _ (by omega)]; exact hR.stInc k1 k2 h12 h
    · have hk' : k2 = c.storages.size := by omega
      rw [hk', st_push_eq]; have := hR.stIn k1 (by omega); omega
  · intro k hk
    simp only [ClangRepl.Value.setSlot_heap, List.length_append, List.length_singleton] at hk ⊢
    rcases Nat.lt_or_ge k m.heap.length with h | h
    · rw [getElem!_append_lt _ _ _ h, st_push_lt _ _ _ (by omega)]
      have := hR.stIn k h
      rw [hfr _ (by omega) (by omega)]
      exact hR.store k h
    · have hk' : k = m.heap.length := by omega
      subst hk'
      rw [getElem!_append_eq, ← hns, st_push_eq]
      exact hst
  · simp only [ClangRepl.Value.setSlot_events]
    rw [hev, hR.ev]
    congr 1
    apply List.map_congr_left
    intro e he
    exact (encode_push _ _ e (fun d k off h => by subst h; rw [hns]; exact hR.evb d k off he)).symm
  · intro d k off h
    simp only [ClangRepl.Value.setSlot_events, ClangRepl.Value.setSlot_heap, List.length_append] at h ⊢
    have := hR.evb d k off h; omega

theorem storeRel_create (E : Nat) (dtor : Option Nat) (size n : Nat) (hs62 : size < 2 ^ 62) (hn63 : n < 2 ^ 63)
    (hdt : ∀ d, dtor = some d → d < 10 ∧ 1 ≤ n ∧ n ≤ E) (a : Nat) (ha : a = if size < 8 then 8 else size) :
    StoreRel E (ClangRepl.Value.createPayload dtor size n) { cells := (newStorage (dtVal dtor) a n).arr, what := "new[]" } := by
  have ha8 : 8 ≤ a := by split at ha <;> omega
  have hpl : (ClangRepl.Value.canary ++ List.replicate (a - 8) 0).length = a := by
    simp [ClangRepl.Value.canary]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [ClangRepl.Value.createPayload]; rw [← ha]; exact ha8
  · simp only [ClangRepl.Value.createPayload]; rw [← ha]; split at ha <;> omega
  · exact hn63
  · simp only [ClangRepl.Value.createPayload]; rw [← ha]; exact hpl
  · exact hdt
  · simp only [ClangRepl.Value.createPayload, Bool.false_eq_true, ite_false]
    rw [← ha]
    refine ⟨by simp, _, rfl, ⟨?_, rfl, rfl, rfl, rfl, ?_, ?_⟩⟩
    · simp [SC.ok_eq, newStorage, canaryCells_length] <;> omega
    · simp [newStorage, canaryCells_length] <;> omega
    · simp [newStorage, canaryCells, ClangRepl.Value.canary]

/-- What `create` needs: the sizes in range, and a destructor's number and element count. -/
def CreateOK (E : Nat) (alloc : Bool) (dtor : Option Nat) (size n : Nat) : Prop :=
  alloc = true → size < 2 ^ 62 ∧ n < 2 ^ 63 ∧ ∀ d, dtor = some d → d < 10 ∧ 1 ≤ n ∧ n ≤ E

set_option maxHeartbeats 4000000 in
theorem op_create (E base F : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (hF : E + 8 ≤ F)
    (i : Nat) (alloc : Bool) (dtor : Option Nat) (size n : Nat) (hok : CreateOK E alloc dtor size n) :
    ∃ c' w', exec (op F c (.create i alloc dtor size n)) w = (.ok c', w') ∧
      R E base c' (ClangRepl.Value.step m (.create i alloc dtor size n)) w' := by
  simp only [op]
  have hns : c.slots.size = m.slots.length := hR.nsl
  by_cases hi : i < m.slots.length
  · cases hsi : ClangRepl.Value.slot m i with
    | some lhs =>
      obtain ⟨_, hli, -⟩ := R_slot_some E base c m w hR i hi lhs hsi
      have hi' : i < c.slots.size := by omega
      simp only [hi', dite_true, hli, ite_true, exec_pure, ClangRepl.Value.step, hsi]
      exact ⟨c, w, rfl, by simp; exact hR⟩
    | none =>
      obtain ⟨hai, hli, hi0, hilt, hil, vi, hci, hoki⟩ := R_slot_none E base c m w hR i hi hsi
      have hi' : i < c.slots.size := by omega
      have hav : c.slots[i] = .ptr (base + i) 0 := by rw [← hai]; simp [getElem!_def, hi']
      obtain ⟨k, rfl⟩ : ∃ k, F = k + 4 := ⟨F - 4, by omega⟩
      have hz : 48 ≤ (blk w.mem (base + i)).cells.size := by simp [hci, vc_size _ hoki]
      have hw0 : 0 < w.mem.size := by omega
      obtain ⟨g1, g2, g3, g4⟩ := lookups w hR.glob
      have hG := hR.glob.symm
      have h3 := hR.b3
      have h3l := hR.b3l
      have h3z := hR.b3z
      have h3c := hR.b3c
      simp only [hi', dite_true, hli, Bool.false_eq_true, ite_false, hav, callN, mClear, mGetKind, mCreatePayload,
        mSetPtr, mSetKind, valueSize, offManual, ClangRepl.Value.step, hsi]
      have hb4 := hR.base4
      xrun [exec_memset, memset0, run_13, «clang::Value::clear()», spec_getKind]
      cases ha : alloc with
      | false =>
        xrun [spec_setKind]
        refine ⟨_, _, rfl, ?_⟩
        refine R_slot1 E base c _ m w _ hR i hi (some { manual := false }) true rfl ?_ ?_ rfl rfl rfl (by simp)
          (fun j hj => live_set_ne _ _ _ _ hj) (live_set_eq _ _ _ (by rw [hR.nlv]; exact hi)) ?_
        · simp only [Array.size_push, Array.size_setIfInBounds]; omega
        · intro b hb hne
          rw [blk_push_lt _ _ _ (by simp only [Array.size_setIfInBounds]; omega), blk_setIf_ne _ _ _ _ (Ne.symm hne)]
        · rw [blk_push_lt _ _ _ (by simp only [Array.size_setIfInBounds]; omega), blk_setIf_same _ _ _ _ rfl hilt]
          refine ⟨by simp [hil], _, rfl, by simp [VC.ok_eq], rfl, 0, by decide, rfl, rfl, by simp⟩
      | true =>
        obtain ⟨hs62, hn63, hdt⟩ := hok ha
        rcases dtor with _ | d
        · simp only [Val.null]
          by_cases h8 : 8 ≤ size
          · xrun [spec_CreatePayload, cpMem, spec_setPtr, spec_setKind]
            simp only [blockOf, exec_pure]
            refine ⟨_, _, rfl, ?_⟩
            refine R_create E base c m w _ hR i hi _ (w.mem.size + 1 + 1 + 1 + 1) (by omega) ?_ rfl ?_ ?_ rfl ?_ ?_
            · simp only [Array.size_push, Array.size_setIfInBounds]; omega
            · simp only [Array.size_push, Array.size_setIfInBounds]; omega
            · intro b hb hne
              simp (disch := sdisch) only [blk_push_lt, blk_setIf_ne]
            · simp (disch := sdisch) only [blk_push_lt, blk_push_eq]
              exact storeRel_create E none size n hs62 hn63 hdt size (by simp; omega)
            · simp (disch := sdisch) only [blk_push_lt, blk_setIf_same]
              refine ⟨by simp [hil], _, rfl, by simp [VC.ok_eq], rfl, 17, by decide, rfl, rfl, fun _ => ⟨rfl, ?_, ?_⟩⟩
              · have := hR.nst; simp; omega
              · dsimp only; rw [← hR.nst, st_push_eq]; simp
          · xrun [spec_CreatePayload_small, cpMem, spec_setPtr, spec_setKind]
            simp only [blockOf, exec_pure]
            refine ⟨_, _, rfl, ?_⟩
            refine R_create E base c m w _ hR i hi _ (w.mem.size + 1 + 1 + 1 + 1) (by omega) ?_ rfl ?_ ?_ rfl ?_ ?_
            · simp only [Array.size_push, Array.size_setIfInBounds]; omega
            · simp only [Array.size_push, Array.size_setIfInBounds]; omega
            · intro b hb hne
              simp (disch := sdisch) only [blk_push_lt, blk_setIf_ne]
            · simp (disch := sdisch) only [blk_push_lt, blk_push_eq]
              exact storeRel_create E none size n hs62 hn63 hdt 8 (by simp; omega)
            · simp (disch := sdisch) only [blk_push_lt, blk_setIf_same]
              refine ⟨by simp [hil], _, rfl, by simp [VC.ok_eq], rfl, 17, by decide, rfl, rfl, fun _ => ⟨rfl, ?_, ?_⟩⟩
              · have := hR.nst; simp; omega
              · dsimp only; rw [← hR.nst, st_push_eq]; simp
        · simp only [jitDtor_eq]
          by_cases h8 : 8 ≤ size
          · xrun [spec_CreatePayload, cpMem, spec_setPtr, spec_setKind]
            simp only [blockOf, exec_pure]
            refine ⟨_, _, rfl, ?_⟩
            refine R_create E base c m w _ hR i hi _ (w.mem.size + 1 + 1 + 1 + 1) (by omega) ?_ rfl ?_ ?_ rfl ?_ ?_
            · simp only [Array.size_push, Array.size_setIfInBounds]; omega
            · simp only [Array.size_push, Array.size_setIfInBounds]; omega
            · intro b hb hne
              simp (disch := sdisch) only [blk_push_lt, blk_setIf_ne]
            · simp (disch := sdisch) only [blk_push_lt, blk_push_eq]
              exact storeRel_create E (some d) size n hs62 hn63 hdt size (by simp; omega)
            · simp (disch := sdisch) only [blk_push_lt, blk_setIf_same]
              refine ⟨by simp [hil], _, rfl, by simp [VC.ok_eq], rfl, 17, by decide, rfl, rfl, fun _ => ⟨rfl, ?_, ?_⟩⟩
              · have := hR.nst; simp; omega
              · dsimp only; rw [← hR.nst, st_push_eq]; simp
          · xrun [spec_CreatePayload_small, cpMem, spec_setPtr, spec_setKind]
            simp only [blockOf, exec_pure]
            refine ⟨_, _, rfl, ?_⟩
            refine R_create E base c m w _ hR i hi _ (w.mem.size + 1 + 1 + 1 + 1) (by omega) ?_ rfl ?_ ?_ rfl ?_ ?_
            · simp only [Array.size_push, Array.size_setIfInBounds]; omega
            · simp only [Array.size_push, Array.size_setIfInBounds]; omega
            · intro b hb hne
              simp (disch := sdisch) only [blk_push_lt, blk_setIf_ne]
            · simp (disch := sdisch) only [blk_push_lt, blk_push_eq]
              exact storeRel_create E (some d) size n hs62 hn63 hdt 8 (by simp; omega)
            · simp (disch := sdisch) only [blk_push_lt, blk_setIf_same]
              refine ⟨by simp [hil], _, rfl, by simp [VC.ok_eq], rfl, 17, by decide, rfl, rfl, fun _ => ⟨rfl, ?_, ?_⟩⟩
              · have := hR.nst; simp; omega
              · dsimp only; rw [← hR.nst, st_push_eq]; simp
  · have hi' : ¬ i < c.slots.size := by omega
    simp only [hi', dite_false, exec_pure, ClangRepl.Value.step]
    refine ⟨c, w, rfl, ?_⟩
    split
    · exact hR
    · omega

end Diff.Sim
