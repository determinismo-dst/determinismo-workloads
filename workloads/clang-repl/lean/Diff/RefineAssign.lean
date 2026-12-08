import Diff.Refine

/-!
# The copy and move assignments
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Diff.Sim

open Cpp Gen Diff

attribute [local irreducible] Gen.Fn.ofName

/-! ## Hand-side facts for the assignments -/

theorem release_heap_length (m : HM) (p : Nat) : (ClangRepl.Value.release m p).heap.length = m.heap.length := by
  unfold ClangRepl.Value.release; split
  · rfl
  · split
    · rfl
    · split <;> simp

theorem release_heap_ne (m : HM) (p q : Nat) (h : q ≠ p) : (ClangRepl.Value.release m p).heap[q]! = m.heap[q]! := by
  unfold ClangRepl.Value.release; split
  · rfl
  · split
    · rfl
    · split <;> exact getElem!_set_ne' _ _ _ _ h

theorem release_heap_dec (m : HM) (p : Nat) (hp : p < m.heap.length) (hf : m.heap[p]!.freed = false)
    (h2 : 2 ≤ m.heap[p]!.refCnt) :
    (ClangRepl.Value.release m p).heap[p]! = { m.heap[p]! with refCnt := m.heap[p]!.refCnt - 1 } := by
  have hget := getElem?_of_lt' m.heap p hp
  simp only [ClangRepl.Value.release, hget, hf, Bool.false_eq_true, ite_false]
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  exact getElem!_set_eq' _ _ _ hp

/-- With no self-assignment, a copy-assignment's `Release` leaves the right-hand side's storage
live, and its count below the limit. -/
theorem copyAssign_pre (m : HM) (hI : ClangRepl.Value.Inv m) (hsl : m.slots.length < 2 ^ 31) (i j : Nat) (hij : i ≠ j)
    (lhs rhs : HV) (hsi : ClangRepl.Value.slot m i = some lhs) (hsj : ClangRepl.Value.slot m j = some rhs) :
    rhs.manual = true →
      (if lhs.manual then ClangRepl.Value.release m lhs.ptr else m).heap[rhs.ptr]!.freed = false ∧
      (if lhs.manual then ClangRepl.Value.release m lhs.ptr else m).heap[rhs.ptr]!.refCnt + 1 < 2 ^ 32 := by
  intro hm
  obtain ⟨hlt, hf, h1, hle⟩ := inv_owned m hI j rhs hsj hm
  cases hl : lhs.manual
  · simp only [Bool.false_eq_true, ite_false]; exact ⟨hf, by omega⟩
  · simp only [ite_true]
    by_cases he : rhs.ptr = lhs.ptr
    · have h2 := ClangRepl.Value.owners_two hij hsi hsj hl hm he
      obtain ⟨bl, hbl, -, hr, -⟩ := ClangRepl.Value.owned_live hI hsj hm
      have hb : m.heap[rhs.ptr]! = bl := by rw [getElem?_of_lt' _ _ hlt] at hbl; exact Option.some.inj hbl
      rw [← he] at h2
      have hge : 2 ≤ m.heap[rhs.ptr]!.refCnt := by rw [hb, hr]; exact h2
      rw [← he, release_heap_dec m rhs.ptr hlt hf hge]
      exact ⟨hf, show m.heap[rhs.ptr]!.refCnt - 1 + 1 < 2 ^ 32 by omega⟩
    · rw [release_heap_ne m lhs.ptr rhs.ptr he]; exact ⟨hf, by omega⟩

/-! ## The copy assignment -/

set_option maxHeartbeats 4000000 in
/-- `operator=(const Value &)` (Value.cpp 186-200), two different slots: the hand replica's
copy-assignment. -/
theorem rel_copyAssign (E base n : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (i j : Nat)
    (hi : i < m.slots.length) (hj : j < m.slots.length) (hij : i ≠ j) (lhs rhs : HV)
    (hsi : ClangRepl.Value.slot m i = some lhs) (hsj : ClangRepl.Value.slot m j = some rhs)
    (hpre1 : lhs.manual = true → m.heap[lhs.ptr]!.freed = false ∧ 1 ≤ m.heap[lhs.ptr]!.refCnt ∧ m.heap[lhs.ptr]!.refCnt < 2 ^ 32)
    (hpre2 : rhs.manual = true →
      (if lhs.manual then ClangRepl.Value.release m lhs.ptr else m).heap[rhs.ptr]!.freed = false ∧
      (if lhs.manual then ClangRepl.Value.release m lhs.ptr else m).heap[rhs.ptr]!.refCnt + 1 < 2 ^ 32)
    (hn : E + 3 ≤ n) (r : Except Sig Val × World)
    (hE : exec (run ext (n + 4) Fn.«clang::Value::operator=(const Value &)» [.ptr (base + i) 0, .ptr (base + j) 0]) w = r) :
    ∃ w', r = (.ok (.ptr (base + i) 0), w') ∧ w'.scopes = w.scopes ∧ w'.temps = w.temps ∧
      R E base c (let m1 := if lhs.manual then ClangRepl.Value.release m lhs.ptr else m
        let m2 := ClangRepl.Value.setSlot m1 i (some rhs)
        if rhs.manual then ClangRepl.Value.retain m2 rhs.ptr else m2) w' := by
  subst hE
  have hbij : base + i ≠ base + j := by omega
  obtain ⟨_, hli, hi0, hilt, hil, vi, hci, hoki, ki, hki32, hkindi, hmani, hptri⟩ := R_slot_some E base c m w hR i hi lhs hsi
  have hw0 : 0 < w.mem.size := by omega
  cases hl : lhs.manual with
  | true =>
    obtain ⟨hpf, hp1, hp2⟩ := hpre1 hl
    obtain ⟨rfl, hpl, hdata⟩ := hptri hl
    simp only [hl, ite_true] at hmani hpre2 ⊢
    have hk17 : decode (cellsAt (blk w.mem (base + i)).cells 32 4) = some 17 := by rw [hci, vc_get_kind _ hoki, hkindi]; rfl
    have hman1 : decode (cellsAt (blk w.mem (base + i)).cells 36 1) = some 1 := by rw [hci, vc_get_manual _ hoki, hmani]; rfl
    have hdat : cellsAt (blk w.mem (base + i)).cells 16 8 = ptrCells (.ptr c.storages[lhs.ptr]! 32) := by
      rw [hci, vc_get_data8 _ hoki, hdata]
    have hz : 48 ≤ (blk w.mem (base + i)).cells.size := by simp [hci, vc_size _ hoki]
    have hpl' : lhs.ptr < m.heap.length := by rw [← hR.nst]; exact hpl
    have hS0 := (R_store_ne E base c m w hR lhs.ptr hpl').2.2
    obtain ⟨g1, g2, g3, g4⟩ := lookups w hR.glob
    have hG := hR.glob.symm
    rw [run_11]
    unfold «clang::Value::operator=(const Value &)»
    xrun [spec_getPtr, spec_getFromPayload]
    generalize hE2 : exec (run ext _ Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» _) _ = r2
    obtain ⟨X, rfl, hXs, hXt, hRX⟩ := rel_release' E base n c m _ (by
        refine R_mem E base c m w _ hR rfl ?_ ?_ rfl
        · simp only [Array.size_push]; omega
        · intro b hb; simp (disch := sdisch) only [sx, sxc, sxd]) lhs.ptr hpl' hpf hp1 hp2 hn r2 hE2
    have hi1 : i < (ClangRepl.Value.release m lhs.ptr).slots.length := by simpa using hi
    have hj1 : j < (ClangRepl.Value.release m lhs.ptr).slots.length := by simpa using hj
    obtain ⟨_, hli', hi0', hilt', hil', vi', hci', hoki', -⟩ :=
      R_slot_some E base c _ X hRX i hi1 lhs (by rw [ClangRepl.Value.slot_release]; exact hsi)
    obtain ⟨_, hlj', hj0', hjlt', hjl', vj, hcj, hokj, kk, hk32, hkind, hman, hptr⟩ :=
      R_slot_some E base c _ X hRX j hj1 rhs (by rw [ClangRepl.Value.slot_release]; exact hsj)
    obtain ⟨li1, li2, li3, li4, li5, li6⟩ := (VC.ok_eq vi').mp hoki'
    obtain ⟨lj1, lj2, lj3, lj4, lj5, lj6⟩ := (VC.ok_eq vj).mp hokj
    have hkd : decode (cellsAt (blk X.mem (base + j)).cells 32 4) = some (kk : Int) := by
      rw [hcj, vc_get_kind _ hokj, hkind, decode_rc _ hk32]
    have hX0 : 0 < X.mem.size := by omega
    cases hr : rhs.manual with
    | true =>
      obtain ⟨hrf, hr2⟩ := hpre2 hr
      obtain ⟨rfl, hrl, hrdata⟩ := hptr hr
      simp only [hr, ite_true] at hman ⊢
      have hrl' : rhs.ptr < (ClangRepl.Value.release m lhs.ptr).heap.length := by rw [← hRX.nst]; exact hrl
      have hT0 := (R_store_ne E base c _ X hRX rhs.ptr hrl').2.2
      have hmd : decode (cellsAt (blk X.mem (base + j)).cells 36 1) = some 1 := by rw [hcj, vc_get_manual _ hokj, hman]; rfl
      clear g1 g2 g3 g4 hG
      obtain ⟨g1, g2, g3, g4⟩ := lookups X hRX.glob
      have hG := hRX.glob.symm
      xrun [spec_getPtr, spec_getFromPayload]
      generalize hE3 : exec (run ext _ Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Retain()» _) _ = r3
      have hsz1 : ∀ x : Block, base + i < (X.mem.setIfInBounds (base + i) x).size := by
        intro x; simp only [Array.size_setIfInBounds]; omega
      have hsz2 : ∀ x y : Block, base + i < ((X.mem.setIfInBounds (base + i) x).push y).size := by
        intro x y; simp only [Array.size_push, Array.size_setIfInBounds]; omega
      obtain ⟨X2, rfl, hX2s, hX2t, hRX2⟩ := rel_retain E base (n + 2) c
        (ClangRepl.Value.setSlot (ClangRepl.Value.release m lhs.ptr) i (some rhs)) _ (by
          refine R_slot1 E base c c _ X _ hRX i hi1 (some rhs) true rfl ?_ ?_ rfl rfl rfl rfl (fun _ _ => rfl) hli' ?_
          · simp only [Array.size_push, Array.size_setIfInBounds]; omega
          · intro b hb hne
            rw [blk_push_lt _ _ _ (by simp only [Array.size_push, Array.size_setIfInBounds]; omega)]
            rw [blk_push_lt _ _ _ (by simp only [Array.size_setIfInBounds]; omega)]
            rw [blk_setIf_ne _ _ _ _ (Ne.symm hne)]
          · rw [blk_push_lt _ _ _ (hsz2 _ _), blk_push_lt _ _ _ (hsz1 _), blk_setIf_same _ _ _ _ rfl hilt']
            refine ⟨by simp [hil'], _, rfl, ?_, rfl, 17, by decide, ?_, ?_, ?_⟩
            · simp [VC.ok_eq, *]
            · rfl
            · simp [hr]
            · intro _; exact ⟨rfl, hrl, by simpa using hrdata⟩)
        rhs.ptr (by simpa using hrl') (by simpa using hrf) (by simpa using hr2) r3 hE3
      xrun []
      refine ⟨_, rfl, by simp [hX2s], by simp [hX2t], ?_⟩
      exact R_mem E base _ _ X2 _ hRX2 rfl (Nat.le_refl _) (fun _ _ => rfl) rfl
    | false =>
      simp only [hr, Bool.false_eq_true, ite_false] at hman ⊢
      have hmd : decode (cellsAt (blk X.mem (base + j)).cells 36 1) = some 0 := by rw [hcj, vc_get_manual _ hokj, hman]; rfl
      xrun []
      refine ⟨_, rfl, by simp [hXs], by simp [hXt], ?_⟩
      refine R_slot1 E base c c _ X _ hRX i hi1 (some rhs) true rfl ?_ ?_ rfl rfl rfl rfl (fun _ _ => rfl) hli' ?_
      · simp only [Array.size_setIfInBounds]; omega
      · intro b _ hne; exact blk_setIf_ne _ _ _ _ (Ne.symm hne)
      · rw [blk_setIf_same _ _ _ _ rfl hilt']
        refine ⟨by simp [hil'], _, rfl, ?_, rfl, kk, hk32, ?_, ?_, ?_⟩
        · simp [VC.ok_eq, *]
        · simp [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ kk) (by omega : (kk : Int) < 4294967296)]
        · simp [hr]
        · simp [hr]
  | false =>
    simp only [hl, Bool.false_eq_true, ite_false] at hmani hpre2 ⊢
    have hman0 : decode (cellsAt (blk w.mem (base + i)).cells 36 1) = some 0 := by rw [hci, vc_get_manual _ hoki, hmani]; rfl
    obtain ⟨_, hlj, hj0, hjlt, hjl, vj, hcj, hokj, kk, hk32, hkind, hman, hptr⟩ := R_slot_some E base c m w hR j hj rhs hsj
    obtain ⟨li1, li2, li3, li4, li5, li6⟩ := (VC.ok_eq vi).mp hoki
    obtain ⟨lj1, lj2, lj3, lj4, lj5, lj6⟩ := (VC.ok_eq vj).mp hokj
    have hkd : decode (cellsAt (blk w.mem (base + j)).cells 32 4) = some (kk : Int) := by
      rw [hcj, vc_get_kind _ hokj, hkind, decode_rc _ hk32]
    cases hr : rhs.manual with
    | true =>
      obtain ⟨hrf, hr2⟩ := hpre2 hr
      obtain ⟨rfl, hrl, hrdata⟩ := hptr hr
      simp only [hr, ite_true] at hman ⊢
      have hrl' : rhs.ptr < m.heap.length := by rw [← hR.nst]; exact hrl
      have hT0 := (R_store_ne E base c m w hR rhs.ptr hrl').2.2
      have hmd : decode (cellsAt (blk w.mem (base + j)).cells 36 1) = some 1 := by rw [hcj, vc_get_manual _ hokj, hman]; rfl
      obtain ⟨g1, g2, g3, g4⟩ := lookups w hR.glob
      have hG := hR.glob.symm
      rw [run_11]
      unfold «clang::Value::operator=(const Value &)»
      xrun [spec_getPtr, spec_getFromPayload]
      generalize hE3 : exec (run ext _ Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Retain()» _) _ = r3
      have hsz1 : ∀ x : Block, base + i < (w.mem.setIfInBounds (base + i) x).size := by
        intro x; simp only [Array.size_setIfInBounds]; omega
      have hsz2 : ∀ x y : Block, base + i < ((w.mem.setIfInBounds (base + i) x).push y).size := by
        intro x y; simp only [Array.size_push, Array.size_setIfInBounds]; omega
      obtain ⟨X2, rfl, hX2s, hX2t, hRX2⟩ := rel_retain E base (n + 2) c (ClangRepl.Value.setSlot m i (some rhs)) _ (by
          refine R_slot1 E base c c _ w _ hR i hi (some rhs) true rfl ?_ ?_ rfl rfl rfl rfl (fun _ _ => rfl) hli ?_
          · simp only [Array.size_push, Array.size_setIfInBounds]; omega
          · intro b hb hne
            rw [blk_push_lt _ _ _ (by simp only [Array.size_push, Array.size_setIfInBounds]; omega)]
            rw [blk_push_lt _ _ _ (by simp only [Array.size_setIfInBounds]; omega)]
            rw [blk_setIf_ne _ _ _ _ (Ne.symm hne)]
          · rw [blk_push_lt _ _ _ (hsz2 _ _), blk_push_lt _ _ _ (hsz1 _), blk_setIf_same _ _ _ _ rfl hilt]
            refine ⟨by simp [hil], _, rfl, ?_, rfl, 17, by decide, ?_, ?_, ?_⟩
            · simp [VC.ok_eq, *]
            · rfl
            · simp [hr]
            · intro _; exact ⟨rfl, hrl, by simpa using hrdata⟩)
        rhs.ptr (by simpa using hrl') (by simpa using hrf) (by simpa using hr2) r3 hE3
      xrun []
      refine ⟨_, rfl, by simp [hX2s], by simp [hX2t], ?_⟩
      exact R_mem E base _ _ X2 _ hRX2 rfl (Nat.le_refl _) (fun _ _ => rfl) rfl
    | false =>
      simp only [hr, Bool.false_eq_true, ite_false] at hman ⊢
      have hmd : decode (cellsAt (blk w.mem (base + j)).cells 36 1) = some 0 := by rw [hcj, vc_get_manual _ hokj, hman]; rfl
      rw [run_11]
      unfold «clang::Value::operator=(const Value &)»
      xrun []
      refine ⟨_, rfl, rfl, rfl, ?_⟩
      refine R_slot1 E base c c _ w _ hR i hi (some rhs) true rfl ?_ ?_ rfl rfl rfl rfl (fun _ _ => rfl) hli ?_
      · simp only [Array.size_setIfInBounds]; omega
      · intro b _ hne; exact blk_setIf_ne _ _ _ _ (Ne.symm hne)
      · rw [blk_setIf_same _ _ _ _ rfl hilt]
        refine ⟨by simp [hil], _, rfl, ?_, rfl, kk, hk32, ?_, ?_, ?_⟩
        · simp [VC.ok_eq, *]
        · simp [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ kk) (by omega : (kk : Int) < 4294967296)]
        · simp [hr]
        · simp [hr]

/-! ## The move assignment -/

set_option maxHeartbeats 8000000 in
/-- `operator=(Value &&)` (Value.cpp 202-215), two different slots: the hand replica's
move-assignment. -/
theorem rel_moveAssign (E base n : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (i j : Nat)
    (hi : i < m.slots.length) (hj : j < m.slots.length) (hij : i ≠ j) (lhs rhs : HV)
    (hsi : ClangRepl.Value.slot m i = some lhs) (hsj : ClangRepl.Value.slot m j = some rhs)
    (hpre1 : lhs.manual = true → m.heap[lhs.ptr]!.freed = false ∧ 1 ≤ m.heap[lhs.ptr]!.refCnt ∧ m.heap[lhs.ptr]!.refCnt < 2 ^ 32)
    (hn : E + 3 ≤ n) (r : Except Sig Val × World)
    (hE : exec (run ext (n + 4) Fn.«clang::Value::operator=(Value &&)» [.ptr (base + i) 0, .ptr (base + j) 0]) w = r) :
    ∃ w', r = (.ok (.ptr (base + i) 0), w') ∧ w'.scopes = w.scopes ∧ w'.temps = w.temps ∧
      R E base c (ClangRepl.Value.setSlot (ClangRepl.Value.setSlot
        (if lhs.manual then ClangRepl.Value.release m lhs.ptr else m) i (some rhs)) j (some (ClangRepl.Value.reset rhs))) w' := by
  subst hE
  have hbij : base + i ≠ base + j := by omega
  have hbne : (base + i == base + j) = false := by simp [hij]
  obtain ⟨_, hli, hi0, hilt, hil, vi, hci, hoki, ki, hki32, hkindi, hmani, hptri⟩ := R_slot_some E base c m w hR i hi lhs hsi
  have hw0 : 0 < w.mem.size := by omega
  cases hl : lhs.manual with
  | true =>
    obtain ⟨hpf, hp1, hp2⟩ := hpre1 hl
    obtain ⟨rfl, hpl, hdata⟩ := hptri hl
    simp only [hl, ite_true] at hmani ⊢
    have hk17 : decode (cellsAt (blk w.mem (base + i)).cells 32 4) = some 17 := by rw [hci, vc_get_kind _ hoki, hkindi]; rfl
    have hman1 : decode (cellsAt (blk w.mem (base + i)).cells 36 1) = some 1 := by rw [hci, vc_get_manual _ hoki, hmani]; rfl
    have hdat : cellsAt (blk w.mem (base + i)).cells 16 8 = ptrCells (.ptr c.storages[lhs.ptr]! 32) := by
      rw [hci, vc_get_data8 _ hoki, hdata]
    have hz : 48 ≤ (blk w.mem (base + i)).cells.size := by simp [hci, vc_size _ hoki]
    have hpl' : lhs.ptr < m.heap.length := by rw [← hR.nst]; exact hpl
    have hS0 := (R_store_ne E base c m w hR lhs.ptr hpl').2.2
    obtain ⟨g1, g2, g3, g4⟩ := lookups w hR.glob
    have hG := hR.glob.symm
    rw [run_12]
    unfold «clang::Value::operator=(Value &&)»
    xrun [spec_getPtr, spec_getFromPayload]
    generalize hE2 : exec (run ext _ Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» _) _ = r2
    obtain ⟨X, rfl, hXs, hXt, hRX⟩ := rel_release' E base n c m _ (by
        refine R_mem E base c m w _ hR rfl ?_ ?_ rfl
        · simp only [Array.size_push]; omega
        · intro b hb; simp (disch := sdisch) only [sx, sxc, sxd]) lhs.ptr hpl' hpf hp1 hp2 hn r2 hE2
    have hi1 : i < (ClangRepl.Value.release m lhs.ptr).slots.length := by simpa using hi
    have hj1 : j < (ClangRepl.Value.release m lhs.ptr).slots.length := by simpa using hj
    obtain ⟨_, hli', hi0', hilt', hil', vi', hci', hoki', -⟩ :=
      R_slot_some E base c _ X hRX i hi1 lhs (by rw [ClangRepl.Value.slot_release]; exact hsi)
    obtain ⟨_, hlj', hj0', hjlt', hjl', vj, hcj, hokj, kk, hk32, hkind, hman, hptr⟩ :=
      R_slot_some E base c _ X hRX j hj1 rhs (by rw [ClangRepl.Value.slot_release]; exact hsj)
    obtain ⟨li1, li2, li3, li4, li5, li6⟩ := (VC.ok_eq vi').mp hoki'
    obtain ⟨lj1, lj2, lj3, lj4, lj5, lj6⟩ := (VC.ok_eq vj).mp hokj
    have hkd : decode (cellsAt (blk X.mem (base + j)).cells 32 4) = some (kk : Int) := by
      rw [hcj, vc_get_kind _ hokj, hkind, decode_rc _ hk32]
    have hX0 : 0 < X.mem.size := by omega
    xrun [run_20, run_21, run_22, run_23, run_24, run_25, run_26, run_27,
      «std::exchange(const class clang::Interpreter *&, nullptr_t &&)», «std::exchange(void *&, nullptr_t &&)»,
      «std::exchange(enum clang::Value::Kind &, enum clang::Value::Kind &&)», «std::exchange(_Bool &, _Bool &&)»,
      «std::__exchange(const class clang::Interpreter *&, nullptr_t &&)», «std::__exchange(void *&, nullptr_t &&)»,
      «std::__exchange(enum clang::Value::Kind &, enum clang::Value::Kind &&)», «std::__exchange(_Bool &, _Bool &&)»]
    refine ⟨_, rfl, by simp [hXs], by simp [hXt], ?_⟩
    refine R_slot2 E base c c _ X _ hRX i j hi1 hj1 hij (some rhs) (some (ClangRepl.Value.reset rhs)) true true rfl ?_ ?_
      rfl rfl rfl rfl (fun _ _ _ => rfl) hli' hlj' ?_ ?_
    · simp only [Array.size_push, Array.size_setIfInBounds]; omega
    · intro b hb hbi hbj
      simp (disch := sdisch) only [blk_push_lt, blk_setIf_ne]
    · simp (disch := sdisch) only [blk_push_lt, blk_setIf_ne, blk_setIf_same]
      refine ⟨by simp [hil'], _, rfl, ?_, rfl, kk, hk32, ?_, ?_, ?_⟩
      · simp [VC.ok_eq, *]
      · simp [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ kk) (by omega : (kk : Int) < 4294967296)]
      · rfl
      · intro hm; obtain ⟨h1, h2, h3⟩ := hptr hm; exact ⟨h1, h2, h3⟩
    · simp (disch := sdisch) only [blk_push_lt, blk_setIf_ne, blk_setIf_same]
      refine ⟨by simp [hjl'], _, rfl, ?_, rfl, 18, by decide, rfl, ?_, ?_⟩
      · simp [VC.ok_eq, *]
      · simp [ClangRepl.Value.reset]
      · simp [ClangRepl.Value.reset]
  | false =>
    simp only [hl, Bool.false_eq_true, ite_false] at hmani ⊢
    have hman0 : decode (cellsAt (blk w.mem (base + i)).cells 36 1) = some 0 := by rw [hci, vc_get_manual _ hoki, hmani]; rfl
    obtain ⟨_, hlj, hj0, hjlt, hjl, vj, hcj, hokj, kk, hk32, hkind, hman, hptr⟩ := R_slot_some E base c m w hR j hj rhs hsj
    obtain ⟨li1, li2, li3, li4, li5, li6⟩ := (VC.ok_eq vi).mp hoki
    obtain ⟨lj1, lj2, lj3, lj4, lj5, lj6⟩ := (VC.ok_eq vj).mp hokj
    have hkd : decode (cellsAt (blk w.mem (base + j)).cells 32 4) = some (kk : Int) := by
      rw [hcj, vc_get_kind _ hokj, hkind, decode_rc _ hk32]
    rw [run_12]
    unfold «clang::Value::operator=(Value &&)»
    xrun [run_20, run_21, run_22, run_23, run_24, run_25, run_26, run_27,
      «std::exchange(const class clang::Interpreter *&, nullptr_t &&)», «std::exchange(void *&, nullptr_t &&)»,
      «std::exchange(enum clang::Value::Kind &, enum clang::Value::Kind &&)», «std::exchange(_Bool &, _Bool &&)»,
      «std::__exchange(const class clang::Interpreter *&, nullptr_t &&)», «std::__exchange(void *&, nullptr_t &&)»,
      «std::__exchange(enum clang::Value::Kind &, enum clang::Value::Kind &&)», «std::__exchange(_Bool &, _Bool &&)»]
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    refine R_slot2 E base c c m w _ hR i j hi hj hij (some rhs) (some (ClangRepl.Value.reset rhs)) true true rfl ?_ ?_
      rfl rfl rfl rfl (fun _ _ _ => rfl) hli hlj ?_ ?_
    · simp only [Array.size_push, Array.size_setIfInBounds]; omega
    · intro b hb hbi hbj
      simp (disch := sdisch) only [blk_push_lt, blk_setIf_ne]
    · simp (disch := sdisch) only [blk_push_lt, blk_setIf_ne, blk_setIf_same]
      refine ⟨by simp [hil], _, rfl, ?_, rfl, kk, hk32, ?_, ?_, ?_⟩
      · simp [VC.ok_eq, *]
      · simp [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ kk) (by omega : (kk : Int) < 4294967296)]
      · rfl
      · intro hm; obtain ⟨h1, h2, h3⟩ := hptr hm; exact ⟨h1, h2, h3⟩
    · simp (disch := sdisch) only [blk_push_lt, blk_setIf_ne, blk_setIf_same]
      refine ⟨by simp [hjl], _, rfl, ?_, rfl, 18, by decide, rfl, ?_, ?_⟩
      · simp [VC.ok_eq, *]
      · simp [ClangRepl.Value.reset]
      · simp [ClangRepl.Value.reset]

/-! ## The assignment operations on the harness -/

theorem op_copyAssign (E base F : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (hI : ClangRepl.Value.Inv m)
    (hsl : m.slots.length < 2 ^ 31) (hF : E + 8 ≤ F) (i j : Nat) (hij : i ≠ j) :
    ∃ c' w', exec (op F c (.copyAssign i j)) w = (.ok c', w') ∧ R E base c' (ClangRepl.Value.step m (.copyAssign i j)) w' := by
  simp only [op]
  have hns : c.slots.size = m.slots.length := hR.nsl
  by_cases hi : i < m.slots.length
  · by_cases hj : j < m.slots.length
    · cases hsi : ClangRepl.Value.slot m i with
      | none =>
        obtain ⟨_, hli, -⟩ := R_slot_none E base c m w hR i hi hsi
        simp only [hli, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hsi]
        exact ⟨c, w, rfl, hR⟩
      | some lhs =>
        obtain ⟨hai, hli, -⟩ := R_slot_some E base c m w hR i hi lhs hsi
        cases hsj : ClangRepl.Value.slot m j with
        | none =>
          obtain ⟨_, hlj, -⟩ := R_slot_none E base c m w hR j hj hsj
          simp only [hlj, Bool.and_false, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hsi, hsj]
          exact ⟨c, w, rfl, hR⟩
        | some rhs =>
          obtain ⟨haj, hlj, -⟩ := R_slot_some E base c m w hR j hj rhs hsj
          obtain ⟨n, rfl⟩ : ∃ n, F = n + 4 := ⟨F - 4, by omega⟩
          simp only [hns, hi, hj, decide_true, hli, hlj, Bool.and_self, ite_true, hai, haj, callN,
            mCopyAssign, exec_bind', ClangRepl.Value.step, hsi, hsj]
          generalize hE : exec (run ext (n + 4) Fn.«clang::Value::operator=(const Value &)» _) w = r
          obtain ⟨X, rfl, -, -, hRX⟩ := rel_copyAssign E base n c m w hR i j hi hj hij lhs rhs hsi hsj
            (inv_pre m hI hsl i lhs hsi) (copyAssign_pre m hI hsl i j hij lhs rhs hsi hsj) (by omega) r hE
          exact ⟨_, X, rfl, hRX⟩
    · have hsj : ClangRepl.Value.slot m j = none := ClangRepl.Value.slot_none_of_ge (by omega)
      simp only [hns, hj, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure,
        ClangRepl.Value.step, hsj]
      exact ⟨c, w, rfl, by cases ClangRepl.Value.slot m i <;> exact hR⟩
  · have hsi : ClangRepl.Value.slot m i = none := ClangRepl.Value.slot_none_of_ge (by omega)
    simp only [hns, hi, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hsi]
    exact ⟨c, w, rfl, hR⟩

theorem op_moveAssign (E base F : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (hI : ClangRepl.Value.Inv m)
    (hsl : m.slots.length < 2 ^ 31) (hF : E + 8 ≤ F) (i j : Nat) :
    ∃ c' w', exec (op F c (.moveAssign i j)) w = (.ok c', w') ∧ R E base c' (ClangRepl.Value.step m (.moveAssign i j)) w' := by
  simp only [op]
  have hns : c.slots.size = m.slots.length := hR.nsl
  by_cases hi : i < m.slots.length
  · by_cases hj : j < m.slots.length
    · cases hsi : ClangRepl.Value.slot m i with
      | none =>
        obtain ⟨_, hli, -⟩ := R_slot_none E base c m w hR i hi hsi
        simp only [hli, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hsi]
        exact ⟨c, w, rfl, hR⟩
      | some lhs =>
        obtain ⟨hai, hli, hi0, hilt, -⟩ := R_slot_some E base c m w hR i hi lhs hsi
        cases hsj : ClangRepl.Value.slot m j with
        | none =>
          obtain ⟨_, hlj, -⟩ := R_slot_none E base c m w hR j hj hsj
          simp only [hlj, Bool.and_false, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hsi, hsj]
          exact ⟨c, w, rfl, hR⟩
        | some rhs =>
          obtain ⟨haj, hlj, -⟩ := R_slot_some E base c m w hR j hj rhs hsj
          obtain ⟨n, rfl⟩ : ∃ n, F = n + 4 := ⟨F - 4, by omega⟩
          simp only [hns, hi, hj, decide_true, hli, hlj, Bool.and_self, ite_true, hai, haj, callN,
            mMoveAssign, exec_bind', ClangRepl.Value.step, hsi, hsj]
          by_cases hij : i = j
          · subst hij
            simp only [ite_true]
            rw [run_12]
            unfold «clang::Value::operator=(Value &&)»
            xrun []
            exact ⟨_, _, rfl, R_mem E base c m w _ hR rfl (Nat.le_refl _) (fun _ _ => rfl) rfl⟩
          · simp only [hij, ite_false]
            generalize hE : exec (run ext (n + 4) Fn.«clang::Value::operator=(Value &&)» _) w = r
            obtain ⟨X, rfl, -, -, hRX⟩ := rel_moveAssign E base n c m w hR i j hi hj hij lhs rhs hsi hsj
              (inv_pre m hI hsl i lhs hsi) (by omega) r hE
            exact ⟨_, X, rfl, hRX⟩
    · have hsj : ClangRepl.Value.slot m j = none := ClangRepl.Value.slot_none_of_ge (by omega)
      simp only [hns, hj, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure,
        ClangRepl.Value.step, hsj]
      exact ⟨c, w, rfl, by cases ClangRepl.Value.slot m i <;> exact hR⟩
  · have hsi : ClangRepl.Value.slot m i = none := ClangRepl.Value.slot_none_of_ge (by omega)
    simp only [hns, hi, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hsi]
    exact ⟨c, w, rfl, hR⟩


end Diff.Sim
