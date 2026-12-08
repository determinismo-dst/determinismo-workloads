import Diff.RefineCreate

/-!
# `construct`: the JIT writes the object's bytes into the payload
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Diff.Sim

open Cpp Gen Diff

attribute [local irreducible] Gen.Fn.ofName

/-- The writes, on the generated side's cells. -/
def writeC (p : List Cell) : List (Nat × UInt8) → List Cell
  | [] => p
  | (k, x) :: rest => writeC (p.set k (.byte x)) rest

theorem writeC_length (p : List Cell) (bs : List (Nat × UInt8)) : (writeC p bs).length = p.length := by
  induction bs generalizing p with
  | nil => rfl
  | cons kx rest ih => obtain ⟨k, x⟩ := kx; simp [writeC, ih]

theorem writeBytes_length (p : List UInt8) (bs : List (Nat × UInt8)) :
    (ClangRepl.Value.writeBytes p bs).length = p.length := by
  induction bs generalizing p with
  | nil => rfl
  | cons kx rest ih => obtain ⟨k, x⟩ := kx; simp [ClangRepl.Value.writeBytes, ih]

theorem writeC_head (p : List Cell) (hp : List UInt8) (bs : List (Nat × UInt8))
    (h : p.take 8 = (hp.take 8).map Cell.byte) :
    (writeC p bs).take 8 = ((ClangRepl.Value.writeBytes hp bs).take 8).map Cell.byte := by
  induction bs generalizing p hp with
  | nil => exact h
  | cons kx rest ih =>
    obtain ⟨k, x⟩ := kx
    apply ih
    rw [List.take_set, h, List.take_set, List.map_set]

theorem bytesOf_u8 (x : UInt8) : bytesOf 1 (x.toNat : Int) = [Cell.byte x] := by
  simp only [bytesOf, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Int.pow_zero, Int.ediv_one]
  congr
  rw [Int.emod_eq_of_lt (by omega) (by have := x.toNat_lt; omega)]
  simp

/-- The construct loop: each byte stored into the payload. -/
theorem exec_writes (bytes : List (Nat × UInt8)) (S : Nat) (s : SC) (W : World) (hS0 : S ≠ 0) (hS : S < W.mem.size)
    (hl : (blk W.mem S).live = true) (hc : (blk W.mem S).cells = s.arr) (hok : s.Ok)
    (hk : ∀ kx ∈ bytes, kx.1 < s.payload.length) :
    ∃ W', exec (forIn bytes PUnit.unit fun x _ => do
        let a ← ptrAdd (.ptr S 32) ↑x.fst
        store a (Ty.int 1 false) (Val.int ↑x.snd.toNat)
        pure (ForInStep.yield PUnit.unit)) W = (.ok PUnit.unit, W') ∧
      W'.mem.size = W.mem.size ∧ (blk W'.mem S).live = true ∧
      (blk W'.mem S).cells = { s with payload := writeC s.payload bytes }.arr ∧
      (∀ b, b ≠ S → blk W'.mem b = blk W.mem b) ∧
      W'.globals = W.globals ∧ W'.events = W.events ∧ W'.scopes = W.scopes ∧ W'.temps = W.temps := by
  induction bytes generalizing W s with
  | nil =>
    refine ⟨W, by simp [List.forIn_nil], rfl, hl, ?_, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
    rw [hc]; rfl
  | cons kx rest ih =>
    obtain ⟨k, x⟩ := kx
    have hk0 : k < s.payload.length := hk (k, x) (by simp)
    have hz : (32 + (k : Int)).toNat + 1 ≤ (blk W.mem S).cells.size := by
      rw [hc, sc_size _ hok]; omega
    rw [List.forIn_cons, exec_bind']
    simp only [exec_bind', exec_ptrAdd, kBind_ok]
    rw [exec_store_int W S (32 + k) 1 false _ hS0 hS hl (by omega) hz]
    simp only [kBind_ok, exec_pure]
    have hset : setMany (blk W.mem S).cells (32 + (k : Int)).toNat (bytesOf 1 (x.toNat : Int)) =
        { s with payload := s.payload.set k (.byte x) }.arr := by
      rw [hc, bytesOf_u8, show (32 + (k : Int)).toNat = 32 + k by omega, sc_set_byte _ hok _ hk0]
    rw [hset]
    generalize hs' : ({ s with payload := s.payload.set k (.byte x) } : SC) = s'
    have hok' : s'.Ok := by rw [← hs']; simp [SC.ok_eq] at hok ⊢; omega
    have hpl : s'.payload = s.payload.set k (.byte x) := by rw [← hs']
    obtain ⟨W', hE, hsz, hl', hc', hfr, hg, he, hsc, ht⟩ := ih s' { W with mem := W.mem.set! S { blk W.mem S with cells := s'.arr } }
      (by simpa using hS) (by rw [blk_set_same _ _ _ _ rfl hS]; exact hl) (by rw [blk_set_same _ _ _ _ rfl hS]) hok'
      (fun kx hkx => by rw [hpl, List.length_set]; exact hk kx (by simp [hkx]))
    refine ⟨W', hE, by simpa using hsz, hl', ?_, ?_, hg, he, hsc, ht⟩
    · rw [hc', hpl, ← hs']; rfl
    · intro b hb; rw [hfr b hb]; exact blk_set_ne _ _ _ _ (Ne.symm hb)

/-- What `construct` needs: the bytes written lie inside the payload (`AllocSize`). -/
def ConstructOK (m : HM) (i : Nat) (bytes : List (Nat × UInt8)) : Prop :=
  ∀ v, ClangRepl.Value.slot m i = some v → v.manual = true → ∀ kx ∈ bytes, kx.1 < m.heap[v.ptr]!.allocSize

set_option maxHeartbeats 2000000 in
theorem op_construct (E base F : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (hI : ClangRepl.Value.Inv m)
    (hF : E + 8 ≤ F) (i : Nat) (bytes : List (Nat × UInt8)) (hok : ConstructOK m i bytes) :
    ∃ c' w', exec (op F c (.construct i bytes)) w = (.ok c', w') ∧
      R E base c' (ClangRepl.Value.step m (.construct i bytes)) w' := by
  simp only [op]
  have hns : c.slots.size = m.slots.length := hR.nsl
  by_cases hi : i < m.slots.length
  · cases hsi : ClangRepl.Value.slot m i with
    | none =>
      obtain ⟨_, hli, -⟩ := R_slot_none E base c m w hR i hi hsi
      simp only [hli, Bool.and_false, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hsi]
      exact ⟨c, w, rfl, hR⟩
    | some v =>
      obtain ⟨hai, hli, hi0, hilt, hil, vi, hci, hoki, kk, hk32, hkind, hman, hptr⟩ := R_slot_some E base c m w hR i hi v hsi
      obtain ⟨n, rfl⟩ : ∃ n, F = n + 1 := ⟨F - 1, by omega⟩
      have hi' : i < c.slots.size := by omega
      have hz : 48 ≤ (blk w.mem (base + i)).cells.size := by simp [hci, vc_size _ hoki]
      simp only [hi', decide_true, hli, Bool.and_self, ite_true, hai, callN, mIsManual, mGetPtr, exec_bind',
        ClangRepl.Value.step, hsi]
      cases hm : v.manual with
      | false =>
        simp only [hm, Bool.false_eq_true, ite_false] at hman ⊢
        have hman0 : decode (cellsAt (blk w.mem (base + i)).cells 36 1) = some 0 := by rw [hci, vc_get_manual _ hoki, hman]; rfl
        rw [spec_isManuallyAlloc n w (base + i) hi0 hilt hil (by omega) (by rw [hman0]; rfl)]
        simp only [hman0, Option.getD_some, kBind_ok, ofBool_eq, exec_truthy_int]
        exact ⟨c, w, rfl, hR⟩
      | true =>
        obtain ⟨rfl, hpl, hdata⟩ := hptr hm
        simp only [hm, ite_true] at hman ⊢
        have hman1 : decode (cellsAt (blk w.mem (base + i)).cells 36 1) = some 1 := by rw [hci, vc_get_manual _ hoki, hman]; rfl
        have hk17 : decode (cellsAt (blk w.mem (base + i)).cells 32 4) = some 17 := by rw [hci, vc_get_kind _ hoki, hkind]; rfl
        have hdat : cellsAt (blk w.mem (base + i)).cells 16 8 = ptrCells (.ptr c.storages[v.ptr]! 32) := by
          rw [hci, vc_get_data8 _ hoki, hdata]
        have hpl' : v.ptr < m.heap.length := by rw [← hR.nst]; exact hpl
        obtain ⟨hS1, hS2, hS0⟩ := R_store_ne E base c m w hR v.ptr hpl'
        obtain ⟨-, hf, -, -⟩ := inv_owned m hI i v hsi hm
        obtain ⟨hbok, hst⟩ := hR.store v.ptr hpl'
        rw [hf] at hst
        simp only [Bool.false_eq_true, ite_false] at hst
        obtain ⟨hl, s, hcells, hso, hsrc, hsdt, hsasz, hsel, hspl, hshd⟩ := hst
        rw [spec_isManuallyAlloc n w (base + i) hi0 hilt hil (by omega) (by rw [hman1]; rfl)]
        simp only [hman1, Option.getD_some, kBind_ok, ofBool_eq, exec_truthy_int]
        simp only [show ((1 : Int) != 0) = true by decide, ite_true, decide_true, exec_bind']
        rw [spec_getPtr n w (base + i) hi0 hilt hil hz hk17, hdat, ptrVal_ptrCells_ptr _ _ hS0, kBind_ok]
        obtain ⟨W', hE, hsz, hl', hc', hfr, hg, he, -, -⟩ := exec_writes bytes c.storages[v.ptr]! s w hS0 hS2 hl hcells hso
          (fun kx hkx => by rw [hspl]; exact hok v hsi hm kx hkx)
        rw [hE]
        simp only [kBind_ok, exec_pure]
        have hget := getElem?_of_lt' m.heap v.ptr hpl'
        simp only [hget]
        refine ⟨c, W', rfl, ?_⟩
        refine R_store E base c m _ w W' hR v.ptr hpl' hg (by omega) (fun b _ hb => hfr b hb) rfl (by simp)
          (fun j hj => getElem!_set_ne' _ _ _ _ hj) ?_ (by rw [he]; exact hR.ev)
          (fun d j off h => by rw [List.length_set]; exact hR.evb d j off h)
        rw [getElem!_set_eq' _ _ _ hpl']
        refine ⟨⟨hbok.asz8, hbok.aszB, hbok.elB, by rw [writeBytes_length]; exact hbok.plen, hbok.dt⟩, ?_⟩
        simp only [hf, Bool.false_eq_true, ite_false]
        refine ⟨hl', _, hc', ⟨?_, hsrc, hsdt, hsasz, hsel, ?_, ?_⟩⟩
        · simp [SC.ok_eq, writeC_length] at hso ⊢; omega
        · rw [writeC_length]; exact hspl
        · exact writeC_head _ _ _ hshd
  · have hi' : ¬ i < c.slots.size := by omega
    have hsi : ClangRepl.Value.slot m i = none := ClangRepl.Value.slot_none_of_ge (by omega)
    simp only [hi', decide_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hsi]
    exact ⟨c, w, rfl, hR⟩

end Diff.Sim
