import Diff.Specs
import Diff.Value

/-!
# The generated Value.cpp refines the hand replica

`R` relates a state of the hand replica (`ClangRepl.Value.M`) to the generated code's world: each
slot's `Value` object and each storage block hold what the hand replica says, and the destructor
calls recorded are the hand replica's, in the generated code's terms. The lemmas here show that
each operation, run on both sides, keeps `R`; `Diff.Sim.refines` puts them together.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Diff.Sim

open Cpp Gen Diff

abbrev HM := ClangRepl.Value.M
abbrev HB := ClangRepl.Value.Block
abbrev HV := ClangRepl.Value.Val

/-- The destructor pointer a storage holds. -/
def dtVal : Option Nat → Val
  | some d => .fn (jitName d)
  | none => .ptr 0 0

/-- A hand event in the generated code's terms. -/
def encode (st : Array Nat) : ClangRepl.Value.Event → Event
  | .dtorCall d k off => { what := "dtor", args := [.int d, .ptr st[k]! (32 + (off : Int))] }
  | .useAfterFree _ => { what := "uaf", args := [] }

/-- The facts about a hand block that never change after `CreatePayload`. -/
structure HBOk (E : Nat) (hb : HB) : Prop where
  asz8 : 8 ≤ hb.allocSize
  aszB : hb.allocSize < 2 ^ 62
  elB : hb.elements < 2 ^ 63
  plen : hb.payload.length = hb.allocSize
  dt : ∀ d, hb.dtor = some d → d < 10 ∧ 1 ≤ hb.elements ∧ hb.elements ≤ E

/-- A live storage block holds the hand block: the header's fields, and the payload's first 8
bytes (the ones `IsAlive` reads). -/
structure SCRel (hb : HB) (s : SC) : Prop where
  ok : s.Ok
  rc : s.rc = bytesOf 4 hb.refCnt
  dtor : s.dtor = ptrCells (dtVal hb.dtor)
  asz : s.asz = bytesOf 8 hb.allocSize
  elems : s.elems = bytesOf 8 hb.elements
  plen : s.payload.length = hb.allocSize
  head : s.payload.take 8 = (hb.payload.take 8).map Cell.byte

def StoreRel (E : Nat) (hb : HB) (b : Block) : Prop :=
  HBOk E hb ∧ (if hb.freed then b.live = false else b.live = true ∧ ∃ s : SC, b.cells = s.arr ∧ SCRel hb s)

/-- A slot's `Value` object holds the hand value: `IsManuallyAlloc`, `ValueKind` (`K_PtrOrObj`
with storage), and the storage's payload in `Data`. -/
def ValRel (st : Array Nat) (hv : HV) (v : VC) : Prop :=
  ∃ k : Nat, k < 2 ^ 32 ∧ v.kind = bytesOf 4 k ∧ v.manual = bytesOf 1 (if hv.manual then 1 else 0) ∧
    (hv.manual = true → k = 17 ∧ hv.ptr < st.size ∧ v.data.take 8 = ptrCells (.ptr st[hv.ptr]! 32))

def SlotRel (st : Array Nat) (o : Option HV) (live : Bool) (b : Block) : Prop :=
  b.live = true ∧ ∃ v : VC, b.cells = v.arr ∧ v.Ok ∧
    match o with
    | none => live = false
    | some hv => live = true ∧ ValRel st hv v

structure R (E base : Nat) (c : CSide) (m : HM) (w : World) : Prop where
  glob : w.globals = G0
  b3 : 3 < w.mem.size
  b3l : (blk w.mem 3).live = true
  b3z : 8 ≤ (blk w.mem 3).cells.size
  b3c : cellsAt (blk w.mem 3).cells 0 8 = canaryCells
  base4 : 4 ≤ base
  nsl : c.slots.size = m.slots.length
  nlv : c.live.size = m.slots.length
  slotAt : ∀ i < m.slots.length, c.slots[i]! = .ptr (base + i) 0
  slotIn : base + m.slots.length ≤ w.mem.size
  slot : ∀ i < m.slots.length, SlotRel c.storages (ClangRepl.Value.slot m i) c.live[i]! (blk w.mem (base + i))
  nst : c.storages.size = m.heap.length
  stIn : ∀ k < m.heap.length, base + m.slots.length ≤ c.storages[k]! ∧ c.storages[k]! < w.mem.size
  stInc : ∀ k1 k2, k1 < k2 → k2 < m.heap.length → c.storages[k1]! < c.storages[k2]!
  store : ∀ k < m.heap.length, StoreRel E m.heap[k]! (blk w.mem c.storages[k]!)
  ev : w.events = (m.events.map (encode c.storages)).toArray
  evb : ∀ d k off, ClangRepl.Value.Event.dtorCall d k off ∈ m.events → k < m.heap.length

/-! ## Changing one storage -/

/-- `R` after a change to storage `k` alone (and blocks pushed past the end). -/
theorem R_store (E base : Nat) (c : CSide) (m m' : HM) (w w' : World) (hR : R E base c m w) (k : Nat)
    (hk : k < m.heap.length) (hG : w'.globals = w.globals) (hsz : w.mem.size ≤ w'.mem.size)
    (hfr : ∀ b < w.mem.size, b ≠ c.storages[k]! → blk w'.mem b = blk w.mem b)
    (hsl : m'.slots = m.slots) (hhl : m'.heap.length = m.heap.length)
    (hho : ∀ j, j ≠ k → m'.heap[j]! = m.heap[j]!)
    (hst : StoreRel E m'.heap[k]! (blk w'.mem c.storages[k]!))
    (hev : w'.events = (m'.events.map (encode c.storages)).toArray)
    (hevb : ∀ d j off, ClangRepl.Value.Event.dtorCall d j off ∈ m'.events → j < m'.heap.length) :
    R E base c m' w' := by
  have hsk := hR.stIn k hk
  have h3 : 3 ≠ c.storages[k]! := by have := hR.base4; omega
  have hslot : ∀ i, ClangRepl.Value.slot m' i = ClangRepl.Value.slot m i := by
    intro i; simp [ClangRepl.Value.slot, hsl]
  constructor
  · rw [hG]; exact hR.glob
  · have := hR.b3; omega
  · rw [hfr 3 hR.b3 h3]; exact hR.b3l
  · rw [hfr 3 hR.b3 h3]; exact hR.b3z
  · rw [hfr 3 hR.b3 h3]; exact hR.b3c
  · exact hR.base4
  · rw [hsl]; exact hR.nsl
  · rw [hsl]; exact hR.nlv
  · rw [hsl]; exact hR.slotAt
  · rw [hsl]; have := hR.slotIn; omega
  · intro i hi
    rw [hsl] at hi
    rw [hslot, hfr _ (by have := hR.slotIn; omega) (by omega)]
    exact hR.slot i hi
  · rw [hhl]; exact hR.nst
  · intro j hj; rw [hhl] at hj; rw [hsl]; have := hR.stIn j hj; omega
  · intro k1 k2 h12 h2; rw [hhl] at h2; exact hR.stInc k1 k2 h12 h2
  · intro j hj
    rw [hhl] at hj
    by_cases hjk : j = k
    · subst hjk; exact hst
    · rw [hho j hjk]
      have hne : c.storages[j]! ≠ c.storages[k]! := by
        rcases Nat.lt_or_gt_of_ne hjk with h | h
        · exact Nat.ne_of_lt (hR.stInc j k h hk)
        · exact Nat.ne_of_gt (hR.stInc k j h hj)
      rw [hfr _ (hR.stIn j hj).2 hne]
      exact hR.store j hj
  · exact hev
  · exact hevb

/-! ## Release -/

theorem isBytes_map (l : List UInt8) : isBytes (l.map Cell.byte) = true := by
  induction l <;> simp_all [isBytes]

theorem bytesOfCells_map (l : List UInt8) : bytesOfCells (l.map Cell.byte) = l := by
  induction l <;> simp_all [bytesOfCells]

theorem getElem!_set_ne' (l : List HB) (k j : Nat) (x : HB) (h : j ≠ k) : (l.set k x)[j]! = l[j]! := by
  simp [List.getElem?_set_ne (Ne.symm h)]

theorem getElem!_set_eq' (l : List HB) (k : Nat) (x : HB) (h : k < l.length) : (l.set k x)[k]! = x := by
  simp [h]

theorem getElem?_of_lt' (l : List HB) (k : Nat) (h : k < l.length) : l[k]? = some l[k]! := by
  simp [h]

theorem decode_rc (r : Nat) (h : r < 2 ^ 32) : decode (bytesOf 4 r) = some (r : Int) := by
  rw [decode_bytesOf _ _ (by omega)]
  congr 1
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem decode_8 (r : Nat) (h : r < 2 ^ 63) : decode (bytesOf 8 r) = some (r : Int) := by
  rw [decode_bytesOf _ _ (by omega)]
  congr 1
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem dtorEvents_enc (st : Array Nat) (k d : Nat) (hb : HB) (hd : hb.dtor = some d) (ha : ClangRepl.Value.isAlive hb = true) :
    ((ClangRepl.Value.dtorEvents k hb).map (encode st)).toArray = dtorEvs d st[k]! (hb.allocSize / hb.elements) hb.elements := by
  simp only [ClangRepl.Value.dtorEvents, hd, ha, ite_true, dtorEvs, List.map_map]
  congr 1

theorem dtorEvents_none (k : Nat) (hb : HB) (hd : hb.dtor = none) : ClangRepl.Value.dtorEvents k hb = [] := by
  simp [ClangRepl.Value.dtorEvents, hd]

theorem dtorEvents_dead (k : Nat) (hb : HB) (ha : ClangRepl.Value.isAlive hb = false) :
    ClangRepl.Value.dtorEvents k hb = [] := by
  unfold ClangRepl.Value.dtorEvents; split <;> simp [ha]

theorem dtorEvents_mem (k d j off : Nat) (hb : HB) (h : ClangRepl.Value.Event.dtorCall d j off ∈ ClangRepl.Value.dtorEvents k hb) :
    j = k := by
  unfold ClangRepl.Value.dtorEvents at h; split at h
  · split at h
    · simp at h; obtain ⟨_, _, h⟩ := h; exact h.2.1.symm
    · simp at h
  · simp at h

set_option maxHeartbeats 1000000 in
/-- `Release` on a live storage, `RefCnt` at least 1: the hand replica's `release`. -/
theorem rel_release (E base n : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (k : Nat)
    (hk : k < m.heap.length) (hf : m.heap[k]!.freed = false) (h1 : 1 ≤ m.heap[k]!.refCnt)
    (h2 : m.heap[k]!.refCnt < 2 ^ 32) (hn : E + 3 ≤ n) :
    ∃ w', exec (run ext (n + 3) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» [.ptr c.storages[k]! 0]) w =
      (.ok .unit, w') ∧ w'.scopes = w.scopes ∧ w'.temps = w.temps ∧ R E base c (ClangRepl.Value.release m k) w' := by
  obtain ⟨hok, hst⟩ := hR.store k hk
  have hget := getElem?_of_lt' m.heap k hk
  generalize hhb : m.heap[k]! = hb at hok hst hf h1 h2 hget
  rw [hf] at hst
  simp only [Bool.false_eq_true, ite_false] at hst
  obtain ⟨hl, s, hcells, hso, hsrc, hsdt, hsasz, hsel, hspl, hshd⟩ := hst
  have hsk := hR.stIn k hk
  generalize hS : c.storages[k]! = S at hsk hl hcells
  have hS0 : S ≠ 0 := by have := hR.base4; omega
  have hS3 : S ≠ 3 := by have := hR.base4; omega
  have hSs : S < w.mem.size := hsk.2
  have hz : 40 ≤ (blk w.mem S).cells.size := by
    rw [hcells, sc_size _ hso, hspl]; have := hok.asz8; omega
  have hz32 : 32 ≤ (blk w.mem S).cells.size := by omega
  have hrc : decode (cellsAt (blk w.mem S).cells 0 4) = some (hb.refCnt : Int) := by
    rw [hcells, sc_get_rc _ hso, hsrc, decode_rc _ h2]
  have hdt : cellsAt (blk w.mem S).cells 8 8 = ptrCells (dtVal hb.dtor) := by rw [hcells, sc_get_dtor _ hso, hsdt]
  have hhead : cellsAt (blk w.mem S).cells 32 8 = (hb.payload.take 8).map Cell.byte := by
    rw [hcells, sc_get_head _ hso, hshd]
  have hasz : decode (cellsAt (blk w.mem S).cells 16 8) = some (hb.allocSize : Int) := by
    rw [hcells, sc_get_asz _ hso, hsasz, decode_8 _ (by have := hok.aszB; omega)]
  have hel : decode (cellsAt (blk w.mem S).cells 24 8) = some (hb.elements : Int) := by
    rw [hcells, sc_get_elems _ hso, hsel, decode_8 _ hok.elB]
  have hfr : ∀ (x : Block) (W : Array Block), (∀ b < w.mem.size, b ≠ S → blk (W.setIfInBounds S x) b = blk W b) := by
    intro x W b _ hb; exact blk_setIf_ne _ _ _ _ (Ne.symm hb)
  by_cases hr1 : hb.refCnt = 1
  · have hrel : ClangRepl.Value.release m k =
        { m with heap := m.heap.set k { hb with refCnt := 0, freed := true }, events := m.events ++ ClangRepl.Value.dtorEvents k hb } := by
      simp [ClangRepl.Value.release, hget, hf, hr1]
    rw [hr1] at hrc
    have hst' : StoreRel E { hb with refCnt := 0, freed := true }
        (blk (w.mem.setIfInBounds S { blk w.mem S with cells := setMany (blk w.mem S).cells 0 (bytesOf 4 0), live := false }) S) := by
      refine ⟨⟨hok.asz8, hok.aszB, hok.elB, hok.plen, hok.dt⟩, ?_⟩
      simp [blk_setIf_same _ _ _ _ rfl hSs]
    have hevb : ∀ d j off, ClangRepl.Value.Event.dtorCall d j off ∈ m.events ++ ClangRepl.Value.dtorEvents k hb →
        j < (m.heap.set k { hb with refCnt := 0, freed := true }).length := by
      intro d j off h
      rw [List.length_set]
      rcases List.mem_append.1 h with h | h
      · exact hR.evb d j off h
      · rw [dtorEvents_mem k d j off hb h]; exact hk
    have hrest : ∀ W : World, W.globals = w.globals → w.mem.size ≤ W.mem.size → (∀ b < w.mem.size, b ≠ S → blk W.mem b = blk w.mem b) →
        StoreRel E { hb with refCnt := 0, freed := true } (blk W.mem S) →
        W.events = (((m.events ++ ClangRepl.Value.dtorEvents k hb)).map (encode c.storages)).toArray →
        R E base c (ClangRepl.Value.release m k) W := by
      intro W hG hsz hfrW hstW hevW
      rw [hrel]
      exact R_store E base c m _ w W hR k hk hG hsz (by rw [hS]; exact hfrW) rfl (by simp)
        (fun j hj => getElem!_set_ne' _ _ _ _ hj)
        (by rw [getElem!_set_eq' _ _ _ hk, hS]; exact hstW) hevW hevb
    cases hd : hb.dtor with
    | none =>
      rw [hd] at hdt
      rw [spec_Release_free_null n w hR.glob S hS0 hSs hl hz32 (by rw [hrc]; rfl) hdt]
      refine ⟨_, rfl, rfl, rfl, hrest _ rfl (by simp) (fun b hb hne => hfr _ _ b hb hne) hst' ?_⟩
      simp [hR.ev, dtorEvents_none k hb hd]
    | some d =>
      obtain ⟨hd10, he1, heE⟩ := hok.dt d hd
      rw [hd] at hdt
      have hbytes : isBytes (cellsAt (blk w.mem S).cells 32 8) = true := by rw [hhead]; exact isBytes_map _
      cases ha : ClangRepl.Value.isAlive hb with
      | false =>
        have hdead : bytesOfCells (cellsAt (blk w.mem S).cells 32 8) = ClangRepl.Value.canary := by
          rw [hhead, bytesOfCells_map]
          simpa [ClangRepl.Value.isAlive] using ha
        rw [spec_Release_free_dead n w hR.glob S hS0 hSs hl hz (by rw [hrc]; rfl) d hdt hbytes hdead hR.b3 hR.b3l hR.b3z
          hR.b3c hS3]
        refine ⟨_, rfl, rfl, rfl, hrest _ rfl (by simp) (fun b hb hne => hfr _ _ b hb hne) hst' ?_⟩
        simp [hR.ev, dtorEvents_dead k hb ha]
      | true =>
        have halive : (bytesOfCells (cellsAt (blk w.mem S).cells 32 8) == ClangRepl.Value.canary) = false := by
          rw [hhead, bytesOfCells_map]
          simpa [ClangRepl.Value.isAlive] using ha
        rw [spec_Release_dtors n w hR.glob S hS0 hSs hl hz (by rw [hrc]; rfl) d hd10 hdt hbytes halive hb.allocSize
          (by have := hok.aszB; omega) hasz hb.elements he1 hok.elB hel (by omega) _ rfl (Nat.mul_div_le _ _)
          hR.b3 hR.b3l hR.b3z hR.b3c hS3]
        refine ⟨_, rfl, rfl, rfl, hrest _ rfl (by simp; omega) ?_ ?_ ?_⟩
        · intro b hb hne
          rw [blk_push_lt _ _ _ (by simp; omega), blk_push_lt _ _ _ (by simp; omega)]
          exact hfr _ _ b hb hne
        · rw [blk_push_lt _ _ _ (by simp; omega), blk_push_lt _ _ _ (by simp; omega)]; exact hst'
        · simp only [hR.ev, List.map_append, ← hS, ← dtorEvents_enc c.storages k d hb hd ha]
          simp
  · have hrel : ClangRepl.Value.release m k = { m with heap := m.heap.set k { hb with refCnt := hb.refCnt - 1 } } := by
      simp [ClangRepl.Value.release, hget, hf, hr1]
    rw [spec_Release_dec n w hR.glob S hS0 hSs hl hz32 hb.refCnt hrc (by omega) h2]
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    rw [hrel]
    refine R_store E base c m _ w _ hR k hk rfl (by simp) (by rw [hS]; exact fun b hb hne => hfr _ _ b hb hne) rfl (by simp)
      (fun j hj => getElem!_set_ne' _ _ _ _ hj) ?_ ?_ ?_
    · rw [getElem!_set_eq' _ _ _ hk, hS]
      refine ⟨⟨hok.asz8, hok.aszB, hok.elB, hok.plen, hok.dt⟩, ?_⟩
      simp only [hf, Bool.false_eq_true, ite_false]
      rw [blk_setIf_same _ _ _ _ rfl hSs]
      refine ⟨hl, { s with rc := bytesOf 4 ((hb.refCnt - 1 : Nat) : Int) }, ?_, ?_⟩
      · simp only [hcells]
        rw [sc_set_rc _ hso _ (by simp)]
        congr 3
        omega
      · exact ⟨by simp [SC.ok_eq] at hso ⊢; omega, rfl, hsdt, hsasz, hsel, hspl, hshd⟩
    · exact hR.ev
    · intro d j off h; rw [List.length_set]; exact hR.evb d j off h

/-- `rel_release`, for a result that a proof has generalized. -/
theorem rel_release' (E base n : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (k : Nat)
    (hk : k < m.heap.length) (hf : m.heap[k]!.freed = false) (h1 : 1 ≤ m.heap[k]!.refCnt)
    (h2 : m.heap[k]!.refCnt < 2 ^ 32) (hn : E + 3 ≤ n) (r : Except Sig Val × World)
    (hE : exec (run ext (n + 3) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» [.ptr c.storages[k]! 0]) w = r) :
    ∃ w', r = (.ok .unit, w') ∧ w'.scopes = w.scopes ∧ w'.temps = w.temps ∧ R E base c (ClangRepl.Value.release m k) w' := by
  obtain ⟨w', h, h1, h2, hR'⟩ := rel_release E base n c m w hR k hk hf h1 h2 hn
  exact ⟨w', hE ▸ h, h1, h2, hR'⟩

/-! ## Changing slots -/

/-- `R` after changes to slots' blocks alone (and blocks pushed past the end). -/
theorem R_slots (E base : Nat) (c c' : CSide) (m m' : HM) (w w' : World) (hR : R E base c m w)
    (hG : w'.globals = w.globals) (hsz : w.mem.size ≤ w'.mem.size)
    (hfr : ∀ b < w.mem.size, (b < base ∨ base + m.slots.length ≤ b) → blk w'.mem b = blk w.mem b)
    (hcs : c'.slots = c.slots) (hcst : c'.storages = c.storages) (hcl : c'.live.size = c.live.size)
    (hml : m'.slots.length = m.slots.length) (hmh : m'.heap = m.heap) (hme : m'.events = m.events)
    (hslot : ∀ i < m.slots.length, SlotRel c.storages (ClangRepl.Value.slot m' i) c'.live[i]! (blk w'.mem (base + i)))
    (hev : w'.events = w.events) : R E base c' m' w' := by
  have hb3 : 3 < base := by have := hR.base4; omega
  constructor
  · rw [hG]; exact hR.glob
  · have := hR.b3; omega
  · rw [hfr 3 hR.b3 (Or.inl hb3)]; exact hR.b3l
  · rw [hfr 3 hR.b3 (Or.inl hb3)]; exact hR.b3z
  · rw [hfr 3 hR.b3 (Or.inl hb3)]; exact hR.b3c
  · exact hR.base4
  · rw [hcs, hml]; exact hR.nsl
  · rw [hcl, hml]; exact hR.nlv
  · rw [hcs, hml]; exact hR.slotAt
  · rw [hml]; have := hR.slotIn; omega
  · intro i hi; rw [hml] at hi; rw [hcst]; exact hslot i hi
  · rw [hcst, hmh]; exact hR.nst
  · intro j hj; rw [hmh] at hj; rw [hcst, hml]; have := hR.stIn j hj; omega
  · intro k1 k2 h12 h2; rw [hmh] at h2; rw [hcst]; exact hR.stInc k1 k2 h12 h2
  · intro j hj
    rw [hmh] at hj
    rw [hcst, hmh, hfr _ (hR.stIn j hj).2 (Or.inr (hR.stIn j hj).1)]
    exact hR.store j hj
  · rw [hev, hme, hcst]; exact hR.ev
  · intro d k off h; rw [hme] at h; rw [hmh]; exact hR.evb d k off h

/-- `R` after blocks pushed past the end. -/
theorem R_mem (E base : Nat) (c : CSide) (m : HM) (w w' : World) (hR : R E base c m w)
    (hG : w'.globals = w.globals) (hsz : w.mem.size ≤ w'.mem.size)
    (hfr : ∀ b < w.mem.size, blk w'.mem b = blk w.mem b) (hev : w'.events = w.events) : R E base c m w' := by
  refine R_slots E base c c m m w w' hR hG hsz (fun b hb _ => hfr b hb) rfl rfl rfl rfl rfl rfl ?_ hev
  intro i hi
  rw [hfr _ (by have := hR.slotIn; omega)]
  exact hR.slot i hi

/-- Pushing a block keeps `R`. -/
theorem R_push (E base : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (x : Block) :
    R E base c m { w with mem := w.mem.push x } :=
  R_mem E base c m w _ hR rfl (by simp) (fun b hb => blk_push_lt _ _ _ hb) rfl

/-- What `R` says of slot `i` when the hand replica has a value there. -/
theorem R_slot_some (E base : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (i : Nat)
    (hi : i < m.slots.length) (hv : HV) (hs : ClangRepl.Value.slot m i = some hv) :
    c.slots[i]! = .ptr (base + i) 0 ∧ c.live[i]! = true ∧ base + i ≠ 0 ∧ base + i < w.mem.size ∧
      (blk w.mem (base + i)).live = true ∧ ∃ v : VC, (blk w.mem (base + i)).cells = v.arr ∧ v.Ok ∧ ValRel c.storages hv v := by
  obtain ⟨hl, v, hc, hok, hrel⟩ := hR.slot i hi
  rw [hs] at hrel
  have := hR.slotIn
  have := hR.base4
  exact ⟨hR.slotAt i hi, hrel.1, by omega, by omega, hl, v, hc, hok, hrel.2⟩

/-- `R` for slot `i` with no hand value. -/
theorem R_slot_none (E base : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (i : Nat)
    (hi : i < m.slots.length) (hs : ClangRepl.Value.slot m i = none) :
    c.slots[i]! = .ptr (base + i) 0 ∧ c.live[i]! = false ∧ base + i ≠ 0 ∧ base + i < w.mem.size ∧
      (blk w.mem (base + i)).live = true ∧ ∃ v : VC, (blk w.mem (base + i)).cells = v.arr ∧ v.Ok := by
  obtain ⟨hl, v, hc, hok, hrel⟩ := hR.slot i hi
  rw [hs] at hrel
  have := hR.slotIn
  have := hR.base4
  exact ⟨hR.slotAt i hi, hrel, by omega, by omega, hl, v, hc, hok⟩

/-- A slot's block, for a storage: different blocks. -/
theorem R_store_ne (E base : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (k : Nat)
    (hk : k < m.heap.length) : base + m.slots.length ≤ c.storages[k]! ∧ c.storages[k]! < w.mem.size ∧ c.storages[k]! ≠ 0 := by
  have := hR.stIn k hk; have := hR.base4; omega

/-! ## Retain -/

/-- `Retain` on a live storage: the hand replica's `retain`. -/
theorem rel_retain (E base n : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (k : Nat)
    (hk : k < m.heap.length) (hf : m.heap[k]!.freed = false) (h2 : m.heap[k]!.refCnt + 1 < 2 ^ 32)
    (r : Except Sig Val × World)
    (hE : exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Retain()» [.ptr c.storages[k]! 0]) w = r) :
    ∃ w', r = (.ok .unit, w') ∧ w'.scopes = w.scopes ∧ w'.temps = w.temps ∧ R E base c (ClangRepl.Value.retain m k) w' := by
  subst hE
  obtain ⟨hok, hst⟩ := hR.store k hk
  have hget := getElem?_of_lt' m.heap k hk
  generalize hhb : m.heap[k]! = hb at hok hst hf h2 hget
  rw [hf] at hst
  simp only [Bool.false_eq_true, ite_false] at hst
  obtain ⟨hl, s, hcells, hso, hsrc, hsdt, hsasz, hsel, hspl, hshd⟩ := hst
  have hsk := R_store_ne E base c m w hR k hk
  generalize hS : c.storages[k]! = S at hsk hl hcells
  have hz : 4 ≤ (blk w.mem S).cells.size := by rw [hcells, sc_size _ hso]; omega
  have hrc : decode (cellsAt (blk w.mem S).cells 0 4) = some (hb.refCnt : Int) := by
    rw [hcells, sc_get_rc _ hso, hsrc, decode_rc _ (by omega)]
  have hrel : ClangRepl.Value.retain m k = { m with heap := m.heap.set k { hb with refCnt := hb.refCnt + 1 } } := by
    simp [ClangRepl.Value.retain, hget, hf]
  rw [spec_Retain n w S hsk.2.2 hsk.2.1 hl hz (by rw [hrc]; rfl)]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  rw [hrel]
  refine R_store E base c m _ w _ hR k hk rfl (by simp) ?_ rfl (by simp)
    (fun j hj => getElem!_set_ne' _ _ _ _ hj) ?_ ?_ ?_
  · rw [hS]; intro b _ hne; exact blk_setIf_ne _ _ _ _ (Ne.symm hne)
  · rw [getElem!_set_eq' _ _ _ hk, hS]
    refine ⟨⟨hok.asz8, hok.aszB, hok.elB, hok.plen, hok.dt⟩, ?_⟩
    simp only [hf, Bool.false_eq_true, ite_false]
    rw [blk_setIf_same _ _ _ _ rfl hsk.2.1]
    refine ⟨hl, { s with rc := bytesOf 4 ((hb.refCnt + 1 : Nat) : Int) }, ?_, ?_⟩
    · rw [hrc, Option.getD_some, hcells, sc_set_rc _ hso _ (by simp)]
      congr 3
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
      simp
    · exact ⟨by simp [SC.ok_eq] at hso ⊢; omega, rfl, hsdt, hsasz, hsel, hspl, hshd⟩
  · exact hR.ev
  · intro d j off h; rw [List.length_set]; exact hR.evb d j off h

/-- `R` after a change to slot `i`'s block alone (and blocks pushed past the end). -/
theorem R_slot1 (E base : Nat) (c c' : CSide) (m : HM) (w w' : World) (hR : R E base c m w) (i : Nat)
    (hi : i < m.slots.length) (o : Option HV) (lv : Bool)
    (hG : w'.globals = w.globals) (hsz : w.mem.size ≤ w'.mem.size)
    (hfr : ∀ b < w.mem.size, b ≠ base + i → blk w'.mem b = blk w.mem b) (hev : w'.events = w.events)
    (hcs : c'.slots = c.slots) (hcst : c'.storages = c.storages) (hcls : c'.live.size = c.live.size)
    (hcl : ∀ j, j ≠ i → c'.live[j]! = c.live[j]!) (hcli : c'.live[i]! = lv)
    (hslot : SlotRel c.storages o lv (blk w'.mem (base + i))) :
    R E base c' (ClangRepl.Value.setSlot m i o) w' := by
  refine R_slots E base c c' m _ w w' hR hG hsz ?_ hcs hcst hcls (by simp) rfl rfl ?_ hev
  · intro b hb hb'; exact hfr b hb (by omega)
  · intro j hj
    rw [ClangRepl.Value.slot_setSlot m i j o hi]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, hcli]; exact hslot
    · simp only [hij, ite_false]
      rw [hcl j (Ne.symm hij), hfr _ (by have := hR.slotIn; omega) (by omega)]
      exact hR.slot j hj

/-- `R` after changes to two slots' blocks (and blocks pushed past the end). -/
theorem R_slot2 (E base : Nat) (c c' : CSide) (m : HM) (w w' : World) (hR : R E base c m w) (i j : Nat)
    (hi : i < m.slots.length) (hj : j < m.slots.length) (hij : i ≠ j) (oi oj : Option HV) (li lj : Bool)
    (hG : w'.globals = w.globals) (hsz : w.mem.size ≤ w'.mem.size)
    (hfr : ∀ b < w.mem.size, b ≠ base + i → b ≠ base + j → blk w'.mem b = blk w.mem b) (hev : w'.events = w.events)
    (hcs : c'.slots = c.slots) (hcst : c'.storages = c.storages) (hcls : c'.live.size = c.live.size)
    (hcl : ∀ k, k ≠ i → k ≠ j → c'.live[k]! = c.live[k]!) (hcli : c'.live[i]! = li) (hclj : c'.live[j]! = lj)
    (hsi : SlotRel c.storages oi li (blk w'.mem (base + i))) (hsj : SlotRel c.storages oj lj (blk w'.mem (base + j))) :
    R E base c' (ClangRepl.Value.setSlot (ClangRepl.Value.setSlot m i oi) j oj) w' := by
  refine R_slots E base c c' m _ w w' hR hG hsz ?_ hcs hcst hcls (by simp) rfl rfl ?_ hev
  · intro b hb hb'; exact hfr b hb (by omega) (by omega)
  · intro k hk
    rw [ClangRepl.Value.slot_setSlot _ j k oj (by simpa using hj), ClangRepl.Value.slot_setSlot m i k oi hi]
    by_cases hjk : j = k
    · subst hjk; simp only [ite_true, hclj]; exact hsj
    · by_cases hik : i = k
      · subst hik; simp only [hjk, ite_false, ite_true, hcli]; exact hsi
      · simp only [hjk, hik, ite_false]
        rw [hcl k (Ne.symm hik) (Ne.symm hjk), hfr _ (by have := hR.slotIn; omega) (by omega) (by omega)]
        exact hR.slot k hk

/-! ## `clear` -/

attribute [local irreducible] Gen.Fn.ofName

set_option maxHeartbeats 2000000 in
/-- `clear()` (Value.cpp 217-224) on a constructed slot: the hand replica's `clear`. -/
theorem rel_clear (E base n : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (i : Nat)
    (hi : i < m.slots.length) (hv : HV) (hs : ClangRepl.Value.slot m i = some hv)
    (hpre : hv.manual = true → m.heap[hv.ptr]!.freed = false ∧ 1 ≤ m.heap[hv.ptr]!.refCnt ∧ m.heap[hv.ptr]!.refCnt < 2 ^ 32)
    (hn : E + 3 ≤ n) (r : Except Sig Val × World)
    (hE : exec (run ext (n + 4) Fn.«clang::Value::clear()» [.ptr (base + i) 0]) w = r) :
    ∃ w', r = (.ok .unit, w') ∧ w'.scopes = w.scopes ∧ w'.temps = w.temps ∧
      R E base c (ClangRepl.Value.setSlot (if hv.manual then ClangRepl.Value.release m hv.ptr else m) i
        (some (ClangRepl.Value.reset hv))) w' := by
  subst hE
  obtain ⟨_, hlive, h0, hlt, hl, v, hc, hok, kk, hk32, hkind, hman, hptr⟩ := R_slot_some E base c m w hR i hi hv hs
  have hw0 : 0 < w.mem.size := by omega
  cases hm : hv.manual with
  | true =>
    obtain ⟨hpf, hp1, hp2⟩ := hpre hm
    obtain ⟨rfl, hpl, hdata⟩ := hptr hm
    simp only [hm, ite_true] at hman
    have hpl' : hv.ptr < m.heap.length := by rw [← hR.nst]; exact hpl
    have hS := R_store_ne E base c m w hR hv.ptr hpl'
    have hS0 := hS.2.2
    have hk17 : decode (cellsAt (blk w.mem (base + i)).cells 32 4) = some 17 := by rw [hc, vc_get_kind _ hok, hkind]; rfl
    have hman1 : decode (cellsAt (blk w.mem (base + i)).cells 36 1) = some 1 := by rw [hc, vc_get_manual _ hok, hman]; rfl
    have hdat : cellsAt (blk w.mem (base + i)).cells 16 8 = ptrCells (.ptr c.storages[hv.ptr]! 32) := by
      rw [hc, vc_get_data8 _ hok, hdata]
    have hz : 48 ≤ (blk w.mem (base + i)).cells.size := by simp [hc, vc_size _ hok]
    obtain ⟨g1, g2, g3, g4⟩ := lookups w hR.glob
    have hG := hR.glob.symm
    rw [run_13]
    unfold «clang::Value::clear()»
    xrun [spec_getPtr, spec_getFromPayload]
    generalize hE2 : exec (run ext _ Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» _) _ = r2
    obtain ⟨X, rfl, hXs, hXt, hRX⟩ := rel_release' E base n c m _ (by
        refine R_mem E base c m w _ hR rfl ?_ ?_ rfl
        · simp only [Array.size_push]; omega
        · intro b hb; simp (disch := sdisch) only [sx, sxc, sxd]) hv.ptr hpl' hpf hp1 hp2 hn r2 hE2
    obtain ⟨_, hlive', h0', hlt', hl', v', hc', hok', kk', hk32', hkind', hman', hptr'⟩ :=
      R_slot_some E base c _ X hRX i (by simpa using hi) hv (by rw [ClangRepl.Value.slot_release]; exact hs)
    simp only [hm, ite_true] at hman'
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := (VC.ok_eq v').mp hok'
    xrun []
    refine ⟨_, rfl, by simp [hXs], by simp [hXt], ?_⟩
    refine R_slot1 E base c c _ X _ hRX i (by simpa using hi) _ true rfl (by simp) ?_ rfl rfl rfl rfl
      (fun _ _ => rfl) hlive' ?_
    · intro b _ hb; exact blk_setIf_ne _ _ _ _ (Ne.symm hb)
    · rw [blk_setIf_same _ _ _ _ rfl hlt']
      refine ⟨by simp [hl'], _, rfl, ?_, rfl, 18, by decide, rfl, ?_, ?_⟩
      · simp [VC.ok_eq, *]
      · simp [ClangRepl.Value.reset]
      · simp [ClangRepl.Value.reset]
  | false =>
    simp only [hm] at hman
    have hman0 : decode (cellsAt (blk w.mem (base + i)).cells 36 1) = some 0 := by rw [hc, vc_get_manual _ hok, hman]; rfl
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := (VC.ok_eq v).mp hok
    rw [run_13]
    unfold «clang::Value::clear()»
    xrun []
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    refine R_slot1 E base c c m w _ hR i hi _ true rfl (by simp) ?_ rfl rfl rfl rfl (fun _ _ => rfl) hlive ?_
    · intro b _ hb; exact blk_setIf_ne _ _ _ _ (Ne.symm hb)
    · rw [blk_setIf_same _ _ _ _ rfl hlt]
      refine ⟨by simp [hl], _, rfl, ?_, rfl, 18, by decide, rfl, ?_, ?_⟩
      · simp [VC.ok_eq, *]
      · simp [ClangRepl.Value.reset]
      · simp [ClangRepl.Value.reset]

/-- `~Value()` (Value.cpp 226): `clear()`. -/
theorem rel_dtor (E base n : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (i : Nat)
    (hi : i < m.slots.length) (hv : HV) (hs : ClangRepl.Value.slot m i = some hv)
    (hpre : hv.manual = true → m.heap[hv.ptr]!.freed = false ∧ 1 ≤ m.heap[hv.ptr]!.refCnt ∧ m.heap[hv.ptr]!.refCnt < 2 ^ 32)
    (hn : E + 3 ≤ n) (r : Except Sig Val × World)
    (hE : exec (run ext (n + 5) Fn.«clang::Value::~Value()» [.ptr (base + i) 0]) w = r) :
    ∃ w', r = (.ok .unit, w') ∧ w'.scopes = w.scopes ∧ w'.temps = w.temps ∧
      R E base c (ClangRepl.Value.setSlot (if hv.manual then ClangRepl.Value.release m hv.ptr else m) i
        (some (ClangRepl.Value.reset hv))) w' := by
  subst hE
  rw [run_14]
  unfold «clang::Value::~Value()»
  xrun []
  generalize hE2 : exec (run ext _ Fn.«clang::Value::clear()» _) _ = r2
  obtain ⟨X, rfl, hXs, hXt, hRX⟩ := rel_clear E base n c m _ (by
      refine R_mem E base c m w _ hR rfl ?_ (fun _ _ => rfl) rfl
      simp) i hi hv hs hpre hn r2 hE2
  xrun []
  exact ⟨_, rfl, rfl, rfl, R_mem E base c _ X _ hRX rfl (Nat.le_refl _) (fun _ _ => rfl) rfl⟩

/-- An owned storage is live, counted, and its count is at most the number of slots. -/
theorem inv_owned (m : HM) (hI : ClangRepl.Value.Inv m) (i : Nat) (v : HV) (hs : ClangRepl.Value.slot m i = some v)
    (hm : v.manual = true) : v.ptr < m.heap.length ∧ m.heap[v.ptr]!.freed = false ∧ 1 ≤ m.heap[v.ptr]!.refCnt ∧
      m.heap[v.ptr]!.refCnt ≤ m.slots.length := by
  obtain ⟨bl, hbl, hf, hr, h1⟩ := ClangRepl.Value.owned_live hI hs hm
  have hlt : v.ptr < m.heap.length := by
    rcases Nat.lt_or_ge v.ptr m.heap.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hbl; cases hbl
  have he : m.heap[v.ptr]! = bl := by
    rw [getElem?_of_lt' _ _ hlt] at hbl; exact Option.some.inj hbl
  rw [he]
  refine ⟨hlt, hf, h1, ?_⟩
  rw [hr]; exact List.countP_le_length

theorem inv_pre (m : HM) (hI : ClangRepl.Value.Inv m) (hsl : m.slots.length < 2 ^ 31) (i : Nat) (hv : HV)
    (hs : ClangRepl.Value.slot m i = some hv) :
    hv.manual = true → m.heap[hv.ptr]!.freed = false ∧ 1 ≤ m.heap[hv.ptr]!.refCnt ∧ m.heap[hv.ptr]!.refCnt < 2 ^ 32 := by
  intro hm; have := inv_owned m hI i hv hs hm; exact ⟨this.2.1, this.2.2.1, by omega⟩

theorem live_set_ne (a : Array Bool) (i j : Nat) (x : Bool) (h : j ≠ i) : (a.set! i x)[j]! = a[j]! := by
  simp only [getElem!_def, Array.set!, Array.getElem?_setIfInBounds, Ne.symm h, ite_false]

theorem live_set_eq (a : Array Bool) (i : Nat) (x : Bool) (h : i < a.size) : (a.set! i x)[i]! = x := by
  simp only [getElem!_def, Array.set!, Array.getElem?_setIfInBounds, h, ite_true]

/-- A destroyed slot: no hand value, not constructed. -/
theorem R_kill (E base : Nat) (c : CSide) (m : HM) (w : World) (i : Nat) (hi : i < m.slots.length) (x : HV)
    (hR : R E base c (ClangRepl.Value.setSlot m i (some x)) w) :
    R E base { c with live := c.live.set! i false } (ClangRepl.Value.setSlot m i none) w := by
  have hi' : i < (ClangRepl.Value.setSlot m i (some x)).slots.length := by simpa using hi
  have h := R_slot1 E base c { c with live := c.live.set! i false } _ w w hR i hi' none false rfl (Nat.le_refl _)
    (fun _ _ _ => rfl) rfl rfl rfl (by simp) (fun j hj => live_set_ne _ _ _ _ hj)
    (live_set_eq _ _ _ (by rw [hR.nlv]; exact hi')) ?_
  · rwa [ClangRepl.Value.setSlot_setSlot] at h
  · obtain ⟨hl, v, hc, hok, -⟩ := hR.slot i hi'
    exact ⟨hl, v, hc, hok, rfl⟩

/-! ## The operations -/

theorem op_clear (E base F : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (hI : ClangRepl.Value.Inv m)
    (hsl : m.slots.length < 2 ^ 31) (hF : E + 8 ≤ F) (i : Nat) :
    ∃ w', exec (op F c (.clear i)) w = (.ok c, w') ∧ R E base c (ClangRepl.Value.step m (.clear i)) w' := by
  simp only [op]
  by_cases hi : i < m.slots.length
  · cases hs : ClangRepl.Value.slot m i with
    | none =>
      obtain ⟨_, hlive, -⟩ := R_slot_none E base c m w hR i hi hs
      simp only [hlive, Bool.and_false, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hs]
      exact ⟨w, rfl, hR⟩
    | some hv =>
      obtain ⟨hat, hlive, -⟩ := R_slot_some E base c m w hR i hi hv hs
      obtain ⟨n, rfl⟩ : ∃ n, F = n + 4 := ⟨F - 4, by omega⟩
      have hi' : i < c.slots.size := by rw [hR.nsl]; exact hi
      simp only [hi', decide_true, hlive, Bool.and_self, ite_true, hat, callN, mClear, exec_bind', ClangRepl.Value.step, hs]
      generalize hE : exec (run ext (n + 4) Fn.«clang::Value::clear()» _) w = r
      obtain ⟨X, rfl, -, -, hRX⟩ := rel_clear E base n c m w hR i hi hv hs (inv_pre m hI hsl i hv hs) (by omega) r hE
      exact ⟨X, rfl, hRX⟩
  · have hs : ClangRepl.Value.slot m i = none := ClangRepl.Value.slot_none_of_ge (by omega)
    have hi' : ¬ i < c.slots.size := by rw [hR.nsl]; exact hi
    simp only [hi', decide_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hs]
    exact ⟨w, rfl, hR⟩

theorem op_destroy (E base F : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (hI : ClangRepl.Value.Inv m)
    (hsl : m.slots.length < 2 ^ 31) (hF : E + 8 ≤ F) (i : Nat) :
    ∃ c' w', exec (op F c (.destroy i)) w = (.ok c', w') ∧ R E base c' (ClangRepl.Value.step m (.destroy i)) w' := by
  simp only [op]
  by_cases hi : i < m.slots.length
  · cases hs : ClangRepl.Value.slot m i with
    | none =>
      obtain ⟨_, hlive, -⟩ := R_slot_none E base c m w hR i hi hs
      simp only [hlive, Bool.and_false, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hs]
      exact ⟨c, w, rfl, hR⟩
    | some hv =>
      obtain ⟨hat, hlive, -⟩ := R_slot_some E base c m w hR i hi hv hs
      obtain ⟨n, rfl⟩ : ∃ n, F = n + 5 := ⟨F - 5, by omega⟩
      have hi' : i < c.slots.size := by rw [hR.nsl]; exact hi
      simp only [hi', decide_true, hlive, Bool.and_self, ite_true, hat, callN, mDtor, exec_bind', ClangRepl.Value.step, hs]
      generalize hE : exec (run ext (n + 5) Fn.«clang::Value::~Value()» _) w = r
      obtain ⟨X, rfl, -, -, hRX⟩ := rel_dtor E base n c m w hR i hi hv hs (inv_pre m hI hsl i hv hs) (by omega) r hE
      refine ⟨_, X, rfl, R_kill E base c _ X i ?_ _ hRX⟩
      split <;> simp [hi]
  · have hs : ClangRepl.Value.slot m i = none := ClangRepl.Value.slot_none_of_ge (by omega)
    have hi' : ¬ i < c.slots.size := by rw [hR.nsl]; exact hi
    simp only [hi', decide_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hs]
    exact ⟨c, w, rfl, hR⟩

/-! ## The copy constructor -/

set_option maxHeartbeats 2000000 in
/-- `Value(const Value &)` (Value.cpp 167-172) into an empty slot: the hand replica's copy. -/
theorem rel_copyCtor (E base n : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (i j : Nat)
    (hi : i < m.slots.length) (hj : j < m.slots.length) (hsi : ClangRepl.Value.slot m i = none) (rhs : HV)
    (hsj : ClangRepl.Value.slot m j = some rhs)
    (hpre : rhs.manual = true → m.heap[rhs.ptr]!.freed = false ∧ m.heap[rhs.ptr]!.refCnt + 1 < 2 ^ 32)
    (r : Except Sig Val × World)
    (hE : exec (run ext (n + 4) Fn.«clang::Value::Value(const Value &)» [.ptr (base + i) 0, .ptr (base + j) 0]) w = r) :
    ∃ w', r = (.ok .unit, w') ∧ w'.scopes = w.scopes ∧ w'.temps = w.temps ∧
      R E base { c with live := c.live.set! i true }
        (let m := ClangRepl.Value.setSlot m i (some rhs); if rhs.manual then ClangRepl.Value.retain m rhs.ptr else m) w' := by
  subst hE
  have hij : i ≠ j := by intro h; subst h; rw [hsi] at hsj; cases hsj
  obtain ⟨_, hli, hi0, hilt, hil, vi, hci, hoki⟩ := R_slot_none E base c m w hR i hi hsi
  obtain ⟨_, hlj, hj0, hjlt, hjl, vj, hcj, hokj, kk, hk32, hkind, hman, hptr⟩ := R_slot_some E base c m w hR j hj rhs hsj
  obtain ⟨li1, li2, li3, li4, li5, li6⟩ := (VC.ok_eq vi).mp hoki
  obtain ⟨lj1, lj2, lj3, lj4, lj5, lj6⟩ := (VC.ok_eq vj).mp hokj
  have hbij : base + i ≠ base + j := by omega
  have hzj : 48 ≤ (blk w.mem (base + j)).cells.size := by simp [hcj, vc_size _ hokj]
  have hzi : 48 ≤ (blk w.mem (base + i)).cells.size := by simp [hci, vc_size _ hoki]
  have hkd : decode (cellsAt (blk w.mem (base + j)).cells 32 4) = some (kk : Int) := by
    rw [hcj, vc_get_kind _ hokj, hkind, decode_rc _ hk32]
  have hw0 : 0 < w.mem.size := by omega
  cases hm : rhs.manual with
  | true =>
    obtain ⟨hpf, hp2⟩ := hpre hm
    obtain ⟨rfl, hpl, hdata⟩ := hptr hm
    simp only [hm, ite_true] at hman
    have hmd : decode (cellsAt (blk w.mem (base + j)).cells 36 1) = some 1 := by rw [hcj, vc_get_manual _ hokj, hman]; rfl
    have hpl' : rhs.ptr < m.heap.length := by rw [← hR.nst]; exact hpl
    have hS := R_store_ne E base c m w hR rhs.ptr hpl'
    have hS0 := hS.2.2
    obtain ⟨g1, g2, g3, g4⟩ := lookups w hR.glob
    have hG := hR.glob.symm
    rw [run_9]
    unfold «clang::Value::Value(const Value &)»
    xrun [spec_getPtr, spec_getFromPayload]
    generalize hE2 : exec (run ext _ Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Retain()» _) _ = r2
    have hsz1 : ∀ x : Block, base + i < (w.mem.setIfInBounds (base + i) x).size := by intro x; simp only [Array.size_setIfInBounds]; omega
    have hsz2 : ∀ x y : Block, base + i < ((w.mem.setIfInBounds (base + i) x).push y).size := by
      intro x y; simp only [Array.size_push, Array.size_setIfInBounds]; omega
    obtain ⟨X, rfl, hXs, hXt, hRX⟩ := rel_retain E base (n + 2) { c with live := c.live.set! i true }
      (ClangRepl.Value.setSlot m i (some rhs)) _ (by
        refine R_slot1 E base c _ m w _ hR i hi (some rhs) true rfl ?_ ?_ rfl rfl rfl (by simp)
          (fun j hj => live_set_ne _ _ _ _ hj) (live_set_eq _ _ _ (by rw [hR.nlv]; exact hi)) ?_
        · simp only [Array.size_push, Array.size_setIfInBounds]; omega
        · intro b hb hne
          have h1 : b < (w.mem.setIfInBounds (base + i) (blk w.mem (base + i))).size := by simp only [Array.size_setIfInBounds]; omega
          simp only [Array.size_push, Array.size_setIfInBounds] at h1 ⊢
          rw [blk_push_lt _ _ _ (by simp only [Array.size_push, Array.size_setIfInBounds]; omega)]
          rw [blk_push_lt _ _ _ (by simp only [Array.size_setIfInBounds]; omega)]
          rw [blk_setIf_ne _ _ _ _ (Ne.symm hne)]
        · rw [blk_push_lt _ _ _ (hsz2 _ _), blk_push_lt _ _ _ (hsz1 _), blk_setIf_same _ _ _ _ rfl hilt]
          refine ⟨by simp [hil], _, rfl, ?_, rfl, 17, by decide, ?_, ?_, ?_⟩
          · simp [VC.ok_eq, *]
          · rfl
          · simp [hm]
          · intro _; exact ⟨rfl, hpl, by simpa using hdata⟩)
      rhs.ptr (by simpa using hpl') (by simpa using hpf) (by simpa using hp2) r2 hE2
    xrun []
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    exact R_mem E base _ _ X _ hRX rfl (Nat.le_refl _) (fun _ _ => rfl) rfl
  | false =>
    simp only [hm] at hman
    have hmd : decode (cellsAt (blk w.mem (base + j)).cells 36 1) = some 0 := by rw [hcj, vc_get_manual _ hokj, hman]; rfl
    rw [run_9]
    unfold «clang::Value::Value(const Value &)»
    xrun []
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    refine R_slot1 E base c _ m w _ hR i hi (some rhs) true rfl ?_ ?_ rfl rfl rfl (by simp)
      (fun j hj => live_set_ne _ _ _ _ hj) (live_set_eq _ _ _ (by rw [hR.nlv]; exact hi)) ?_
    · simp only [Array.size_setIfInBounds]; omega
    · intro b _ hne; exact blk_setIf_ne _ _ _ _ (Ne.symm hne)
    · rw [blk_setIf_same _ _ _ _ rfl hilt]
      refine ⟨by simp [hil], _, rfl, ?_, rfl, kk, hk32, ?_, ?_, ?_⟩
      · simp [VC.ok_eq, *]
      · simp [Int.emod_eq_of_lt (by omega : (0 : Int) ≤ kk) (by omega : (kk : Int) < 4294967296)]
      · simp [hm]
      · simp [hm]

theorem op_copyCtor (E base F : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (hI : ClangRepl.Value.Inv m)
    (hsl : m.slots.length < 2 ^ 31) (hF : E + 8 ≤ F) (i j : Nat) :
    ∃ c' w', exec (op F c (.copyCtor i j)) w = (.ok c', w') ∧ R E base c' (ClangRepl.Value.step m (.copyCtor i j)) w' := by
  simp only [op]
  have hns : c.slots.size = m.slots.length := hR.nsl
  by_cases hi : i < m.slots.length
  · by_cases hj : j < m.slots.length
    · cases hsi : ClangRepl.Value.slot m i with
      | none =>
        obtain ⟨hai, hli, -⟩ := R_slot_none E base c m w hR i hi hsi
        cases hsj : ClangRepl.Value.slot m j with
        | none =>
          obtain ⟨_, hlj, -⟩ := R_slot_none E base c m w hR j hj hsj
          simp only [hlj, Bool.and_false, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hsi, hsj]
          exact ⟨c, w, rfl, hR⟩
        | some rhs =>
          obtain ⟨haj, hlj, -⟩ := R_slot_some E base c m w hR j hj rhs hsj
          obtain ⟨n, rfl⟩ : ∃ n, F = n + 4 := ⟨F - 4, by omega⟩
          simp only [hns, hi, hj, decide_true, hli, hlj, Bool.not_false, Bool.and_self, ite_true, hai, haj, callN,
            mCopyCtor, exec_bind', ClangRepl.Value.step, hsi, hsj, ite_eq_right_iff, Nat.not_le.2 hi, ite_false]
          generalize hE : exec (run ext (n + 4) Fn.«clang::Value::Value(const Value &)» _) w = r
          have hpre : rhs.manual = true → m.heap[rhs.ptr]!.freed = false ∧ m.heap[rhs.ptr]!.refCnt + 1 < 2 ^ 32 := by
            intro hm; have := inv_owned m hI j rhs hsj hm; exact ⟨this.2.1, by omega⟩
          obtain ⟨X, rfl, -, -, hRX⟩ := rel_copyCtor E base n c m w hR i j hi hj hsi rhs hsj hpre r hE
          exact ⟨_, X, rfl, hRX⟩
      | some lhs =>
        obtain ⟨_, hli, -⟩ := R_slot_some E base c m w hR i hi lhs hsi
        simp only [hli, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure,
          ClangRepl.Value.step, hsi]
        exact ⟨c, w, rfl, hR⟩
    · have hsj : ClangRepl.Value.slot m j = none := ClangRepl.Value.slot_none_of_ge (by omega)
      simp only [hns, hj, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure,
        ClangRepl.Value.step, hsj]
      exact ⟨c, w, rfl, by cases ClangRepl.Value.slot m i <;> exact hR⟩
  · simp only [hns, hi, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step]
    refine ⟨c, w, rfl, ?_⟩
    split
    · split
      · exact hR
      · omega
    · exact hR

/-! ## The move constructor -/

/-- A write to block `i` after one to block `j`, merged with the earlier write to `i`. -/
@[sxc] theorem setIf_collapse (a : Array Block) (i j : Nat) (x y z : Block) (h : i ≠ j) :
    ((a.setIfInBounds i x).setIfInBounds j y).setIfInBounds i z = (a.setIfInBounds i z).setIfInBounds j y := by
  apply Array.ext_getElem?; intro k
  simp only [Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all

set_option maxHeartbeats 4000000 in
/-- `Value(Value &&)` (Value.cpp 174-184) into an empty slot: the hand replica's move. -/
theorem rel_moveCtor (E base n : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w) (i j : Nat)
    (hi : i < m.slots.length) (hj : j < m.slots.length) (hsi : ClangRepl.Value.slot m i = none) (rhs : HV)
    (hsj : ClangRepl.Value.slot m j = some rhs) (r : Except Sig Val × World)
    (hE : exec (run ext (n + 4) Fn.«clang::Value::Value(Value &&)» [.ptr (base + i) 0, .ptr (base + j) 0]) w = r) :
    ∃ w', r = (.ok .unit, w') ∧ w'.scopes = w.scopes ∧ w'.temps = w.temps ∧
      R E base { c with live := c.live.set! i true }
        (ClangRepl.Value.setSlot (ClangRepl.Value.setSlot m i (some rhs)) j (some (ClangRepl.Value.reset rhs))) w' := by
  subst hE
  have hij : i ≠ j := by intro h; subst h; rw [hsi] at hsj; cases hsj
  obtain ⟨_, hli, hi0, hilt, hil, vi, hci, hoki⟩ := R_slot_none E base c m w hR i hi hsi
  obtain ⟨_, hlj, hj0, hjlt, hjl, vj, hcj, hokj, kk, hk32, hkind, hman, hptr⟩ := R_slot_some E base c m w hR j hj rhs hsj
  obtain ⟨li1, li2, li3, li4, li5, li6⟩ := (VC.ok_eq vi).mp hoki
  obtain ⟨lj1, lj2, lj3, lj4, lj5, lj6⟩ := (VC.ok_eq vj).mp hokj
  have hbij : base + i ≠ base + j := by omega
  have hkd : decode (cellsAt (blk w.mem (base + j)).cells 32 4) = some (kk : Int) := by
    rw [hcj, vc_get_kind _ hokj, hkind, decode_rc _ hk32]
  have hw0 : 0 < w.mem.size := by omega
  rw [run_10]
  unfold «clang::Value::Value(Value &&)»
  xrun [run_20, run_21, run_22, run_23, run_24, run_25, run_26, run_27,
    «std::exchange(const class clang::Interpreter *&, nullptr_t &&)», «std::exchange(void *&, nullptr_t &&)»,
    «std::exchange(enum clang::Value::Kind &, enum clang::Value::Kind &&)», «std::exchange(_Bool &, _Bool &&)»,
    «std::__exchange(const class clang::Interpreter *&, nullptr_t &&)», «std::__exchange(void *&, nullptr_t &&)»,
    «std::__exchange(enum clang::Value::Kind &, enum clang::Value::Kind &&)», «std::__exchange(_Bool &, _Bool &&)»]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  refine R_slot2 E base c _ m w _ hR i j hi hj hij (some rhs) (some (ClangRepl.Value.reset rhs)) true true rfl ?_ ?_ rfl
    rfl rfl (by simp) (fun k hk _ => live_set_ne _ _ _ _ hk) (live_set_eq _ _ _ (by rw [hR.nlv]; exact hi))
    (by rw [live_set_ne _ _ _ _ (Ne.symm hij)]; exact hlj) ?_ ?_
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

theorem op_moveCtor (E base F : Nat) (c : CSide) (m : HM) (w : World) (hR : R E base c m w)
    (hF : E + 8 ≤ F) (i j : Nat) :
    ∃ c' w', exec (op F c (.moveCtor i j)) w = (.ok c', w') ∧ R E base c' (ClangRepl.Value.step m (.moveCtor i j)) w' := by
  simp only [op]
  have hns : c.slots.size = m.slots.length := hR.nsl
  by_cases hi : i < m.slots.length
  · by_cases hj : j < m.slots.length
    · cases hsi : ClangRepl.Value.slot m i with
      | none =>
        obtain ⟨hai, hli, -⟩ := R_slot_none E base c m w hR i hi hsi
        cases hsj : ClangRepl.Value.slot m j with
        | none =>
          obtain ⟨_, hlj, -⟩ := R_slot_none E base c m w hR j hj hsj
          simp only [hlj, Bool.and_false, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step, hsi, hsj]
          exact ⟨c, w, rfl, hR⟩
        | some rhs =>
          obtain ⟨haj, hlj, -⟩ := R_slot_some E base c m w hR j hj rhs hsj
          have hij : i ≠ j := by intro h; subst h; rw [hsi] at hsj; cases hsj
          obtain ⟨n, rfl⟩ : ∃ n, F = n + 4 := ⟨F - 4, by omega⟩
          have hbne : (i != j) = true := by simp [hij]
          simp only [hns, hi, hj, decide_true, hli, hlj, Bool.not_false, Bool.and_self, ite_true, hai, haj, callN,
            mMoveCtor, exec_bind', ClangRepl.Value.step, hsi, hsj, hij, hbne, false_or, Nat.not_le.2 hi, ite_false]
          generalize hE : exec (run ext (n + 4) Fn.«clang::Value::Value(Value &&)» _) w = r
          obtain ⟨X, rfl, -, -, hRX⟩ := rel_moveCtor E base n c m w hR i j hi hj hsi rhs hsj r hE
          exact ⟨_, X, rfl, hRX⟩
      | some lhs =>
        obtain ⟨_, hli, -⟩ := R_slot_some E base c m w hR i hi lhs hsi
        simp only [hli, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure,
          ClangRepl.Value.step, hsi]
        exact ⟨c, w, rfl, hR⟩
    · have hsj : ClangRepl.Value.slot m j = none := ClangRepl.Value.slot_none_of_ge (by omega)
      simp only [hns, hj, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure,
        ClangRepl.Value.step, hsj]
      exact ⟨c, w, rfl, by cases ClangRepl.Value.slot m i <;> exact hR⟩
  · simp only [hns, hi, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, exec_pure, ClangRepl.Value.step]
    refine ⟨c, w, rfl, ?_⟩
    split
    · split
      · exact hR
      · omega
    · exact hR

end Diff.Sim
