import Diff.ValueSim
import Diff.UndoRefine
import Diff.Value
import Diff.ScopeFrame

/-!
# Generated `Value` construct: success and simulation
-/

namespace Diff

open Cpp Gen

set_option maxHeartbeats 16000000
set_option maxRecDepth 1000000

/-! ## Loading concrete cell patterns -/

/-- One byte at offset 36: `isManuallyAlloc`. -/
theorem eval_load_bool_byte (w : World) (b : Nat) (off : Nat) (bl : Block) (m : Bool)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hbound : off + 48 ≤ bl.cells.size)
    (hext : bl.cells.extract (off + 36) (off + 37) = #[.byte (if m then 1 else 0)]) :
    Eval (Cpp.load (.ptr b ((off : Int) + 36)) .bool) w = (.ok (Cpp.ofBool m), w) := by
  simp only [Cpp.load, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w b _ bl 1 "load" hb hbl hlive (by omega) (by omega)]
  dsimp only
  have h36 : ((off : Int) + 36).toNat = off + 36 := by omega
  rw [h36, show off + 36 + 1 = off + 37 by omega, hext]
  simp [Cpp.decode]
  cases m <;> rfl

/-- The Kind word at offset 32 is `K_PtrOrObj` (17). -/
theorem eval_load_int_17 (w : World) (b : Nat) (off : Nat) (bl : Block)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hbound : off + 48 ≤ bl.cells.size)
    (hext : bl.cells.extract (off + 32) (off + 36) = #[.byte 17, .byte 0, .byte 0, .byte 0]) :
    Eval (Cpp.load (.ptr b ((off : Int) + 32)) (.int 4 false)) w = (.ok (.int 17), w) := by
  simp only [Cpp.load, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w b _ bl 4 "load" hb hbl hlive (by omega) (by omega)]
  dsimp only
  have h32 : ((off : Int) + 32).toNat = off + 32 := by omega
  rw [h32, show off + 32 + 4 = off + 36 by omega, hext]
  simp [Cpp.decode, Cpp.wrap]

/-- The eight pointer fragments at offset 16. -/
theorem eval_load_ptr_frags (w : World) (b : Nat) (off : Nat) (bl : Block) (p : Val)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hbound : off + 48 ≤ bl.cells.size)
    (hext : bl.cells.extract (off + 16) (off + 24) =
      #[.frag p 0 8, .frag p 1 8, .frag p 2 8, .frag p 3 8,
        .frag p 4 8, .frag p 5 8, .frag p 6 8, .frag p 7 8]) :
    Eval (Cpp.load (.ptr b ((off : Int) + 16)) .ptr) w = (.ok p, w) := by
  simp only [Cpp.load, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w b _ bl 8 "load" hb hbl hlive (by omega) (by omega)]
  dsimp only
  have h16 : ((off : Int) + 16).toNat = off + 16 := by omega
  rw [h16, show off + 16 + 8 = off + 24 by omega, hext]
  simp

/-! ## The generated `isManuallyAlloc` and `getPtr` -/

theorem fn_ofName_isManual : Fn.ofName mIsManual = Fn.«clang::Value::isManuallyAlloc()» := rfl

theorem run_isManual_64 (ext : (String → List Val → M Val) → String → List Val → M Val)
    (args : List Val) :
    Gen.run ext 64 Fn.«clang::Value::isManuallyAlloc()» args =
      Gen.«clang::Value::isManuallyAlloc()» (Gen.run ext 63) 63 args := rfl

/-- **The generated `isManuallyAlloc` succeeds and returns the hand flag.** -/
theorem eval_isManuallyAlloc (w : World) (b : Nat) (off : Nat) (bl : Block) (manual : Bool)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hbound : off + 48 ≤ bl.cells.size)
    (hext : bl.cells.extract (off + 36) (off + 37) = #[.byte (if manual then 1 else 0)]) :
    Eval (callN mIsManual [.ptr b (off : Int)]) w = (.ok (Cpp.ofBool manual), w) := by
  simp only [callN, fuel, fn_ofName_isManual]
  rw [run_isManual_64]
  simp only [Gen.«clang::Value::isManuallyAlloc()», Cpp.body, Cpp.scope, Cpp.arg, Cpp.ptrAdd]
  simp only [Cpp.load, Cpp.block]
  have h36 : ((off : Int) + 36).toNat = off + 36 := by omega
  have hbnd : ¬ ((off : Int) + 36 < 0 ∨ bl.cells.size < ((off : Int) + 36).toNat + 1) := by
    rw [h36]
    omega
  have htake : List.take 1 (List.drop ((off : Int) + 36).toNat bl.cells.toList) =
      [Cell.byte (if manual then 1 else 0)] := by
    have h := congrArg Array.toList hext
    simp only [Array.toList_extract, List.extract_eq_take_drop] at h
    have h1 : off + 37 - (off + 36) = 1 := by omega
    simpa [h36, h1] using h
  simp [Ty.size, hb, hbl, hlive, hbnd, htake, Cpp.decode]
  cases manual <;> rfl

theorem fn_ofName_getPtr : Fn.ofName mGetPtr = Fn.«clang::Value::getPtr()» := rfl

theorem run_getPtr_64 (ext : (String → List Val → M Val) → String → List Val → M Val)
    (args : List Val) :
    Gen.run ext 64 Fn.«clang::Value::getPtr()» args =
      Gen.«clang::Value::getPtr()» (Gen.run ext 63) 63 args := rfl

/-- **The generated `getPtr` succeeds** when the Kind is `K_PtrOrObj` and the pointer field is
the eight fragments of `p`. -/
theorem eval_getPtr (w : World) (b : Nat) (off : Nat) (bl : Block) (p : Val)
    (hb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true)
    (hbound : off + 48 ≤ bl.cells.size)
    (hkind : bl.cells.extract (off + 32) (off + 36) = #[.byte 17, .byte 0, .byte 0, .byte 0])
    (hptr : bl.cells.extract (off + 16) (off + 24) =
      #[.frag p 0 8, .frag p 1 8, .frag p 2 8, .frag p 3 8,
        .frag p 4 8, .frag p 5 8, .frag p 6 8, .frag p 7 8]) :
    Eval (callN mGetPtr [.ptr b (off : Int)]) w = (.ok p, w) := by
  simp only [callN, fuel, fn_ofName_getPtr]
  rw [run_getPtr_64]
  simp [Gen.«clang::Value::getPtr()», Cpp.body, Cpp.scope, Cpp.arg, Cpp.ptrAdd,
    Cpp.valEq, Cpp.truthy, Cpp.ofBool, Cpp.Val.toInt, Cpp.wrap,
    eval_load_int_17, eval_load_ptr_frags,
    hb, hbl, hlive, hbound, hkind, hptr]

/-! ## The `WellFormedOp` facts -/

theorem wellFormedOp_construct (m : ClangRepl.Value.M) (i : Nat) (bytes : List (Nat × UInt8))
    (h : WellFormedOp m (.construct i bytes)) :
    ∃ v bl, i < m.slots.length ∧ ClangRepl.Value.slot m i = some v ∧ v.manual = true ∧
      m.heap[v.ptr]? = some bl ∧ bytes.all (fun p => decide (p.1 < bl.allocSize)) = true := by
  unfold WellFormedOp wellFormedOp at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hi, h2⟩ := h
  rw [decide_eq_true_eq] at hi
  cases hs : ClangRepl.Value.slot m i with
  | none => simp [hs] at h2
  | some v =>
    simp only [hs] at h2
    rw [Bool.and_eq_true] at h2
    obtain ⟨hm, h3⟩ := h2
    cases hb : m.heap[v.ptr]? with
    | none => simp [hb] at h3
    | some bl =>
      simp only [hb] at h3
      exact ⟨v, bl, hi, rfl, hm, hb, h3⟩

/-! ## Storing the bytes -/

/-- A byte store into the storage payload: it succeeds, keeps the storage live and its size, and
leaves every other block alone. -/
theorem eval_store_byte (w : World) (sb k : Nat) (x : UInt8) (blw : Block)
    (hsb : sb ≠ 0) (hblw : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hbound : 32 + k + 1 ≤ blw.cells.size) :
    ∃ w', Eval (Cpp.store (.ptr sb ((32 : Int) + (k : Int))) (.int 1 false) (.int (x.toNat : Int))) w =
      (.ok (), w') ∧
      (∃ blw', w'.mem[sb]? = some blw' ∧ blw'.live = true ∧ blw'.cells.size = blw.cells.size) ∧
      ∀ b, b ≠ sb → w'.mem[b]? = w.mem[b]? := by
  simp only [Cpp.store, Ty.size]
  rw [eval_bind]
  have hoff : 0 ≤ (32 : Int) + (k : Int) := by omega
  have hbnd : ((32 : Int) + (k : Int)).toNat + 1 ≤ blw.cells.size := by
    have h : ((32 : Int) + (k : Int)).toNat = 32 + k := by omega
    omega
  rw [eval_block_success w sb _ blw 1 "store" hsb hblw hlive hoff hbnd]
  dsimp only
  let blw' : Block := { blw with cells := Cpp.setCellsGo blw.cells ((32 : Int) + (k : Int)).toNat (Cpp.bytesOf 1 (x.toNat : Int)) }
  let w' : World := { w with mem := w.mem.set! sb blw' }
  refine ⟨w', ?_, ?_, ?_⟩
  · simp only [w', blw', Cpp.Val.toInt, eval_bind, eval_pure]
    rw [eval_setCells]
    simp [hblw]
  · have hlt : sb < w.mem.size := (Array.getElem?_eq_some_iff.mp hblw).1
    refine ⟨blw', ?_, ?_, ?_⟩
    · simp [w', blw', hlt]
    · simp [w', blw', hlt, hlive]
    · simp [w', blw', hlt, setCellsGo_size]
  · intro b hne
    simp only [w', blw', Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    have : ¬ (sb = b) := fun h => hne h.symm
    simp [this]

/-- The loop invariant while writing bytes: the target block is live with the given size, and
every other block is untouched from the start. -/
def StoreLoopInv (w0 : World) (sb size : Nat) (w : World) : Prop :=
  (∃ blw, w.mem[sb]? = some blw ∧ blw.live = true ∧ blw.cells.size = size) ∧
  ∀ b, b ≠ sb → w.mem[b]? = w0.mem[b]?

theorem storeLoopInv_init (w : World) (sb size : Nat) (blw : Block)
    (h : w.mem[sb]? = some blw) (hl : blw.live = true) (hs : blw.cells.size = size) :
    StoreLoopInv w sb size w :=
  ⟨⟨blw, h, hl, hs⟩, fun _ _ => rfl⟩

/-- One byte of the loop. -/
theorem storeLoop_step (w0 w : World) (sb size : Nat) (p : Nat × UInt8)
    (hsb : sb ≠ 0) (hinv : StoreLoopInv w0 sb size w) (hp : 32 + p.1 + 1 ≤ size) :
    ∃ w', Eval (do
        let q ← Cpp.ptrAdd (.ptr sb (32 : Int)) (p.1 : Int)
        Cpp.store q (.int 1 false) (.int (p.2.toNat : Int))
        pure (ForInStep.yield PUnit.unit)) w = (.ok (ForInStep.yield PUnit.unit), w') ∧
      StoreLoopInv w0 sb size w' := by
  obtain ⟨⟨blw, hblw, hlive, hsize⟩, hframe⟩ := hinv
  have hbound : 32 + p.1 + 1 ≤ blw.cells.size := by
    rw [hsize]
    exact hp
  obtain ⟨w', hstore, ⟨blw', hblw', hlive', hsize'⟩, hframe'⟩ :=
    eval_store_byte w sb p.1 p.2 blw hsb hblw hlive hbound
  refine ⟨w', ?_, ⟨⟨blw', hblw', hlive', by rw [hsize', hsize]⟩, ?_⟩⟩
  · simp only [Cpp.ptrAdd, eval_bind, eval_pure, hstore]
  · intro b hb
    rw [hframe' b hb]
    exact hframe b hb

/-- **The generated byte-writing loop succeeds**, preserving the loop invariant. -/
theorem eval_store_bytes (w0 w : World) (sb size : Nat) (hsb : sb ≠ 0)
    (bytes : List (Nat × UInt8)) (hinv : StoreLoopInv w0 sb size w)
    (hbytes : ∀ p ∈ bytes, 32 + p.1 + 1 ≤ size) :
    ∃ w', Eval (forIn bytes PUnit.unit (fun (p : Nat × UInt8) _ => do
        let q ← Cpp.ptrAdd (.ptr sb (32 : Int)) (p.1 : Int)
        Cpp.store q (.int 1 false) (.int (p.2.toNat : Int))
        pure (ForInStep.yield PUnit.unit))) w = (.ok PUnit.unit, w') ∧
      StoreLoopInv w0 sb size w' := by
  induction bytes generalizing w with
  | nil =>
    exact ⟨w, by simp, hinv⟩
  | cons p ps ih =>
    rw [List.forIn_cons]
    have hp : 32 + p.1 + 1 ≤ size := hbytes p (by simp)
    obtain ⟨w1, hstep, hinv1⟩ := storeLoop_step w0 w sb size p hsb hinv hp
    simp only [eval_bind, hstep]
    exact ih w1 hinv1 (fun q hq => hbytes q (by simp [hq]))


/-! ## The hand `construct` changes only the payload -/

theorem step_construct_slots (m : ClangRepl.Value.M) (i : Nat) (bytes : List (Nat × UInt8)) :
    (ClangRepl.Value.step m (.construct i bytes)).slots = m.slots := by
  simp only [ClangRepl.Value.step]
  repeat' (first | split | simp)

theorem step_construct_slot (m : ClangRepl.Value.M) (i j : Nat)
    (bytes : List (Nat × UInt8)) :
    ClangRepl.Value.slot (ClangRepl.Value.step m (.construct i bytes)) j =
      ClangRepl.Value.slot m j := by
  simp [ClangRepl.Value.slot, step_construct_slots]

theorem step_construct_heap_length (m : ClangRepl.Value.M) (i : Nat)
    (bytes : List (Nat × UInt8)) :
    (ClangRepl.Value.step m (.construct i bytes)).heap.length = m.heap.length := by
  simp only [ClangRepl.Value.step]
  repeat' (first | split | simp)

/-- A block present after `construct` was present before, with the same `AllocSize` (the
operation changes only a payload). -/
theorem step_construct_heap_exists (m : ClangRepl.Value.M) (i : Nat) (bytes : List (Nat × UInt8))
    (k : Nat) (bl : ClangRepl.Value.Block)
    (h : (ClangRepl.Value.step m (.construct i bytes)).heap[k]? = some bl) :
    ∃ bl0, m.heap[k]? = some bl0 ∧ bl.allocSize = bl0.allocSize := by
  simp only [ClangRepl.Value.step] at h
  cases hs : ClangRepl.Value.slot m i with
  | none => simp [hs] at h; exact ⟨bl, h, rfl⟩
  | some v =>
    simp only [hs] at h
    by_cases hm : v.manual = true
    · simp only [hm, ite_true] at h
      cases hb : m.heap[v.ptr]? with
      | none => simp [hb] at h; exact ⟨bl, h, rfl⟩
      | some bl0 =>
        simp only [hb] at h
        have hlt : v.ptr < m.heap.length := (List.getElem?_eq_some_iff.mp hb).1
        rw [ClangRepl.Value.getElem?_heap_set hlt] at h
        by_cases hk : v.ptr = k
        · subst hk
          simp only [ite_true, Option.some.injEq] at h
          subst h
          exact ⟨bl0, hb, rfl⟩
        · simp only [hk, ite_false] at h
          exact ⟨bl, h, rfl⟩
    · simp only [hm] at h
      exact ⟨bl, h, rfl⟩

/-! ## The extended simulation relation -/

/-- The eight fragments of a pointer, as `setPtr` writes them. -/
def ptrCells (p : Val) : Array Cell :=
  #[.frag p 0 8, .frag p 1 8, .frag p 2 8, .frag p 3 8,
    .frag p 4 8, .frag p 5 8, .frag p 6 8, .frag p 7 8]

/-- The byte `IsManuallyAlloc` reads at offset 36. -/
def manualByte (manual : Bool) : Array Cell :=
  #[.byte (if manual then 1 else 0)]

/-- The word `getKind` reads at offset 32 for a pointer or object value. -/
def kindWord : Array Cell :=
  #[.byte 17, .byte 0, .byte 0, .byte 0]

/-- The simulation relation for `Value` with the world: slot shape and liveness, the generated
`Value` object of every constructed slot (live, `IsManuallyAlloc` at 36, Kind at 32, `getPtr` at
16, for manual values), and the generated storage blocks (live, payload of at least
`32 + AllocSize` bytes). -/
structure SimCore (m : ClangRepl.Value.M) (c : CSide) (w : World) : Prop where
  slots_len : c.slots.size = m.slots.length
  storages_len : c.storages.size = m.heap.length
  live_iff : ∀ (i : Nat), i < m.slots.length →
    (c.live[i]! = true ↔ (ClangRepl.Value.slot m i).isSome)
  value_obj : ∀ (i : Nat) (v : ClangRepl.Value.Val), ClangRepl.Value.slot m i = some v →
    ∃ (b : Nat) (off : Int) (bl : Block),
      (c.slots[i]! : Val) = Val.ptr b off ∧ b ≠ 0 ∧ w.mem[b]? = some bl ∧ bl.live = true ∧
      0 ≤ off ∧ off.toNat + valueSize ≤ (bl.cells : Array Cell).size ∧
      (bl.cells : Array Cell).extract (off.toNat + 36) (off.toNat + 37) = manualByte v.manual ∧
      (v.manual = true →
        (bl.cells : Array Cell).extract (off.toNat + 32) (off.toNat + 36) = kindWord) ∧
      (v.manual = true →
        (bl.cells : Array Cell).extract (off.toNat + 16) (off.toNat + 24) =
          ptrCells (Val.ptr (c.storages[v.ptr]!) payloadOffset))
  storage_obj : ∀ (k : Nat) (bl : ClangRepl.Value.Block), m.heap[k]? = some bl →
    ∃ (blw : Block), (c.storages[k]!) ≠ 0 ∧ w.mem[(c.storages[k]!)]? = some blw ∧ blw.live = true ∧
      payloadOffset.toNat + bl.allocSize ≤ blw.cells.size
  slot_ne_storage : ∀ (i : Nat) (v : ClangRepl.Value.Val) (k : Nat) (bl : ClangRepl.Value.Block)
      (b : Nat) (off : Int),
    ClangRepl.Value.slot m i = some v → m.heap[k]? = some bl →
    c.slots[i]! = .ptr b off → (c.storages[k]!) ≠ b
  storages_distinct : ∀ (k l : Nat), k < m.heap.length → l < m.heap.length → k ≠ l →
    (c.storages[k]!) ≠ (c.storages[l]!)


/-- Evaluating a bind whose head is known, without a `match`. -/
theorem eval_bind_ok {α β : Type} (x : M α) (f : α → M β) (w w' : World) (a : α)
    (hx : Eval x w = (.ok a, w')) :
    Eval (x >>= f) w = Eval (f a) w' := by
  rw [eval_bind, hx]

/-- `(fun _ => yield ()) <$> m` is the same loop step as `m; pure (yield ())`. -/
theorem map_yield (m : M Unit) :
    ((fun _ => ForInStep.yield PUnit.unit) <$> m : M (ForInStep PUnit)) =
      (do m; pure (ForInStep.yield PUnit.unit)) := rfl

/-! ## The generated `op` on `construct` -/

theorem op_construct_success_frame (m : ClangRepl.Value.M) (c : CSide) (w : World)
    (i : Nat) (bytes : List (Nat × UInt8))
    (h : SimCore m c w) (hwf : WellFormedOp m (.construct i bytes)) :
    ∃ (v : ClangRepl.Value.Val) (bl : ClangRepl.Value.Block) (blw : Block) (w' : World),
      ClangRepl.Value.slot m i = some v ∧ m.heap[v.ptr]? = some bl ∧
      w.mem[(c.storages[v.ptr]!)]? = some blw ∧
      (op c (.construct i bytes)).run w = (.ok c, w') ∧
      StoreLoopInv w (c.storages[v.ptr]!) blw.cells.size w' := by
  obtain ⟨v, bl, hi, hslot, hman, hheap, hall⟩ := wellFormedOp_construct m i bytes hwf
  obtain ⟨b, off, blv, hslots, hb, hmem, hlive, hoff, hbound, hmanual, hkind, hptr⟩ :=
    h.value_obj i v hslot
  obtain ⟨blw, hsb0, hmemw, hlivew, hsize⟩ := h.storage_obj v.ptr bl hheap
  have hic : i < c.slots.size := by rw [h.slots_len]; exact hi
  have hlivec : c.live[i]! = true := (h.live_iff i hi).mpr (by rw [hslot]; rfl)
  have hpo : payloadOffset.toNat = 32 := rfl
  have hbytes : ∀ p ∈ bytes, 32 + p.1 + 1 ≤ blw.cells.size := by
    intro p hp
    have hp' : p.1 < bl.allocSize := by
      have := (List.all_eq_true.mp hall) p hp
      simpa using this
    omega
  have hcond : (decide (i < c.slots.size) && c.live[i]!) = true := by
    rw [Bool.and_eq_true]
    exact ⟨by rw [decide_eq_true_eq]; exact hic, hlivec⟩
  have hoff_int : ((off.toNat : Int)) = off := Int.toNat_of_nonneg hoff
  have hmanual_byte : blv.cells.extract (off.toNat + 36) (off.toNat + 37) =
      #[.byte (if true then 1 else 0)] := by
    simpa [manualByte, hman] using hmanual
  have hkind' : blv.cells.extract (off.toNat + 32) (off.toNat + 36) = kindWord :=
    hkind hman
  have hptr' : blv.cells.extract (off.toNat + 16) (off.toNat + 24) =
      ptrCells (Val.ptr (c.storages[v.ptr]!) payloadOffset) :=
    hptr hman
  have hslots' : c.slots[i]! = Val.ptr b (off.toNat : Int) := by
    rw [hslots]
    congr 1
    exact hoff_int.symm
  have hmanual_run : Eval (callN mIsManual [Val.ptr b (off.toNat : Int)]) w =
      (.ok (Cpp.ofBool true), w) :=
    eval_isManuallyAlloc w b off.toNat blv true hb hmem hlive (by simpa [valueSize] using hbound)
      hmanual_byte
  have htruthy_run : Eval (Cpp.truthy (Cpp.ofBool true)) w = (.ok true, w) := by
    simp [Cpp.truthy, Cpp.ofBool]
  have hget_run : Eval (callN mGetPtr [Val.ptr b (off.toNat : Int)]) w =
      (.ok (Val.ptr (c.storages[v.ptr]!) payloadOffset), w) :=
    eval_getPtr w b off.toNat blv (Val.ptr (c.storages[v.ptr]!) payloadOffset) hb hmem hlive
      (by simpa [valueSize] using hbound) (by simpa [kindWord] using hkind')
      (by simpa [ptrCells] using hptr')
  obtain ⟨w', hloop, hinv⟩ := eval_store_bytes w w (c.storages[v.ptr]!) blw.cells.size hsb0 bytes
    (storeLoopInv_init w (c.storages[v.ptr]!) blw.cells.size blw hmemw hlivew rfl) hbytes
  refine ⟨v, bl, blw, w', hslot, hheap, hmemw, ?_, hinv⟩
  change Eval (op c (.construct i bytes)) w = (.ok c, w')
  simp only [op, hcond, ite_true]
  rw [hslots']
  change Eval (
      callN mIsManual [Val.ptr b (off.toNat : Int)] >>= fun m =>
      Cpp.truthy m >>= fun t =>
      (if t = true then
        (callN mGetPtr [Val.ptr b (off.toNat : Int)] >>= fun p =>
         (forIn bytes PUnit.unit (fun (x : Nat × UInt8) _ => do
            let q ← Cpp.ptrAdd p (x.1 : Int)
            Cpp.store q (.int 1 false) (.int (x.2.toNat : Int))
            pure (ForInStep.yield PUnit.unit))) >>= fun _ => pure c)
       else pure c)) w = (.ok c, w')
  rw [eval_bind_ok (callN mIsManual [Val.ptr b (off.toNat : Int)]) _ w w _ hmanual_run]
  rw [eval_bind_ok (Cpp.truthy (Cpp.ofBool true)) _ w w _ htruthy_run]
  simp only [ite_true]
  rw [eval_bind_ok (callN mGetPtr [Val.ptr b (off.toNat : Int)]) _ w w _ hget_run]
  have hloop' : Eval (forIn bytes PUnit.unit (fun (x : Nat × UInt8) _ => do
        let q ← Cpp.ptrAdd (Val.ptr (c.storages[v.ptr]!) payloadOffset) (x.1 : Int)
        Cpp.store q (.int 1 false) (.int (x.2.toNat : Int))
        pure (ForInStep.yield PUnit.unit))) w = (.ok PUnit.unit, w') := by
    simpa [payloadOffset] using hloop
  rw [eval_bind_ok _ (fun _ => pure c) w w' PUnit.unit hloop']
  simp only [eval_pure]

/-- **The generated `construct` succeeds** under the semantic relation and well-formedness. -/
theorem op_construct_success (m : ClangRepl.Value.M) (c : CSide) (w : World)
    (i : Nat) (bytes : List (Nat × UInt8))
    (h : SimCore m c w) (hwf : WellFormedOp m (.construct i bytes)) :
    ∃ w', (op c (.construct i bytes)).run w = (.ok c, w') := by
  obtain ⟨v, bl, blw, w', -, -, -, hrun, -⟩ := op_construct_success_frame m c w i bytes h hwf
  exact ⟨w', hrun⟩

/-- **A successful generated `construct` preserves the full relation**: the hand `construct`
changes only the payload, and the generated operation writes only the target storage block's
payload, so every slot object and every storage block is unchanged. -/
theorem op_construct_simCore (m : ClangRepl.Value.M) (c : CSide) (w : World)
    (i : Nat) (bytes : List (Nat × UInt8))
    (h : SimCore m c w) (hwf : WellFormedOp m (.construct i bytes)) :
    ∃ w', (op c (.construct i bytes)).run w = (.ok c, w') ∧
      SimCore (ClangRepl.Value.step m (.construct i bytes)) c w' := by
  obtain ⟨v, bl, blw, w', hslot, hheap, hmemw, hrun, hinv⟩ :=
    op_construct_success_frame m c w i bytes h hwf
  refine ⟨w', hrun, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step_construct_slots]; exact h.slots_len
  · rw [step_construct_heap_length]; exact h.storages_len
  · intro j hj
    rw [step_construct_slot]
    exact h.live_iff j (by simpa [step_construct_slots] using hj)
  · intro j wj hj
    have hjm : ClangRepl.Value.slot m j = some wj := by
      simpa [step_construct_slot] using hj
    obtain ⟨b, off, blv, hslotw, hb, hmem, hlive, hoff, hbound, hmanual, hkind, hptr⟩ :=
      h.value_obj j wj hjm
    refine ⟨b, off, blv, hslotw, hb, ?_, hlive, hoff, hbound, hmanual, hkind, hptr⟩
    by_cases hbne : b = (c.storages[v.ptr]!)
    · have hdisj := h.slot_ne_storage j wj v.ptr bl b off hjm hheap hslotw
      exact (hdisj hbne.symm).elim
    · rw [hinv.2 b hbne]
      exact hmem
  · intro k blk hk
    obtain ⟨blk0, hk0, hsize_eq⟩ := step_construct_heap_exists m i bytes k blk hk
    obtain ⟨blwk, hsb0, hmemk, hlivek, hsizek⟩ := h.storage_obj k blk0 hk0
    by_cases hkv : k = v.ptr
    · subst hkv
      obtain ⟨blw', hmemw', hlivew', hsize'⟩ := hinv.1
      have hblwk : blwk = blw := by
        rw [hmemw] at hmemk
        exact (Option.some.inj hmemk).symm
      subst hblwk
      exact ⟨blw', hsb0, hmemw', hlivew', by rw [hsize', hsize_eq]; exact hsizek⟩
    · have hklt : k < m.heap.length := (List.getElem?_eq_some_iff.mp hk0).1
      have hvlt : v.ptr < m.heap.length := (List.getElem?_eq_some_iff.mp hheap).1
      have hne : (c.storages[k]!) ≠ (c.storages[v.ptr]!) :=
        h.storages_distinct k v.ptr hklt hvlt hkv
      exact ⟨blwk, hsb0, by rw [hinv.2 (c.storages[k]!) hne]; exact hmemk, hlivek,
        by rw [hsize_eq]; exact hsizek⟩
  · intro j wj k blk b off hj hk hslotj
    have hj' : ClangRepl.Value.slot m j = some wj := by
      simpa [step_construct_slot] using hj
    obtain ⟨blk0, hk0, -⟩ := step_construct_heap_exists m i bytes k blk hk
    exact h.slot_ne_storage j wj k blk0 b off hj' hk0 hslotj
  · intro k l hk hl hne
    exact h.storages_distinct k l
      (by simpa [step_construct_heap_length] using hk)
      (by simpa [step_construct_heap_length] using hl) hne

/-! ## The refcount/event extension of the relation -/

/-- The bytes of a little-endian integer of `n` bytes. -/
def intCells (n : Nat) (v : Int) : Array Cell := (Cpp.bytesOf n v).toArray

/-- The eight pointer fragments of the generated destructor (or null when there is none). -/
def dtorCells : Option Nat → Array Cell
  | none => ptrCells Val.null
  | some d => ptrCells (jitDtor d)

/-- The full relation: the construct-level `SimCore` plus the storage layout, the generated
destructor events, and the facts that make the reachable blocks safe to release. -/
structure SimFull (m : ClangRepl.Value.M) (c : CSide) (w : World) : Prop extends SimCore m c w where
  slots_distinct : ∀ (i j : Nat), i < m.slots.length → j < m.slots.length → i ≠ j →
    (c.slots[i]! : Val) ≠ (c.slots[j]! : Val)
  storage_rep : ∀ (k : Nat) (bl : ClangRepl.Value.Block), m.heap[k]? = some bl →
    ∃ (blw : Block), (c.storages[k]!) ≠ 0 ∧ w.mem[(c.storages[k]!)]? = some blw ∧
      blw.live = (!bl.freed) ∧
      (bl.freed = false → blw.cells.extract 0 4 = intCells 4 (bl.refCnt : Int)) ∧
      (bl.freed = false → bl.refCnt < 2^32) ∧
      blw.cells.extract 8 16 = dtorCells bl.dtor ∧
      blw.cells.extract 16 24 = intCells 8 (bl.allocSize : Int) ∧
      blw.cells.extract 24 32 = intCells 8 (bl.elements : Int) ∧
      payloadOffset.toNat + bl.allocSize ≤ blw.cells.size
  events_ok : genDtors w c = handDtors m
  no_uaf : ∀ e ∈ m.events, e.isUAF = false
  reachable_live : ∀ (i : Nat) (v : ClangRepl.Value.Val), ClangRepl.Value.slot m i = some v →
    v.manual = true → ∃ (k : Nat) (bl : ClangRepl.Value.Block),
      m.heap[k]? = some bl ∧ k = v.ptr ∧ bl.freed = false ∧ 1 ≤ bl.refCnt

/-! ## The generated `ValueStorage::Release`: freed blocks fault -/

def mRelease := "clang/lib/Interpreter/Value.cpp:_ZN12_GLOBAL__N_112ValueStorage7ReleaseEv"

theorem fn_ofName_release : Fn.ofName mRelease =
    Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» := rfl

theorem run_release_64 (ext : (String → List Val → M Val) → String → List Val → M Val)
    (args : List Val) :
    Gen.run ext 64 Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» args =
      Gen.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» (Gen.run ext 63) 63 args := rfl

/-- **The generated `Release` faults on a freed block**: its first refcount load hits a block
whose World liveness flag is false. -/
theorem eval_release_freed_fault (w : World) (sb : Nat) (blw : Block)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hfree : blw.live = false) :
    ∃ msg, Eval (callN mRelease [.ptr sb 0]) w = (.error (.fault msg), w) := by
  simp only [callN, fuel, fn_ofName_release]
  rw [run_release_64]
  simp only [Gen.«Value.cpp:(anonymous namespace)::ValueStorage::Release()», Cpp.body, Cpp.scope,
    Cpp.arg, Cpp.ptrAdd]
  simp [Cpp.load, Cpp.block, hsb, hbl, hfree]

/-- **A freed hand storage reachable from the relation makes the generated `Release` fault.** -/
theorem simFull_release_fault_of_freed (m : ClangRepl.Value.M) (c : CSide) (w : World)
    (k : Nat) (bl : ClangRepl.Value.Block)
    (h : SimFull m c w) (hheap : m.heap[k]? = some bl) (hfree : bl.freed = true) :
    ∃ msg, Eval (callN mRelease [.ptr (c.storages[k]!) 0]) w = (.error (.fault msg), w) := by
  obtain ⟨blw, hsb0, hmem, hlive, -, -, -, -, -, -⟩ := h.storage_rep k bl hheap
  have hlive' : blw.live = false := by
    rw [hlive, hfree]
    rfl
  exact eval_release_freed_fault w (c.storages[k]!) blw hsb0 hmem hlive'

/-! ## Small scope-frame lemmas needed by the live `Release` path -/

theorem eval_setCells_scopes (w : World) (s : List (List Cleanup)) (b off : Nat) (cs : List Cell) :
    Eval (Cpp.setCells b off cs) { w with scopes := s } =
      (match Eval (Cpp.setCells b off cs) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) := by
  unfold Cpp.setCells
  simp only [eval_modify]
  cases h : w.mem[b]? with
  | none => simp [h]
  | some bl => simp [h]

/-- The generated 4-byte store used for the refcount, under a scope frame. -/
theorem eval_store_int4_scopes (w : World) (s : List (List Cleanup)) (sb : Nat) (off : Int) (n : Int) :
    Eval (Cpp.store (.ptr sb off) (.int 4 false) (.int n)) { w with scopes := s } =
      (match Eval (Cpp.store (.ptr sb off) (.int 4 false) (.int n)) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) := by
  simp only [Cpp.store, Ty.size]
  rw [eval_bind]
  rw [eval_block_scopes]
  cases hb : Eval (Cpp.block (.ptr sb off) 4 "store") w with
  | mk r w' =>
    cases r with
    | error e => simp [hb]
    | ok a =>
      obtain ⟨b, o, bl⟩ := a
      simp only [hb, Cpp.Val.toInt, eval_bind, eval_pure]
      rw [eval_setCells_scopes]

/-- The generated `free` of a non-null block start, under a scope frame. -/
theorem eval_free_ptr_zero_scopes (w : World) (s : List (List Cleanup)) (sb : Nat) (hsb : sb ≠ 0) :
    Eval (Cpp.free (.ptr sb 0)) { w with scopes := s } =
      (match Eval (Cpp.free (.ptr sb 0)) w with
       | (.ok a, w') => (.ok a, { w' with scopes := s })
       | (.error e, w') => (.error e, { w' with scopes := s })) := by
  simp only [Cpp.free]
  rw [eval_bind]
  rw [eval_get]
  cases h : w.mem[sb]? with
  | none => simp [h]
  | some bl =>
    by_cases hl : bl.live = false
    · simp [h, hl]
    · simp [h, hl, eval_set]

/-- The little-endian bytes of a 4-byte integer decode back to its wrapped value. -/
theorem decode_intCells4 (v : Int) : Cpp.decode (intCells 4 v).toList = some (Cpp.wrap 4 false v) := by
  have hr : List.range 4 = [0,1,2,3] := by decide +kernel
  simp [intCells, Cpp.bytesOf, Cpp.decode, hr, Cpp.wrap]
  omega

set_option maxHeartbeats 50000000 in
/-- The little-endian bytes of an 8-byte integer decode back to its wrapped value. -/
theorem decode_intCells8 (v : Int) : Cpp.decode (intCells 8 v).toList = some (Cpp.wrap 8 false v) := by
  have hr : List.range 8 = [0,1,2,3,4,5,6,7] := by decide +kernel
  simp [intCells, Cpp.bytesOf, Cpp.decode, hr, Cpp.wrap]
  omega

theorem wrap8_false_eq (v : Int) (h0 : 0 ≤ v) (h1 : v < 2^63) : Cpp.wrap 8 false v = v := by
  simp [Cpp.wrap]
  omega

/-- The generated 8-byte integer load at an offset, from the explicit byte cells. -/
theorem eval_load_int8 (w : World) (sb : Nat) (off : Int) (blw : Block) (c : Int)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (ho : 0 ≤ off) (hb : off.toNat + 8 ≤ blw.cells.size)
    (href : blw.cells.extract off.toNat (off.toNat + 8) = intCells 8 c) :
    Eval (Cpp.load (.ptr sb off) (.int 8 false)) w =
      (.ok (.int (Cpp.wrap 8 false c)), w) := by
  simp only [Cpp.load, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w sb off blw 8 "load" hsb hbl hlive ho hb]
  dsimp only
  rw [href, decode_intCells8]
  simp [wrap8_false_idem]

/-- The generated 8-byte integer store at an offset, with the explicit result world. -/
theorem eval_store_int8_base (w : World) (sb : Nat) (off : Int) (n : Int) (blw : Block)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hoff : 0 ≤ off) (hbound : off.toNat + 8 ≤ blw.cells.size) :
    Eval (Cpp.store (.ptr sb off) (.int 8 false) (.int n)) w =
      (.ok (), { w with mem := w.mem.set! sb (show Block from
        { blw with cells := Cpp.setCellsGo blw.cells off.toNat (Cpp.bytesOf 8 n) }) }) := by
  simp only [Cpp.store, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w sb off blw 8 "store" hsb hbl hlive hoff hbound]
  dsimp only
  simp only [Cpp.Val.toInt, eval_bind, eval_pure]
  rw [eval_setCells]
  simp [hbl]

theorem wrap4_false_idem (v : Int) : Cpp.wrap 4 false (Cpp.wrap 4 false v) = Cpp.wrap 4 false v := by
  simp [Cpp.wrap]

theorem wrap4_false_eq (v : Int) (h0 : 0 ≤ v) (h1 : v < 2^32) : Cpp.wrap 4 false v = v := by
  simp [Cpp.wrap]
  omega

/-- The generated 4-byte refcount load at offset 0, from the explicit byte cells. -/
theorem eval_load_intCells4_zero (w : World) (sb : Nat) (blw : Block) (c : Int)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 4 ≤ blw.cells.size) (href : blw.cells.extract 0 4 = intCells 4 c) :
    Eval (Cpp.load (.ptr sb 0) (.int 4 false)) w =
      (.ok (.int (Cpp.wrap 4 false c)), w) := by
  simp only [Cpp.load, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w sb 0 blw 4 "load" hsb hbl hlive (by omega) (by omega)]
  dsimp only
  have h0 : ((0 : Int)).toNat = 0 := rfl
  rw [h0, href, decode_intCells4]
  simp [wrap4_false_idem]

/-- The generated 4-byte refcount store at an offset, with the explicit result world. -/
theorem eval_store_int4_base (w : World) (sb : Nat) (off : Int) (n : Int) (blw : Block)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hoff : 0 ≤ off) (hbound : off.toNat + 4 ≤ blw.cells.size) :
    Eval (Cpp.store (.ptr sb off) (.int 4 false) (.int n)) w =
      (.ok (), { w with mem := w.mem.set! sb (show Block from { blw with cells := Cpp.setCellsGo blw.cells off.toNat (Cpp.bytesOf 4 n) }) }) := by
  simp only [Cpp.store, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w sb off blw 4 "store" hsb hbl hlive hoff hbound]
  dsimp only
  simp only [Cpp.Val.toInt, eval_bind, eval_pure]
  rw [eval_setCells]
  simp [hbl]

theorem eval_seq_pure (m : M Unit) (w : World) :
    Eval (do m; pure ()) w = Eval m w := by
  simp [eval_bind, eval_pure]

/-- `Cpp.body` of a body that returns normally. -/
theorem eval_body_ok (body : M Unit) (w w' : World)
    (h : Eval body w = (.ok (), w')) :
    Eval (Cpp.body body) w = (.ok .unit, w') := by
  unfold Cpp.body
  simp [h, eval_tryCatch, eval_pure]

/-- A `Cpp.scope` over a body that keeps its pushed empty frame: it just removes that frame. -/
theorem eval_scope_ok (dtor : String → Val → M Unit) (body : M Unit)
    (w : World) (s : List (List Cleanup)) (w' : World)
    (h : Eval body { w with scopes := [] :: s } = (.ok (), { w' with scopes := [] :: s })) :
    Eval (Cpp.scope dtor body) { w with scopes := s } = (.ok (), { w' with scopes := s }) := by
  unfold Cpp.scope
  simp only [eval_bind, eval_modify, eval_get]
  rw [eval_tryCatch]
  simp [h, eval_bind, eval_pure, eval_runCleanups_nil]

/-! ## The live `Release` with `RefCnt > 1` -/

def releaseGtOneWorld (w : World) (sb : Nat) (blw : Block) (c : Int) : World :=
  { w with mem := w.mem.set! sb { blw with cells := Cpp.setCellsGo blw.cells 0 (Cpp.bytesOf 4 (c - 1)) } }

/-- **The generated `Release` on a live block with `RefCnt > 1`**: it decrements the 4-byte
refcount at offset 0 and skips the destructor/free branch.  The hypothesis `hglobals` says the
assert message literal is already cached, so `strLit` does not allocate during the assert. -/
theorem eval_release_gt_one (w : World) (sb : Nat) (blw : Block) (c : Int)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 32 ≤ blw.cells.size)
    (href : blw.cells.extract 0 4 = intCells 4 c)
    (hc : 1 < c) (hc0 : 0 ≤ c) (hc32 : c < 2^32)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧ w.globals.lookup "lit:Can't release if reference count is already zero" = some (Val.ptr b off)) :
    Eval (callN mRelease [.ptr sb 0]) w = (.ok .unit, releaseGtOneWorld w sb blw c) := by
  let W := releaseGtOneWorld w sb blw c
  simp only [callN, fuel, fn_ofName_release]
  rw [run_release_64]
  simp only [Gen.«Value.cpp:(anonymous namespace)::ValueStorage::Release()»]
  apply eval_body_ok (w := w) (w' := W)
  apply eval_scope_ok (w := w) (s := w.scopes) (w' := W)
  rw [eval_bind]
  rw [eval_scope_ok (w := { w with scopes := [] :: w.scopes }) (s := [] :: w.scopes)
    (w' := { W with scopes := [] :: w.scopes })]
  simp [eval_pure]
  simp [eval_load_int4_scopes, eval_load_intCells4_zero, eval_store_int4_scopes,
    href, hbl, hlive, hsize, hc, hc0, hc32, Cpp.arg, Cpp.ptrAdd, Cpp.truthy, Cpp.valEq, Cpp.ofBool,
    Cpp.Val.toInt, Cpp.wrap, wrap4_false_eq, wrap4_false_idem]
  rw [eval_load_intCells4_zero w sb blw c hsb hbl hlive (by omega) href]
  simp only [eval_pure, wrap4_false_eq c hc0 hc32]
  have hpos : 0 < c := by omega
  obtain ⟨b, off, hb, hp⟩ := hglobals
  simp [hpos, Cpp.strLit]
  rw [hp]
  simp [Cpp.truthy, hb]
  apply eval_scope_ok (w := { w with scopes := [] :: [] :: w.scopes }) (s := [] :: [] :: w.scopes)
    (w' := { W with scopes := [] :: [] :: w.scopes })
  have hcmod : (c - 1) % 4294967296 = c - 1 := by omega
  rw [eval_bind]
  rw [eval_load_int4_scopes w ([] :: [] :: [] :: w.scopes) (.ptr sb 0)]
  rw [eval_load_intCells4_zero w sb blw c hsb hbl hlive (by omega) href]
  simp only [eval_pure, wrap4_false_eq c hc0 hc32]
  simp only [eval_bind, eval_pure, hcmod]
  rw [eval_store_int4_scopes w ([] :: [] :: [] :: w.scopes) sb 0 (c - 1)]
  rw [eval_store_int4_base w sb 0 (c - 1) blw hsb hbl hlive (by omega) (by omega)]
  simp only [eval_pure]
  simp only [Int.toNat_zero, Nat.zero_add]
  let blw0 : Block := { blw with cells := Cpp.setCellsGo blw.cells 0 (Cpp.bytesOf 4 (c - 1)) }
  let w0 : World := { w with mem := w.mem.set! sb blw0, scopes := [] :: [] :: [] :: w.scopes }
  have hlt : sb < w.mem.size := (Array.getElem?_eq_some_iff.mp hbl).1
  have hbl0 : w0.mem[sb]? = some blw0 := by
    simp [w0, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hlt]
  have hlive0 : blw0.live = true := by simp [blw0, hlive]
  have hsize0 : 4 ≤ blw0.cells.size := by
    simp [blw0, setCellsGo_size]
    omega
  have href0 : blw0.cells.extract 0 4 = intCells 4 (c - 1) := by
    simp only [blw0, intCells]
    have h4 : 4 ≤ blw.cells.size := by omega
    have h := setCellsGo_extract (a := blw.cells) (off := 0) (cs := Cpp.bytesOf 4 (c - 1))
      (by simpa [Cpp.bytesOf] using h4)
    simpa [Cpp.bytesOf] using h
  rw [eval_load_int4_scopes w0 ([] :: [] :: [] :: w.scopes) (.ptr sb 0)]
  rw [eval_load_intCells4_zero w0 sb blw0 (c - 1) hsb hbl0 hlive0 hsize0 href0]
  simp only [eval_pure, wrap4_false_eq (c - 1) (by omega) (by omega)]
  have hneq : c - 1 ≠ 0 := by omega
  simp [hneq]
  simp [w0, W, releaseGtOneWorld, blw0]

/-! ## Memcmp/IsAlive sublemmas -/

/-- The extraction of `n > 0` cells starts with the cell at the offset. -/
theorem extract_cons {a : Array Cell} {i n : Nat} (hn : 0 < n) (h : i < a.size) :
    ∃ rest, (a.extract i (i + n)).toList = a[i] :: rest := by
  rw [Array.toList_extract, List.extract_eq_take_drop]
  rw [show i + n - i = n by omega]
  cases n with
  | zero => omega
  | succ k =>
    rw [List.drop_eq_getElem_cons (by simpa using h)]
    rw [List.take_succ_cons]
    refine ⟨List.take k (List.drop (i + 1) a.toList), ?_⟩
    rw [Array.getElem_toList (by simpa using h)]

/-- `memcmp` of eight-byte regions whose first bytes differ: the result is the first byte
difference, with the world unchanged. -/
theorem eval_memcmp_first_diff (w : World) (b1 b2 : Nat) (o1 o2 : Nat) (bl1 bl2 : Block)
    (x y : UInt8)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (h1 : w.mem[b1]? = some bl1) (h2 : w.mem[b2]? = some bl2)
    (hl1 : bl1.live = true) (hl2 : bl2.live = true)
    (hbd1 : o1 + 8 ≤ bl1.cells.size) (hbd2 : o2 + 8 ≤ bl2.cells.size)
    (hc1 : bl1.cells[o1]? = some (.byte x)) (hc2 : bl2.cells[o2]? = some (.byte y))
    (hne : x ≠ y) :
    Eval (Cpp.memcmp (.ptr b1 (o1 : Int)) (.ptr b2 (o2 : Int)) 8) w =
      (Except.ok ((x.toNat : Int) - (y.toNat : Int)), w) := by
  unfold Cpp.memcmp
  have h8 : ((8 == 0) = true) = False := by decide
  simp only [h8, ite_false]
  simp only [eval_bind, eval_pure]
  rw [eval_block_success w b1 (o1 : Int) bl1 8 "memcmp" hb1 h1 hl1 (by omega) (by omega)]
  dsimp only
  rw [eval_block_success w b2 (o2 : Int) bl2 8 "memcmp" hb2 h2 hl2 (by omega) (by omega)]
  dsimp only
  obtain ⟨rest1, hx⟩ := extract_cons (a := bl1.cells) (i := o1) (n := 8) (by omega) (by omega)
  obtain ⟨rest2, hy⟩ := extract_cons (a := bl2.cells) (i := o2) (n := 8) (by omega) (by omega)
  have hcell1 : bl1.cells[o1] = .byte x := by
    have := hc1
    rw [Array.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have hcell2 : bl2.cells[o2] = .byte y := by
    have := hc2
    rw [Array.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have hx' : (bl1.cells.extract o1 (o1 + 8)).toList = (.byte x) :: rest1 := by
    rw [hx, hcell1]
  have hy' : (bl2.cells.extract o2 (o2 + 8)).toList = (.byte y) :: rest2 := by
    rw [hy, hcell2]
  have ho1 : ((o1 : Int)).toNat = o1 := by omega
  have ho2 : ((o2 : Int)).toNat = o2 := by omega
  rw [ho1, ho2, hx', hy', Cpp.memcmp.go.eq_1]
  simp [hne]

/-- `Cpp.body` of a body that returns through `.ret`. -/
theorem eval_body_ret_scope (body : M Unit) (w w' : World) (v : Val)
    (h : Eval body w = (.error (.ret v), w')) :
    Eval (Cpp.body body) w = (.ok v, w') := by
  unfold Cpp.body
  simp [h, eval_tryCatch, eval_pure]

/-- `Cpp.scope` over a body that returns through `.ret`: it removes its pushed empty frame,
runs no cleanups, and rethrows the `.ret`. -/
theorem eval_scope_ret_scope (dtor : String → Val → M Unit) (body : M Unit)
    (w : World) (s : List (List Cleanup)) (w' : World) (v : Val)
    (h : Eval body { w with scopes := [] :: s } = (.error (.ret v), { w' with scopes := [] :: s })) :
    Eval (Cpp.scope dtor body) { w with scopes := s } = (.error (.ret v), { w' with scopes := s }) := by
  unfold Cpp.scope
  simp only [eval_bind, eval_modify, eval_get]
  rw [eval_tryCatch]
  simp [h, eval_bind, eval_pure, eval_runCleanups_nil, eval_throw]

theorem run_ext_63 (ext : (String → List Val → M Val) → String → List Val → M Val)
    (s : String) (args : List Val) :
    Gen.run ext 63 (.ext s) args =
      ext (fun m a => Gen.run ext 62 (Fn.ofName m) a) s args := rfl

theorem eval_memcmp_ext (w : World) (a b : Val) :
    Eval (Gen.run Diff.ext 63 (.ext "memcmp") [a, b, .int 8]) w =
      (match Eval (Cpp.memcmp a b 8) w with
       | (.ok i, w') => (.ok (.int i), w')
       | (.error e, w') => (.error e, w')) := by
  rw [run_ext_63]
  simp [Diff.ext, Cpp.Val.toInt]
  cases h : Eval (Cpp.memcmp a b 8) w with
  | mk r w' =>
    cases r <;> simp

theorem run_isAlive_64 (ext : (String → List Val → M Val) → String → List Val → M Val)
    (args : List Val) :
    Gen.run ext 64 Fn.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()» args =
      Gen.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()» (Gen.run ext 63) 63 args := rfl

theorem run_getPayload2_63 (ext : (String → List Val → M Val) → String → List Val → M Val)
    (args : List Val) :
    Gen.run ext 63 Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2» args =
      Gen.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2» (Gen.run ext 62) 62 args := rfl

/-- The generated `ValueStorage::getPayload()` returns `this + 32` and leaves the world alone. -/
theorem eval_getPayload2_body (w : World) (call : Fn → List Val → M Val) (fuel : Nat)
    (b : Nat) (off : Int) :
    Eval (Gen.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2» call fuel
      [.ptr b off]) w = (.ok (.ptr b (off + 32)), w) := by
  simp only [Gen.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2», Cpp.arg, Cpp.ptrAdd]
  apply eval_body_ret_scope
  apply eval_scope_ret_scope (w := w) (s := w.scopes) (w' := w)
  rw [eval_bind]
  rw [eval_scope_ret_scope (w := { w with scopes := [] :: w.scopes }) (s := [] :: w.scopes)
    (w' := { w with scopes := [] :: w.scopes })]
  simp [eval_pure]

/-- The generated `ValueStorage::getPayload()` returns `this + 32` and leaves the world alone. -/
theorem eval_getPayload_body (w : World) (call : Fn → List Val → M Val) (fuel : Nat)
    (b : Nat) (off : Int) :
    Eval (Gen.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload()» call fuel
      [.ptr b off]) w = (.ok (.ptr b (off + 32)), w) := by
  simp only [Gen.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload()», Cpp.arg, Cpp.ptrAdd]
  apply eval_body_ret_scope
  apply eval_scope_ret_scope (w := w) (s := w.scopes) (w' := w)
  rw [eval_bind]
  rw [eval_scope_ret_scope (w := { w with scopes := [] :: w.scopes }) (s := [] :: w.scopes)
    (w' := { w with scopes := [] :: w.scopes })]
  simp

theorem eval_ext_dtor (w : World) (call : String → List Val → M Val)
    (s : String) (d : Nat) (args : List Val)
    (hidx : jitDtors.idxOf? s = some d) :
    Eval (Diff.ext call s args) w =
      (.ok .unit, { w with events := w.events.push { what := "dtor", args := Val.int (d : Int) :: args } }) := by
  obtain ⟨h, heq, -⟩ := List.idxOf?_eq_some_iff.mp hidx
  have hmem : s ∈ jitDtors := by simpa [heq] using List.getElem_mem h
  have h1 : s ≠ "memcpy" := by intro hs; rw [hs] at hmem; simp [jitDtors] at hmem
  have h2 : s ≠ "memcmp" := by intro hs; rw [hs] at hmem; simp [jitDtors] at hmem
  have h3 : s ≠ "__assert_fail" := by intro hs; rw [hs] at hmem; simp [jitDtors] at hmem
  simp [Diff.ext, hidx, h1, h2, Cpp.event, eval_modify]

theorem eval_callPtr_jitDtor (w : World) (s : String) (d : Nat) (args : List Val)
    (hof : Fn.ofName s = .ext s) (hidx : jitDtors.idxOf? s = some d) :
    Eval (Gen.callPtr (Gen.run Diff.ext 63) (.fn s) args) w =
      (.ok .unit, { w with events := w.events.push { what := "dtor", args := Val.int (d : Int) :: args } }) := by
  simp only [Gen.callPtr, hof, run_ext_63]
  exact eval_ext_dtor w (fun m a => Gen.run Diff.ext 62 (Fn.ofName m) a) s d args hidx

/-- A string literal already cached in the globals evaluates to its pointer. -/
theorem eval_strLit_cached (w : World) (s : String) (p : Val)
    (h : w.globals.lookup ("lit:" ++ s) = some p) :
    Eval (Cpp.strLit s) w = (.ok p, w) := by
  simp [Cpp.strLit, h]

/-- The canary global `gl_14`, when already cached, evaluates to the cached pointer without
allocating. -/
theorem eval_gl14_cached (call : Fn → List Val → M Val) (fuel : Nat) (w : World)
    (cb : Nat) (coff : Int)
    (h : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (Val.ptr cb coff)) :
    Eval (gl_14 call fuel) w = (.ok (Val.ptr cb coff), w) := by
  simp [gl_14, Cpp.global, h]

/-! ## What is checked here and what remains

Checked: the construct success/preservation of `SimCore`; the storage/liveness/refcount/destructor-
event fields of `SimFull`; the generated `Release` fault on a freed block, and its use from
`SimFull` (`simFull_release_fault_of_freed`); the scope-frame lemmas for the generated 4-byte
refcount store, the generated `free` of a non-null block start, and the `Cpp.body`/`Cpp.scope`
wrappers used by `Release`; the live `Release` with `RefCnt > 1`
(`eval_release_gt_one`, assuming the assert message literal is already cached); the full generated
`IsAlive`; the live `Release` with `RefCnt = 1` and no destructor
(`eval_release_one_no_dtor`), including the decrement, the null-destructor check, and `deleteBlock`;
and the same last release with a non-null destructor whose payload still equals the canary
(`eval_release_one_dead`), where the generated `IsAlive` skips the loop.

The destructor-loop layer is checked separately: the generated condition, body, increment, the
index block, and the traced `n`-iteration run (`eval_dtor_loop_trace`).

Not yet checked:
* `Release` with `RefCnt = 1`, a live payload, and a destructor: the `Elements` assert, the
  `Stride`/`Idx` locals, and the composition of the traced loop through the cleanup scopes;
* `clear` and `destroy`.  `clear` on the manual branch calls `getFromPayload(getPtr)`, hence
  `getPayloadOffset` (with the global `Dummy` initialization); the non-manual branch still needs
  the four generated stores and the slot/storage frame.
-/

/-- The canary global under a scope frame. -/
theorem eval_gl14_cached_scope (call : Fn → List Val → M Val) (fuel : Nat)
    (w : World) (s : List (List Cleanup)) (cb : Nat) (coff : Int)
    (h : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (Val.ptr cb coff)) :
    Eval (gl_14 call fuel) { w with scopes := s } =
      (.ok (Val.ptr cb coff), { w with scopes := s }) := by
  simpa using eval_gl14_cached call fuel { w with scopes := s } cb coff (by simpa using h)

/-- First-byte `memcmp` under a scope frame. -/
theorem eval_memcmp_first_diff_scope (w : World) (s : List (List Cleanup))
    (b1 b2 : Nat) (o1 o2 : Nat) (bl1 bl2 : Block) (x y : UInt8)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (h1 : w.mem[b1]? = some bl1) (h2 : w.mem[b2]? = some bl2)
    (hl1 : bl1.live = true) (hl2 : bl2.live = true)
    (hbd1 : o1 + 8 ≤ bl1.cells.size) (hbd2 : o2 + 8 ≤ bl2.cells.size)
    (hc1 : bl1.cells[o1]? = some (.byte x)) (hc2 : bl2.cells[o2]? = some (.byte y))
    (hne : x ≠ y) :
    Eval (Cpp.memcmp (.ptr b1 (o1 : Int)) (.ptr b2 (o2 : Int)) 8) { w with scopes := s } =
      (.ok ((x.toNat : Int) - (y.toNat : Int)), { w with scopes := s }) := by
  simpa using eval_memcmp_first_diff (w := { w with scopes := s }) b1 b2 o1 o2 bl1 bl2 x y
    hb1 hb2 (by simpa using h1) (by simpa using h2) hl1 hl2 hbd1 hbd2 hc1 hc2 hne

theorem world_scopes_self (w : World) :
    ({ w with scopes := w.scopes } : World) = w := rfl

theorem world_scopes (w : World) (s : List (List Cleanup)) :
    ({ mem := w.mem, scopes := s, temps := w.temps,
       globals := w.globals, events := w.events, extState := w.extState } : World) =
      { w with scopes := s } := rfl

/-- The explicit record literal used by the generated scope frames is the update form. -/
theorem world_scopes2 (w : World) :
    ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps,
       globals := w.globals, events := w.events, extState := w.extState } : World) =
      { w with scopes := [] :: [] :: w.scopes } := rfl

theorem eval_memcmp_ext_direct (w : World) (a b : Val) :
    Eval (Diff.ext (fun m a => Gen.run Diff.ext 62 (Fn.ofName m) a) "memcmp"
      [a, b, .int 8]) w =
      (match Eval (Cpp.memcmp a b 8) w with
       | (.ok i, w') => (.ok (.int i), w')
       | (.error e, w') => (.error e, w')) := by
  simp [Diff.ext, Cpp.Val.toInt]
  cases h : Eval (Cpp.memcmp a b 8) w with
  | mk r w' =>
    cases r <;> simp

theorem eval_memcmp_ext_scope (w : World) (s : List (List Cleanup)) (a b : Val) :
    Eval (Gen.run Diff.ext 63 (.ext "memcmp") [a, b, .int 8]) { w with scopes := s } =
      (match Eval (Cpp.memcmp a b 8) { w with scopes := s } with
       | (.ok i, w') => (.ok (.int i), w')
       | (.error e, w') => (.error e, w')) := by
  simpa using eval_memcmp_ext { w with scopes := s } a b

theorem eval_memcmp_first_diff_record (w : World) (s : List (List Cleanup))
    (b1 b2 : Nat) (o1 o2 : Nat) (bl1 bl2 : Block) (x y : UInt8)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (h1 : w.mem[b1]? = some bl1) (h2 : w.mem[b2]? = some bl2)
    (hl1 : bl1.live = true) (hl2 : bl2.live = true)
    (hbd1 : o1 + 8 ≤ bl1.cells.size) (hbd2 : o2 + 8 ≤ bl2.cells.size)
    (hc1 : bl1.cells[o1]? = some (.byte x)) (hc2 : bl2.cells[o2]? = some (.byte y))
    (hne : x ≠ y) :
    Eval (Cpp.memcmp (.ptr b1 (o1 : Int)) (.ptr b2 (o2 : Int)) 8)
      ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (.ok ((x.toNat : Int) - (y.toNat : Int)),
        ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World)) := by
  simpa using eval_memcmp_first_diff_scope w s b1 b2 o1 o2 bl1 bl2 x y
    hb1 hb2 h1 h2 hl1 hl2 hbd1 hbd2 hc1 hc2 hne

theorem getD_singleton_val (a : Val) : ([a][0]?).getD .undef = a := rfl

theorem list_getD_singleton (a : Val) : ([a].getD 0 .undef) = a := rfl

theorem eval_gl14_cached_record (call : Fn → List Val → M Val) (fuel : Nat)
    (w : World) (s : List (List Cleanup)) (cb : Nat) (coff : Int)
    (h : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (Val.ptr cb coff)) :
    Eval (gl_14 call fuel)
        ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World) =
      (.ok (Val.ptr cb coff),
        ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World)) := by
  simpa using eval_gl14_cached call fuel { w with scopes := s } cb coff (by simpa using h)

theorem eval_memcmp_ext_direct_record (w : World) (s : List (List Cleanup)) (a b : Val) :
    Eval (Diff.ext (fun m a => Gen.run Diff.ext 62 (Fn.ofName m) a) "memcmp"
      [a, b, .int 8])
      ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (match Eval (Cpp.memcmp a b 8)
        ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World) with
       | (.ok i, w') => (.ok (.int i), w')
       | (.error e, w') => (.error e, w')) := by
  simpa using eval_memcmp_ext_direct { w with scopes := s } a b

theorem eval_isAlive_inner
    (w : World) (sb : Nat) (off : Int) (cb : Nat) (coff : Int)
    (blw blc : Block) (x y : UInt8)
    (ho : 0 ≤ off) (hcoff0 : 0 ≤ coff)
    (hgl : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (.ptr cb coff))
    (hmem0 : w.mem[sb]? = some blw) (hcanary : w.mem[cb]? = some blc)
    (hsb : sb ≠ 0) (hcb : cb ≠ 0)
    (hlw : blw.live = true) (hlc : blc.live = true)
    (hbw : (off + 32).toNat + 8 ≤ blw.cells.size)
    (hbc : coff.toNat + 8 ≤ blc.cells.size)
    (hcw : blw.cells[(off + 32).toNat]? = some (.byte x))
    (hcc : blc.cells[coff.toNat]? = some (.byte y))
    (hne : x ≠ y) :
    Eval
      (do
        let __do_lift ←
          do
            let a ←
              do
                let __do_lift ←
                  do
                    let __do_lift ← pure (arg [Val.ptr sb off] 0)
                    run ext 63 Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2»
                      ([__do_lift] ++ [])
                let __do_lift_1 ← gl_14 (run ext 63) 63
                let __do_lift_2 ← pure (Val.int 8)
                run ext 63 (Fn.ext "memcmp") [__do_lift, __do_lift_1, __do_lift_2]
            let b ← pure (Val.int 0)
            let __do_lift ← valEq a b
            pure (ofBool !__do_lift)
        throw (Sig.ret __do_lift)
        pure ())
      { w with scopes := [] :: [] :: w.scopes } =
      (Except.error (Sig.ret (ofBool true)), { w with scopes := [] :: [] :: w.scopes }) := by
  simp only [list_getD_singleton, List.append_nil, eval_bind, eval_pure, run_getPayload2_63,
    eval_getPayload2_body, Cpp.arg]
  have hgl14 : Eval (gl_14 (Gen.run Diff.ext 63) 63)
      ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (.ok (.ptr cb coff),
        ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World)) :=
    eval_gl14_cached_record (Gen.run Diff.ext 63) 63 w ([] :: [] :: w.scopes) cb coff (by simpa using hgl)
  simp only [hgl14]
  have hoff : ((off + 32).toNat : Int) = off + 32 := Int.toNat_of_nonneg (by omega)
  have hcoff : (coff.toNat : Int) = coff := Int.toNat_of_nonneg hcoff0
  rw [← hoff, ← hcoff]
  rw [run_ext_63]
  rw [eval_memcmp_ext_direct_record]
  have hmem : Eval (Cpp.memcmp (Val.ptr sb ((off + 32).toNat : Int))
      (Val.ptr cb (coff.toNat : Int)) 8)
      ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (.ok ((x.toNat : Int) - (y.toNat : Int)),
        ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World)) :=
    eval_memcmp_first_diff_record w ([] :: [] :: w.scopes) sb cb (off + 32).toNat coff.toNat
      blw blc x y hsb hcb hmem0 hcanary hlw hlc hbw hbc hcw hcc hne
  rw [hmem]
  have hxy : x.toNat ≠ y.toNat := fun h => hne (UInt8.toNat.inj h)
  simp [Cpp.Val.toInt, Cpp.valEq, Cpp.ofBool, hxy]
  omega

theorem eval_isAlive
    (w : World) (sb : Nat) (off : Int) (cb : Nat) (coff : Int)
    (blw blc : Block) (x y : UInt8)
    (ho : 0 ≤ off) (hcoff0 : 0 ≤ coff)
    (hgl : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (.ptr cb coff))
    (hmem0 : w.mem[sb]? = some blw) (hcanary : w.mem[cb]? = some blc)
    (hsb : sb ≠ 0) (hcb : cb ≠ 0)
    (hlw : blw.live = true) (hlc : blc.live = true)
    (hbw : (off + 32).toNat + 8 ≤ blw.cells.size)
    (hbc : coff.toNat + 8 ≤ blc.cells.size)
    (hcw : blw.cells[(off + 32).toNat]? = some (.byte x))
    (hcc : blc.cells[coff.toNat]? = some (.byte y))
    (hne : x ≠ y) :
    Eval (Gen.run Diff.ext 64 Fn.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()»
      [.ptr sb off]) w = (.ok (Cpp.ofBool true), w) := by
  rw [run_isAlive_64]
  simp only [Gen.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()»]
  apply eval_body_ret_scope
  rw [← world_scopes_self w]
  apply eval_scope_ret_scope
  rw [eval_seq_pure]
  rw [← world_scopes_self w]
  apply eval_scope_ret_scope
  simpa using eval_isAlive_inner w sb off cb coff blw blc x y ho hcoff0
    hgl hmem0 hcanary hsb hcb hlw hlc hbw hbc hcw hcc hne


/-! ## The live `Release` with `RefCnt = 1` and no destructor -/

theorem eval_load_ptrCells (w : World) (sb : Nat) (o : Int) (blw : Block) (p : Val)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (ho : 0 ≤ o) (hb : o.toNat + 8 ≤ blw.cells.size)
    (hext : blw.cells.extract o.toNat (o.toNat + 8) = ptrCells p) :
    Eval (Cpp.load (.ptr sb o) .ptr) w = (.ok p, w) := by
  simp only [Cpp.load, Ty.size]
  rw [eval_bind]
  rw [eval_block_success w sb o blw 8 "load" hsb hbl hlive ho hb]
  dsimp only
  rw [hext]
  simp [ptrCells]

theorem eval_free_ptr_zero_live (w : World) (sb : Nat) (blw : Block)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true) :
    Eval (Cpp.free (.ptr sb 0)) w =
      (.ok (), { w with mem := w.mem.set! sb { blw with live := false } }) := by
  simp only [Cpp.free]
  rw [eval_bind, eval_get]
  simp [hbl, hlive, eval_set]

def releaseOneNoDtorWorld (w : World) (sb : Nat) (blw : Block) : World :=
  let nb : Block := { blw with cells := Cpp.setCellsGo blw.cells 0 (Cpp.bytesOf 4 0), live := false }
  { w with mem := w.mem.set! sb nb }

theorem eval_release_one_no_dtor (w : World) (sb : Nat) (blw : Block)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 32 ≤ blw.cells.size)
    (href : blw.cells.extract 0 4 = intCells 4 1)
    (hdto : blw.cells.extract 8 16 = dtorCells none)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧ w.globals.lookup "lit:Can't release if reference count is already zero" = some (Val.ptr b off)) :
    Eval (callN mRelease [.ptr sb 0]) w = (.ok .unit, releaseOneNoDtorWorld w sb blw) := by
  let W := releaseOneNoDtorWorld w sb blw
  simp only [callN, fuel, fn_ofName_release]
  rw [run_release_64]
  simp only [Gen.«Value.cpp:(anonymous namespace)::ValueStorage::Release()»]
  apply eval_body_ok (w := w) (w' := W)
  apply eval_scope_ok (w := w) (s := w.scopes) (w' := W)
  rw [eval_bind]
  rw [eval_scope_ok (w := { w with scopes := [] :: w.scopes }) (s := [] :: w.scopes)
    (w' := { W with scopes := [] :: w.scopes })]
  simp [eval_pure]
  -- refcount assert + decrement
  simp [eval_load_int4_scopes, eval_load_intCells4_zero, eval_store_int4_scopes,
    href, hbl, hlive, hsize, Cpp.arg, Cpp.ptrAdd, Cpp.truthy, Cpp.valEq, Cpp.ofBool,
    Cpp.Val.toInt, Cpp.wrap, wrap4_false_eq, wrap4_false_idem]
  rw [eval_load_intCells4_zero w sb blw 1 hsb hbl hlive (by omega) href]
  simp only [eval_pure, wrap4_false_eq 1 (by omega) (by omega)]
  obtain ⟨b, off, hb, hp⟩ := hglobals
  simp [Cpp.strLit]
  rw [hp]
  simp [Cpp.truthy, hb]
  -- now in the then branch of dec == 0
  apply eval_scope_ok (w := { w with scopes := [] :: [] :: w.scopes }) (s := [] :: [] :: w.scopes)
    (w' := { W with scopes := [] :: [] :: w.scopes })
  rw [eval_bind]
  rw [eval_load_int4_scopes w ([] :: [] :: [] :: w.scopes) (.ptr sb 0)]
  rw [eval_load_intCells4_zero w sb blw 1 hsb hbl hlive (by omega) href]
  simp only [eval_pure, wrap4_false_eq 1 (by omega) (by omega)]
  simp only [eval_bind, eval_pure]
  have hsub : (1 - 1 : Int) % 4294967296 = 0 := by decide +kernel
  rw [hsub]
  rw [eval_store_int4_scopes w ([] :: [] :: [] :: w.scopes) sb 0 0]
  rw [eval_store_int4_base w sb 0 0 blw hsb hbl hlive (by omega) (by omega)]
  simp only [eval_pure]
  simp only [Int.toNat_zero, Nat.zero_add]
  let blw0 : Block := { blw with cells := Cpp.setCellsGo blw.cells 0 (Cpp.bytesOf 4 0) }
  let w0 : World := { w with mem := w.mem.set! sb blw0, scopes := [] :: [] :: [] :: w.scopes }
  have hlt : sb < w.mem.size := (Array.getElem?_eq_some_iff.mp hbl).1
  have hbl0 : w0.mem[sb]? = some blw0 := by
    simp [w0, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hlt]
  have hlive0 : blw0.live = true := by simp [blw0, hlive]
  have hsize0 : 32 ≤ blw0.cells.size := by
    simp [blw0, setCellsGo_size]
    omega
  have href0 : blw0.cells.extract 0 4 = intCells 4 0 := by
    simp only [blw0, intCells]
    have h4 : 4 ≤ blw.cells.size := by omega
    have h := setCellsGo_extract (a := blw.cells) (off := 0) (cs := Cpp.bytesOf 4 0)
      (by simpa [Cpp.bytesOf] using h4)
    simpa [Cpp.bytesOf] using h
  -- next scope: load RefCnt (now 0) == 0, enter then branch
  rw [eval_load_int4_scopes w0 ([] :: [] :: [] :: w.scopes) (.ptr sb 0)]
  rw [eval_load_intCells4_zero w0 sb blw0 0 hsb hbl0 hlive0 (by omega) href0]
  simp only [eval_pure, wrap4_false_eq 0 (by omega) (by omega)]
  have hdtor0 : blw0.cells.extract 8 16 = dtorCells none := by
    simp only [blw0]
    rw [setCellsGo_extract_frame blw.cells 0 (Cpp.bytesOf 4 0) 8 8 (by right; simp [Cpp.bytesOf])]
    exact hdto
  rw [ite_true]
  apply eval_scope_ok (w := w0) (s := w0.scopes)
    (w' := { W with scopes := w0.scopes })
  -- scope4 body: scope5; deleteBlock; pure ()
  rw [eval_bind]
  have hbl5 : ({ w0 with scopes := [] :: w0.scopes } : World).mem[sb]? = some blw0 := by
    simp [hbl0]
  have hlive5 : blw0.live = true := hlive0
  have hsize5 : 32 ≤ blw0.cells.size := hsize0
  have hext5 : blw0.cells.extract 8 16 = ptrCells (.ptr 0 0) := by
    simpa [dtorCells, Val.null] using hdtor0
  -- scope5: the destructor check returns normally without touching memory
  rw [eval_scope_ok (w := { w0 with scopes := [] :: w0.scopes }) (s := [] :: w0.scopes)
    (w' := { w0 with scopes := [] :: w0.scopes })]
  · -- continuation: deleteBlock and pure
    dsimp only
    simp only [Gen.deleteBlock]
    rw [eval_free_ptr_zero_live { w0 with scopes := [] :: w0.scopes } sb blw0 hsb hbl5 hlive5]
    simp [W, releaseOneNoDtorWorld, w0, blw0]
  · -- the do block of the destructor check
    rw [eval_bind]
    rw [eval_load_ptrCells { w0 with scopes := [] :: [] :: w0.scopes } sb 8 blw0 (.ptr 0 0)
      hsb (by simp [hbl0]) hlive5 (by omega) (by omega) hext5]
    simp only [eval_bind]
    simp [Cpp.truthy, eval_pure]


/-! ## The canary equal: `IsAlive` is false -/

theorem memcmp_go_eq (w : World) (xs : List Cell)
    (h : ∀ c ∈ xs, ∃ x : UInt8, c = .byte x) :
    Eval (Cpp.memcmp.go xs xs) w = (.ok 0, w) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨x, rfl⟩ := h c (by simp)
    simp only [Cpp.memcmp.go]
    rw [if_pos (by simp)]
    exact ih (fun d hd => h d (by simp [hd]))

theorem eval_memcmp_eq (w : World) (b1 b2 : Nat) (o1 o2 : Nat) (bl1 bl2 : Block) (n : Nat)
    (xs : List Cell)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (h1 : w.mem[b1]? = some bl1) (h2 : w.mem[b2]? = some bl2)
    (hl1 : bl1.live = true) (hl2 : bl2.live = true)
    (hbd1 : o1 + n ≤ bl1.cells.size) (hbd2 : o2 + n ≤ bl2.cells.size)
    (hx1 : (bl1.cells.extract o1 (o1 + n)).toList = xs)
    (hx2 : (bl2.cells.extract o2 (o2 + n)).toList = xs)
    (hall : ∀ c ∈ xs, ∃ x : UInt8, c = .byte x)
    (hn : n ≠ 0) :
    Eval (Cpp.memcmp (.ptr b1 (o1 : Int)) (.ptr b2 (o2 : Int)) n) w = (.ok 0, w) := by
  unfold Cpp.memcmp
  have h8 : ((n == 0) = true) = False := by simp [hn]
  simp only [h8, ite_false]
  simp only [eval_bind]
  rw [eval_block_success w b1 (o1 : Int) bl1 n "memcmp" hb1 h1 hl1 (by omega) (by omega)]
  dsimp only
  rw [eval_block_success w b2 (o2 : Int) bl2 n "memcmp" hb2 h2 hl2 (by omega) (by omega)]
  dsimp only
  have ho1 : ((o1 : Int)).toNat = o1 := by omega
  have ho2 : ((o2 : Int)).toNat = o2 := by omega
  rw [ho1, ho2, hx1, hx2]
  exact memcmp_go_eq w xs hall

theorem eval_memcmp_eq_record (w : World) (s : List (List Cleanup))
    (b1 b2 : Nat) (o1 o2 : Nat) (bl1 bl2 : Block) (n : Nat)
    (xs : List Cell)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (h1 : w.mem[b1]? = some bl1) (h2 : w.mem[b2]? = some bl2)
    (hl1 : bl1.live = true) (hl2 : bl2.live = true)
    (hbd1 : o1 + n ≤ bl1.cells.size) (hbd2 : o2 + n ≤ bl2.cells.size)
    (hx1 : (bl1.cells.extract o1 (o1 + n)).toList = xs)
    (hx2 : (bl2.cells.extract o2 (o2 + n)).toList = xs)
    (hall : ∀ c ∈ xs, ∃ x : UInt8, c = .byte x)
    (hn : n ≠ 0) :
    Eval (Cpp.memcmp (.ptr b1 (o1 : Int)) (.ptr b2 (o2 : Int)) n)
      ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (.ok 0,
        ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World)) := by
  simpa using eval_memcmp_eq { w with scopes := s } b1 b2 o1 o2 bl1 bl2 n xs
    hb1 hb2 (by simpa using h1) (by simpa using h2) hl1 hl2 hbd1 hbd2 hx1 hx2 hall hn

theorem eval_isAlive_false_inner
    (w : World) (sb : Nat) (off : Int) (cb : Nat) (coff : Int)
    (blw blc : Block) (xs : List Cell)
    (ho : 0 ≤ off) (hcoff0 : 0 ≤ coff)
    (hgl : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (.ptr cb coff))
    (hmem0 : w.mem[sb]? = some blw) (hcanary : w.mem[cb]? = some blc)
    (hsb : sb ≠ 0) (hcb : cb ≠ 0)
    (hlw : blw.live = true) (hlc : blc.live = true)
    (hbw : (off + 32).toNat + 8 ≤ blw.cells.size)
    (hbc : coff.toNat + 8 ≤ blc.cells.size)
    (hx1 : (blw.cells.extract (off + 32).toNat ((off + 32).toNat + 8)).toList = xs)
    (hx2 : (blc.cells.extract coff.toNat (coff.toNat + 8)).toList = xs)
    (hall : ∀ c ∈ xs, ∃ x : UInt8, c = .byte x) :
    Eval
      (do
        let __do_lift ←
          do
            let a ←
              do
                let __do_lift ←
                  do
                    let __do_lift ← pure (arg [Val.ptr sb off] 0)
                    run ext 63 Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2»
                      ([__do_lift] ++ [])
                let __do_lift_1 ← gl_14 (run ext 63) 63
                let __do_lift_2 ← pure (Val.int 8)
                run ext 63 (Fn.ext "memcmp") [__do_lift, __do_lift_1, __do_lift_2]
            let b ← pure (Val.int 0)
            let __do_lift ← valEq a b
            pure (ofBool !__do_lift)
        throw (Sig.ret __do_lift)
        pure ())
      { w with scopes := [] :: [] :: w.scopes } =
      (Except.error (Sig.ret (ofBool false)), { w with scopes := [] :: [] :: w.scopes }) := by
  simp only [list_getD_singleton, List.append_nil, eval_bind, eval_pure, run_getPayload2_63,
    eval_getPayload2_body, Cpp.arg]
  have hgl14 : Eval (gl_14 (Gen.run Diff.ext 63) 63)
      ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (.ok (.ptr cb coff),
        ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World)) :=
    eval_gl14_cached_record (Gen.run Diff.ext 63) 63 w ([] :: [] :: w.scopes) cb coff (by simpa using hgl)
  simp only [hgl14]
  have hoff : ((off + 32).toNat : Int) = off + 32 := Int.toNat_of_nonneg (by omega)
  have hcoff : (coff.toNat : Int) = coff := Int.toNat_of_nonneg hcoff0
  rw [← hoff, ← hcoff]
  rw [run_ext_63]
  rw [eval_memcmp_ext_direct_record]
  have hmem : Eval (Cpp.memcmp (Val.ptr sb ((off + 32).toNat : Int))
      (Val.ptr cb (coff.toNat : Int)) 8)
      ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (.ok 0,
        ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World)) :=
    eval_memcmp_eq_record w ([] :: [] :: w.scopes) sb cb (off + 32).toNat coff.toNat
      blw blc 8 xs hsb hcb hmem0 hcanary hlw hlc hbw hbc hx1 hx2 hall (by omega)
  rw [hmem]
  simp [Cpp.Val.toInt, Cpp.valEq, Cpp.ofBool]

theorem eval_isAlive_false
    (w : World) (sb : Nat) (off : Int) (cb : Nat) (coff : Int)
    (blw blc : Block) (xs : List Cell)
    (ho : 0 ≤ off) (hcoff0 : 0 ≤ coff)
    (hgl : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (.ptr cb coff))
    (hmem0 : w.mem[sb]? = some blw) (hcanary : w.mem[cb]? = some blc)
    (hsb : sb ≠ 0) (hcb : cb ≠ 0)
    (hlw : blw.live = true) (hlc : blc.live = true)
    (hbw : (off + 32).toNat + 8 ≤ blw.cells.size)
    (hbc : coff.toNat + 8 ≤ blc.cells.size)
    (hx1 : (blw.cells.extract (off + 32).toNat ((off + 32).toNat + 8)).toList = xs)
    (hx2 : (blc.cells.extract coff.toNat (coff.toNat + 8)).toList = xs)
    (hall : ∀ c ∈ xs, ∃ x : UInt8, c = .byte x) :
    Eval (Gen.run Diff.ext 64 Fn.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()»
      [.ptr sb off]) w = (.ok (Cpp.ofBool false), w) := by
  rw [run_isAlive_64]
  simp only [Gen.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()»]
  apply eval_body_ret_scope
  rw [← world_scopes_self w]
  apply eval_scope_ret_scope
  rw [eval_seq_pure]
  rw [← world_scopes_self w]
  apply eval_scope_ret_scope
  simpa using eval_isAlive_false_inner w sb off cb coff blw blc xs ho hcoff0
    hgl hmem0 hcanary hsb hcb hlw hlc hbw hbc hx1 hx2 hall


/-! ## Fuel-generic `IsAlive` and shifts -/

theorem run_ext_succ (ext : (String → List Val → M Val) → String → List Val → M Val)
    (n : Nat) (s : String) (args : List Val) :
    Gen.run ext (n + 1) (.ext s) args =
      ext (fun m a => Gen.run ext n (Fn.ofName m) a) s args := rfl

theorem run_getPayload2_succ (ext : (String → List Val → M Val) → String → List Val → M Val)
    (n : Nat) (args : List Val) :
    Gen.run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2» args =
      Gen.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2» (Gen.run ext n) n args := rfl

theorem eval_memcmp_ext_gen (n : Nat) (w : World) (a b : Val) :
    Eval (Gen.run Diff.ext (n + 1) (.ext "memcmp") [a, b, .int 8]) w =
      (match Eval (Cpp.memcmp a b 8) w with
       | (.ok i, w') => (.ok (.int i), w')
       | (.error e, w') => (.error e, w')) := by
  rw [run_ext_succ]
  simp [Diff.ext, Cpp.Val.toInt]
  cases h : Eval (Cpp.memcmp a b 8) w with
  | mk r w' => cases r <;> simp

theorem eval_memcmp_ext_gen_scope (n : Nat) (w : World) (s : List (List Cleanup)) (a b : Val) :
    Eval (Gen.run Diff.ext (n + 1) (.ext "memcmp") [a, b, .int 8]) { w with scopes := s } =
      (match Eval (Cpp.memcmp a b 8) { w with scopes := s } with
       | (.ok i, w') => (.ok (.int i), w')
       | (.error e, w') => (.error e, w')) := by
  simpa using eval_memcmp_ext_gen n { w with scopes := s } a b

theorem eval_memcmp_ext_gen_record (n : Nat) (w : World) (s : List (List Cleanup)) (a b : Val) :
    Eval (Gen.run Diff.ext (n + 1) (.ext "memcmp") [a, b, .int 8])
      ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (match Eval (Cpp.memcmp a b 8)
        ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World) with
       | (.ok i, w') => (.ok (.int i), w')
       | (.error e, w') => (.error e, w')) := by
  simpa using eval_memcmp_ext_gen_scope n w s a b

theorem eval_isAlive_false_inner_gen
    (m : Nat) (w : World) (sb : Nat) (off : Int) (cb : Nat) (coff : Int)
    (blw blc : Block) (xs : List Cell)
    (ho : 0 ≤ off) (hcoff0 : 0 ≤ coff)
    (hgl : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (.ptr cb coff))
    (hmem0 : w.mem[sb]? = some blw) (hcanary : w.mem[cb]? = some blc)
    (hsb : sb ≠ 0) (hcb : cb ≠ 0)
    (hlw : blw.live = true) (hlc : blc.live = true)
    (hbw : (off + 32).toNat + 8 ≤ blw.cells.size)
    (hbc : coff.toNat + 8 ≤ blc.cells.size)
    (hx1 : (blw.cells.extract (off + 32).toNat ((off + 32).toNat + 8)).toList = xs)
    (hx2 : (blc.cells.extract coff.toNat (coff.toNat + 8)).toList = xs)
    (hall : ∀ c ∈ xs, ∃ x : UInt8, c = .byte x) :
    Eval
      (do
        let __do_lift ←
          do
            let a ←
              do
                let __do_lift ←
                  do
                    let __do_lift ← pure (arg [Val.ptr sb off] 0)
                    run ext (m + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2»
                      ([__do_lift] ++ [])
                let __do_lift_1 ← gl_14 (run ext (m + 1)) (m + 1)
                let __do_lift_2 ← pure (Val.int 8)
                run ext (m + 1) (Fn.ext "memcmp") [__do_lift, __do_lift_1, __do_lift_2]
            let b ← pure (Val.int 0)
            let __do_lift ← valEq a b
            pure (ofBool !__do_lift)
        throw (Sig.ret __do_lift)
        pure ())
      { w with scopes := [] :: [] :: w.scopes } =
      (Except.error (Sig.ret (ofBool false)), { w with scopes := [] :: [] :: w.scopes }) := by
  simp only [list_getD_singleton, List.append_nil, eval_bind, eval_pure, run_getPayload2_succ,
    eval_getPayload2_body, Cpp.arg]
  have hgl14 : Eval (gl_14 (Gen.run Diff.ext (m + 1)) (m + 1))
      ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (.ok (.ptr cb coff),
        ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World)) :=
    eval_gl14_cached_record (Gen.run Diff.ext (m + 1)) (m + 1) w ([] :: [] :: w.scopes) cb coff (by simpa using hgl)
  simp only [hgl14]
  have hoff : ((off + 32).toNat : Int) = off + 32 := Int.toNat_of_nonneg (by omega)
  have hcoff : (coff.toNat : Int) = coff := Int.toNat_of_nonneg hcoff0
  rw [← hoff, ← hcoff]
  rw [eval_memcmp_ext_gen_record m]
  have hmem : Eval (Cpp.memcmp (Val.ptr sb ((off + 32).toNat : Int))
      (Val.ptr cb (coff.toNat : Int)) 8)
      ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (.ok 0,
        ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World)) :=
    eval_memcmp_eq_record w ([] :: [] :: w.scopes) sb cb (off + 32).toNat coff.toNat
      blw blc 8 xs hsb hcb hmem0 hcanary hlw hlc hbw hbc hx1 hx2 hall (by omega)
  rw [hmem]
  simp [Cpp.Val.toInt, Cpp.valEq, Cpp.ofBool]

theorem run_isAlive_succ (ext : (String → List Val → M Val) → String → List Val → M Val)
    (fuel : Nat) (args : List Val) :
    Gen.run ext (fuel + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()» args =
      Gen.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()» (Gen.run ext fuel) fuel args := rfl

theorem eval_isAlive_false_gen
    (m : Nat) (w : World) (sb : Nat) (off : Int) (cb : Nat) (coff : Int)
    (blw blc : Block) (xs : List Cell)
    (ho : 0 ≤ off) (hcoff0 : 0 ≤ coff)
    (hgl : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (.ptr cb coff))
    (hmem0 : w.mem[sb]? = some blw) (hcanary : w.mem[cb]? = some blc)
    (hsb : sb ≠ 0) (hcb : cb ≠ 0)
    (hlw : blw.live = true) (hlc : blc.live = true)
    (hbw : (off + 32).toNat + 8 ≤ blw.cells.size)
    (hbc : coff.toNat + 8 ≤ blc.cells.size)
    (hx1 : (blw.cells.extract (off + 32).toNat ((off + 32).toNat + 8)).toList = xs)
    (hx2 : (blc.cells.extract coff.toNat (coff.toNat + 8)).toList = xs)
    (hall : ∀ c ∈ xs, ∃ x : UInt8, c = .byte x) :
    Eval (Gen.run Diff.ext (m + 2) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()»
      [.ptr sb off]) w = (.ok (Cpp.ofBool false), w) := by
  rw [run_isAlive_succ]
  simp only [Gen.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()»]
  apply eval_body_ret_scope
  rw [← world_scopes_self w]
  apply eval_scope_ret_scope
  rw [eval_seq_pure]
  rw [← world_scopes_self w]
  apply eval_scope_ret_scope
  simpa using eval_isAlive_false_inner_gen m w sb off cb coff blw blc xs ho hcoff0
    hgl hmem0 hcanary hsb hcb hlw hlc hbw hbc hx1 hx2 hall


/-! ## The last release with a destructor and an untouched payload -/

theorem eval_release_one_dead (w : World) (sb : Nat) (blw : Block)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 40 ≤ blw.cells.size)
    (href : blw.cells.extract 0 4 = intCells 4 1)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧ w.globals.lookup "lit:Can't release if reference count is already zero" = some (Val.ptr b off))
    (cb : Nat) (coff : Int) (blc : Block) (xs : List Cell)
    (hcb : cb ≠ 0) (hcbne : cb ≠ sb)
    (hcanary : w.mem[cb]? = some blc)
    (hgl : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (.ptr cb coff))
    (hlc : blc.live = true) (hcoff0 : 0 ≤ coff)
    (hbc : coff.toNat + 8 ≤ blc.cells.size)
    (hx1 : (blw.cells.extract 32 40).toList = xs)
    (hx2 : (blc.cells.extract coff.toNat (coff.toNat + 8)).toList = xs)
    (hall : ∀ c ∈ xs, ∃ x : UInt8, c = .byte x) :
    Eval (callN mRelease [.ptr sb 0]) w = (.ok .unit, releaseOneNoDtorWorld w sb blw) := by
  let W := releaseOneNoDtorWorld w sb blw
  simp only [callN, fuel, fn_ofName_release]
  rw [run_release_64]
  simp only [Gen.«Value.cpp:(anonymous namespace)::ValueStorage::Release()»]
  apply eval_body_ok (w := w) (w' := W)
  apply eval_scope_ok (w := w) (s := w.scopes) (w' := W)
  rw [eval_bind]
  rw [eval_scope_ok (w := { w with scopes := [] :: w.scopes }) (s := [] :: w.scopes)
    (w' := { W with scopes := [] :: w.scopes })]
  simp [eval_pure]
  simp [eval_load_int4_scopes, eval_load_intCells4_zero, eval_store_int4_scopes,
    href, hbl, hlive, (by omega : 32 ≤ blw.cells.size), Cpp.arg, Cpp.ptrAdd, Cpp.truthy, Cpp.valEq, Cpp.ofBool,
    Cpp.Val.toInt, Cpp.wrap, wrap4_false_eq, wrap4_false_idem]
  rw [eval_load_intCells4_zero w sb blw 1 hsb hbl hlive (by omega) href]
  simp only [eval_pure, wrap4_false_eq 1 (by omega) (by omega)]
  obtain ⟨b, off, hb, hp⟩ := hglobals
  simp [Cpp.strLit]
  rw [hp]
  simp [Cpp.truthy, hb]
  apply eval_scope_ok (w := { w with scopes := [] :: [] :: w.scopes }) (s := [] :: [] :: w.scopes)
    (w' := { W with scopes := [] :: [] :: w.scopes })
  rw [eval_bind]
  rw [eval_load_int4_scopes w ([] :: [] :: [] :: w.scopes) (.ptr sb 0)]
  rw [eval_load_intCells4_zero w sb blw 1 hsb hbl hlive (by omega) href]
  simp only [eval_pure, wrap4_false_eq 1 (by omega) (by omega)]
  simp only [eval_bind, eval_pure]
  have hsub : (1 - 1 : Int) % 4294967296 = 0 := by decide +kernel
  rw [hsub]
  rw [eval_store_int4_scopes w ([] :: [] :: [] :: w.scopes) sb 0 0]
  rw [eval_store_int4_base w sb 0 0 blw hsb hbl hlive (by omega) (by omega)]
  simp only [eval_pure]
  simp only [Int.toNat_zero, Nat.zero_add]
  let blw0 : Block := { blw with cells := Cpp.setCellsGo blw.cells 0 (Cpp.bytesOf 4 0) }
  let w0 : World := { w with mem := w.mem.set! sb blw0, scopes := [] :: [] :: [] :: w.scopes }
  have hlt : sb < w.mem.size := (Array.getElem?_eq_some_iff.mp hbl).1
  have hbl0 : w0.mem[sb]? = some blw0 := by
    simp [w0, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hlt]
  have hlive0 : blw0.live = true := by simp [blw0, hlive]
  have hsize0 : 32 ≤ blw0.cells.size := by
    simp [blw0, setCellsGo_size]
    omega
  have href0 : blw0.cells.extract 0 4 = intCells 4 0 := by
    simp only [blw0, intCells]
    have h4 : 4 ≤ blw.cells.size := by omega
    have h := setCellsGo_extract (a := blw.cells) (off := 0) (cs := Cpp.bytesOf 4 0)
      (by simpa [Cpp.bytesOf] using h4)
    simpa [Cpp.bytesOf] using h
  rw [eval_load_int4_scopes w0 ([] :: [] :: [] :: w.scopes) (.ptr sb 0)]
  rw [eval_load_intCells4_zero w0 sb blw0 0 hsb hbl0 hlive0 (by omega) href0]
  simp only [eval_pure, wrap4_false_eq 0 (by omega) (by omega)]
  have hdtor0 : blw0.cells.extract 8 16 = ptrCells (.fn name) := by
    simp only [blw0]
    rw [setCellsGo_extract_frame blw.cells 0 (Cpp.bytesOf 4 0) 8 8 (by right; simp [Cpp.bytesOf])]
    exact hdto
  rw [ite_true]
  apply eval_scope_ok (w := w0) (s := w0.scopes)
    (w' := { W with scopes := w0.scopes })
  rw [eval_bind]
  have hbl5 : ({ w0 with scopes := [] :: w0.scopes } : World).mem[sb]? = some blw0 := by
    simp [hbl0]
  have hlive5 : blw0.live = true := hlive0
  have h0 : ({ w0 with scopes := [] :: w0.scopes } : World).mem[cb]? = some blc := by
    simp only [w0, Array.set!_eq_setIfInBounds]
    rw [Array.getElem?_setIfInBounds]
    simp [show sb ≠ cb from fun h => hcbne h.symm, hcanary]
  have hx10 : (blw0.cells.extract 32 40).toList = xs := by
    simp only [blw0]
    rw [setCellsGo_extract_frame blw.cells 0 (Cpp.bytesOf 4 0) 32 8 (by right; simp [Cpp.bytesOf])]
    exact hx1
  have hbound0 : 32 + 8 ≤ blw0.cells.size := by
    simp [blw0, setCellsGo_size]
    omega
  rw [eval_scope_ok (w := { w0 with scopes := [] :: w0.scopes }) (s := [] :: w0.scopes)
    (w' := { w0 with scopes := [] :: w0.scopes })]
  · dsimp only
    simp only [Gen.deleteBlock]
    rw [eval_free_ptr_zero_live { w0 with scopes := [] :: w0.scopes } sb blw0 hsb hbl5 hlive5]
    simp [W, releaseOneNoDtorWorld, w0, blw0]
  · rw [eval_bind]
    rw [eval_load_ptrCells { w0 with scopes := [] :: [] :: w0.scopes } sb 8 blw0 (.fn name)
      hsb (by simp [hbl0]) hlive5 (by omega) (by omega) hdtor0]
    simp only [eval_bind]
    simp only [eval_bind, eval_pure]
    simp
    rw [eval_isAlive_false_gen 61 { w0 with scopes := [] :: [] :: w0.scopes } sb 0 cb coff blw0 blc xs
      (by omega) hcoff0 (by simpa using hgl) (by simpa using hbl0) (by simpa using h0)
      hsb hcb hlive5 hlc hbound0 hbc hx10 hx2 hall]
    simp [Cpp.truthy, Cpp.ofBool, eval_bind, eval_pure]


/-! ## The destructor loop: locals, traced iterations, cleanup -/

theorem eval_alloc (w : World) (n : Nat) (s : String) :
    Eval (Cpp.alloc n s) w =
      (.ok (.ptr w.mem.size 0),
        { w with mem := w.mem.push { cells := Array.replicate n .undef, live := true, what := s } }) := by
  unfold Cpp.alloc
  simp [eval_bind, eval_get, eval_set]

theorem eval_local (w : World) (n : Nat) (s : String) (f : List Cleanup) (fs : List (List Cleanup))
    (hs : w.scopes = f :: fs) :
    Eval (Cpp.«local» n s) w =
      (.ok (.ptr w.mem.size 0),
        { w with mem := w.mem.push { cells := Array.replicate n .undef, live := true, what := s },
                 scopes := (({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup) :: f) :: fs }) := by
  unfold Cpp.«local»
  simp only [eval_bind]
  rw [eval_alloc]
  simp only [eval_pure]
  unfold Cpp.pushCleanup
  simp [hs]

theorem eval_scope_ok_cleanups (dtor : String → Val → M Unit) (body : M Unit)
    (w : World) (s : List (List Cleanup)) (w' : World) (frame : List Cleanup) (w'' : World)
    (h : Eval body { w with scopes := [] :: s } = (.ok (), { w' with scopes := frame :: s }))
    (hc : Eval (Cpp.runCleanups dtor frame) { w' with scopes := s } = (.ok (), w'')) :
    Eval (Cpp.scope dtor body) { w with scopes := s } = (.ok (), w'') := by
  unfold Cpp.scope
  simp only [eval_bind, eval_modify, eval_get]
  rw [eval_tryCatch]
  simp only [h, eval_bind, eval_pure]
  simp only [List.headD_cons, List.tail_cons]
  rw [hc]

theorem eval_runCleanups_free (dtor : String → Val → M Unit) (w : World) (b : Nat) (bl : Block)
    (hsb : b ≠ 0) (hbl : w.mem[b]? = some bl) (hlive : bl.live = true) :
    Eval (Cpp.runCleanups dtor [({ obj := Val.ptr b 0, free := true } : Cleanup)]) w =
      (.ok (), { w with mem := w.mem.set! b { bl with live := false } }) := by
  unfold Cpp.runCleanups
  simp only [if_true, eval_bind, eval_pure]
  rw [eval_free_ptr_zero_live w b bl hsb hbl hlive]
  simp

def idxCells : Nat → Array Cell
  | 0 => Cpp.setCellsGo (Array.replicate 8 .undef) 0 (Cpp.bytesOf 8 0)
  | i + 1 => Cpp.setCellsGo (idxCells i) 0 (Cpp.bytesOf 8 ((i : Int) + 1))

def idxBlock (i : Nat) : Block :=
  { cells := idxCells i, live := true, what := "Idx_1" }

theorem idxCells_size (i : Nat) : (idxCells i).size = 8 := by
  induction i with
  | zero => simp [idxCells, setCellsGo_size]
  | succ i ih => simp [idxCells, setCellsGo_size, ih]

theorem idxCells_extract (i : Nat) : (idxCells i).extract 0 8 = intCells 8 (i : Int) := by
  induction i with
  | zero =>
    simp only [idxCells, intCells]
    have h := setCellsGo_extract (a := Array.replicate 8 Cell.undef) (off := 0)
      (cs := Cpp.bytesOf 8 0) (by simp [Cpp.bytesOf])
    simpa [Cpp.bytesOf] using h
  | succ i ih =>
    simp only [idxCells, intCells]
    have h8 : (idxCells i).size = 8 := idxCells_size i
    have h := setCellsGo_extract (a := idxCells i) (off := 0)
      (cs := Cpp.bytesOf 8 ((i : Int) + 1)) (by simpa [Cpp.bytesOf, h8])
    simpa [Cpp.bytesOf] using h

theorem idxCells_succ (i : Nat) :
    Cpp.setCellsGo (idxCells i) 0 (Cpp.bytesOf 8 ((i : Int) + 1)) = idxCells (i + 1) := rfl

def dtorEvent (d : Nat) (sb : Nat) (off : Nat) : Event :=
  { what := "dtor", args := [Val.int (d : Int), Val.ptr sb (off : Int)] }

theorem truthy_ofBool (w : World) (b : Bool) :
    Eval (Cpp.truthy (Cpp.ofBool b)) w = (.ok b, w) := by
  cases b <;> rfl

theorem run_getPayload_succ (ext : (String → List Val → M Val) → String → List Val → M Val)
    (n : Nat) (args : List Val) :
    Gen.run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload()» args =
      Gen.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload()» (Gen.run ext n) n args := rfl

theorem eval_dtor_loop_body (w : World) (sb ib ms : Nat) (blw iblk sblk : Block)
    (i n stride d : Nat) (name : String)
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (hib : ib ≠ 0) (hmem_ib : w.mem[ib]? = some iblk) (hlive_i : iblk.live = true)
    (hsize_i : 8 ≤ iblk.cells.size) (hidx : iblk.cells.extract 0 8 = intCells 8 (i : Int))
    (hms : ms ≠ 0) (hmem_ms : w.mem[ms]? = some sblk) (hlive_m : sblk.live = true)
    (hsize_m : 8 ≤ sblk.cells.size) (hstride : sblk.cells.extract 0 8 = intCells 8 (stride : Int))
    (hi0 : 0 ≤ (i : Int)) (hi63 : (i : Int) < 2^63)
    (hs0 : 0 ≤ (stride : Int)) (hs63 : (stride : Int) < 2^63)
    (his63 : (i * stride : Nat) < 2^63)
    (hof : Fn.ofName name = .ext name) (hid : jitDtors.idxOf? name = some d) :
    Eval
      (do
        let dtor ← Cpp.load (Val.ptr sb 8) .ptr
        let a ← Gen.run Diff.ext 63 Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload()»
          [Val.ptr sb 0]
        let b ←
          do
            let a ← Cpp.load (Val.ptr ib 0) (Ty.int 8 false)
            let b ← Cpp.load (Val.ptr ms 0) (Ty.int 8 false)
            pure (Val.int (Cpp.wrap 8 false ((← a.toInt) * (← b.toInt))))
        let _ ← Gen.callPtr (Gen.run Diff.ext 63) dtor [← Cpp.ptrAdd a ((← b.toInt) * 1)]
        pure ())
      w =
      (.ok (), { w with events := w.events.push (dtorEvent d sb (32 + i * stride)) }) := by
  simp only [eval_bind]
  rw [eval_load_ptrCells w sb 8 blw (.fn name) hsb hmem_sb hlive_s (by omega) (by omega) hdto]
  simp only [eval_pure]
  rw [run_getPayload_succ]
  rw [eval_getPayload_body]
  simp only [eval_bind, eval_pure]
  rw [eval_load_int8 w ib 0 iblk (i : Int) hib hmem_ib hlive_i (by omega) (by omega) (by simpa using hidx)]
  simp only [eval_bind, eval_pure, Cpp.Val.toInt, wrap8_false_eq (i : Int) hi0 hi63]
  rw [eval_load_int8 w ms 0 sblk (stride : Int) hms hmem_ms hlive_m (by omega) (by omega) (by simpa using hstride)]
  simp only [eval_pure, Cpp.Val.toInt, wrap8_false_eq (stride : Int) hs0 hs63]
  have hmul : Cpp.wrap 8 false ((i : Int) * (stride : Int)) = (i * stride : Nat) := by
    rw [wrap8_false_eq]
    · simp
    · omega
    · have h' : ((i * stride : Nat) : Int) < 2^63 := by exact_mod_cast his63
      simpa [Int.natCast_mul] using h'
  rw [hmul]
  simp only [eval_bind, eval_pure, Cpp.ptrAdd]
  rw [eval_callPtr_jitDtor w name d _ hof hid]
  simp only [dtorEvent, Int.natCast_add, Int.natCast_mul, Int.mul_one, Int.zero_add]
  rfl

theorem eval_dtor_loop_cond (w : World) (ib sb : Nat) (iblk blw : Block) (i n : Nat)
    (hib : ib ≠ 0) (hmem_ib : w.mem[ib]? = some iblk) (hlive_i : iblk.live = true)
    (hsize_i : 8 ≤ iblk.cells.size) (hidx : iblk.cells.extract 0 8 = intCells 8 (i : Int))
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 32 ≤ blw.cells.size) (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hi0 : 0 ≤ (i : Int)) (hi63 : (i : Int) < 2^63)
    (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63) :
    Eval
      (do
        let a ← Cpp.load (Val.ptr ib 0) (Ty.int 8 false)
        let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false)
        pure (Cpp.ofBool ((← a.toInt) < (← b.toInt))))
      w = (.ok (Cpp.ofBool (i < n)), w) := by
  simp only [eval_bind]
  rw [eval_load_int8 w ib 0 iblk (i : Int) hib hmem_ib hlive_i (by omega) (by omega)
    (by simpa using hidx)]
  simp only [eval_bind, eval_pure, wrap8_false_eq (i : Int) hi0 hi63]
  rw [eval_load_int8 w sb 24 blw (n : Int) hsb hmem_sb hlive_s (by omega) (by omega)
    (by simpa using helems)]
  simp only [eval_pure, wrap8_false_eq (n : Int) hn0 hn63]
  simp [Cpp.Val.toInt, Cpp.ofBool, Int.ofNat_lt]

theorem eval_dtor_loop_inc (w : World) (ib : Nat) (iblk : Block) (i : Nat)
    (hib : ib ≠ 0) (hmem : w.mem[ib]? = some iblk) (hlive : iblk.live = true)
    (hsize : 8 ≤ iblk.cells.size) (hidx : iblk.cells.extract 0 8 = intCells 8 (i : Int))
    (hi0 : 0 ≤ (i : Int)) (hi63 : (i : Int) < 2^63) (hi1 : (i : Int) + 1 < 2^63) :
    Eval
      (do
        let p2 ← pure (Val.ptr ib 0)
        Cpp.store p2 (Ty.int 8 false) (Val.int (Cpp.wrap 8 false ((← (← Cpp.load p2 (Ty.int 8 false)).toInt) + 1)))
        pure ())
      w =
      (.ok (), { w with mem := w.mem.set! ib (show Block from
        { iblk with cells := Cpp.setCellsGo iblk.cells 0 (Cpp.bytesOf 8 ((i : Int) + 1)) }) }) := by
  simp only [eval_bind, eval_pure]
  rw [eval_load_int8 w ib 0 iblk (i : Int) hib hmem hlive (by omega) (by omega) (by simpa using hidx)]
  simp only [Cpp.Val.toInt, wrap8_false_eq (i : Int) hi0 hi63]
  simp only [eval_pure]
  have hw : Cpp.wrap 8 false ((i : Int) + 1) = (i : Int) + 1 :=
    wrap8_false_eq ((i : Int) + 1) (by omega) hi1
  rw [hw]
  rw [eval_store_int8_base w ib 0 ((i : Int) + 1) iblk hib hmem hlive (by omega) (by omega)]
  simp



/-! ## The traced live destructor loop -/

theorem eval_dtor_loop_cond_truthy (w : World) (ib sb : Nat) (iblk blw : Block) (i n : Nat)
    (hib : ib ≠ 0) (hmem_ib : w.mem[ib]? = some iblk) (hlive_i : iblk.live = true)
    (hsize_i : 8 ≤ iblk.cells.size) (hidx : iblk.cells.extract 0 8 = intCells 8 (i : Int))
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 32 ≤ blw.cells.size) (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hi0 : 0 ≤ (i : Int)) (hi63 : (i : Int) < 2^63)
    (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63) :
    Eval
      (do
        Cpp.truthy (← (do
          let a ← Cpp.load (Val.ptr ib 0) (Ty.int 8 false)
          let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false)
          pure (Cpp.ofBool ((← a.toInt) < (← b.toInt))))))
      w = (.ok (decide (i < n)), w) := by
  rw [eval_bind]
  rw [eval_dtor_loop_cond w ib sb iblk blw i n hib hmem_ib hlive_i hsize_i hidx
    hsb hmem_sb hlive_s hsize_s helems hi0 hi63 hn0 hn63]
  exact truthy_ofBool w (decide (i < n))

theorem eval_dtor_loop_cond_true (w : World) (ib sb : Nat) (iblk blw : Block) (i n : Nat)
    (hib : ib ≠ 0) (hmem_ib : w.mem[ib]? = some iblk) (hlive_i : iblk.live = true)
    (hsize_i : 8 ≤ iblk.cells.size) (hidx : iblk.cells.extract 0 8 = intCells 8 (i : Int))
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 32 ≤ blw.cells.size) (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hi0 : 0 ≤ (i : Int)) (hi63 : (i : Int) < 2^63)
    (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63) (hi : i < n) :
    Eval
      (do
        Cpp.truthy (← (do
          let a ← Cpp.load (Val.ptr ib 0) (Ty.int 8 false)
          let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false)
          pure (Cpp.ofBool ((← a.toInt) < (← b.toInt))))))
      w = (.ok true, w) := by
  rw [eval_dtor_loop_cond_truthy w ib sb iblk blw i n hib hmem_ib hlive_i hsize_i hidx
    hsb hmem_sb hlive_s hsize_s helems hi0 hi63 hn0 hn63]
  simp [hi]

theorem eval_dtor_loop_cond_false (w : World) (ib sb : Nat) (iblk blw : Block) (i n : Nat)
    (hib : ib ≠ 0) (hmem_ib : w.mem[ib]? = some iblk) (hlive_i : iblk.live = true)
    (hsize_i : 8 ≤ iblk.cells.size) (hidx : iblk.cells.extract 0 8 = intCells 8 (i : Int))
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 32 ≤ blw.cells.size) (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hi0 : 0 ≤ (i : Int)) (hi63 : (i : Int) < 2^63)
    (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63) (hi : ¬ i < n) :
    Eval
      (do
        Cpp.truthy (← (do
          let a ← Cpp.load (Val.ptr ib 0) (Ty.int 8 false)
          let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false)
          pure (Cpp.ofBool ((← a.toInt) < (← b.toInt))))))
      w = (.ok false, w) := by
  rw [eval_dtor_loop_cond_truthy w ib sb iblk blw i n hib hmem_ib hlive_i hsize_i hidx
    hsb hmem_sb hlive_s hsize_s helems hi0 hi63 hn0 hn63]
  simp [hi]

def loopEvents (d sb stride : Nat) (i : Nat) : Array Event :=
  ((List.range i).map (fun j => dtorEvent d sb (32 + j * stride))).toArray

theorem loopEvents_succ (d sb stride i : Nat) :
    loopEvents d sb stride i ++ #[dtorEvent d sb (32 + i * stride)] = loopEvents d sb stride (i + 1) := by
  unfold loopEvents
  rw [List.range_succ]
  simp [List.map_append]

def loopWorld (base : World) (ib sb : Nat) (d stride : Nat) (i : Nat) : World :=
  { base with mem := base.mem.set! ib (idxBlock i), events := base.events ++ loopEvents d sb stride i }

theorem eval_dtor_loop_trace
    (base : World) (sb ib ms : Nat) (blw sblk : Block) (n stride d : Nat) (name : String)
    (hsb : sb ≠ 0) (hbase_sb : base.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hib : ib ≠ 0) (hibs : ib ≠ sb) (hibm : ib ≠ ms)
    (hms : ms ≠ 0) (hbase_ms : base.mem[ms]? = some sblk) (hlive_m : sblk.live = true)
    (hsize_m : 8 ≤ sblk.cells.size) (hstride : sblk.cells.extract 0 8 = intCells 8 (stride : Int))
    (hidx0 : base.mem[ib]? = some (idxBlock 0))
    (hn : n < 63) (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63)
    (hnstride : n * stride < 2^63)
    (hs0 : 0 ≤ (stride : Int)) (hs63 : (stride : Int) < 2^63)
    (hof : Fn.ofName name = .ext name) (hid : jitDtors.idxOf? name = some d) :
    Eval
      (Cpp.loop 63
        (do
          Cpp.truthy (← (do
            let a ← Cpp.load (Val.ptr ib 0) (Ty.int 8 false)
            let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false)
            pure (Cpp.ofBool ((← a.toInt) < (← b.toInt))))))
        (do
          let dtor ← Cpp.load (Val.ptr sb 8) .ptr
          let a ← Gen.run Diff.ext 63 Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload()»
            [Val.ptr sb 0]
          let b ←
            do
              let a ← Cpp.load (Val.ptr ib 0) (Ty.int 8 false)
              let b ← Cpp.load (Val.ptr ms 0) (Ty.int 8 false)
              pure (Val.int (Cpp.wrap 8 false ((← a.toInt) * (← b.toInt))))
          let _ ← Gen.callPtr (Gen.run Diff.ext 63) dtor [← Cpp.ptrAdd a ((← b.toInt) * 1)]
          pure ())
        (do
          let p2 ← pure (Val.ptr ib 0)
          Cpp.store p2 (Ty.int 8 false) (Val.int (Cpp.wrap 8 false ((← (← Cpp.load p2 (Ty.int 8 false)).toInt) + 1)))
          pure ()))
      (loopWorld base ib sb d stride 0) =
      (.ok (), loopWorld base ib sb d stride n) := by
  have hiblt : ib < base.mem.size := (Array.getElem?_eq_some_iff.mp hidx0).1
  apply eval_loop_trace_fuel (n := n) (w := fun i => loopWorld base ib sb d stride i)
    (u := fun i => { loopWorld base ib sb d stride i with
      events := (loopWorld base ib sb d stride i).events ++ #[dtorEvent d sb (32 + i * stride)] })
  · omega
  · intro i hi
    exact eval_dtor_loop_cond_true (loopWorld base ib sb d stride i) ib sb (idxBlock i) blw i n
      hib (by simp [loopWorld, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hibs, hbase_sb, hiblt])
      (by rfl : (idxBlock i).live = true) (by simp [idxBlock, idxCells_size]) (by simp [idxBlock, idxCells_extract])
      hsb (by simp [loopWorld, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hibs, hbase_sb, hiblt])
      hlive_s (by omega : 32 ≤ blw.cells.size)
      (by simp [loopWorld, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hibs, hbase_sb, helems, hiblt])
      (by omega) (by omega) hn0 hn63 hi
  · intro i hi
    apply eval_dtor_loop_body (w := loopWorld base ib sb d stride i)
      (sb := sb) (ib := ib) (ms := ms) (blw := blw) (iblk := idxBlock i) (sblk := sblk)
      (i := i) (n := n) (stride := stride) (d := d) (name := name)
    · exact hsb
    · simp [loopWorld, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hibs, hbase_sb]
    · exact hlive_s
    · exact hsize_s
    · exact hdto
    · exact hib
    · simp [loopWorld, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hbase_sb, hiblt]
    · exact (by rfl : (idxBlock i).live = true)
    · simp [idxBlock, idxCells_size]
    · simp [idxBlock, idxCells_extract]
    · exact hms
    · simp [loopWorld, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hibm, hbase_ms]
    · exact hlive_m
    · exact hsize_m
    · exact hstride
    · omega
    · omega
    · exact hs0
    · exact hs63
    · have : i * stride < 2^63 := by
        have : i * stride ≤ n * stride := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
        omega
      omega
    · exact hof
    · exact hid
  · intro i hi
    have h1 : (i : Int) + 1 < 2^63 := by omega
    rw [eval_dtor_loop_inc (w := { loopWorld base ib sb d stride i with
        events := (loopWorld base ib sb d stride i).events ++ #[dtorEvent d sb (32 + i * stride)] })
      (ib := ib) (iblk := idxBlock i) (i := i) hib _ (by rfl : (idxBlock i).live = true)
      (by simp [idxBlock, idxCells_size]) (by simp [idxBlock, idxCells_extract]) (by omega) (by omega) h1]
    · simp only [loopWorld]
      simp only [Except.ok.injEq, Prod.mk.injEq, and_true, true_and]
      rw [World.mk.injEq]
      refine ⟨?_, rfl, rfl, rfl, ?_, rfl⟩
      · simp only [Array.set!_eq_setIfInBounds]
        rw [Array.setIfInBounds_setIfInBounds]
        congr 1
      · rw [Array.append_assoc, loopEvents_succ]
    · simp [loopWorld, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hbase_sb, hiblt]
  · exact eval_dtor_loop_cond_false (loopWorld base ib sb d stride n) ib sb (idxBlock n) blw n n
      hib (by simp [loopWorld, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hibs, hbase_sb, hiblt])
      (by rfl : (idxBlock n).live = true) (by simp [idxBlock, idxCells_size])
      (by simp [idxBlock, idxCells_extract])
      hsb (by simp [loopWorld, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hibs, hbase_sb, hiblt])
      hlive_s (by omega : 32 ≤ blw.cells.size)
      (by simp [loopWorld, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hibs, hbase_sb, helems, hiblt])
      (by omega) (by omega) hn0 hn63 (by omega)


/-! ## Index-local allocation/store and the loop-body composition -/

def localRaw (what : String) : Block := { cells := Array.replicate 8 .undef, what := what }

theorem array_set!_eq_self {α : Type} (a : Array α) (i : Nat) (v : α)
    (h : a[i]? = some v) : a.set! i v = a := by
  apply Array.ext
  · simp [Array.size_set!]
  · intro j hj1 hj2
    have hget : a[j]? = (a.set! i v)[j]? := by
      rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases hji : i = j
      · subst j
        rw [h]
        simp [hj2]
      · simp [hji]
    rw [Array.getElem?_eq_getElem hj2, Array.getElem?_eq_getElem hj1] at hget
    exact Option.some.inj hget.symm

theorem loopWorld_zero (base : World) (ib sb d stride : Nat)
    (h : base.mem[ib]? = some (idxBlock 0)) :
    loopWorld base ib sb d stride 0 = base := by
  unfold loopWorld loopEvents
  rw [array_set!_eq_self base.mem ib (idxBlock 0) h]
  simp [Array.append_empty]

theorem eval_local_store_int8 (w : World) (s : List (List Cleanup)) (what : String) (v : Int)
    (hne : w.mem.size ≠ 0) :
    Eval
      (do
        let l ← Cpp.«local» 8 what
        Cpp.store l (Ty.int 8 false) (Val.int v)
        pure ())
      { w with scopes := [] :: s } =
      (.ok (), { w with
        mem := (w.mem.push (localRaw what)).set! w.mem.size
          ({ localRaw what with cells := Cpp.setCellsGo (localRaw what).cells 0 (Cpp.bytesOf 8 v) } : Block),
        scopes := [({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s }) := by
  simp only [eval_bind, eval_pure]
  rw [eval_local { w with scopes := [] :: s } 8 what [] s rfl]
  simp only [eval_pure]
  let raw : Block := { cells := Array.replicate 8 Cell.undef, what := what }
  let c : Cleanup := { obj := Val.ptr w.mem.size 0, free := true }
  have hstore : Eval (Cpp.store (.ptr w.mem.size 0) (Ty.int 8 false) (Val.int v))
      ({ w with mem := w.mem.push raw, scopes := [c] :: s } : World) =
      (.ok (), { w with
        mem := (w.mem.push raw).set! w.mem.size ({ raw with cells := Cpp.setCellsGo raw.cells 0 (Cpp.bytesOf 8 v) } : Block),
        scopes := [c] :: s }) :=
    eval_store_int8_base (w := ({ w with mem := w.mem.push raw, scopes := [c] :: s } : World))
      (sb := w.mem.size) (off := 0) (n := v) (blw := raw) hne (by simp) rfl (by omega) (by simp [raw])
  rw [hstore]
  simp [raw, c, localRaw]

theorem eval_local_store_int8_bind (w : World) (s : List (List Cleanup)) (what : String) (v : Int)
    (hne : w.mem.size ≠ 0) (k : M Unit) :
    Eval
      (do
        let l ← Cpp.«local» 8 what
        Cpp.store l (Ty.int 8 false) (Val.int v)
        k)
      { w with scopes := [] :: s } =
      Eval k { w with
        mem := (w.mem.push (localRaw what)).set! w.mem.size
          ({ localRaw what with cells := Cpp.setCellsGo (localRaw what).cells 0 (Cpp.bytesOf 8 v) } : Block),
        scopes := [({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s } := by
  simp only [eval_bind]
  rw [eval_local { w with scopes := [] :: s } 8 what [] s rfl]
  simp only [eval_pure]
  let raw : Block := { cells := Array.replicate 8 Cell.undef, what := what }
  let c : Cleanup := { obj := Val.ptr w.mem.size 0, free := true }
  have hstore : Eval (Cpp.store (.ptr w.mem.size 0) (Ty.int 8 false) (Val.int v))
      ({ w with mem := w.mem.push raw, scopes := [c] :: s } : World) =
      (.ok (), { w with
        mem := (w.mem.push raw).set! w.mem.size ({ raw with cells := Cpp.setCellsGo raw.cells 0 (Cpp.bytesOf 8 v) } : Block),
        scopes := [c] :: s }) :=
    eval_store_int8_base (w := ({ w with mem := w.mem.push raw, scopes := [c] :: s } : World))
      (sb := w.mem.size) (off := 0) (n := v) (blw := raw) hne (by simp) rfl (by omega) (by simp [raw])
  rw [hstore]
  simp [raw, c, localRaw]

theorem eval_idx_body
    (w : World) (s : List (List Cleanup)) (sb ms : Nat) (blw sblk : Block)
    (n stride d : Nat) (name : String)
    (hne : w.mem.size ≠ 0) (hibs : w.mem.size ≠ sb) (hibm : w.mem.size ≠ ms)
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (hms : ms ≠ 0) (hmem_ms : w.mem[ms]? = some sblk) (hlive_m : sblk.live = true)
    (hsize_m : 8 ≤ sblk.cells.size) (hstride : sblk.cells.extract 0 8 = intCells 8 (stride : Int))
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hn : n < 63) (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63)
    (hnstride : n * stride < 2^63)
    (hs0 : 0 ≤ (stride : Int)) (hs63 : (stride : Int) < 2^63)
    (hof : Fn.ofName name = .ext name) (hid : jitDtors.idxOf? name = some d) :
    Eval
      (do
        let l ← Cpp.«local» 8 "Idx_1"
        Cpp.store l (Ty.int 8 false) (Val.int 0)
        Cpp.loop 63
          (do
            Cpp.truthy (← (do
              let a ← Cpp.load (Val.ptr w.mem.size 0) (Ty.int 8 false)
              let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false)
              pure (Cpp.ofBool ((← a.toInt) < (← b.toInt))))))
          (do
            let dtor ← Cpp.load (Val.ptr sb 8) .ptr
            let a ← Gen.run Diff.ext 63 Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload()»
              [Val.ptr sb 0]
            let b ←
              do
                let a ← Cpp.load (Val.ptr w.mem.size 0) (Ty.int 8 false)
                let b ← Cpp.load (Val.ptr ms 0) (Ty.int 8 false)
                pure (Val.int (Cpp.wrap 8 false ((← a.toInt) * (← b.toInt))))
            let _ ← Gen.callPtr (Gen.run Diff.ext 63) dtor [← Cpp.ptrAdd a ((← b.toInt) * 1)]
            pure ())
          (do
            let p2 ← pure (Val.ptr w.mem.size 0)
            Cpp.store p2 (Ty.int 8 false) (Val.int (Cpp.wrap 8 false ((← (← Cpp.load p2 (Ty.int 8 false)).toInt) + 1)))
            pure ())
        pure ())
      { w with scopes := [] :: s } =
      (.ok (), loopWorld
        { w with
          mem := (w.mem.push (localRaw "Idx_1")).set! w.mem.size (idxBlock 0),
          scopes := [({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s }
        w.mem.size sb d stride n) := by
  rw [eval_local_store_int8_bind (w := w) (s := s) (what := "Idx_1") (v := 0) hne]
  · rw [eval_seq_pure]
    let base : World := { w with
      mem := (w.mem.push (localRaw "Idx_1")).set! w.mem.size (idxBlock 0),
      scopes := [({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s }
    have hbase_sb : base.mem[sb]? = some blw := by
      simp only [base, Array.set!_eq_setIfInBounds]
      rw [Array.getElem?_setIfInBounds]
      rw [Array.getElem?_push]
      simp [hibs, show sb ≠ w.mem.size from fun h => hibs h.symm, hmem_sb]
    have hbase_ms : base.mem[ms]? = some sblk := by
      simp only [base, Array.set!_eq_setIfInBounds]
      rw [Array.getElem?_setIfInBounds]
      rw [Array.getElem?_push]
      simp [hibm, show ms ≠ w.mem.size from fun h => hibm h.symm, hmem_ms]
    have hidx0 : base.mem[w.mem.size]? = some (idxBlock 0) := by
      simp only [base, Array.set!_eq_setIfInBounds]
      rw [Array.getElem?_setIfInBounds]
      simp [Array.size_push, Array.getElem?_push_eq]
    have htrace := eval_dtor_loop_trace base sb w.mem.size ms blw sblk n stride d name
      hsb hbase_sb hlive_s hsize_s hdto helems
      hne hibs hibm hms hbase_ms hlive_m hsize_m hstride hidx0
      hn hn0 hn63 hnstride hs0 hs63 hof hid
    rw [loopWorld_zero base w.mem.size sb d stride hidx0] at htrace
    exact htrace


/-! ## The Elements assert and the abstract index body -/

theorem eval_assert_elements (w : World) (call : Fn → List Val → M Val) (sb : Nat) (blw : Block) (n : Nat)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 32 ≤ blw.cells.size)
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hn : 0 < n) (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧
      w.globals.lookup "lit:We at least should have 1 element in Value" = some (Val.ptr b off)) :
    Eval
      (do
        if (← truthy (← ((do
          if (← truthy (← ((do
            pure (ofBool (← truthy (← ((do
              load (← ((do ptrAdd (← (pure (Val.ptr sb 0))) (24 : Int))))
                (.int 8 false)))))))))) then
            (do pure (ofBool (← truthy (← ((do
              pure (ofBool (← truthy (← (strLit "We at least should have 1 element in Value"))))))))))
          else pure (Val.int 0))))) then
          (do let _ ← (pure (Val.int (0 : Int))); pure Val.unit)
        else
          (do call (Fn.ext "__assert_fail") [(← (strLit "Elements && \"We at least should have 1 element in Value\"")), (← (strLit "/Users/pfeodrippe/dev/llvm-project-23.1.0/clang/lib/Interpreter/Value.cpp")), (← ((do pure (Val.int (wrap 4 false (← (← (pure (Val.int (64 : Int)))).toInt)))))), (← (strLit "void (anonymous namespace)::ValueStorage::Release()"))]))
      w = (.ok .unit, w) := by
  simp only [eval_bind, eval_pure, Cpp.ptrAdd, Int.zero_add]
  rw [eval_load_int8 w sb 24 blw (n : Int) hsb hbl hlive (by omega) (by omega) (by simpa using helems)]
  simp only [Cpp.Val.toInt, wrap8_false_eq (n : Int) hn0 hn63]
  obtain ⟨b, off, hb, hp⟩ := hglobals
  simp [Cpp.strLit, hp, Cpp.truthy, Cpp.ofBool, hb, show n ≠ 0 from Nat.ne_of_gt hn]

def idxBody (w : World) (sb ms : Nat) : M Unit := do
  let l ← Cpp.«local» 8 "Idx_1"
  Cpp.store l (Ty.int 8 false) (Val.int 0)
  Cpp.loop 63
    (do
      Cpp.truthy (← (do
        let a ← Cpp.load (Val.ptr w.mem.size 0) (Ty.int 8 false)
        let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false)
        pure (Cpp.ofBool ((← a.toInt) < (← b.toInt))))))
    (do
      let dtor ← Cpp.load (Val.ptr sb 8) .ptr
      let a ← Gen.run Diff.ext 63 Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload()»
        [Val.ptr sb 0]
      let b ←
        do
          let a ← Cpp.load (Val.ptr w.mem.size 0) (Ty.int 8 false)
          let b ← Cpp.load (Val.ptr ms 0) (Ty.int 8 false)
          pure (Val.int (Cpp.wrap 8 false ((← a.toInt) * (← b.toInt))))
      let _ ← Gen.callPtr (Gen.run Diff.ext 63) dtor [← Cpp.ptrAdd a ((← b.toInt) * 1)]
      pure ())
    (do
      let p2 ← pure (Val.ptr w.mem.size 0)
      Cpp.store p2 (Ty.int 8 false) (Val.int (Cpp.wrap 8 false ((← (← Cpp.load p2 (Ty.int 8 false)).toInt) + 1)))
      pure ())
  pure ()

theorem eval_idx_body' (w : World) (s : List (List Cleanup)) (sb ms : Nat) (blw sblk : Block)
    (n stride d : Nat) (name : String)
    (hne : w.mem.size ≠ 0) (hibs : w.mem.size ≠ sb) (hibm : w.mem.size ≠ ms)
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (hms : ms ≠ 0) (hmem_ms : w.mem[ms]? = some sblk) (hlive_m : sblk.live = true)
    (hsize_m : 8 ≤ sblk.cells.size) (hstride : sblk.cells.extract 0 8 = intCells 8 (stride : Int))
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hn : n < 63) (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63)
    (hnstride : n * stride < 2^63)
    (hs0 : 0 ≤ (stride : Int)) (hs63 : (stride : Int) < 2^63)
    (hof : Fn.ofName name = .ext name) (hid : jitDtors.idxOf? name = some d) :
    Eval (idxBody w sb ms) { w with scopes := [] :: s } =
      (.ok (), loopWorld
        { w with
          mem := (w.mem.push (localRaw "Idx_1")).set! w.mem.size (idxBlock 0),
          scopes := [({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s }
        w.mem.size sb d stride n) := by
  simpa [idxBody] using eval_idx_body w s sb ms blw sblk n stride d name
    hne hibs hibm hsb hmem_sb hlive_s hsize_s hdto hms hmem_ms hlive_m hsize_m hstride
    helems hn hn0 hn63 hnstride hs0 hs63 hof hid


/-! ## The index scope closes: free the index block and restore the frame -/

def idxScopeWorld (w : World) (s : List (List Cleanup)) (sb d stride n : Nat) : World :=
  let base : World := { w with
    mem := (w.mem.push (localRaw "Idx_1")).set! w.mem.size (idxBlock 0),
    scopes := [({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s }
  { mem := (loopWorld base w.mem.size sb d stride n).mem.set! w.mem.size
      ({ idxBlock n with live := false } : Block),
    scopes := s,
    temps := (loopWorld base w.mem.size sb d stride n).temps,
    globals := (loopWorld base w.mem.size sb d stride n).globals,
    events := (loopWorld base w.mem.size sb d stride n).events,
    extState := (loopWorld base w.mem.size sb d stride n).extState }

theorem eval_idx_scope
    (w : World) (s : List (List Cleanup)) (sb ms : Nat) (blw sblk : Block)
    (n stride d : Nat) (name : String)
    (hne : w.mem.size ≠ 0) (hibs : w.mem.size ≠ sb) (hibm : w.mem.size ≠ ms)
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (hms : ms ≠ 0) (hmem_ms : w.mem[ms]? = some sblk) (hlive_m : sblk.live = true)
    (hsize_m : 8 ≤ sblk.cells.size) (hstride : sblk.cells.extract 0 8 = intCells 8 (stride : Int))
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hn : n < 63) (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63)
    (hnstride : n * stride < 2^63)
    (hs0 : 0 ≤ (stride : Int)) (hs63 : (stride : Int) < 2^63)
    (hof : Fn.ofName name = .ext name) (hid : jitDtors.idxOf? name = some d)
    (dtor : String → Val → M Unit) :
    Eval (Cpp.scope dtor (idxBody w sb ms)) { w with scopes := s } = (.ok (), idxScopeWorld w s sb d stride n) := by
  let base : World := { w with
    mem := (w.mem.push (localRaw "Idx_1")).set! w.mem.size (idxBlock 0),
    scopes := [({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s }
  let c : Cleanup := { obj := Val.ptr w.mem.size 0, free := true }
  have hbody : Eval (idxBody w sb ms) { w with scopes := [] :: s } =
      (.ok (), loopWorld base w.mem.size sb d stride n) := by
    simpa [base, c] using eval_idx_body' w s sb ms blw sblk n stride d name
      hne hibs hibm hsb hmem_sb hlive_s hsize_s hdto hms hmem_ms hlive_m hsize_m hstride
      helems hn hn0 hn63 hnstride hs0 hs63 hof hid
  have hidx : (loopWorld base w.mem.size sb d stride n).mem[w.mem.size]? = some (idxBlock n) := by
    simp [loopWorld, base, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_push]
  have hclean : Eval (Cpp.runCleanups dtor [c])
      { (loopWorld base w.mem.size sb d stride n) with scopes := s } =
      (.ok (), { (loopWorld base w.mem.size sb d stride n) with
        mem := (loopWorld base w.mem.size sb d stride n).mem.set! w.mem.size
          ({ idxBlock n with live := false } : Block),
        scopes := s }) := by
    simpa [c, world_scopes] using eval_runCleanups_free dtor
      ({ (loopWorld base w.mem.size sb d stride n) with scopes := s }) w.mem.size (idxBlock n)
      hne (by simpa using hidx) rfl
  have hscope := eval_scope_ok_cleanups dtor (idxBody w sb ms) w s
    { (loopWorld base w.mem.size sb d stride n) with scopes := s } [c]
    { (loopWorld base w.mem.size sb d stride n) with
      mem := (loopWorld base w.mem.size sb d stride n).mem.set! w.mem.size
        ({ idxBlock n with live := false } : Block),
      scopes := s }
    hbody hclean
  simpa [idxScopeWorld, base, c, world_scopes, Array.set!_eq_setIfInBounds] using hscope


/-! ## The Stride local and its scope body -/

def assertElements (sb : Nat) (call : Fn → List Val → M Val) : M Val :=
  (do
        if (← truthy (← ((do
          if (← truthy (← ((do
            pure (ofBool (← truthy (← ((do
              load (← ((do ptrAdd (← (pure (Val.ptr sb 0))) (24 : Int))))
                (.int 8 false)))))))))) then
            (do pure (ofBool (← truthy (← ((do
              pure (ofBool (← truthy (← (strLit "We at least should have 1 element in Value"))))))))))
          else pure (Val.int 0))))) then
          (do let _ ← (pure (Val.int (0 : Int))); pure Val.unit)
        else
          (do call (Fn.ext "__assert_fail") [(← (strLit "Elements && \"We at least should have 1 element in Value\"")), (← (strLit "/Users/pfeodrippe/dev/llvm-project-23.1.0/clang/lib/Interpreter/Value.cpp")), (← ((do pure (Val.int (wrap 4 false (← (← (pure (Val.int (64 : Int)))).toInt)))))), (← (strLit "void (anonymous namespace)::ValueStorage::Release()"))]))

theorem eval_assert_elements' (w : World) (call : Fn → List Val → M Val) (sb : Nat) (blw : Block) (n : Nat)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 32 ≤ blw.cells.size)
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hn : 0 < n) (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧
      w.globals.lookup "lit:We at least should have 1 element in Value" = some (Val.ptr b off)) :
    Eval (assertElements sb call) w = (.ok .unit, w) := by
  simpa [assertElements] using eval_assert_elements w call sb blw n hsb hbl hlive hsize helems hn hn0 hn63 hglobals

def strideBlock (stride : Nat) : Block :=
  { cells := Cpp.setCellsGo (Array.replicate 8 .undef) 0 (Cpp.bytesOf 8 (stride : Int)),
    live := true, what := "Stride_0" }

def strideWorld (w : World) (s : List (List Cleanup)) (stride : Nat) : World :=
  let raw : Block := localRaw "Stride_0"
  { w with
    mem := (w.mem.push raw).set! w.mem.size (strideBlock stride),
    scopes := [({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s }

theorem strideBlock_extract (stride : Nat) :
    (strideBlock stride).cells.extract 0 8 = intCells 8 (stride : Int) := by
  simp only [strideBlock, intCells]
  have h := setCellsGo_extract (a := Array.replicate 8 Cell.undef) (off := 0)
    (cs := Cpp.bytesOf 8 (stride : Int)) (by simp [Cpp.bytesOf])
  simpa [Cpp.bytesOf] using h

theorem strideBlock_live (stride : Nat) : (strideBlock stride).live = true := rfl

theorem strideBlock_size (stride : Nat) : (strideBlock stride).cells.size = 8 := by
  simp [strideBlock, setCellsGo_size]

theorem strideWorld_mem_ms (w : World) (s : List (List Cleanup)) (stride : Nat) :
    (strideWorld w s stride).mem[w.mem.size]? = some (strideBlock stride) := by
  simp only [strideWorld]
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [Array.size_push]

theorem strideWorld_mem_sb (w : World) (s : List (List Cleanup)) (stride : Nat) (sb : Nat)
    (hsbne : w.mem.size ≠ sb) (hmem : w.mem[sb]? = some blw) :
    (strideWorld w s stride).mem[sb]? = some blw := by
  simp only [strideWorld]
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [hsbne, show sb ≠ w.mem.size from fun h => hsbne h.symm, hmem, Array.getElem?_push]

theorem strideWorld_size (w : World) (s : List (List Cleanup)) (stride : Nat) :
    (strideWorld w s stride).mem.size = w.mem.size + 1 := by
  simp [strideWorld, Array.size_set!, Array.size_push]

theorem eval_stride_body
    (w : World) (s : List (List Cleanup)) (sb : Nat) (blw : Block)
    (n stride d : Nat) (name : String) (dtor : String → Val → M Unit) (call : Fn → List Val → M Val)
    (hne : w.mem.size ≠ 0) (hsbne : w.mem.size ≠ sb)
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hn : 0 < n) (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63) (hnlt : n < 63)
    (hnstride : n * stride < 2^63)
    (hs0 : 0 ≤ (stride : Int)) (hs63 : (stride : Int) < 2^63)
    (hof : Fn.ofName name = .ext name) (hid : jitDtors.idxOf? name = some d)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧
      w.globals.lookup "lit:We at least should have 1 element in Value" = some (Val.ptr b off)) :
    Eval
      (do
        let _ ← assertElements sb call
        let l ← Cpp.«local» 8 "Stride_0"
        Cpp.store l (Ty.int 8 false) (Val.int (stride : Int))
        Cpp.scope dtor (idxBody (strideWorld w s stride) sb w.mem.size)
        pure ())
      { w with scopes := [] :: s } =
      (Except.ok (), idxScopeWorld (strideWorld w s stride)
        ([({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s)
        sb d stride n) := by
  rw [eval_bind]
  rw [eval_assert_elements' (w := { w with scopes := [] :: s }) call sb blw n
    hsb (by simpa using hmem_sb) hlive_s (by simpa using (by omega : 32 ≤ blw.cells.size))
    (by simpa using helems) hn hn0 hn63 (by simpa using hglobals)]
  dsimp only
  rw [eval_local_store_int8_bind (w := w) (s := s) (what := "Stride_0") (v := (stride : Int)) hne]
  · rw [eval_seq_pure]
    have hsb_lt : sb < w.mem.size := (Array.getElem?_eq_some_iff.mp hmem_sb).1
    have hnew0 : (strideWorld w s stride).mem.size ≠ 0 := by
      rw [strideWorld_size]; omega
    have hnew_sb : (strideWorld w s stride).mem.size ≠ sb := by
      rw [strideWorld_size]; omega
    have hnew_old : (strideWorld w s stride).mem.size ≠ w.mem.size := by
      rw [strideWorld_size]; omega
    change Eval (Cpp.scope dtor (idxBody (strideWorld w s stride) sb w.mem.size))
        (strideWorld w s stride) =
      (Except.ok (), idxScopeWorld (strideWorld w s stride)
        ([({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s) sb d stride n)
    exact eval_idx_scope (strideWorld w s stride)
      ([({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s)
      sb w.mem.size blw (strideBlock stride) n stride d name
      hnew0 hnew_sb hnew_old
      hsb (strideWorld_mem_sb w s stride sb hsbne hmem_sb) hlive_s hsize_s hdto
      hne
      (strideWorld_mem_ms w s stride) (strideBlock_live stride) (by simp [strideBlock_size])
      (strideBlock_extract stride) helems hnlt hn0 hn63 hnstride hs0 hs63 hof hid dtor


/-! ## Fuel-generic live `IsAlive` -/

theorem eval_memcmp_ext_any (call : String → List Val → M Val) (w : World) (a b : Val) :
    Eval (Diff.ext call "memcmp" [a, b, .int 8]) w =
      (match Eval (Cpp.memcmp a b 8) w with
       | (.ok i, w') => (.ok (.int i), w')
       | (.error e, w') => (.error e, w')) := by
  simp [Diff.ext, Cpp.Val.toInt]
  cases h : Eval (Cpp.memcmp a b 8) w with
  | mk r w' => cases r <;> simp

theorem eval_memcmp_ext_any_record (call : String → List Val → M Val) (w : World)
    (s : List (List Cleanup)) (a b : Val) :
    Eval (Diff.ext call "memcmp" [a, b, .int 8])
      ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (match Eval (Cpp.memcmp a b 8)
        ({ mem := w.mem, scopes := s, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World) with
       | (.ok i, w') => (.ok (.int i), w')
       | (.error e, w') => (.error e, w')) := by
  simpa using eval_memcmp_ext_any call { w with scopes := s } a b

theorem eval_isAlive_inner_gen
    (m : Nat) (w : World) (sb : Nat) (off : Int) (cb : Nat) (coff : Int)
    (blw blc : Block) (x y : UInt8)
    (ho : 0 ≤ off) (hcoff0 : 0 ≤ coff)
    (hgl : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (.ptr cb coff))
    (hmem0 : w.mem[sb]? = some blw) (hcanary : w.mem[cb]? = some blc)
    (hsb : sb ≠ 0) (hcb : cb ≠ 0)
    (hlw : blw.live = true) (hlc : blc.live = true)
    (hbw : (off + 32).toNat + 8 ≤ blw.cells.size)
    (hbc : coff.toNat + 8 ≤ blc.cells.size)
    (hcw : blw.cells[(off + 32).toNat]? = some (.byte x))
    (hcc : blc.cells[coff.toNat]? = some (.byte y))
    (hne : x ≠ y) :
    Eval
      (do
        let __do_lift ←
          do
            let a ←
              do
                let __do_lift ←
                  do
                    let __do_lift ← pure (arg [Val.ptr sb off] 0)
                    run ext (m + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2»
                      ([__do_lift] ++ [])
                let __do_lift_1 ← gl_14 (run ext (m + 1)) (m + 1)
                let __do_lift_2 ← pure (Val.int 8)
                run ext (m + 1) (Fn.ext "memcmp") [__do_lift, __do_lift_1, __do_lift_2]
            let b ← pure (Val.int 0)
            let __do_lift ← valEq a b
            pure (ofBool !__do_lift)
        throw (Sig.ret __do_lift)
        pure ())
      { w with scopes := [] :: [] :: w.scopes } =
      (Except.error (Sig.ret (ofBool true)), { w with scopes := [] :: [] :: w.scopes }) := by
  simp only [list_getD_singleton, List.append_nil, eval_bind, eval_pure, run_getPayload2_succ,
    eval_getPayload2_body, Cpp.arg]
  have hgl14 : Eval (gl_14 (Gen.run Diff.ext (m + 1)) (m + 1))
      ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (.ok (.ptr cb coff),
        ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World)) :=
    eval_gl14_cached_record (Gen.run Diff.ext (m + 1)) (m + 1) w ([] :: [] :: w.scopes) cb coff (by simpa using hgl)
  simp only [hgl14]
  have hoff : ((off + 32).toNat : Int) = off + 32 := Int.toNat_of_nonneg (by omega)
  have hcoff : (coff.toNat : Int) = coff := Int.toNat_of_nonneg hcoff0
  rw [← hoff, ← hcoff]
  rw [run_ext_succ]
  rw [eval_memcmp_ext_any_record (fun mname a => Gen.run Diff.ext m (Fn.ofName mname) a)]
  have hmem : Eval (Cpp.memcmp (Val.ptr sb ((off + 32).toNat : Int))
      (Val.ptr cb (coff.toNat : Int)) 8)
      ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
         events := w.events, extState := w.extState } : World) =
      (.ok ((x.toNat : Int) - (y.toNat : Int)),
        ({ mem := w.mem, scopes := [] :: [] :: w.scopes, temps := w.temps, globals := w.globals,
           events := w.events, extState := w.extState } : World)) :=
    eval_memcmp_first_diff_record w ([] :: [] :: w.scopes) sb cb (off + 32).toNat coff.toNat
      blw blc x y hsb hcb hmem0 hcanary hlw hlc hbw hbc hcw hcc hne
  rw [hmem]
  have hxy : x.toNat ≠ y.toNat := fun h => hne (UInt8.toNat.inj h)
  simp [Cpp.Val.toInt, Cpp.valEq, Cpp.ofBool, hxy]
  omega

theorem eval_isAlive_gen
    (m : Nat) (w : World) (sb : Nat) (off : Int) (cb : Nat) (coff : Int)
    (blw blc : Block) (x y : UInt8)
    (ho : 0 ≤ off) (hcoff0 : 0 ≤ coff)
    (hgl : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (.ptr cb coff))
    (hmem0 : w.mem[sb]? = some blw) (hcanary : w.mem[cb]? = some blc)
    (hsb : sb ≠ 0) (hcb : cb ≠ 0)
    (hlw : blw.live = true) (hlc : blc.live = true)
    (hbw : (off + 32).toNat + 8 ≤ blw.cells.size)
    (hbc : coff.toNat + 8 ≤ blc.cells.size)
    (hcw : blw.cells[(off + 32).toNat]? = some (.byte x))
    (hcc : blc.cells[coff.toNat]? = some (.byte y))
    (hne : x ≠ y) :
    Eval (Gen.run Diff.ext (m + 2) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()»
      [.ptr sb off]) w = (.ok (Cpp.ofBool true), w) := by
  rw [run_isAlive_succ (fuel := m + 1)]
  simp only [Gen.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()»]
  apply eval_body_ret_scope
  rw [← world_scopes_self w]
  apply eval_scope_ret_scope
  rw [eval_seq_pure]
  rw [← world_scopes_self w]
  apply eval_scope_ret_scope
  simpa using eval_isAlive_inner_gen m w sb off cb coff blw blc x y ho hcoff0
    hgl hmem0 hcanary hsb hcb hlw hlc hbw hbc hcw hcc hne


/-! ## The Stride scope closes -/

def strideScopeWorld (w : World) (s : List (List Cleanup)) (sb d stride n : Nat) : World :=
  let sw := strideWorld w s stride
  let iw := idxScopeWorld sw ([({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s) sb d stride n
  { mem := iw.mem.set! w.mem.size ({ strideBlock stride with live := false } : Block),
    scopes := s, temps := iw.temps, globals := iw.globals, events := iw.events, extState := iw.extState }

theorem eval_stride_scope
    (w : World) (s : List (List Cleanup)) (sb : Nat) (blw : Block)
    (n stride d : Nat) (name : String) (dtor : String → Val → M Unit) (call : Fn → List Val → M Val)
    (hne : w.mem.size ≠ 0) (hsbne : w.mem.size ≠ sb)
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (hn : 0 < n) (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63) (hnlt : n < 63)
    (hnstride : n * stride < 2^63)
    (hs0 : 0 ≤ (stride : Int)) (hs63 : (stride : Int) < 2^63)
    (hof : Fn.ofName name = .ext name) (hid : jitDtors.idxOf? name = some d)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧
      w.globals.lookup "lit:We at least should have 1 element in Value" = some (Val.ptr b off)) :
    Eval
      (Cpp.scope dtor
        (do
          let _ ← assertElements sb call
          let l ← Cpp.«local» 8 "Stride_0"
          Cpp.store l (Ty.int 8 false) (Val.int (stride : Int))
          Cpp.scope dtor (idxBody (strideWorld w s stride) sb w.mem.size)
          pure ()))
      { w with scopes := s } =
      (.ok (), strideScopeWorld w s sb d stride n) := by
  let sw := strideWorld w s stride
  let c : Cleanup := { obj := Val.ptr w.mem.size 0, free := true }
  have hbody : Eval
      (do
        let _ ← assertElements sb call
        let l ← Cpp.«local» 8 "Stride_0"
        Cpp.store l (Ty.int 8 false) (Val.int (stride : Int))
        Cpp.scope dtor (idxBody sw sb w.mem.size)
        pure ())
      { w with scopes := [] :: s } =
      (.ok (), idxScopeWorld sw ([c] :: s) sb d stride n) := by
    simpa [sw, c] using eval_stride_body w s sb blw n stride d name dtor call
      hne hsbne hsb hmem_sb hlive_s hsize_s hdto helems hn hn0 hn63 hnlt hnstride hs0 hs63 hof hid hglobals
  have hstride_mem : (idxScopeWorld sw ([c] :: s) sb d stride n).mem[w.mem.size]? = some (strideBlock stride) := by
    simp [sw, idxScopeWorld, strideWorld, loopWorld, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_push]
  have hclean : Eval (Cpp.runCleanups dtor [c])
      { (idxScopeWorld sw ([c] :: s) sb d stride n) with scopes := s } =
      (.ok (), { (idxScopeWorld sw ([c] :: s) sb d stride n) with
        mem := (idxScopeWorld sw ([c] :: s) sb d stride n).mem.set! w.mem.size
          ({ strideBlock stride with live := false } : Block),
        scopes := s }) := by
    simpa [c] using eval_runCleanups_free dtor
      ({ (idxScopeWorld sw ([c] :: s) sb d stride n) with scopes := s }) w.mem.size (strideBlock stride)
      hne (by simpa using hstride_mem) rfl
  have hscope := eval_scope_ok_cleanups dtor
    (do
      let _ ← assertElements sb call
      let l ← Cpp.«local» 8 "Stride_0"
      Cpp.store l (Ty.int 8 false) (Val.int (stride : Int))
      Cpp.scope dtor (idxBody sw sb w.mem.size)
      pure ())
    w s
    { (idxScopeWorld sw ([c] :: s) sb d stride n) with scopes := s } [c]
    { (idxScopeWorld sw ([c] :: s) sb d stride n) with
      mem := (idxScopeWorld sw ([c] :: s) sb d stride n).mem.set! w.mem.size
        ({ strideBlock stride with live := false } : Block),
      scopes := s }
    hbody hclean
  simpa [strideScopeWorld, sw, c, world_scopes, Array.set!_eq_setIfInBounds] using hscope


/-! ## The generated stride division -/

theorem eval_stride_value (w : World) (sb : Nat) (blw : Block) (alloc n stride : Nat)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 32 ≤ blw.cells.size)
    (halloc : blw.cells.extract 16 24 = intCells 8 (alloc : Int))
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (halloc0 : 0 ≤ (alloc : Int)) (halloc63 : (alloc : Int) < 2^63)
    (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63) (hn : n ≠ 0)
    (hstride : Int.tdiv (alloc : Int) (n : Int) = (stride : Int))
    (hs0 : 0 ≤ (stride : Int)) (hs63 : (stride : Int) < 2^63) :
    Eval
      (do
        let a ← Cpp.load (Val.ptr sb 16) (Ty.int 8 false)
        let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false)
        let y ← b.toInt
        if y == 0 then fault "division by zero"
        else pure (Val.int (Cpp.wrap 8 false (Int.tdiv (← a.toInt) y))))
      w = (.ok (.int (stride : Int)), w) := by
  simp only [eval_bind]
  rw [eval_load_int8 w sb 16 blw (alloc : Int) hsb hbl hlive (by omega) (by omega) halloc]
  simp only [Cpp.Val.toInt, wrap8_false_eq (alloc : Int) halloc0 halloc63, eval_pure]
  rw [eval_load_int8 w sb 24 blw (n : Int) hsb hbl hlive (by omega) (by omega) helems]
  simp only [Cpp.Val.toInt, wrap8_false_eq (n : Int) hn0 hn63, eval_pure]
  have hn0' : (n : Int) ≠ 0 := by exact_mod_cast hn
  have hbeq : ((n : Int) == 0) = false := by
    rw [beq_eq_false_iff_ne]
    exact hn0'
  rw [hbeq]
  simp only [Bool.false_eq_true, if_false, eval_bind, eval_pure]
  rw [hstride, wrap8_false_eq (stride : Int) hs0 hs63]


/-! ## The generated stride-value body -/

theorem strideStoreWorld_eq (w : World) (s : List (List Cleanup)) (stride : Nat) :
    ({ w with
        mem := (w.mem.push (localRaw "Stride_0")).set! w.mem.size
          ({ localRaw "Stride_0" with
             cells := Cpp.setCellsGo (localRaw "Stride_0").cells 0 (Cpp.bytesOf 8 (stride : Int)) } : Block),
        scopes := [({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s } : World) =
      strideWorld w s stride := by
  simp [strideWorld, localRaw, strideBlock]

theorem eval_stride_body_gen
    (w : World) (s : List (List Cleanup)) (sb : Nat) (blw : Block)
    (n stride d alloc : Nat) (name : String) (dtor : String → Val → M Unit) (call : Fn → List Val → M Val)
    (hne : w.mem.size ≠ 0) (hsbne : w.mem.size ≠ sb)
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (halloc : blw.cells.extract 16 24 = intCells 8 (alloc : Int))
    (halloc0 : 0 ≤ (alloc : Int)) (halloc63 : (alloc : Int) < 2^63)
    (hnnz : n ≠ 0)
    (hstride : Int.tdiv (alloc : Int) (n : Int) = (stride : Int))
    (hn : 0 < n) (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63) (hnlt : n < 63)
    (hnstride : n * stride < 2^63)
    (hs0 : 0 ≤ (stride : Int)) (hs63 : (stride : Int) < 2^63)
    (hof : Fn.ofName name = .ext name) (hid : jitDtors.idxOf? name = some d)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧
      w.globals.lookup "lit:We at least should have 1 element in Value" = some (Val.ptr b off)) :
    Eval
      (do
        let _ ← assertElements sb call
        let l ← Cpp.«local» 8 "Stride_0"
        Cpp.store l (Ty.int 8 false) (← ((do let a ← Cpp.load (Val.ptr sb 16) (Ty.int 8 false); let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false); let y ← b.toInt; if y == 0 then fault "division by zero" else pure (Val.int (Cpp.wrap 8 false (Int.tdiv (← a.toInt) y))))))
        Cpp.scope dtor (idxBody (strideWorld w s stride) sb w.mem.size)
        pure ())
      { w with scopes := [] :: s } =
      (Except.ok (), idxScopeWorld (strideWorld w s stride)
        ([({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s)
        sb d stride n)  := by
  rw [eval_bind]
  rw [eval_assert_elements' (w := { w with scopes := [] :: s }) call sb blw n
    hsb (by simpa using hmem_sb) hlive_s (by simpa using (by omega : 32 ≤ blw.cells.size))
    (by simpa using helems) hn hn0 hn63 (by simpa using hglobals)]
  dsimp only
  rw [eval_bind]
  rw [eval_local { w with scopes := [] :: s } 8 "Stride_0" [] s rfl]
  simp only [eval_pure]
  let c : Cleanup := { obj := Val.ptr w.mem.size 0, free := true }
  let w1 : World := { w with
    mem := w.mem.push (localRaw "Stride_0"),
    scopes := [c] :: s }
  change Eval
      (do
        let a ← (do
          let a ← Cpp.load (Val.ptr sb 16) (Ty.int 8 false)
          let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false)
          let y ← b.toInt
          if y == 0 then fault "division by zero"
          else pure (Val.int (Cpp.wrap 8 false (Int.tdiv (← a.toInt) y))))
        Cpp.store (Val.ptr w.mem.size 0) (Ty.int 8 false) a
        Cpp.scope dtor (idxBody (strideWorld w s stride) sb w.mem.size)
        pure ()) w1 = _
  rw [eval_bind]
  have hw1_sb : w1.mem[sb]? = some blw := by
    simp [w1, Array.getElem?_push, show sb ≠ w.mem.size from fun h => hsbne h.symm, hmem_sb]
  rw [eval_stride_value w1 sb blw alloc n stride hsb hw1_sb hlive_s (by omega) halloc helems
    halloc0 halloc63 hn0 hn63 hnnz hstride hs0 hs63]
  simp only [eval_pure]
  rw [eval_bind]
  rw [eval_store_int8_base w1 w.mem.size 0 (stride : Int) (localRaw "Stride_0") hne
    (by simp [w1]) (by simp [localRaw]) (by omega) (by simp [localRaw])]
  simp only [eval_bind, eval_pure]
  have hsb_lt : sb < w.mem.size := (Array.getElem?_eq_some_iff.mp hmem_sb).1
  have hnew0 : (strideWorld w s stride).mem.size ≠ 0 := by rw [strideWorld_size]; omega
  have hnew_sb : (strideWorld w s stride).mem.size ≠ sb := by rw [strideWorld_size]; omega
  have hnew_old : (strideWorld w s stride).mem.size ≠ w.mem.size := by rw [strideWorld_size]; omega
  simp only [w1, Int.toNat_zero]
  rw [strideStoreWorld_eq w s stride]
  have hworld : ({ strideWorld w s stride with
      scopes := [({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s } : World) =
      strideWorld w s stride := rfl
  rw [show Eval (Cpp.scope dtor (idxBody (strideWorld w s stride) sb w.mem.size))
        (strideWorld w s stride) =
      Eval (Cpp.scope dtor (idxBody (strideWorld w s stride) sb w.mem.size))
        ({ strideWorld w s stride with
           scopes := [({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s } : World) from rfl]
  rw [eval_idx_scope (strideWorld w s stride)
    ([({ obj := Val.ptr w.mem.size 0, free := true } : Cleanup)] :: s)
    sb w.mem.size blw (strideBlock stride) n stride d name
    hnew0 hnew_sb hnew_old
    hsb (strideWorld_mem_sb w s stride sb hsbne hmem_sb) hlive_s hsize_s hdto
    hne
    (strideWorld_mem_ms w s stride) (strideBlock_live stride) (by simp [strideBlock_size])
    (strideBlock_extract stride) helems hnlt hn0 hn63 hnstride hs0 hs63 hof hid dtor]


/-! ## The generated stride-value scope -/

theorem eval_stride_scope_gen
    (w : World) (s : List (List Cleanup)) (sb : Nat) (blw : Block)
    (n stride d alloc : Nat) (name : String) (dtor : String → Val → M Unit) (call : Fn → List Val → M Val)
    (hne : w.mem.size ≠ 0) (hsbne : w.mem.size ≠ sb)
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (halloc : blw.cells.extract 16 24 = intCells 8 (alloc : Int))
    (halloc0 : 0 ≤ (alloc : Int)) (halloc63 : (alloc : Int) < 2^63)
    (hnnz : n ≠ 0)
    (hstride : Int.tdiv (alloc : Int) (n : Int) = (stride : Int))
    (hn : 0 < n) (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63) (hnlt : n < 63)
    (hnstride : n * stride < 2^63)
    (hs0 : 0 ≤ (stride : Int)) (hs63 : (stride : Int) < 2^63)
    (hof : Fn.ofName name = .ext name) (hid : jitDtors.idxOf? name = some d)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧
      w.globals.lookup "lit:We at least should have 1 element in Value" = some (Val.ptr b off)) :
    Eval
      (Cpp.scope dtor
        (do
          let _ ← assertElements sb call
          let l ← Cpp.«local» 8 "Stride_0"
          Cpp.store l (Ty.int 8 false) ((← ((do let a ← Cpp.load (Val.ptr sb 16) (Ty.int 8 false); let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false); let y ← b.toInt; if y == 0 then fault "division by zero" else pure (Val.int (Cpp.wrap 8 false (Int.tdiv (← a.toInt) y)))))))
          Cpp.scope dtor (idxBody (strideWorld w s stride) sb w.mem.size)
          pure ()))
      { w with scopes := s } =
      (.ok (), strideScopeWorld w s sb d stride n) := by
  let sw := strideWorld w s stride
  let c : Cleanup := { obj := Val.ptr w.mem.size 0, free := true }
  have hbody : Eval
      (do
        let _ ← assertElements sb call
        let l ← Cpp.«local» 8 "Stride_0"
        Cpp.store l (Ty.int 8 false) ((← ((do let a ← Cpp.load (Val.ptr sb 16) (Ty.int 8 false); let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false); let y ← b.toInt; if y == 0 then fault "division by zero" else pure (Val.int (Cpp.wrap 8 false (Int.tdiv (← a.toInt) y)))))))
        Cpp.scope dtor (idxBody sw sb w.mem.size)
        pure ())
      { w with scopes := [] :: s } =
      (.ok (), idxScopeWorld sw ([c] :: s) sb d stride n) := by
    simpa [sw, c] using eval_stride_body_gen w s sb blw n stride d alloc name dtor call
      hne hsbne hsb hmem_sb hlive_s hsize_s hdto helems halloc halloc0 halloc63 hnnz hstride
      hn hn0 hn63 hnlt hnstride hs0 hs63 hof hid hglobals
  have hstride_mem : (idxScopeWorld sw ([c] :: s) sb d stride n).mem[w.mem.size]? = some (strideBlock stride) := by
    simp [sw, idxScopeWorld, strideWorld, loopWorld, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_push]
  have hclean : Eval (Cpp.runCleanups dtor [c])
      { (idxScopeWorld sw ([c] :: s) sb d stride n) with scopes := s } =
      (.ok (), { (idxScopeWorld sw ([c] :: s) sb d stride n) with
        mem := (idxScopeWorld sw ([c] :: s) sb d stride n).mem.set! w.mem.size
          ({ strideBlock stride with live := false } : Block),
        scopes := s }) := by
    simpa [c] using eval_runCleanups_free dtor
      ({ (idxScopeWorld sw ([c] :: s) sb d stride n) with scopes := s }) w.mem.size (strideBlock stride)
      hne (by simpa using hstride_mem) rfl
  have hscope := eval_scope_ok_cleanups dtor
    (do
      let _ ← assertElements sb call
      let l ← Cpp.«local» 8 "Stride_0"
      Cpp.store l (Ty.int 8 false) ((← ((do let a ← Cpp.load (Val.ptr sb 16) (Ty.int 8 false); let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false); let y ← b.toInt; if y == 0 then fault "division by zero" else pure (Val.int (Cpp.wrap 8 false (Int.tdiv (← a.toInt) y)))))))
      Cpp.scope dtor (idxBody sw sb w.mem.size)
      pure ())
    w s
    { (idxScopeWorld sw ([c] :: s) sb d stride n) with scopes := s } [c]
    { (idxScopeWorld sw ([c] :: s) sb d stride n) with
      mem := (idxScopeWorld sw ([c] :: s) sb d stride n).mem.set! w.mem.size
        ({ strideBlock stride with live := false } : Block),
      scopes := s }
    hbody hclean
  simpa [strideScopeWorld, sw, c, world_scopes, Array.set!_eq_setIfInBounds] using hscope


/-! ## The raw generated stride scope -/

theorem eval_stride_scope_gen_raw
    (w : World) (s : List (List Cleanup)) (sb : Nat) (blw : Block)
    (n stride d alloc : Nat) (name : String) (dtor : String → Val → M Unit) (call : Fn → List Val → M Val)
    (hne : w.mem.size ≠ 0) (hsbne : w.mem.size ≠ sb)
    (hsb : sb ≠ 0) (hmem_sb : w.mem[sb]? = some blw) (hlive_s : blw.live = true)
    (hsize_s : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (helems : blw.cells.extract 24 32 = intCells 8 (n : Int))
    (halloc : blw.cells.extract 16 24 = intCells 8 (alloc : Int))
    (halloc0 : 0 ≤ (alloc : Int)) (halloc63 : (alloc : Int) < 2^63)
    (hnnz : n ≠ 0)
    (hstride : Int.tdiv (alloc : Int) (n : Int) = (stride : Int))
    (hn : 0 < n) (hn0 : 0 ≤ (n : Int)) (hn63 : (n : Int) < 2^63) (hnlt : n < 63)
    (hnstride : n * stride < 2^63)
    (hs0 : 0 ≤ (stride : Int)) (hs63 : (stride : Int) < 2^63)
    (hof : Fn.ofName name = .ext name) (hid : jitDtors.idxOf? name = some d)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧
      w.globals.lookup "lit:We at least should have 1 element in Value" = some (Val.ptr b off)) :
    Eval
      (Cpp.scope dtor
        (do
          let _ ← (do
        if (← truthy (← ((do
          if (← truthy (← ((do
            pure (ofBool (← truthy (← ((do
              load (← ((do ptrAdd (← (pure (Val.ptr sb 0))) (24 : Int))))
                (.int 8 false)))))))))) then
            (do pure (ofBool (← truthy (← ((do
              pure (ofBool (← truthy (← (strLit "We at least should have 1 element in Value"))))))))))
          else pure (Val.int 0))))) then
          (do let _ ← (pure (Val.int (0 : Int))); pure Val.unit)
        else
          (do call (Fn.ext "__assert_fail") [(← (strLit "Elements && \"We at least should have 1 element in Value\"")), (← (strLit "/Users/pfeodrippe/dev/llvm-project-23.1.0/clang/lib/Interpreter/Value.cpp")), (← ((do pure (Val.int (wrap 4 false (← (← (pure (Val.int (64 : Int)))).toInt)))))), (← (strLit "void (anonymous namespace)::ValueStorage::Release()"))]))
          let l ← Cpp.«local» 8 "Stride_0"
          Cpp.store l (Ty.int 8 false) ((← ((do let a ← Cpp.load (Val.ptr sb 16) (Ty.int 8 false); let b ← Cpp.load (Val.ptr sb 24) (Ty.int 8 false); let y ← b.toInt; if y == 0 then fault "division by zero" else pure (Val.int (Cpp.wrap 8 false (Int.tdiv (← a.toInt) y)))))))
          Cpp.scope dtor (idxBody (strideWorld w s stride) sb w.mem.size)
          pure ()))
      { w with scopes := s } =
      (.ok (), strideScopeWorld w s sb d stride n) := by
  simpa [assertElements] using eval_stride_scope_gen w s sb blw n stride d alloc name dtor call
    hne hsbne hsb hmem_sb hlive_s hsize_s hdto helems halloc halloc0 halloc63 hnnz hstride
    hn hn0 hn63 hnlt hnstride hs0 hs63 hof hid hglobals


/-! ## The generated dtor/IsAlive check -/

theorem eval_dtor_check_true (w : World) (sb : Nat) (blw : Block) (name : String)
    (cb : Nat) (coff : Int) (blc : Block) (x y : UInt8)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (hcb : cb ≠ 0) (hcoff0 : 0 ≤ coff)
    (hcanary : w.mem[cb]? = some blc)
    (hgl : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (.ptr cb coff))
    (hlc : blc.live = true) (hbc : coff.toNat + 8 ≤ blc.cells.size)
    (hcw : blw.cells[32]? = some (.byte x))
    (hcc : blc.cells[coff.toNat]? = some (.byte y))
    (hne : x ≠ y) :
    Eval
      (do
        Cpp.truthy (← (do
          if (← Cpp.truthy (← (do
            pure (Cpp.ofBool (← Cpp.truthy (← (do
              Cpp.load (← (do Cpp.ptrAdd (← (pure (Val.ptr sb 0))) 8)) .ptr))))))) then
            (do pure (Cpp.ofBool (← Cpp.truthy (← (Gen.run Diff.ext 63
              Fn.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()» [.ptr sb 0])))))
          else pure (Val.int 0))))
      w = (.ok true, w) := by
  simp only [eval_bind, eval_pure, Cpp.ptrAdd, Int.zero_add]
  rw [eval_load_ptrCells w sb 8 blw (.fn name) hsb hbl hlive (by omega) (by omega) hdto]
  simp [eval_pure, Cpp.truthy, Cpp.ofBool]
  rw [eval_isAlive_gen 61 w sb 0 cb coff blw blc x y (by omega) hcoff0
    (by simpa using hgl) (by simpa using hbl) (by simpa using hcanary)
    hsb hcb hlive hlc (by omega) hbc hcw hcc hne]
  simp [Cpp.truthy, Cpp.ofBool]


/-! ## The generated dtor branch -/

theorem eval_dtor_branch_true (w : World) (sb : Nat) (blw : Block) (name : String)
    (cb : Nat) (coff : Int) (blc : Block) (x y : UInt8) (body : M Unit)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 40 ≤ blw.cells.size)
    (hdto : blw.cells.extract 8 16 = ptrCells (.fn name))
    (hcb : cb ≠ 0) (hcoff0 : 0 ≤ coff)
    (hcanary : w.mem[cb]? = some blc)
    (hgl : w.globals.lookup "_ZN12_GLOBAL__N_112ValueStorage6CanaryE" = some (.ptr cb coff))
    (hlc : blc.live = true) (hbc : coff.toNat + 8 ≤ blc.cells.size)
    (hcw : blw.cells[32]? = some (.byte x))
    (hcc : blc.cells[coff.toNat]? = some (.byte y))
    (hne : x ≠ y) :
    Eval
      (do
        let x ← Cpp.load (Val.ptr sb 8) Ty.ptr
        let x ←
          match x with
            | Val.int v => pure (v != 0)
            | Val.ptr b off => pure (b != 0 || off != 0)
            | Val.fn name => pure true
            | Val.flt f => pure (f != 0)
            | v => fault (toString "not a condition: " ++ toString (repr v))
        let __do_lift ←
          if x = true then do
              let __do_lift ← Gen.run Diff.ext 63
                Fn.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()» [Val.ptr sb 0]
              (fun a => Val.int (if a = true then 1 else 0)) <$>
                  match __do_lift with
                  | Val.int v => pure (v != 0)
                  | Val.ptr b off => pure (b != 0 || off != 0)
                  | Val.fn name => pure true
                  | Val.flt f => pure (f != 0)
                  | v => fault (toString "not a condition: " ++ toString (repr v))
            else pure (Val.int 0)
        let __do_lift ←
          match __do_lift with
            | Val.int v => pure (v != 0)
            | Val.ptr b off => pure (b != 0 || off != 0)
            | Val.fn name => pure true
            | Val.flt f => pure (f != 0)
            | v => fault (toString "not a condition: " ++ toString (repr v))
        if __do_lift = true then body else pure ())
      w = Eval body w := by
  simp only [eval_bind]
  rw [eval_load_ptrCells w sb 8 blw (.fn name) hsb hbl hlive (by omega) (by omega) hdto]
  simp only [eval_bind, eval_pure, ite_true]
  have hisalive : Eval (Gen.run Diff.ext 63
      Fn.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()» [Val.ptr sb 0]) w =
      (.ok (Cpp.ofBool true), w) := by
    simpa using eval_isAlive_gen 61 w sb 0 cb coff blw blc x y (by omega) hcoff0
      (by simpa using hgl) (by simpa using hbl) (by simpa using hcanary)
      hsb hcb hlive hlc (by omega) hbc hcw hcc hne
  rw [hisalive]
  simp [Cpp.truthy, Cpp.ofBool, eval_bind, eval_pure]


/-- `f <$> pure a` runs as `pure (f a)`; used for the generated `ofBool` maps. -/
theorem eval_map_pure {α β : Type} (f : α → β) (a : α) (w : World) :
    Eval (f <$> (pure a : M α)) w = (.ok (f a), w) := by
  simp [eval_pure]



/-- The exact generated `ofBool` map, with the inner literal at `Int`. -/
theorem eval_map_ofBool_exact (w : World) :
    Eval ((fun a => Val.int (if a = true then 1 else 0)) <$>
      pure ((if True then (1 : Int) else 0) != 0)) w =
    (Except.ok (Val.int 1), w) := by
  rw [eval_map_pure]
  simp

/-- The same generated map with the inner literal at `Nat`. -/
theorem eval_map_ofBool_exact_nat (w : World) :
    Eval ((fun a => Val.int (if a = true then 1 else 0)) <$>
      pure ((if True then (1 : Nat) else 0) != 0)) w =
    (Except.ok (Val.int 1), w) := by
  rw [eval_map_pure]
  simp



/-! ## The generated truthy/ofBool check -/

theorem eval_truthy_ofBool_true (w : World) :
    Eval
      (match Cpp.ofBool true with
       | Val.int v => pure (v != 0)
       | Val.ptr b off => pure (b != 0 || off != 0)
       | Val.fn name => pure true
       | Val.flt f => pure (f != 0)
       | v => fault (toString "not a condition: " ++ toString (repr v))) w =
      (Except.ok true, w) := by
  simp [Cpp.ofBool]


/-! ## The generated refcount assert -/

def assertRefCnt (sb : Nat) (call : Fn → List Val → M Val) : M Val :=
  ((do if (← truthy (← ((do if (← truthy (← ((do let a ← ((do load (← ((do ptrAdd (← (pure (Val.ptr sb 0) : M Val)) (0 : Int)) : M Val)) (.int 4 false)) : M Val); let b ← ((do pure (Val.int (wrap 4 false (← (← (pure (Val.int (0 : Int)) : M Val)).toInt)))) : M Val); (do pure (ofBool ((← a.toInt) > (← b.toInt))))) : M Val))) then (do pure (ofBool (← truthy (← ((do pure (ofBool (← truthy (← (strLit "Can't release if reference count is already zero"))))) : M Val))))) else pure (Val.int 0)) : M Val))) then ((do let _ ← (pure (Val.int (0 : Int)) : M Val); pure Val.unit) : M Val) else ((do call (Fn.ext "__assert_fail") [(← (strLit "RefCnt > 0 && \"Can't release if reference count is already zero\"")), (← (strLit "/Users/pfeodrippe/dev/llvm-project-23.1.0/clang/lib/Interpreter/Value.cpp")), (← ((do pure (Val.int (wrap 4 false (← (← (pure (Val.int (60 : Int)) : M Val)).toInt)))) : M Val)), (← (strLit "void (anonymous namespace)::ValueStorage::Release()"))]) : M Val)))

theorem eval_assert_refcnt (w : World) (call : Fn → List Val → M Val) (sb : Nat) (blw : Block)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 4 ≤ blw.cells.size)
    (href : blw.cells.extract 0 4 = intCells 4 1)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧
      w.globals.lookup "lit:Can't release if reference count is already zero" = some (Val.ptr b off)) :
    Eval (assertRefCnt sb call) w = (.ok .unit, w) := by
  obtain ⟨b, off, hb, hp⟩ := hglobals
  simp [assertRefCnt, eval_load_intCells4_zero w sb blw 1 hsb hbl hlive (by omega) href,
    href, hbl, hlive, hsize, Cpp.arg, Cpp.ptrAdd, Cpp.truthy, Cpp.valEq, Cpp.ofBool,
    Cpp.Val.toInt, Cpp.wrap, wrap4_false_eq, wrap4_false_idem, Cpp.strLit, hp, hb]


/-! ## The generated refcount assert with the `this` argument form -/

def assertRefCntArg (sb : Nat) (call : Fn → List Val → M Val) : M Val :=
  ((do if (← truthy (← ((do if (← truthy (← ((do let a ← ((do load (← ((do ptrAdd (← (pure (arg [Val.ptr sb 0] 0) : M Val)) (0 : Int)) : M Val)) (.int 4 false)) : M Val); let b ← ((do pure (Val.int (wrap 4 false (← (← (pure (Val.int (0 : Int)) : M Val)).toInt)))) : M Val); (do pure (ofBool ((← a.toInt) > (← b.toInt))))) : M Val))) then (do pure (ofBool (← truthy (← ((do pure (ofBool (← truthy (← (strLit "Can't release if reference count is already zero"))))) : M Val))))) else pure (Val.int 0)) : M Val))) then ((do let _ ← (pure (Val.int (0 : Int)) : M Val); pure Val.unit) : M Val) else ((do call (Fn.ext "__assert_fail") [(← (strLit "RefCnt > 0 && \"Can't release if reference count is already zero\"")), (← (strLit "/Users/pfeodrippe/dev/llvm-project-23.1.0/clang/lib/Interpreter/Value.cpp")), (← ((do pure (Val.int (wrap 4 false (← (← (pure (Val.int (60 : Int)) : M Val)).toInt)))) : M Val)), (← (strLit "void (anonymous namespace)::ValueStorage::Release()"))]) : M Val)))

theorem eval_assert_refcnt_arg (w : World) (call : Fn → List Val → M Val) (sb : Nat) (blw : Block)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 4 ≤ blw.cells.size)
    (href : blw.cells.extract 0 4 = intCells 4 1)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧
      w.globals.lookup "lit:Can't release if reference count is already zero" = some (Val.ptr b off)) :
    Eval (assertRefCntArg sb call) w = (.ok .unit, w) := by
  simpa [assertRefCntArg, assertRefCnt, Cpp.arg] using
    eval_assert_refcnt w call sb blw hsb hbl hlive hsize href hglobals


/-! ## The generated refcount assert, raw form -/

theorem eval_assert_refcnt_raw (w : World) (call : Fn → List Val → M Val) (sb : Nat) (blw : Block)
    (hsb : sb ≠ 0) (hbl : w.mem[sb]? = some blw) (hlive : blw.live = true)
    (hsize : 4 ≤ blw.cells.size)
    (href : blw.cells.extract 0 4 = intCells 4 1)
    (hglobals : ∃ (b off : Nat), b ≠ 0 ∧
      w.globals.lookup "lit:Can't release if reference count is already zero" = some (Val.ptr b off)) :
    Eval (((do if (← truthy (← ((do if (← truthy (← ((do let a ← ((do load (← ((do ptrAdd (← (pure (arg [Val.ptr sb 0] 0) : M Val)) (0 : Int)) : M Val)) (.int 4 false)) : M Val); let b ← ((do pure (Val.int (wrap 4 false (← (← (pure (Val.int (0 : Int)) : M Val)).toInt)))) : M Val); (do pure (ofBool ((← a.toInt) > (← b.toInt))))) : M Val))) then (do pure (ofBool (← truthy (← ((do pure (ofBool (← truthy (← (strLit "Can't release if reference count is already zero"))))) : M Val))))) else pure (Val.int 0)) : M Val))) then ((do let _ ← (pure (Val.int (0 : Int)) : M Val); pure Val.unit) : M Val) else ((do call (Fn.ext "__assert_fail") [(← (strLit "RefCnt > 0 && \"Can't release if reference count is already zero\"")), (← (strLit "/Users/pfeodrippe/dev/llvm-project-23.1.0/clang/lib/Interpreter/Value.cpp")), (← ((do pure (Val.int (wrap 4 false (← (← (pure (Val.int (60 : Int)) : M Val)).toInt)))) : M Val)), (← (strLit "void (anonymous namespace)::ValueStorage::Release()"))]) : M Val)))) w = (.ok .unit, w) := by
  simpa [assertRefCntArg] using
    eval_assert_refcnt_arg w call sb blw hsb hbl hlive hsize href hglobals

end Diff
