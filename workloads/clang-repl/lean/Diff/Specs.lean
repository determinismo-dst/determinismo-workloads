import Diff.Cells
import Diff.Dispatch

/-!
# What each generated function does

The functions of Value.cpp and Value.h the `Value` operations reach, as cpp2lean translated
them, each run on any world that meets its preconditions: the result and the world after, as a
function of the world before. Each is proved by running the generated body symbolically (the
`sx` lemmas), and each is then used, instead of the body, by the proofs of its callers.

The blocks a function allocates for its parameters and locals are freed when it returns; they stay
in the heap as freed blocks (`junk`), above every block that existed before the call.
-/

namespace Diff.Sim
open Cpp Gen Diff

attribute [local irreducible] Gen.Fn.ofName

/-- The globals after the prelude: `Dummy`, the canary, and `Release`'s two string literals. -/
def G0 : List (String × Val) :=
  [(dummyKey, .ptr 4 0), (canaryKey, .ptr 3 0), (litElements, .ptr 2 0), (litRelease, .ptr 1 0)]

@[sx, sxd] theorem G0_dummy : G0.lookup dummyKey = some (.ptr 4 0) := rfl
@[sx, sxd] theorem G0_canary : G0.lookup canaryKey = some (.ptr 3 0) := rfl
@[sx, sxd] theorem G0_elements : G0.lookup litElements = some (.ptr 2 0) := rfl
@[sx, sxd] theorem G0_release : G0.lookup litRelease = some (.ptr 1 0) := rfl
@[sxd] theorem G0_dummy' : (G0.lookup dummyKey).isSome = true := by decide
@[sxd] theorem G0_canary' : (G0.lookup canaryKey).isSome = true := by decide
@[sxd] theorem G0_elements' : (G0.lookup litElements).isSome = true := by decide
@[sxd] theorem G0_release' : (G0.lookup litRelease).isSome = true := by decide


theorem lookups (w : World) (hG : w.globals = G0) :
    w.globals.lookup dummyKey = some (.ptr 4 0) ∧ w.globals.lookup canaryKey = some (.ptr 3 0) ∧
    w.globals.lookup litElements = some (.ptr 2 0) ∧ w.globals.lookup litRelease = some (.ptr 1 0) := by
  rw [hG]; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The external models: `memcmp`, `memcpy`, the JIT's destructors -/

@[sx] theorem exec_event (what : String) (args : List Val) (w : World) :
    exec (event what args) w = (.ok ⟨⟩, { w with events := w.events.push { what, args } }) := rfl

/-- The canary's bytes as cells. -/
def canaryCells : List Cell := ClangRepl.Value.canary.map Cell.byte

@[sx, sxd] theorem canaryCells_bytes : isBytes canaryCells = true := by decide
@[sx, sxd] theorem canaryCells_length : canaryCells.length = 8 := by decide
@[sx] theorem canaryCells_val : bytesOfCells canaryCells = ClangRepl.Value.canary := rfl

theorem exec_gl_50 (call : Fn → List Val → M Val) (fuel : Nat) (w : World)
    (h : (w.globals.lookup dummyKey).isSome = true) :
    exec (gl_50 call fuel) w = (.ok ((w.globals.lookup dummyKey).getD .undef), w) := by
  unfold gl_50; exact exec_global_found _ _ _ _ h

theorem exec_gl_14 (call : Fn → List Val → M Val) (fuel : Nat) (w : World)
    (h : (w.globals.lookup canaryKey).isSome = true) :
    exec (gl_14 call fuel) w = (.ok ((w.globals.lookup canaryKey).getD .undef), w) := by
  unfold gl_14; exact exec_global_found _ _ _ _ h

theorem spec_getPayload (n : Nat) (w : World) (b : Nat) (o : Int) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload()» [.ptr b o]) w =
      (.ok (.ptr b (o + 32)), w) := by
  rw [run_1]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::getPayload()»
  xrun []

theorem spec_getPayload2 (n : Nat) (w : World) (b : Nat) (o : Int) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2» [.ptr b o]) w =
      (.ok (.ptr b (o + 32)), w) := by
  rw [run_2]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::getPayload() #2»
  xrun []

/-- `getPayloadOffset()` (Value.cpp 46-49): 32, from `Dummy`'s address and its payload's. -/
theorem spec_getPayloadOffset (n : Nat) (w : World) (hG : w.globals = G0) :
    exec (run ext (n + 2) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayloadOffset()» []) w =
      (.ok (.int 32), w) := by
  obtain ⟨g1, g2, g3, g4⟩ := lookups w hG
  replace hG := hG.symm
  rw [run_3]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::getPayloadOffset()»
  xrun [exec_gl_50, spec_getPayload]

/-- `getFromPayload(Payload)` (Value.cpp 51-55): the storage, 32 bytes before the payload. -/
theorem spec_getFromPayload (n : Nat) (w : World) (hG : w.globals = G0) (hw : 0 < w.mem.size) (b : Nat) (o : Int) (hb : b ≠ 0) :
    exec (run ext (n + 3) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getFromPayload(void *)» [.ptr b o]) w =
      (.ok (.ptr b (o + -32)), { w with
        mem := (w.mem.push (junk "Payload_0" (ptrCells (.ptr b o)))).push (junk "R_1" (ptrCells (.ptr b (o + -32)))) }) := by
  obtain ⟨g1, g2, g3, g4⟩ := lookups w hG
  replace hG := hG.symm
  rw [run_4]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::getFromPayload(void *)»
  xrun [spec_getPayloadOffset]

/-- `Retain()` (Value.cpp 57): `++RefCnt`. -/
theorem spec_Retain (n : Nat) (w : World) (s : Nat) (h0 : s ≠ 0) (hs : s < w.mem.size)
    (hl : (blk w.mem s).live = true) (hz : 4 ≤ (blk w.mem s).cells.size)
    (hd : (decode (cellsAt (blk w.mem s).cells 0 4)).isSome = true) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Retain()» [.ptr s 0]) w =
      (.ok .unit, { w with mem := w.mem.setIfInBounds s { blk w.mem s with cells := (setMany (blk w.mem s).cells 0
        (bytesOf 4 (((decode (cellsAt (blk w.mem s).cells 0 4)).getD 0 % 4294967296 + 1) % 4294967296))) } }) := by
  rw [run_5]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::Retain()»
  xrun []

/-- `isManuallyAlloc()` (Value.h): `IsManuallyAlloc`. -/
theorem spec_isManuallyAlloc (n : Nat) (w : World) (t : Nat) (h0 : t ≠ 0) (ht : t < w.mem.size)
    (hl : (blk w.mem t).live = true) (hz : 37 ≤ (blk w.mem t).cells.size)
    (hd : (decode (cellsAt (blk w.mem t).cells 36 1)).isSome = true) :
    exec (run ext (n + 1) Fn.«clang::Value::isManuallyAlloc()» [.ptr t 0]) w =
      (.ok (ofBool ((decode (cellsAt (blk w.mem t).cells 36 1)).getD 0 != 0)), w) := by
  rw [run_16]
  unfold «clang::Value::isManuallyAlloc()»
  xrun []

/-- `getKind()` (Value.h): `ValueKind`. -/
theorem spec_getKind (n : Nat) (w : World) (t : Nat) (h0 : t ≠ 0) (ht : t < w.mem.size)
    (hl : (blk w.mem t).live = true) (hz : 36 ≤ (blk w.mem t).cells.size)
    (hd : (decode (cellsAt (blk w.mem t).cells 32 4)).isSome = true) :
    exec (run ext (n + 1) Fn.«clang::Value::getKind()» [.ptr t 0]) w =
      (.ok (.int ((decode (cellsAt (blk w.mem t).cells 32 4)).getD 0 % 4294967296)), w) := by
  rw [run_17]
  unfold «clang::Value::getKind()»
  xrun []

/-- `getPtr()` (Value.cpp 228-231): asserts `ValueKind == K_PtrOrObj` (17), then `Data.m_Ptr`. -/
theorem spec_getPtr (n : Nat) (w : World) (t : Nat) (h0 : t ≠ 0) (ht : t < w.mem.size)
    (hl : (blk w.mem t).live = true) (hz : 48 ≤ (blk w.mem t).cells.size)
    (hk : decode (cellsAt (blk w.mem t).cells 32 4) = some 17) :
    exec (run ext (n + 1) Fn.«clang::Value::getPtr()» [.ptr t 0]) w =
      (.ok (ptrVal (cellsAt (blk w.mem t).cells 16 8)), w) := by
  rw [run_15]
  unfold «clang::Value::getPtr()»
  xrun []

/-- `setKind(K)` (Value.h). -/
theorem spec_setKind (n : Nat) (w : World) (hw : 0 < w.mem.size) (t : Nat) (k : Int) (h0 : t ≠ 0)
    (ht : t < w.mem.size) (hl : (blk w.mem t).live = true) (hz : 36 ≤ (blk w.mem t).cells.size)
    (hk0 : 0 ≤ k) (hk1 : k < 4294967296) :
    exec (run ext (n + 1) Fn.«clang::Value::setKind(Kind)» [.ptr t 0, .int k]) w =
      (.ok .unit, { w with mem := (w.mem.setIfInBounds t { blk w.mem t with
        cells := setMany (blk w.mem t).cells 32 (bytesOf 4 k) }).push (junk "K_0" (bytesOf 4 k)) }) := by
  rw [run_18]
  unfold «clang::Value::setKind(Kind)»
  xrun []

/-- `setPtr(Ptr)` (Value.h): `Data.m_Ptr = Ptr`. -/
theorem spec_setPtr (n : Nat) (w : World) (hw : 0 < w.mem.size) (t : Nat) (b : Nat) (o : Int) (h0 : t ≠ 0)
    (ht : t < w.mem.size) (hl : (blk w.mem t).live = true) (hz : 24 ≤ (blk w.mem t).cells.size) (hb : b ≠ 0) :
    exec (run ext (n + 1) Fn.«clang::Value::setPtr(void *)» [.ptr t 0, .ptr b o]) w =
      (.ok .unit, { w with mem := (w.mem.setIfInBounds t { blk w.mem t with
        cells := setMany (blk w.mem t).cells 16 (ptrCells (.ptr b o)) }).push (junk "Ptr_0" (ptrCells (.ptr b o))) }) := by
  rw [run_19]
  unfold «clang::Value::setPtr(void *)»
  xrun []

/-- `IsAlive()` (Value.cpp 76-78): the payload's first 8 bytes are not the canary's. -/
theorem spec_IsAlive (n : Nat) (w : World) (hG : w.globals = G0) (s : Nat) (h0 : s ≠ 0) (hs : s < w.mem.size)
    (hl : (blk w.mem s).live = true) (hz : 40 ≤ (blk w.mem s).cells.size)
    (hbytes : isBytes (cellsAt (blk w.mem s).cells 32 8) = true)
    (h3 : 3 < w.mem.size) (h3l : (blk w.mem 3).live = true) (h3z : 8 ≤ (blk w.mem 3).cells.size)
    (h3c : cellsAt (blk w.mem 3).cells 0 8 = canaryCells) :
    exec (run ext (n + 2) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()» [.ptr s 0]) w =
      (.ok (ofBool (!(bytesOfCells (cellsAt (blk w.mem s).cells 32 8) == ClangRepl.Value.canary))), w) := by
  obtain ⟨g1, g2, g3, g4⟩ := lookups w hG
  replace hG := hG.symm
  rw [run_7]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::IsAlive()»
  xrun [spec_getPayload2, exec_gl_14]


/-! ## `Release` -/

@[sx] theorem tdiv_natCast (m k : Nat) : (m : Int).tdiv k = ((m / k : Nat) : Int) := (Int.ofNat_tdiv m k).symm

/-- `Release`'s destructor calls: `Dtor(Payload + i * Stride)` for the first `k` elements. -/
@[sx] def dtorEv (d s st i : Nat) : Event := { what := "dtor", args := [.int d, .ptr s (32 + (i : Int) * st)] }
def dtorEvs (d s st k : Nat) : Array Event := ((List.range k).map (dtorEv d s st)).toArray

@[sx] theorem dtorEvs_zero (d s st : Nat) : dtorEvs d s st 0 = #[] := rfl
@[sx] theorem dtorEvs_succ (d s st k : Nat) : dtorEvs d s st (k + 1) = (dtorEvs d s st k).push (dtorEv d s st k) := by
  simp [dtorEvs, List.range_succ]

/-- `Release()` (Value.cpp 59-71), `RefCnt` above 1: `--RefCnt`. -/
theorem spec_Release_dec (n : Nat) (w : World) (hG : w.globals = G0) (s : Nat) (h0 : s ≠ 0) (hs : s < w.mem.size)
    (hl : (blk w.mem s).live = true) (hz : 32 ≤ (blk w.mem s).cells.size)
    (rc : Nat) (hrc : decode (cellsAt (blk w.mem s).cells 0 4) = some (rc : Int)) (h2 : 2 ≤ rc) (h3 : rc < 2 ^ 32) :
    exec (run ext (n + 3) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» [.ptr s 0]) w =
      (.ok .unit, { w with
        mem := w.mem.setIfInBounds s { blk w.mem s with cells := setMany (blk w.mem s).cells 0 (bytesOf 4 ((rc : Int) - 1)) } }) := by
  obtain ⟨g1, g2, g3, g4⟩ := lookups w hG
  replace hG := hG.symm
  rw [run_6]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::Release()»
  xrun []

/-- `Release()`, the last reference, no destructor: `RefCnt` 0, the block freed. -/
theorem spec_Release_free_null (n : Nat) (w : World) (hG : w.globals = G0) (s : Nat) (h0 : s ≠ 0) (hs : s < w.mem.size)
    (hl : (blk w.mem s).live = true) (hz : 32 ≤ (blk w.mem s).cells.size)
    (hrc : decode (cellsAt (blk w.mem s).cells 0 4) = some 1)
    (hdt : cellsAt (blk w.mem s).cells 8 8 = ptrCells (.ptr 0 0)) :
    exec (run ext (n + 3) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» [.ptr s 0]) w =
      (.ok .unit, { w with
        mem := w.mem.setIfInBounds s { blk w.mem s with cells := setMany (blk w.mem s).cells 0 (bytesOf 4 0), live := false } }) := by
  obtain ⟨g1, g2, g3, g4⟩ := lookups w hG
  replace hG := hG.symm
  rw [run_6]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::Release()»
  xrun []

/-- `Release()`, the last reference, a destructor, the canary intact (nothing constructed): freed,
no destructor call. -/
theorem spec_Release_free_dead (n : Nat) (w : World) (hG : w.globals = G0) (s : Nat) (h0 : s ≠ 0) (hs : s < w.mem.size)
    (hl : (blk w.mem s).live = true) (hz : 40 ≤ (blk w.mem s).cells.size)
    (hrc : decode (cellsAt (blk w.mem s).cells 0 4) = some 1)
    (d : Nat) (hdt : cellsAt (blk w.mem s).cells 8 8 = ptrCells (.fn (jitName d)))
    (hbytes : isBytes (cellsAt (blk w.mem s).cells 32 8) = true)
    (hdead : bytesOfCells (cellsAt (blk w.mem s).cells 32 8) = ClangRepl.Value.canary)
    (h3 : 3 < w.mem.size) (h3l : (blk w.mem 3).live = true) (h3z : 8 ≤ (blk w.mem 3).cells.size)
    (h3c : cellsAt (blk w.mem 3).cells 0 8 = canaryCells) (hs3 : s ≠ 3) :
    exec (run ext (n + 3) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» [.ptr s 0]) w =
      (.ok .unit, { w with
        mem := w.mem.setIfInBounds s { blk w.mem s with cells := setMany (blk w.mem s).cells 0 (bytesOf 4 0), live := false } }) := by
  obtain ⟨g1, g2, g3, g4⟩ := lookups w hG
  replace hG := hG.symm
  rw [run_6]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::Release()»
  xrun [spec_IsAlive]

set_option maxHeartbeats 1000000 in
/-- `Release()`, the last reference, a destructor, an object constructed: `Dtor` on each element,
`Stride` apart, then freed. -/
theorem spec_Release_dtors (n : Nat) (w : World) (hG : w.globals = G0) (s : Nat) (h0 : s ≠ 0)
    (hs : s < w.mem.size) (hl : (blk w.mem s).live = true) (hz : 40 ≤ (blk w.mem s).cells.size)
    (hrc : decode (cellsAt (blk w.mem s).cells 0 4) = some 1)
    (d : Nat) (hd : d < 10) (hdt : cellsAt (blk w.mem s).cells 8 8 = ptrCells (.fn (jitName d)))
    (hbytes : isBytes (cellsAt (blk w.mem s).cells 32 8) = true)
    (halive : (bytesOfCells (cellsAt (blk w.mem s).cells 32 8) == ClangRepl.Value.canary) = false)
    (a : Nat) (ha : a < 2 ^ 63) (hasz : decode (cellsAt (blk w.mem s).cells 16 8) = some (a : Int))
    (e : Nat) (he : 1 ≤ e) (he2 : e < 2 ^ 63) (hel : decode (cellsAt (blk w.mem s).cells 24 8) = some (e : Int)) (hf : e + 3 ≤ n)
    (st : Nat) (hst : a / e = st) (hmul : e * st ≤ a)
    (h3 : 3 < w.mem.size) (h3l : (blk w.mem 3).live = true) (h3z : 8 ≤ (blk w.mem 3).cells.size)
    (h3c : cellsAt (blk w.mem 3).cells 0 8 = canaryCells) (hs3 : s ≠ 3) :
    exec (run ext (n + 3) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::Release()» [.ptr s 0]) w =
      (.ok .unit, { w with
        mem := ((w.mem.setIfInBounds s { blk w.mem s with cells := setMany (blk w.mem s).cells 0 (bytesOf 4 0), live := false }).push
          (junk "Stride_0" (bytesOf 8 st))).push (junk "Idx_1" (bytesOf 8 e)),
        events := w.events ++ dtorEvs d s st e }) := by
  have hsta : st ≤ a := hst ▸ Nat.div_le_self a e
  obtain ⟨g1, g2, g3, g4⟩ := lookups w hG
  replace hG := hG.symm
  rw [run_6]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::Release()»
  xrun [spec_IsAlive]
  rw [exec_loop_from (F := fun W i => { W with
      mem := W.mem.setIfInBounds (w.mem.size + 1) { cells := (bytesOf 8 i).toArray, what := "Idx_1" },
      events := W.events ++ dtorEvs d s st i })
    (B := fun W i => { W with
      mem := W.mem.setIfInBounds (w.mem.size + 1) { cells := (bytesOf 8 i).toArray, what := "Idx_1" },
      events := (W.events ++ dtorEvs d s st i).push (dtorEv d s st i) })
    (e := e)]
  · xrun [dtorEvs_zero]
  · intro i hi
    xrun []
  · intro i hi
    have hmi : (i : Int) * st ≤ a := by
      have : i * st ≤ e * st := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast (by omega : i * st ≤ a)
    have hm0 : 0 ≤ (i : Int) * st := Int.mul_nonneg (by omega) (by omega)
    xrun [spec_getPayload, exec_run_jit]
  · intro i hi
    xrun []
  · omega
  · xrun [dtorEvs_zero]

theorem spec_ValueStorage (n : Nat) (w : World) (hw : 0 < w.mem.size) (p : Nat) (hp0 : p ≠ 0) (hp : p < w.mem.size)
    (hl : (blk w.mem p).live = true) (hz : 32 ≤ (blk w.mem p).cells.size)
    (dt : Val) (hdt : ptrVal (ptrCells dt) = dt) (a e : Nat) (ha : a < 2 ^ 63) (he : e < 2 ^ 63) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::ValueStorage(void *, size_t, size_t)»
      [.ptr p 0, dt, .int a, .int e]) w =
      (.ok .unit, { w with
        mem := (((w.mem.setIfInBounds p { blk w.mem p with cells := setMany (setMany (setMany (setMany (blk w.mem p).cells
          0 (bytesOf 4 1)) 8 (ptrCells dt)) 16 (bytesOf 8 a)) 24 (bytesOf 8 e) }).push (junk "DtorF_0" (ptrCells dt))).push
          (junk "AllocSize_1" (bytesOf 8 a))).push (junk "ElementsNum_2" (bytesOf 8 e)) }) := by
  rw [run_8]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::ValueStorage(void *, size_t, size_t)»
  xrun []

/-- A new storage: `RefCnt` 1, the destructor, the sizes, the canary over the payload's first 8 bytes. -/
def newStorage (dt : Val) (a e : Nat) : SC :=
  { rc := bytesOf 4 1, pad := List.replicate 4 .undef, dtor := ptrCells dt, asz := bytesOf 8 a, elems := bytesOf 8 e,
    payload := canaryCells ++ (List.replicate a .undef).drop 8 }

/-- The heap after `CreatePayload`: its parameters' and locals' blocks, freed, and the new block. -/
def cpMem (m : Array Block) (dt : Val) (a a' e : Nat) : Array Block :=
  ((((((((m.push (junk "DtorF_0" (ptrCells dt))).push (junk "AllocSize_1" (bytesOf 8 a'))).push
    (junk "ElementsSize_2" (bytesOf 8 e))).push (junk "Buf_3" (ptrCells (.ptr (m.size + 1 + 1 + 1 + 1) 0)))).push
    { cells := (newStorage dt a e).arr, what := "new[]" }).push (junk "VS_4" (ptrCells (.ptr (m.size + 1 + 1 + 1 + 1) 0)))).push
    (junk "DtorF_0" (ptrCells dt))).push (junk "AllocSize_1" (bytesOf 8 a))).push (junk "ElementsNum_2" (bytesOf 8 e))

set_option maxHeartbeats 1000000 in
/-- `CreatePayload(DtorF, AllocSize, ElementsNum)` (Value.cpp 32-41), `AllocSize` at least 8: a new
block of `32 + AllocSize` bytes, its header written, the canary over the payload; the payload's
address. -/
theorem spec_CreatePayload (n : Nat) (w : World) (hG : w.globals = G0) (hw : 3 < w.mem.size)
    (dt : Val) (hdt : ptrVal (ptrCells dt) = dt) (a e : Nat) (ha : a < 2 ^ 62) (ha8 : 8 ≤ a) (he : e < 2 ^ 63)
    (h3l : (blk w.mem 3).live = true) (h3z : 8 ≤ (blk w.mem 3).cells.size)
    (h3c : cellsAt (blk w.mem 3).cells 0 8 = canaryCells) :
    exec (run ext (n + 3) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::CreatePayload(void *, size_t, size_t)»
      [dt, .int a, .int e]) w =
      (.ok (.ptr (w.mem.size + 1 + 1 + 1 + 1) 32), { w with mem := cpMem w.mem dt a a e }) := by
  obtain ⟨g1, g2, g3, g4⟩ := lookups w hG
  replace hG := hG.symm
  rw [run_0]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::CreatePayload(void *, size_t, size_t)»
  xrun [spec_getPayloadOffset, spec_getPayload, exec_gl_14, spec_ValueStorage]
  simp only [cpMem, newStorage, junk_eq]

theorem replicate40 : Array.replicate 40 Cell.undef = (SC.undef 8).arr := nrfl rfl

theorem cast8 : ((8 : Nat) : Int) = 8 := nrfl rfl

/-- `spec_ValueStorage` at the literal size 8. -/
theorem spec_ValueStorage8 (n : Nat) (w : World) (hw : 0 < w.mem.size) (p : Nat) (hp0 : p ≠ 0) (hp : p < w.mem.size)
    (hl : (blk w.mem p).live = true) (hz : 32 ≤ (blk w.mem p).cells.size)
    (dt : Val) (hdt : ptrVal (ptrCells dt) = dt) (e : Nat) (he : e < 2 ^ 63) :
    exec (run ext (n + 1) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::ValueStorage(void *, size_t, size_t)»
      [.ptr p 0, dt, .int 8, .int e]) w =
      (.ok .unit, { w with
        mem := (((w.mem.setIfInBounds p { blk w.mem p with cells := setMany (setMany (setMany (setMany (blk w.mem p).cells
          0 (bytesOf 4 1)) 8 (ptrCells dt)) 16 (bytesOf 8 8)) 24 (bytesOf 8 e) }).push (junk "DtorF_0" (ptrCells dt))).push
          (junk "AllocSize_1" (bytesOf 8 8))).push (junk "ElementsNum_2" (bytesOf 8 e)) }) := by
  have := spec_ValueStorage n w hw p hp0 hp hl hz dt hdt 8 e (by decide) he
  simpa using this

set_option maxHeartbeats 1000000 in
/-- `CreatePayload` with `AllocSize` under 8: raised to 8 (Value.cpp 35-36). -/
theorem spec_CreatePayload_small (n : Nat) (w : World) (hG : w.globals = G0) (hw : 3 < w.mem.size)
    (dt : Val) (hdt : ptrVal (ptrCells dt) = dt) (a e : Nat) (ha8 : a < 8) (he : e < 2 ^ 63)
    (h3l : (blk w.mem 3).live = true) (h3z : 8 ≤ (blk w.mem 3).cells.size)
    (h3c : cellsAt (blk w.mem 3).cells 0 8 = canaryCells) :
    exec (run ext (n + 3) Fn.«Value.cpp:(anonymous namespace)::ValueStorage::CreatePayload(void *, size_t, size_t)»
      [dt, .int a, .int e]) w =
      (.ok (.ptr (w.mem.size + 1 + 1 + 1 + 1) 32), { w with mem := cpMem w.mem dt 8 8 e }) := by
  obtain ⟨g1, g2, g3, g4⟩ := lookups w hG
  replace hG := hG.symm
  rw [run_0]
  unfold «Value.cpp:(anonymous namespace)::ValueStorage::CreatePayload(void *, size_t, size_t)»
  xrun [spec_getPayloadOffset, spec_getPayload, exec_gl_14, spec_ValueStorage8]
  rw [replicate40]
  simp (disch := sdisch) only [sx, sxc, sxd, cpMem, newStorage, junk_eq, cast8]

end Diff.Sim
