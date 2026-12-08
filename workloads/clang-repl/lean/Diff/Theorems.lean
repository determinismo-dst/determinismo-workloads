import Diff.Value

/-!
# Theorems about the translated Value.cpp

The hand replica's theorems about `Value` (`ClangRepl.Value`), proved again, this time about the
code cpp2lean generated from Value.cpp and Value.h: the program Clang compiles, on a byte-level
heap, not a reading of it. Each is checked by Lean's kernel evaluating the generated functions
(`decide +kernel`: no compiled code is trusted, no `native_decide`).

A value is made the way `Value(In, Ty)` makes one for an object (Value.cpp 150-163):
`IsManuallyAlloc = true`, `setPtr(ValueStorage::CreatePayload(Dtor, AllocSize, Elements))`. The
JIT's work (constructing the object) is writing its bytes; a destructor the JIT compiled is a
function pointer whose calls are recorded. Everything else is the translated C++.
-/

namespace Diff

open Cpp Gen

/-- What the generated code does on a list of operations: the fault that stopped it (if any),
and the destructor calls as (destructor, storage, offset in the payload). -/
def scenario (ops : List ClangRepl.Value.Op) : Option String × List (Nat × Nat × Nat) :=
  let go : M CSide := do
    let mut c ← start 2
    for o in ops do
      c ← op fuel c o
    pure c
  match (go.run).run {} with
  | (.ok c, w) => (none, genDtors w c)
  | (.error (.fault m), _) => (some m, [])
  | (.error _, _) => (some "stopped", [])

/-- A storage's `RefCnt` after the operations, read from the generated heap. -/
def refCnt (ops : List ClangRepl.Value.Op) (k : Nat) : Option Int :=
  let go : M Int := do
    let mut c ← start 2
    for o in ops do
      c ← op fuel c o
    (← load (.ptr c.storages[k]! 0) (.int 4 false)).toInt
  match ((go.run).run {}).1 with
  | .ok n => some n
  | .error _ => none

/-- A byte of a storage's payload after the operations. -/
def payloadByte (ops : List ClangRepl.Value.Op) (k : Nat) (off : Int) : Option Int :=
  let go : M Int := do
    let mut c ← start 2
    for o in ops do
      c ← op fuel c o
    (← load (.ptr c.storages[k]! (payloadOffset + off)) (.int 1 false)).toInt
  match ((go.run).run {}).1 with
  | .ok n => some n
  | .error _ => none

/-- An object that writes its first byte is destroyed once, at offset 0 of the payload. The hand
replica's `object_destroyed`. -/
theorem gen_object_destroyed :
    scenario [.create 0 true (some 7) 8 1, .construct 0 [(0, 1)], .destroy 0] = (none, [(7, 0, 0)]) := by
  decide +kernel

/-- **C8 in the translated code**: an object whose construction writes no byte is never
destroyed (`IsAlive`, Value.cpp 76-78, finds the canary intact). The hand replica's
`empty_class_not_destroyed`. -/
theorem gen_empty_class_not_destroyed :
    scenario [.create 0 true (some 7) 1 1, .destroy 0] = (none, []) := by
  decide +kernel

/-- **C9 in the translated code**: an object whose bytes are the canary's is never destroyed. -/
theorem gen_canary_object_not_destroyed :
    scenario [.create 0 true (some 7) 8 1,
      .construct 0 [(0, 0x4c), (1, 0x37), (2, 0xad), (3, 0x8f), (4, 0x2d), (5, 0x23), (6, 0x95), (7, 0x91)],
      .destroy 0] = (none, []) := by
  decide +kernel

/-- **C10 in the translated code**: two one-byte objects are destroyed at offsets 0 and 4
(`CreatePayload` raised `AllocSize` to 8, `Release` steps by `AllocSize / Elements`). -/
theorem gen_small_array_wrong_offsets :
    scenario [.create 0 true (some 7) 2 2, .construct 0 [(0, 1), (1, 2)], .destroy 0] =
      (none, [(7, 0, 0), (7, 0, 4)]) := by
  decide +kernel

/-- And offset 4 holds the canary's fifth byte, 45 (`0x2d`): what the second destructor sees. -/
theorem gen_small_array_second_reads_canary :
    payloadByte [.create 0 true (some 7) 2 2, .construct 0 [(0, 1), (1, 2)]] 0 4 = some 45 := by
  decide +kernel

/-- A copy raises the count to 2. -/
theorem gen_copy_counts : refCnt [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyCtor 1 0] 0 = some 2 := by
  decide +kernel

/-- A storage shared by a copy is destroyed when its last owner goes, not before. -/
theorem gen_shared_storage_destroyed_last :
    scenario [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyCtor 1 0, .destroy 0] = (none, []) ∧
    scenario [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyCtor 1 0, .destroy 0, .destroy 1] =
      (none, [(1, 0, 0)]) := by
  decide +kernel

/-- A move assignment releases the old storage and takes the other's; the moved-from value owns
nothing. A self move assignment does nothing (its `this != &RHS` test, Value.cpp 203). -/
theorem gen_move_assign :
    scenario [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .create 1 true (some 2) 8 1,
      .construct 1 [(0, 1)], .moveAssign 0 1, .destroy 0, .destroy 1] = (none, [(1, 0, 0), (2, 1, 0)]) ∧
    scenario [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .moveAssign 0 0, .destroy 0] =
      (none, [(1, 0, 0)]) := by
  decide +kernel

/-- **C12 in the translated code**: a self copy-assignment of a value that solely owns its
storage reads freed memory. `operator=(const Value &)` (Value.cpp 186-200) releases (the count
reaches 0, the destructor runs, `delete[]`), then `Retain` loads the count from the freed block.
The hand replica's `self_copy_assign_uaf`. -/
theorem gen_self_copy_assign_uaf :
    scenario [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyAssign 0 0] =
      (some "load: block 14 (new[]) already freed", []) := by
  decide +kernel

/-- The hand replica and the generated code agree, state for state, on these sequences
(`Diff.diff`: slots, `IsManuallyAlloc`, storages, counts, frees, destructor calls, and the use
after free at the same operation). The search in `DiffMain` checks every sequence up to a length. -/
theorem gen_refines_cases :
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .destroy 0] = none ∧
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyCtor 1 0, .destroy 0, .destroy 1] = none ∧
    diff 2 [.create 0 true (some 7) 2 2, .construct 0 [(0, 1), (1, 2)], .destroy 0] = none ∧
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyAssign 0 0] = none := by
  decide +kernel

end Diff
