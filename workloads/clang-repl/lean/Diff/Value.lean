import Gen.Run
import ClangRepl.Value
import Determinismo

/-!
# The generated Value.cpp against the hand replica

The hand replica (`ClangRepl.Value`) says what `Value`'s reference counting does: a machine of
slots and storages. The generated code (`Gen`, from Value.cpp and Value.h by cpp2lean) is the C++
itself, on a byte-level heap. This runs the same operation on both and compares them after every
operation, field by field:

- each slot: constructed or not; if constructed, `IsManuallyAlloc`, and the storage it points to
  (the `k`-th storage made on one side is the `k`-th on the other);
- each storage: its `RefCnt` while live, freed or not;
- the destructor calls, in order, with the offset each runs at (from the payload's start);
- a use after free: an event in the hand replica, a fault (an access to a freed block) in the
  generated code; both must happen at the same operation.

The relation compared is the simulation a refinement proof would carry. A search over every
sequence of operations up to a length checks it.
-/

namespace Diff

deriving instance Inhabited for ClangRepl.Value.Block

open Cpp Gen

/-- The destructors the JIT compiled, as function pointers: `jitDtor k` is the `k`-th. -/
def jitDtors : List String :=
  ["jit:dtor0", "jit:dtor1", "jit:dtor2", "jit:dtor3", "jit:dtor4", "jit:dtor5", "jit:dtor6", "jit:dtor7",
   "jit:dtor8", "jit:dtor9"]

def jitDtor (k : Nat) : Val := .fn (jitDtors.getD k "jit:dtor?")

/-- Models of what Value.cpp calls outside the translated code. Calling a destructor the JIT
compiled records the call: `dtor`, with its number and the address it ran at. -/
def ext (_callName : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  match name, args with
  | "memcpy", [d, s, n] => memcpy d s (← n.toInt).toNat; pure d
  | "memcmp", [a, b, n] => pure (.int (← memcmp a b (← n.toInt).toNat))
  | "__assert_fail", _ => fault "assertion failed"
  | _, _ =>
    match jitDtors.idxOf? name with
    | some k => do event "dtor" (.int k :: args); pure .unit
    | none => fault s!"external function without a model: {name}"

/-- Calls nest at most this deep (Value's deepest chain is a few calls). -/
def fuel : Nat := 64

def callN (name : String) (args : List Val) : M Val := run ext fuel (Fn.ofName name) args

def mCopyCtor := "_ZN5clang5ValueC1ERKS0_"
def mMoveCtor := "_ZN5clang5ValueC1EOS0_"
def mCopyAssign := "_ZN5clang5ValueaSERKS0_"
def mMoveAssign := "_ZN5clang5ValueaSEOS0_"
def mClear := "_ZN5clang5Value5clearEv"
def mDtor := "_ZN5clang5ValueD1Ev"
def mGetPtr := "_ZNK5clang5Value6getPtrEv"
def mSetPtr := "_ZN5clang5Value6setPtrEPv"
def mSetKind := "_ZN5clang5Value7setKindENS0_4KindE"
def mGetKind := "_ZNK5clang5Value7getKindEv"
def mIsManual := "_ZNK5clang5Value15isManuallyAllocEv"
def mCreatePayload := "clang/lib/Interpreter/Value.cpp:_ZN12_GLOBAL__N_112ValueStorage13CreatePayloadEPvmm"

/-- `sizeof(Value)`, and where `IsManuallyAlloc` is (from the layout Clang computed). -/
def valueSize : Nat := 48
def offManual : Int := 36
/-- `ValueStorage::getPayloadOffset()`. -/
def payloadOffset : Int := 32

/-- The C++ side: the slots' blocks, which are constructed, and the storages made so far. -/
structure CSide where
  slots : Array Val
  live : Array Bool
  storages : Array Nat := #[]
  deriving Inhabited

def blockOf : Val → Option Nat
  | .ptr b _ => some b
  | _ => none

/-- One hand operation on the generated code. Operations the hand replica ignores (constructing
over a live value, using an empty slot) are not run. -/
def op (s : CSide) : ClangRepl.Value.Op → M CSide
  | .create i alloc dtor size n => do
    if h : i < s.slots.size then
      if s.live[i]! then return s
      let v := s.slots[i]
      memset v 0 valueSize
      let _ ← callN mClear [v]
      let kUnspec ← callN mGetKind [v]
      let mut s := { s with live := s.live.set! i true }
      if alloc then
        let dt : Val := match dtor with | some d => jitDtor d | none => Val.null
        let p ← callN mCreatePayload [dt, .int size, .int n]
        store (← ptrAdd v offManual) .bool (.int 1)
        let _ ← callN mSetPtr [v, p]
        let _ ← callN mSetKind [v, .int ((← kUnspec.toInt) - 1)]
        if let some b := blockOf p then s := { s with storages := s.storages.push b }
      else
        let _ ← callN mSetKind [v, .int 0]
      return s
    else return s
  | .construct i bytes => do
    if i < s.slots.size && s.live[i]! then
      let v := s.slots[i]!
      if ← truthy (← callN mIsManual [v]) then
        let p ← callN mGetPtr [v]
        for (k, x) in bytes do
          store (← ptrAdd p k) (.int 1 false) (.int x.toNat)
    return s
  | .copyCtor i j => do
    if i < s.slots.size && j < s.slots.size && !s.live[i]! && s.live[j]! then
      let _ ← callN mCopyCtor [s.slots[i]!, s.slots[j]!]
      return { s with live := s.live.set! i true }
    return s
  | .moveCtor i j => do
    if i < s.slots.size && j < s.slots.size && i != j && !s.live[i]! && s.live[j]! then
      let _ ← callN mMoveCtor [s.slots[i]!, s.slots[j]!]
      return { s with live := s.live.set! i true }
    return s
  | .copyAssign i j => do
    if i < s.slots.size && j < s.slots.size && s.live[i]! && s.live[j]! then
      let _ ← callN mCopyAssign [s.slots[i]!, s.slots[j]!]
    return s
  | .moveAssign i j => do
    if i < s.slots.size && j < s.slots.size && s.live[i]! && s.live[j]! then
      let _ ← callN mMoveAssign [s.slots[i]!, s.slots[j]!]
    return s
  | .clear i => do
    if i < s.slots.size && s.live[i]! then
      let _ ← callN mClear [s.slots[i]!]
    return s
  | .destroy i => do
    if i < s.slots.size && s.live[i]! then
      let _ ← callN mDtor [s.slots[i]!]
      return { s with live := s.live.set! i false }
    return s

/-- `n` slots: blocks for `Value` objects, none constructed. -/
def start (n : Nat) : M CSide := do
  let mut slots := #[]
  for k in [0:n] do
    slots := slots.push (← alloc valueSize s!"slot {k}")
  pure { slots, live := Array.replicate n false }

/-- The hand replica's destructor events, as (dtor, storage number, offset in the payload). -/
def handDtors (m : ClangRepl.Value.M) : List (Nat × Nat × Nat) :=
  m.events.filterMap fun
    | .dtorCall d b off => some (d, b, off)
    | _ => none

def handUAF (m : ClangRepl.Value.M) : Bool := m.events.any ClangRepl.Value.Event.isUAF

/-- The generated side's destructor events, in the same terms. -/
def genDtors (w : World) (c : CSide) : List (Nat × Nat × Nat) :=
  w.events.toList.filterMap fun e =>
    match e.args with
    | [.int d, .ptr b off] =>
      match c.storages.idxOf? b with
      | some k => some (d.toNat, k, (off - payloadOffset).toNat)
      | none => some (d.toNat, 1000000 + b, off.toNat)
    | _ => none

/-- Read the generated state as the hand replica's terms, and compare. -/
def compare (m : ClangRepl.Value.M) (c : CSide) : M (Option String) := do
  let w ← get
  -- slots
  for i in [0:c.slots.size] do
    let hs := ClangRepl.Value.slot m i
    match hs, c.live[i]! with
    | none, false => pure ()
    | some hv, true =>
      let v := c.slots[i]!
      let manual ← truthy (← callN mIsManual [v])
      if manual != hv.manual then return some s!"slot {i}: IsManuallyAlloc {manual}, hand {hv.manual}"
      if manual then
        let p ← callN mGetPtr [v]
        match blockOf p with
        | some b =>
          if c.storages.idxOf? b != some hv.ptr then
            return some s!"slot {i}: storage block {b}, hand storage {hv.ptr}"
        | none => return some s!"slot {i}: pointer {repr p}"
    | _, _ => return some s!"slot {i}: constructed {c.live[i]!}, hand {hs.isSome}"
  -- storages
  if c.storages.size != m.heap.length then return some s!"{c.storages.size} storages, hand {m.heap.length}"
  for k in [0:c.storages.size] do
    let b := c.storages[k]!
    let hb := m.heap[k]!
    let live := (w.mem[b]?.map (·.live)).getD false
    if live == hb.freed then return some s!"storage {k}: live {live}, hand freed {hb.freed}"
    if live then
      let rc ← load (.ptr b 0) (.int 4 false)
      if (← rc.toInt) != hb.refCnt then return some s!"storage {k}: RefCnt {repr rc}, hand {hb.refCnt}"
  -- destructor calls
  let gd := genDtors w c
  if gd != handDtors m then return some s!"destructor calls {gd}, hand {handDtors m}"
  pure none

/-- Both sides through a list of operations, compared after each. `none`: they agree throughout
(up to a use after free, which both must reach at the same operation). -/
def diff (nslots : Nat) (ops : List ClangRepl.Value.Op) : Option String := Id.run do
  let init : M (CSide × ClangRepl.Value.M) := do pure (← start nslots, ClangRepl.Value.empty nslots)
  let ((r : Except Sig (CSide × ClangRepl.Value.M)), w0) := (init.run).run {}
  let .ok (c0, m0) := r | return some "start failed"
  let mut c := c0
  let mut m := m0
  let mut w := w0
  let mut k := 0
  for o in ops do
    k := k + 1
    let m' := ClangRepl.Value.step m o
    let (r, w') := ((op c o).run).run w
    let uafH := handUAF m' && !handUAF m
    match r with
    | .error (.fault msg) =>
      if uafH then return none   -- both reach the use after free here
      return some s!"op {k} ({repr o}): the C++ faults ({msg}), the hand replica does not"
    | .error e => return some s!"op {k}: {repr e}"
    | .ok c' =>
      if uafH then return some s!"op {k} ({repr o}): use after free in the hand replica, the C++ runs on"
      let (r2, _) := ((compare m' c').run).run w'
      match r2 with
      | .ok (some d) => return some s!"op {k} ({repr o}): {d}"
      | .ok none => pure ()
      | .error e => return some s!"op {k}: comparing: {repr e}"
      c := c'
      m := m'
      w := w'
  none


/-! ## Kernel-checked generated/hand agreement on canonical sequences

`diff` is an executable checker; these theorems kernel-evaluate it for the canonical
operation sequences, so the generated `Value` code and the hand replica are proved to agree
(including the self copy-assignment fault) rather than merely run. -/

theorem value_diff_nil :
    diff 2 [] = none := by
  decide +kernel

theorem value_diff_create_destroy :
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .destroy 0] = none := by
  decide +kernel

theorem value_diff_copy_destroy :
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyCtor 1 0,
      .destroy 0, .destroy 1] = none := by
  decide +kernel

theorem value_diff_small_array :
    diff 2 [.create 0 true (some 7) 2 2, .construct 0 [(0, 1), (1, 2)],
      .destroy 0] = none := by
  decide +kernel

theorem value_diff_self_copy_assign :
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)],
      .copyAssign 0 0] = none := by
  decide +kernel

theorem value_diff_move_destroy :
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .moveCtor 1 0,
      .destroy 0, .destroy 1] = none := by
  decide +kernel

theorem value_diff_clear :
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .clear 0,
      .destroy 0] = none := by
  decide +kernel

theorem value_diff_copy_assign :
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)],
      .create 1 true (some 2) 8 1, .construct 1 [(0, 2)],
      .copyAssign 0 1, .destroy 0, .destroy 1] = none := by
  decide +kernel

theorem value_diff_move_assign :
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)],
      .create 1 true (some 2) 8 1, .construct 1 [(0, 2)],
      .moveAssign 0 1, .destroy 0, .destroy 1] = none := by
  decide +kernel

theorem value_diff_release_three_dtor :
    diff 2 [.create 0 true (some 8) 24 3,
      .construct 0 [(0, 1), (8, 2), (16, 3)], .destroy 0] = none := by
  decide +kernel

theorem value_diff_release_one_dtor :
    diff 2 [.create 0 true (some 7) 8 1, .construct 0 [(0, 1)], .destroy 0] = none := by
  decide +kernel

theorem value_diff_release_one_no_dtor :
    diff 2 [.create 0 true none 8 1, .construct 0 [(0, 1)], .destroy 0] = none := by
  decide +kernel

theorem value_diff_builtin_clear :
    diff 2 [.create 0 false none 0 1, .clear 0, .destroy 0] = none := by
  decide +kernel

end Diff
