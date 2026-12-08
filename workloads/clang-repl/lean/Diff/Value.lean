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

/-- Calls nest at most this deep, and a loop runs at most this many times: the bound the
translation puts on recursion and loops (`Cpp.loop`). Enough for Value's calls and for arrays of
up to 50 elements; the refinement theorem (`Diff.Sim.refines`) holds for any bound that covers
the arrays in the sequence. -/
def fuel : Nat := 64

def callN (F : Nat) (f : Fn) (args : List Val) : M Val := run ext F f args

def mCopyCtor : Fn := Fn.«clang::Value::Value(const Value &)»
def mMoveCtor : Fn := Fn.«clang::Value::Value(Value &&)»
def mCopyAssign : Fn := Fn.«clang::Value::operator=(const Value &)»
def mMoveAssign : Fn := Fn.«clang::Value::operator=(Value &&)»
def mClear : Fn := Fn.«clang::Value::clear()»
def mDtor : Fn := Fn.«clang::Value::~Value()»
def mGetPtr : Fn := Fn.«clang::Value::getPtr()»
def mSetPtr : Fn := Fn.«clang::Value::setPtr(void *)»
def mSetKind : Fn := Fn.«clang::Value::setKind(Kind)»
def mGetKind : Fn := Fn.«clang::Value::getKind()»
def mIsManual : Fn := Fn.«clang::Value::isManuallyAlloc()»
def mCreatePayload : Fn := Fn.«Value.cpp:(anonymous namespace)::ValueStorage::CreatePayload(void *, size_t, size_t)»
def mGetPayloadOffset : Fn := Fn.«Value.cpp:(anonymous namespace)::ValueStorage::getPayloadOffset()»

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
def op (F : Nat) (s : CSide) : ClangRepl.Value.Op → M CSide
  | .create i alloc dtor size n => do
    if h : i < s.slots.size then
      if s.live[i]! then return s
      let v := s.slots[i]
      memset v 0 valueSize
      let _ ← callN F mClear [v]
      let kUnspec ← callN F mGetKind [v]
      let mut s := { s with live := s.live.set! i true }
      if alloc then
        let dt : Val := match dtor with | some d => jitDtor d | none => Val.null
        let p ← callN F mCreatePayload [dt, .int size, .int n]
        store (← ptrAdd v offManual) .bool (.int 1)
        let _ ← callN F mSetPtr [v, p]
        let _ ← callN F mSetKind [v, .int ((← kUnspec.toInt) - 1)]
        if let some b := blockOf p then s := { s with storages := s.storages.push b }
      else
        let _ ← callN F mSetKind [v, .int 0]
      return s
    else return s
  | .construct i bytes => do
    if i < s.slots.size && s.live[i]! then
      let v := s.slots[i]!
      if ← truthy (← callN F mIsManual [v]) then
        let p ← callN F mGetPtr [v]
        for (k, x) in bytes do
          store (← ptrAdd p k) (.int 1 false) (.int x.toNat)
    return s
  | .copyCtor i j => do
    if i < s.slots.size && j < s.slots.size && !s.live[i]! && s.live[j]! then
      let _ ← callN F mCopyCtor [s.slots[i]!, s.slots[j]!]
      return { s with live := s.live.set! i true }
    return s
  | .moveCtor i j => do
    if i < s.slots.size && j < s.slots.size && i != j && !s.live[i]! && s.live[j]! then
      let _ ← callN F mMoveCtor [s.slots[i]!, s.slots[j]!]
      return { s with live := s.live.set! i true }
    return s
  | .copyAssign i j => do
    if i < s.slots.size && j < s.slots.size && s.live[i]! && s.live[j]! then
      let _ ← callN F mCopyAssign [s.slots[i]!, s.slots[j]!]
    return s
  | .moveAssign i j => do
    if i < s.slots.size && j < s.slots.size && s.live[i]! && s.live[j]! then
      let _ ← callN F mMoveAssign [s.slots[i]!, s.slots[j]!]
    return s
  | .clear i => do
    if i < s.slots.size && s.live[i]! then
      let _ ← callN F mClear [s.slots[i]!]
    return s
  | .destroy i => do
    if i < s.slots.size && s.live[i]! then
      let _ ← callN F mDtor [s.slots[i]!]
      return { s with live := s.live.set! i false }
    return s

/-- What exists before the first `Value`: the two string literals `Release`'s assertions use and
the canary (in the binary's read-only data from the start), and `getPayloadOffset`'s `Dummy` (a
function-local static, made by the first call). Made with a fuel of its own. -/
def prelude : M Unit := do
  let _ ← strLit "Can't release if reference count is already zero"
  let _ ← strLit "We at least should have 1 element in Value"
  let _ ← gl_14 (run ext 16) 16
  let _ ← callN 16 mGetPayloadOffset []

/-- `n` slots: blocks for `Value` objects, none constructed, after the prelude. -/
def start (n : Nat) : M CSide := do
  prelude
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

/-- The first of these checks that finds a difference. -/
def firstDiff : List (M (Option String)) → M (Option String)
  | [] => pure none
  | x :: xs => do
    match ← x with
    | some d => pure (some d)
    | none => firstDiff xs

/-- Slot `i`, read through the C++ accessors, against the hand replica's. -/
def compareSlot (F : Nat) (m : ClangRepl.Value.M) (c : CSide) (i : Nat) : M (Option String) := do
  let hs := ClangRepl.Value.slot m i
  match hs, c.live[i]! with
  | none, false => pure none
  | some hv, true =>
    let v := c.slots[i]!
    let manual ← truthy (← callN F mIsManual [v])
    if manual != hv.manual then return some s!"slot {i}: IsManuallyAlloc {manual}, hand {hv.manual}"
    if manual then
      let p ← callN F mGetPtr [v]
      match blockOf p with
      | some b =>
        if c.storages.idxOf? b != some hv.ptr then
          return some s!"slot {i}: storage block {b}, hand storage {hv.ptr}"
      | none => return some s!"slot {i}: pointer {repr p}"
    pure none
  | _, _ => pure (some s!"slot {i}: constructed {c.live[i]!}, hand {hs.isSome}")

/-- Storage `k`: freed or not, and its `RefCnt` while live. `w` is the world before the slots
were read (reading them changes no block). -/
def compareStorage (m : ClangRepl.Value.M) (c : CSide) (w : World) (k : Nat) : M (Option String) := do
  let b := c.storages[k]!
  let hb := m.heap[k]!
  let live := (w.mem[b]?.map (·.live)).getD false
  if live == hb.freed then return some s!"storage {k}: live {live}, hand freed {hb.freed}"
  if live then
    let rc ← load (.ptr b 0) (.int 4 false)
    if (← rc.toInt) != hb.refCnt then return some s!"storage {k}: RefCnt {repr rc}, hand {hb.refCnt}"
  pure none

/-- Read the generated state as the hand replica's terms, and compare. -/
def compare (F : Nat) (m : ClangRepl.Value.M) (c : CSide) : M (Option String) := do
  let w ← get
  if let some d ← firstDiff ((List.range c.slots.size).map (compareSlot F m c)) then return some d
  if c.storages.size != m.heap.length then return some s!"{c.storages.size} storages, hand {m.heap.length}"
  if let some d ← firstDiff ((List.range c.storages.size).map (compareStorage m c w)) then return some d
  let gd := genDtors w c
  if gd != handDtors m then return some s!"destructor calls {gd}, hand {handDtors m}"
  pure none

/-- Run on a world. -/
def exec {α} (c : M α) (w : World) : Except Sig α × World := c.run.run w

/-- Both sides through the rest of a list of operations, compared after each; `k` numbers them. -/
def diffFrom (F : Nat) : CSide → ClangRepl.Value.M → World → Nat → List ClangRepl.Value.Op → Option String
  | _, _, _, _, [] => none
  | c, m, w, k, o :: os =>
    let m' := ClangRepl.Value.step m o
    let uafH := handUAF m' && !handUAF m
    match exec (op F c o) w with
    | (.error (.fault msg), _) =>
      if uafH then none   -- both reach the use after free here
      else some s!"op {k} ({repr o}): the C++ faults ({msg}), the hand replica does not"
    | (.error e, _) => some s!"op {k}: {repr e}"
    | (.ok c', w') =>
      if uafH then some s!"op {k} ({repr o}): use after free in the hand replica, the C++ runs on"
      else match exec (compare F m' c') w' with
        | (.ok (some d), _) => some s!"op {k} ({repr o}): {d}"
        | (.ok none, _) => diffFrom F c' m' w' (k + 1) os
        | (.error e, _) => some s!"op {k}: comparing: {repr e}"

/-- Both sides through a list of operations, compared after each, with `F` as the fuel. `none`:
they agree throughout (up to a use after free, which both must reach at the same operation). -/
def diffF (F nslots : Nat) (ops : List ClangRepl.Value.Op) : Option String :=
  match exec (start nslots) {} with
  | (.ok c0, w0) => diffFrom F c0 (ClangRepl.Value.empty nslots) w0 1 ops
  | _ => some "start failed"

def diff (nslots : Nat) (ops : List ClangRepl.Value.Op) : Option String := diffF fuel nslots ops

end Diff
