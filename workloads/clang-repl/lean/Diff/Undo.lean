import Diff.Print

/-!
# The translated `Interpreter::Undo`

This runs `Gen.«clang::Interpreter::Undo(unsigned int)»` on a fake `clang::Interpreter` whose
`std::list<PartialTranslationUnit>` is a real libstdc++ list in the byte heap: sentinel at
`Interpreter+56` (`next`, `prev`, `size` at +0, +8, +16), 32-byte nodes (`_List_node_base` then
a 16-byte `PartialTranslationUnit`), the PTU's `TUPart` pointer at node+16.

Everything Clang does outside the translated code is modeled: `_M_unhook` (out-of-line in
libstdc++), `IncrementalParser::CleanUpPTU`, the executor's `removeModule` (skipped when there is
no executor), allocation, and `llvm::StringError`'s constructor. The rest — `Undo`'s checks, the
loop, `getEffectivePTUSize`, `size`, `back`, `pop_back`, `_M_erase`, `_M_destroy_node`,
`~PartialTranslationUnit` — is the generated C++.

`InitPTUSize` is at `Interpreter+80`. The fake parser object (`Interpreter+24`) holds the failed
input's pending-module marker at +8; `Undo` only passes the parser pointer to `CleanUpPTU`, which
does not touch the pending module (it cleans the *previous* PTU's lookup map).
-/

namespace Diff

open Cpp Gen

/-- `std::__detail::_List_node_base::_M_unhook()`: `prev->next = next; next->prev = prev`. -/
def unhook (node : Val) : M Unit := do
  let prev ← load (← ptrAdd node 8) .ptr
  let next ← load node .ptr
  store prev .ptr next
  store (← ptrAdd next 8) .ptr prev

/-- The external calls the translated `Undo` and its callees make. -/
def undoExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  recordExt name
  match name, args with
  | "_ZNSt8__detail15_List_node_base9_M_unhookEv", [node] => unhook node; pure .unit
  | "__builtin_expect", [v, _] => pure v
  | "__builtin_is_constant_evaluated", [] => pure (.int 0)
  | "_ZNSt3_V215system_categoryEv", _ => pure (.ptr 0 0x5000)
  | "_ZN5clang17IncrementalParser10CleanUpPTUEPNS_19TranslationUnitDeclE", _ => pure .unit
  | "_ZN5clang19IncrementalExecutor12removeModuleERNS_22PartialTranslationUnitE", [_, err, _] => do
      let fails := match (← get).extState.lookup "executorFails" with
        | some (.int 1) => true
        | _ => false
      if fails then store err .ptr (.ptr 0 0xdead) else store err .ptr .null
      pure .unit
  | "_ZN4llvm11StringErrorC1ERKNS_5TwineESt10error_code", _ => pure .unit
  | "_ZN4llvm11StringErrorD1Ev", _ => pure .unit
  | "_ZN4llvm13ErrorInfoBaseD1Ev", _ => pure .unit
  | "_ZN4llvm5ErrorD1Ev", _ => pure .unit
  | "__builtin_strlen", [p] => do let s ← readCString p; pure (.int s.length)
  | "strlen", [p] => do let s ← readCString p; pure (.int s.length)
  | "__builtin_memcpy", [d, s, n] => memcpy d s (← n.toInt).toNat; pure d
  | "memcpy", [d, s, n] => memcpy d s (← n.toInt).toNat; pure d
  | "memmove", [d, s, n] => memcpy d s (← n.toInt).toNat; pure d
  | "memset", [d, c, n] => memset d (← c.toInt) (← n.toInt).toNat; pure d
  | "__builtin_memcmp", [a, b, n] => pure (.int (← memcmp a b (← n.toInt).toNat))
  | "memcmp", [a, b, n] => pure (.int (← memcmp a b (← n.toInt).toNat))
  | "_ZdlPv", [_] | "_ZdaPv", [_] | "_ZdlPvm", [_, _] | "_ZdaPvm", [_, _] => pure .unit
  | "__builtin_operator_delete", _ => pure .unit
  | "__builtin_operator_new", [n] => alloc (← n.toInt).toNat "operator new"
  | "_Znwm", [n] | "_Znam", [n] => alloc (← n.toInt).toNat "operator new"
  | "__assert_fail", _ => fault "assertion failed"
  | "_ZSt21__glibcxx_assert_failPKciS0_S0_", _ => fault "glibc++ assertion failed"
  | _, _ =>
    match Fn.ofName name with
    | .ext _ => fault s!"external function without a model: {name}"
    | _ => call name args

/-- Fuel: `Undo`'s loop is a few dozen generated calls per popped PTU. -/
def undoFuel : Nat := 20000

def undoCall (f : Fn) (args : List Val) : M Val := run undoExt undoFuel f args

/-- The result of building a list segment: its first node (or the sentinel), its last node (or
`prev`), and the node spine in order. -/
structure Built where
  first : Val
  last : Val
  nodes : List Val
  deriving Repr

/-- Build (and link) the nodes after `prev`, tail first, then insert the head. Returning the first
node lets the caller link a head without looking through the recursion again. -/
def buildNodes (lst prev : Val) : List Val → M Built
  | [] => do
      store (← ptrAdd prev 0) .ptr lst
      store (← ptrAdd lst 8) .ptr prev
      pure ⟨lst, prev, []⟩
  | t :: ts => do
      let tail ← buildNodes lst prev ts
      let node ← alloc 32 "PTU node"
      store (← ptrAdd node 0) .ptr tail.first
      store (← ptrAdd node 8) .ptr prev
      store (← ptrAdd node 16) .ptr t
      -- tail.first is `lst` when the tail is empty, so this sets the header's prev too
      store (← ptrAdd tail.first 8) .ptr node
      store (← ptrAdd prev 0) .ptr node
      pure ⟨node, if tail.nodes.isEmpty then node else tail.last, node :: tail.nodes⟩

/-- Make a list whose sentinel is `lst`, one 32-byte node per TU pointer in `tus` (first to
last). Each node's `TheModule` is null. The nodes are allocated in order and linked as they are
made, so the recursion is on `tus` (the layout is the same as libstdc++'s `list`). -/
def buildList (lst : Val) (tus : List Val) : M Unit := do
  store lst .ptr lst
  store (← ptrAdd lst 8) .ptr lst
  let _ ← buildNodes lst lst tus
  -- the size's last write is after the links: a proof of the list shape need not look through `go`
  store (← ptrAdd lst 16) (.int 8 false) (.int tus.length)

/-- A fake `clang::Interpreter`: zeroed 96 bytes, a list at +56 over `tus`, `InitPTUSize` at
+80, no executor, and a fake parser at +24 whose +8 is `pending` (the failed input's module). -/
def mkInterp (tus : List Val) (init : Nat) (pending : Val) : M Val := do
  let interp ← alloc 96 "Interpreter"
  memset interp 0 96
  let parser ← alloc 16 "fake IncrementalParser"
  memset parser 0 16
  store (← ptrAdd parser 8) .ptr pending
  store (← ptrAdd interp 24) .ptr parser
  store (← ptrAdd interp 32) .ptr .null
  store (← ptrAdd interp 80) (.int 4 false) (.int init)
  buildList (← ptrAdd interp 56) tus
  pure interp

/-- Read the TU pointers of the list's nodes, first to last. -/
def readList : Val → Nat → M (List Val)
  | _, 0 => pure []
  | lst, k + 1 => do
    let node ← load lst .ptr
    if ← valEq node lst then pure []
    else do
      let tu ← load (← ptrAdd node 16) .ptr
      let rest ← readList node k
      pure (tu :: rest)

/-- The integer addresses of a list of TU pointers. -/
def tuAddrs : List Val → List Int
  | [] => []
  | .ptr 0 off :: rest => off :: tuAddrs rest
  | _ :: _ => [-1]

/-- What a run of the translated `Undo` leaves: whether it returned success (a null
`llvm::Error`), the list size, and the remaining TU pointers. -/
structure UndoResult where
  ok : Bool
  size : Int
  tus : List Val
  deriving Repr, Inhabited

/-- A fake interpreter with an `IncrementalExecutor` at +32 (a zeroed 16-byte object, so the
translated `unique_ptr::operator bool` is true and `removeModule` goes to the external model). -/
def mkInterpExec (tus : List Val) (init : Nat) : M Val := do
  let interp ← mkInterp tus init .null
  let exec ← alloc 16 "fake IncrementalExecutor"
  memset exec 0 16
  store (← ptrAdd interp 32) .ptr exec
  pure interp

/-- Run `Undo(n)` on a list of `tus` with `InitPTUSize = init`; return the outcome. With `exec`,
the interpreter has an executor and `removeModule` is modeled; `execFails` makes that call return
an error. A model fault is reported as `size = -1` with the message in `tus`. -/
def genUndoWithExec (tus : List Val) (n : Int) (init : Nat) (exec execFails : Bool) :
    Option UndoResult :=
  let go : M UndoResult := do
    let interp ← if exec then mkInterpExec tus init else mkInterp tus init .null
    let err ← alloc 8 "Error"
    let _ ← undoCall Fn.«clang::Interpreter::Undo(unsigned int)» [interp, err, .int n]
    let e ← load err .ptr
    let ok ← valEq e .null
    let lst ← ptrAdd interp 56
    let size ← (← load (← ptrAdd lst 16) (.int 8 false)).toInt
    let tus ← readList lst size.toNat
    pure { ok, size, tus }
  let w : World := if execFails then { ({} : World) with extState := [("executorFails", .int 1)] } else {}
  match ((go.run).run w).1 with
  | .ok r => some r
  | .error (.fault m) => some { ok := false, size := -1, tus := [.fn m] }
  | .error _ => none

def genUndoWith (tus : List Val) (n : Int) (init : Nat) : Option UndoResult :=
  genUndoWithExec tus n init false false

def genUndo (tus : List Val) (n : Int) : Option UndoResult := genUndoWith tus n 0

/-- Run `Undo(1)` with a pending module (pointer `pending`) stored in the parser object, and
return the pending marker read back afterwards (`none` if the run stopped). -/
def genUndoPending (tus : List Val) (pending : Val) : Option Val :=
  let go : M Val := do
    let interp ← mkInterp tus 0 pending
    let parser ← load (← ptrAdd interp 24) .ptr
    let err ← alloc 8 "Error"
    let _ ← undoCall Fn.«clang::Interpreter::Undo(unsigned int)» [interp, err, .int 1]
    load (← ptrAdd parser 8) .ptr
  match ((go.run).run {}).1 with
  | .ok v => some v
  | .error _ => none

/-- Run a sequence of `Undo(n)` calls on one interpreter; return each call's success and the
final list. -/
def genUndoSeq (tus : List Val) (init : Nat) (ns : List Int) :
    Option (List Bool × Int × List Val) :=
  let go : M (List Bool × Int × List Val) := do
    let interp ← mkInterp tus init .null
    let lst ← ptrAdd interp 56
    let mut oks : List Bool := []
    for n in ns do
      let err ← alloc 8 "Error"
      let _ ← undoCall Fn.«clang::Interpreter::Undo(unsigned int)» [interp, err, .int n]
      let e ← load err .ptr
      oks := oks ++ [← valEq e .null]
    let size ← (← load (← ptrAdd lst 16) (.int 8 false)).toInt
    let tus ← readList lst size.toNat
    pure (oks, size, tus)
  match ((go.run).run {}).1 with
  | .ok r => some r
  | .error (.fault m) => some ([false], -1, [.fn m])
  | .error _ => none

/-- Summarize a sequence run for theorem statements. -/
def seqSummary : Option (List Bool × Int × List Val) → Option (List Bool × Int × List Int)
  | none => none
  | some (oks, size, tus) => some (oks, size, tuAddrs tus)

/-- Summarize a run for theorem statements: success flag, list size, TU addresses. -/
def summary : Option UndoResult → Option (Bool × Int × List Int)
  | none => none
  | some r => some (r.ok, r.size, tuAddrs r.tus)

/-- **The translated `Undo` on an empty list returns the “No input left to undo” error** and
leaves the list empty: `getEffectivePTUSize() == 0` takes the `make_error` branch before any
pop. -/
theorem gen_undo_empty_error : summary (genUndo [] 1) = some (false, 0, []) := by
  decide +kernel

/-- **One PTU: the translated `Undo(1)` pops it** and succeeds; `getEffectivePTUSize` goes 1 to
0 and `pop_back` unlinks the node. -/
theorem gen_undo_one_pops : summary (genUndo [.ptr 0 1001] 1) = some (true, 0, []) := by
  decide +kernel

/-- **Two PTUs: the translated `Undo(1)` pops the last**, leaving the first. This is C13's state
transition: the failed input registered no PTU (the hand model's `iparse_error_ptus`), so
`%undo` pops the previous successful unit. -/
theorem gen_undo_two_pops_last :
    summary (genUndo [.ptr 0 1001, .ptr 0 1002] 1) = some (true, 1, [1001]) := by
  decide +kernel

/-- `Undo(2)` on two PTUs empties the list. -/
theorem gen_undo_two_pops_both :
    summary (genUndo [.ptr 0 1001, .ptr 0 1002] 2) = some (true, 0, []) := by
  decide +kernel

/-- **`N > getEffectivePTUSize()` returns the “only have {1}” error before the loop** and leaves
the list untouched: with two PTUs and `InitPTUSize = 1`, the effective size is 1 and `Undo(2)`
pops nothing. -/
theorem gen_undo_too_many_keeps_list :
    summary (genUndoWith [.ptr 0 1001, .ptr 0 1002] 2 1) = some (false, 2, [1001, 1002]) := by
  decide +kernel

/-- **`Undo` does not touch a failed input's pending module**: the marker stored in the
incremental parser survives `Undo(1)` unchanged, even though a PTU is popped. (C14: `Undo` calls
`CleanUpPTU` on `PTUs.back().TUPart`, the previous unit, and never reaches the module the failed
input handed to CodeGen; that module is not in `PTUs`.) -/
theorem gen_undo_keeps_pending :
    (genUndoPending [.ptr 0 1001] (.ptr 0 0x9000)).map
      (fun v => match v with | .ptr b off => (b, off) | _ => (0, -1)) = some (0, 0x9000) := by
  decide +kernel


/-- **`Undo(0)` succeeds and pops nothing** (the loop body runs zero times). -/
theorem gen_undo_zero_noop :
    summary (genUndo [.ptr 0 1001] 0) = some (true, 1, [1001]) := by
  decide +kernel

/-- **Two `Undo(1)` calls on two PTUs both succeed and empty the list.** -/
theorem gen_undo_twice_empties :
    seqSummary (genUndoSeq [.ptr 0 1001, .ptr 0 1002] 0 [1, 1]) =
      some ([true, true], 0, []) := by
  decide +kernel

/-- **A third `Undo(1)` after C13's `%undo` errors with “No input left to undo”** and leaves the
list empty: the failed input registered no PTU, so there is nothing left to undo. -/
theorem gen_undo_third_errors :
    seqSummary (genUndoSeq [.ptr 0 1001, .ptr 0 1002] 0 [1, 1, 1]) =
      some ([true, true, false], 0, []) := by
  decide +kernel

/-- **With an executor (the real configuration), `Undo(1)` calls `removeModule(PTUs.back())`
first and then pops it**: one PTU, successful `removeModule`, empty list. -/
theorem gen_undo_exec_one_pops :
    summary (genUndoWithExec [.ptr 0 1001] 1 0 true false) = some (true, 0, []) := by
  decide +kernel

/-- Two PTUs with an executor: `removeModule` on the last, then pop; the first remains. -/
theorem gen_undo_exec_two_pops_last :
    summary (genUndoWithExec [.ptr 0 1001, .ptr 0 1002] 1 0 true false) =
      some (true, 1, [1001]) := by
  decide +kernel

/-- **If `removeModule` returns an error, `Undo` returns it before `pop_back`**: the list is
untouched. -/
theorem gen_undo_exec_remove_error_keeps_list :
    summary (genUndoWithExec [.ptr 0 1001, .ptr 0 1002] 1 0 true true) =
      some (false, 2, [1001, 1002]) := by
  decide +kernel

/-- **Only the runtime prelude is left (`InitPTUSize = 1`, one PTU): `Undo(1)` returns the “No
input left to undo” error** and pops nothing — the state after C13's `%undo` has no user input to
undo again. -/
theorem gen_undo_prelude_only_error :
    summary (genUndoWith [.ptr 0 1] 1 1) = some (false, 1, [1]) := by
  decide +kernel

/-- **With a user-start marker of 1 and two PTUs, `Undo(1)` pops only the second**: C13's exact
state (the runtime prelude is PTU 1, the `printf` declaration PTU 2; the failed input added no
PTU, so `%undo` takes the `printf` unit and leaves the prelude). -/
theorem gen_undo_user_one_of_two :
    summary (genUndoWith [.ptr 0 1, .ptr 0 2] 1 1) = some (true, 1, [1]) := by
  decide +kernel

end Diff
