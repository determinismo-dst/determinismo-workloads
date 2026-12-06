import Diff.Pending
import Diff.Overload

/-!
# C69/C70: the JIT's per-PTU module/lookup step clears `dlerror` and sets `errno`

`Interpreter::Execute` calls the executor's `addModule` before the PTU's code runs.  The JIT's
symbol lookup inside that step is the external libc interaction: it clears the thread-local
`dlerror` state and sets `errno` (ENOENT).  A `dlerror()`/`errno` read in the same PTU happens
after its own `addModule`, so it sees the input's value; a later PTU's `addModule` runs first and
clobbers it.

This runs the generated `Execute` once per PTU; the `addModule` libc effect is the explicit
external boundary.
-/

namespace Diff

open Cpp Gen

def jitStateExt (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZN5clang19IncrementalExecutor9addModuleERNS_22PartialTranslationUnitE", [_, err, _] => do
      let d ← global "dlerrorState" 8
      let e ← global "errnoState" 8
      store d (.int 8 false) (.int 0)
      store e (.int 8 false) (.int 2)
      event "addModule" []
      store err .ptr .null
      pure .unit
  | _, _ => pendingExt (fun s a => Gen.run pendingExt 30000 (Fn.ofName s) a) name args

def jitStateCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | .ext name => jitStateExt name args
  | _ => Gen.run pendingExt 30000 f args

def jitStateExecute : M Unit := do
  let interp ← alloc 96 "Interpreter"
  memset interp 0 96
  let exec ← alloc 16 "Executor"
  memset exec 0 16
  store (← ptrAdd interp 32) .ptr exec
  let ptu ← alloc 16 "PTU"
  memset ptu 0 16
  store (← ptrAdd ptu 8) .ptr (.ptr 0 0x9000)
  let err ← alloc 8 "Error"
  let _ ← Gen.«clang::Interpreter::Execute(PartialTranslationUnit &)» jitStateCall 30000 [interp, err, ptu]
  pure ()

/-- Same PTU: the input sets `dlerror`/`errno` after its own `addModule` and reads them.
Later PTU: the next `addModule` clears/sets them before the read. -/
def jitStateRun (samePtu : Bool) : Option (Int × Int) :=
  let go : M (Int × Int) := do
    let d ← global "dlerrorState" 8
    let e ← global "errnoState" 8
    store d (.int 8 false) (.int 0)
    store e (.int 8 false) (.int 0)
    jitStateExecute
    store d (.int 8 false) (.int 1)
    store e (.int 8 false) (.int 42)
    if !samePtu then jitStateExecute
    pure ((← (← load d (.int 8 false)).toInt), (← (← load e (.int 8 false)).toInt))
  match ((go.run).run ({} : World)).1 with
  | .ok r => some r
  | _ => none

/-- **C69/C70 on generated source**: with the input in the same PTU, `dlerror` still reports the
error and `errno` is 42; a later PTU's generated `Execute`/`addModule` runs first, clearing
`dlerror` and setting `errno` to 2. -/
theorem gen_jit_lookup_clobbers_state :
    jitStateRun true = some (1, 42) ∧
    jitStateRun false = some (0, 2) :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
