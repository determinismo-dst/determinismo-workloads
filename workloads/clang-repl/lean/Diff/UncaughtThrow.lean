import Diff.Pending
import Diff.RuntimeModels

/-!
# C19: an uncaught top-level throw terminates the process

`Interpreter::Execute`/`ParseAndExecute` have no C++ exception catch around the JIT code.  A
top-level `throw` reaches libc++abi's uncaught-exception handler and `std::terminate`; a
try/catch in the input catches it and the REPL continues.

This runs the generated `Interpreter::Execute`; the executor's constructor/run step is the
external libc++abi boundary that raises the uncaught exception.
-/

namespace Diff

open Cpp Gen

/-- The `runCtors` step is where the input's JIT code runs.  Its exception outcome is the shared
libc++abi model: an uncaught throw terminates the process; a caught throw returns normally. -/
def throwExt (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZNK5clang19IncrementalExecutor8runCtorsEv", [_, err] => do
      let kind := match (← get).extState.lookup "throwCaught" with
        | some (.int 1) => Runtime.InputKind.caughtThrow
        | _ => Runtime.InputKind.uncaughtThrow
      match Runtime.evalInput kind with
      | .terminated =>
          fault "libc++abi: terminating due to uncaught exception"
      | .value _ =>
          store err .ptr .null
          pure .unit
  | _, _ => pendingExt (fun s a => Gen.run pendingExt 30000 (Fn.ofName s) a) name args

def throwCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | .ext name => throwExt name args
  | _ => Gen.run pendingExt 30000 f args

/-- Run the generated `Execute` for a top-level throw; `caught` selects a try/catch input. -/
def uncaughtRun (caught : Bool) : Option String :=
  let go : M String := do
    let interp ← alloc 96 "Interpreter"
    memset interp 0 96
    let exec ← alloc 16 "Executor"
    memset exec 0 16
    store (← ptrAdd interp 32) .ptr exec
    let ptu ← alloc 16 "PTU"
    memset ptu 0 16
    store (← ptrAdd ptu 8) .ptr (.ptr 0 0x9000)
    let err ← alloc 8 "Error"
    let _ ← Gen.«clang::Interpreter::Execute(PartialTranslationUnit &)» throwCall 30000 [interp, err, ptu]
    pure "continued"
  let w : World := { ({} : World) with extState :=
    [("throwCaught", .int (if caught then 1 else 0))] }
  match (go.run).run w with
  | (.ok s, _) => some s
  | (.error (.fault m), _) => some ("terminated: " ++ m)
  | _ => none

/-- **C19 on generated source**: the generated `Execute` does not catch the uncaught throw; the
external libc++abi boundary terminates.  The try/catch input completes. -/
theorem gen_uncaught_throw_terminates :
    uncaughtRun false = some "terminated: libc++abi: terminating due to uncaught exception" ∧
    uncaughtRun true = some "continued" :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
