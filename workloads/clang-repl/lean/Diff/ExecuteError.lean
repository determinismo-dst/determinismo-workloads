import Diff.Pending

/-!
# A failing executor `addModule` aborts the generated `Interpreter::ParseAndExecute`

The temporary-helper findings (C43/C44 and the other `temp-*`/`temporary-*` cases) share one
control-flow fact: the JIT cannot materialize the PTU's module because some helper symbol is
missing, so the executor's `addModule` returns an `llvm::Error`.  The generated
`Interpreter::Execute` returns that error before `runCtors`, and the generated
`ParseAndExecute` returns it before touching the caller's `Value` - so no value line is printed.

This file proves that generated path.  `Interpreter::Parse` is a successful external parse
producing one PTU; the executor's `addModule` is the external JIT boundary and returns an opaque
error.  The specific missing symbol is evidence from the binary; the control flow around it is the
generated C++.
-/

namespace Diff

open Cpp Gen

/-- A successful `Interpreter::Parse` producing one PTU at `0x9000`, then the regular pending
external models.  The failing `addModule` is selected by the `addModuleFails` state. -/
def execErrorExt (name : String) (args : List Val) : M Val :=
  match name, args with
  | "_ZNSt17reference_wrapperIN5clang22PartialTranslationUnitEED1Ev", _ => pure .unit
  | "_ZN4llvm8ExpectedIRN5clang22PartialTranslationUnitEEUt_D1Ev", _ => pure .unit
  | "_ZN4llvm8ExpectedIRN5clang22PartialTranslationUnitEED1Ev", _ => pure .unit
  | _, _ => pendingExt (fun s a => Gen.run pendingExt 30000 (Fn.ofName s) a) name args

def execErrorCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | Fn.«clang::Interpreter::Parse(llvm::StringRef)» => do
      let sret := arg args 1
      memset sret 0 16
      let ptu ← alloc 16 "PTU"
      memset ptu 0 16
      store (← ptrAdd ptu 8) .ptr (.ptr 0 0x9000)
      store sret .ptr ptu
      store (← ptrAdd sret 8) .bool (.int 0)
      pure .unit
  | Fn.«clang::Value::isValid()» => pure (.int 0)
  | .ext name => execErrorExt name args
  | _ => Gen.run pendingExt 30000 f args

/-- Run the generated `Interpreter::ParseAndExecute`.  Return the returned error's address, the
sentinel in the caller's `Value` (unchanged means it was never printed), and the `addModule` /
`runCtors` call counts. -/
def genParseExecuteRun (addModuleFails : Bool) : Option (Int × Int × Nat × Nat) :=
  let go : M (Int × Int × Nat × Nat) := do
    let interp ← alloc 192 "Interpreter"
    memset interp 0 192
    let exec ← alloc 16 "Executor"
    memset exec 0 16
    store (← ptrAdd interp 32) .ptr exec
    let code ← alloc 16 "StringRef"
    memset code 0 16
    let v ← alloc 48 "Value"
    memset v 0 48
    store v (.int 8 false) (.int 0x7777)
    let err ← alloc 8 "Error"
    store err .ptr .null
    let _ ← Gen.«clang::Interpreter::ParseAndExecute(llvm::StringRef, Value *)»
      execErrorCall 30000 [interp, err, code, v]
    let e ← (← load err .ptr).toInt
    let sentinel ← (← load v (.int 8 false)).toInt
    let evs := (← get).events.toList
    let add := evs.filter (fun e => e.what == "addModule") |>.length
    let ctor := evs.filter (fun e => e.what == "runCtors") |>.length
    pure (e, sentinel, add, ctor)
  let w : World := if addModuleFails then { ({} : World) with extState := [("addModuleFails", .int 1)] } else {}
  match ((go.run).run w).1 with
  | .ok r => some r
  | _ => none

#eval genParseExecuteRun true
#eval genParseExecuteRun false

/-- **A missing helper aborts the generated `ParseAndExecute`**: the executor's `addModule` error is
returned, `runCtors` is skipped, and the caller's `Value` is untouched, so no value line is
printed.  `0xdead` is the opaque JIT error; the observed missing symbol is the external boundary. -/
theorem gen_parseAndExecute_addModule_error :
    genParseExecuteRun true = some (0xdead, 0x7777, 1, 0) := by
  decide +kernel

/-- The control: a successful `addModule` runs `runCtors` and returns success. -/
theorem gen_parseAndExecute_addModule_ok :
    genParseExecuteRun false = some (0, 0x7777, 1, 1) := by
  decide +kernel

end Diff
