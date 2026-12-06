import Diff.Print
import Diff.InterpParse

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-!
# A rejected value makes the next input fail

`rejected-value-fails-next-input` is `IncrementalAction.cpp` 134-156: when the consumer's
`convertExprToValue` fails for a semi-missing top-level statement, `HandleTopLevelDecl` logs the
error and returns `false` (the declaration was rejected).  A later input sees
`Diags.hasErrorOccurred()` and `HandleTopLevelDecl` returns `true` without handling it; the parse
loop then returns "Parsing failed." (`IncrementalParser.cpp` 86-93), so no PTU is registered.

This runs the generated `InProcessPrintingASTConsumer::HandleTopLevelDecl` on a fake
`DeclGroupRef` with one `TopLevelStmtDecl`; `convertExprToValue` and the diagnostic flags are the
external boundary.
-/

namespace Diff

open Cpp Gen

/-- External calls of the generated `HandleTopLevelDecl` on the reject path. -/
def rejectExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZNK5clang12DeclGroupRef6isNullEv", [_] => pure (.int 0)
  | "_ZN5clang12DeclGroupRef5beginEv", [_] => do
      let a ← global "rejectArr" 8; load a .ptr
  | "_ZN5clang12DeclGroupRef3endEv", [_] => do
      let a ← global "rejectArr" 8; let p ← load a .ptr; ptrAdd p 8
  | "_ZN5clang16TopLevelStmtDecl7classofEPKNS_4DeclE", [p] => do
      let q ← p.toInt; pure (.int (if q == 0x8000 then 1 else 0))
  | "_ZN5clang4Stmt7classofEPKNS_4StmtE", [_] => pure (.int 1)
  | "_ZN5clang4Expr7classofEPKNS_4StmtE", [_] => pure (.int 1)
  | "_ZNK5clang16TopLevelStmtDecl13isSemiMissingEv", [_] => pure (.int 1)
  | "_ZN5clang16TopLevelStmtDecl7getStmtEv", [_]
  | "_ZNK5clang16TopLevelStmtDecl7getStmtEv", [_] => pure (.ptr 0 0x8100)
  | "_ZN5clang11Interpreter18convertExprToValueEPNS_4ExprE", [_, sret, _] => do
      memset sret 0 16
      let e ← global "rejectErr" 8
      let ep ← load e .ptr
      store sret .ptr ep
      store (← ptrAdd sret 8) .bool (.int 1)
      pure .unit
  | "_ZN5clang11Interpreter19getCompilerInstanceEv", [_] => pure (.ptr 0 0x8200)
  | "_ZNK5clang16CompilerInstance14getDiagnosticsEv", [_] => pure (.ptr 0 0x8300)
  | "_ZNK5clang17DiagnosticsEngine16hasErrorOccurredEv", [_] => do
      let w ← get
      pure (.int (match w.extState.lookup "rejectDiag" with
        | some (.int 1) => 1 | _ => 0))
  | "_ZN4llvm4errsEv", [] => pure (.ptr 0 0x8500)
  | "_ZN4llvm21logAllUnhandledErrorsENS_5ErrorERNS_11raw_ostreamENS_5TwineE", _ => pure .unit
  | "_ZN4llvm5ErrorD1Ev", _ => pure .unit
  | "_ZN4llvm13ErrorInfoBaseD1Ev", _ => pure .unit
  | "_ZN4llvm8ExpectedIPN5clang4ExprEEUt_D1Ev", _ => pure .unit
  | "__builtin_memcpy", [d, s, n] | "memcpy", [d, s, n] => do
      memcpy d s (← n.toInt).toNat; pure d
  | "memset", [d, c, n] => do memset d (← c.toInt) (← n.toInt).toNat; pure d
  | "__builtin_is_constant_evaluated", [] => pure (.int 0)
  | "__builtin_expect", [v, _] => pure v
  | "__assert_fail", _ => pure .unit
  | _, _ => fault s!"unmodeled reject ext: {name} / {args.length}"

def rejectCall (f : Fn) (args : List Val) : M Val := Gen.run rejectExt 20000 f args

/-- Run the generated `HandleTopLevelDecl` with a semimissing statement and an error from
`convertExprToValue` (`diagErr` sets the diagnostic flag seen by a later call). -/
def rejectRun (diagErr : Bool) : Option Int :=
  let go : M Int := do
    let arr ← alloc 16 "decl array"
    store arr .ptr (.ptr 0 0x8000)
    let ga ← global "rejectArr" 8; store ga .ptr arr
    let errObj ← alloc 16 "ErrorInfoBase"; memset errObj 0 16
    store errObj .ptr (.vt "llvm::ErrorInfoBase")
    let ge ← global "rejectErr" 8; store ge .ptr errObj
    let consumer ← alloc 64 "InProcessPrintingASTConsumer"; memset consumer 0 64
    let interp ← alloc 8 "Interpreter"
    store (← ptrAdd consumer 56) .ptr interp
    let dgr ← alloc 8 "DGR"
    store dgr .ptr (.ptr 0 0x7000)
    (← rejectCall Fn.«clang::InProcessPrintingASTConsumer::HandleTopLevelDecl(DeclGroupRef)»
      [consumer, dgr]).toInt
  let w : World := if diagErr then { ({} : World) with extState := [("rejectDiag", .int 1)] } else {}
  match ((go.run).run w).1 with
  | .ok n => some n
  | _ => none

#eval rejectRun false
#eval rejectRun true

/-- A failed value conversion rejects the declaration: `HandleTopLevelDecl` returns `false`. -/
theorem gen_reject_value_returns_false : rejectRun false = some 0 := by
  decide +kernel

/-- Once the diagnostic error is set, the next `HandleTopLevelDecl` returns `true` without
handling the declaration. -/
theorem gen_after_error_skips : rejectRun true = some 1 := by
  decide +kernel

/-- **C-candidate on generated source**: the rejected value makes `HandleTopLevelDecl` return
`false`; the next input's consumer call sees the diagnostic error and returns `true` without
handling it.  The parser loop's `hasErrorOccurred` branch (IncrementalParser.cpp 86-93) then
returns "Parsing failed."; the failed parse branch is `parse_error_registers_no_ptu`. -/
theorem gen_rejected_value_fails_next_input :
    (rejectRun false = some 0) ∧
    (rejectRun true = some 1) ∧
    (parseSliceRun true = some (true, 0)) :=
  ⟨gen_reject_value_returns_false, gen_after_error_skips, parse_error_registers_no_ptu⟩

end Diff
