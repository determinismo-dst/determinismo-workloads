import Diff.Print
import Diff.Overload
import Gen.Run

/-!
# C99: the generated `HandleTopLevelDecl` passes a non-`Expr` `IfStmt` to the printer

`IncrementalAction.cpp:143-153` does `cast<Expr>(TLSD->getStmt())` for every semi-missing
top-level statement and hands the result to `Interpreter::convertExprToValue`, without checking
that the statement is an expression.  For `if (1) 2` the statement is an `IfStmt`, so the printer
is entered with a non-`Expr` and SIGSEGVs.

This file runs the generated `InProcessPrintingASTConsumer::HandleTopLevelDecl` on a one-decl
group whose `TopLevelStmtDecl` is semi-missing.  The AST/consumer queries and the printer's crash
are the external boundary; the cast and the call are the translated C++.
-/

namespace Diff

open Cpp Gen

/-- The AST/consumer calls of the generated `HandleTopLevelDecl`. -/
def ifSemiExt (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZNK5clang12DeclGroupRef6isNullEv", _ => pure (.int 0)
  | "_ZN5clang12DeclGroupRef5beginEv", _ => fakePtr "iter"
  | "_ZN5clang12DeclGroupRef3endEv", _ => do
      let it ← fakePtr "iter"
      ptrAdd it 8
  | "_ZN5clang11Interpreter19getCompilerInstanceEv", _ => pure (.ptr 0 0x7100)
  | "_ZNK5clang16CompilerInstance14getDiagnosticsEv", _ => pure (.ptr 0 0x7200)
  | "_ZNK5clang17DiagnosticsEngine16hasErrorOccurredEv", _ => pure (.int 0)
  | "_ZNK5clang16TopLevelStmtDecl13isSemiMissingEv", _ => do
      match (← get).extState.lookup "ifSemiMissing" with
      | some (.int 1) => pure (.int 1)
      | _ => pure (.int 0)
  | "_ZN5clang16TopLevelStmtDecl7getStmtEv", _ => pure (.ptr 0 0x8200)
  | "_ZN5clang16TopLevelStmtDecl7setStmtEPNS_4StmtE", _ => pure .unit
  | "_ZN5clang11Interpreter18convertExprToValueEPNS_4ExprE", _ =>
      fault "convertExprToValue on a non-Expr IfStmt"
  | "_ZN5clang17MultiplexConsumer18HandleTopLevelDeclENS_12DeclGroupRefE", _ => pure .unit
  | "__assert_fail", _ => pure .unit
  | _, _ => fault s!"unmodeled if-semi ext: {name} / {args.length}"

def ifSemiCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | Fn.«llvm::dyn_cast(class clang::Decl *)» => pure (.ptr 0 0x8100)
  | Fn.«llvm::cast(class clang::Stmt *)» => pure (arg args 0)
  | .ext name => ifSemiExt name args
  | _ => fault s!"unmodeled if-semi call: {repr f}"

/-- Run the generated `HandleTopLevelDecl` on a one-decl group whose decl is a
`TopLevelStmtDecl`; `semiMissing` selects the malformed `if (1) 2` form. -/
def ifSemiRun (semiMissing : Bool) : Option String :=
  let go : M String := do
    let this ← alloc 64 "InProcessPrintingASTConsumer"
    memset this 0 64
    store (← ptrAdd this 56) .ptr (.ptr 0 0x7000)
    let iter ← alloc 16 "DeclGroupRef iterator"
    memset iter 0 16
    store iter .ptr (.ptr 0 0x8000)
    let w ← get
    set { w with extState :=
      [("ifSemiMissing", Val.int (if semiMissing then 1 else 0)), ("iter", iter)] ++ w.extState }
    let dgr ← alloc 8 "DeclGroupRef"
    store dgr .ptr (.ptr 0 0x7000)
    let _ ← Gen.«clang::InProcessPrintingASTConsumer::HandleTopLevelDecl(DeclGroupRef)»
      ifSemiCall 8000 [this, dgr]
    pure "ok"
  match ((go.run).run ({} : World)).1 with
  | .ok s => some s
  | .error (.fault m) => some ("fault: " ++ m)
  | _ => none

#eval ifSemiRun true
#eval ifSemiRun false

/-- **C99 on the generated consumer**: a semi-missing `TopLevelStmtDecl` whose statement is an
`IfStmt` is cast to `Expr` and passed to `convertExprToValue`, which is the SIGSEGV point. -/
theorem gen_ifSemi_passes_nonExpr :
    ifSemiRun true = some "fault: convertExprToValue on a non-Expr IfStmt" := by
  decide +kernel

/-- The semicolon control is not semi-missing and skips the conversion. -/
theorem gen_ifSemi_semicolon_skips :
    ifSemiRun false = some "ok" := by
  decide +kernel

end Diff
