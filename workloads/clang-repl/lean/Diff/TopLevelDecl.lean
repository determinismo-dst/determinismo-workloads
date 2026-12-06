import GenTopLevel.Run
import Diff.Print
import Diff.Overload

/-!
# C28/C67: the generated `TopLevelStmtDecl::getSourceRange` dereferences a null `Statement`

`Decl.cpp:5883-5885` is

```
SourceRange TopLevelStmtDecl::getSourceRange() const {
  return SourceRange(getLocation(), Statement->getEndLoc());
}
```

A top-level `return` leaves `Statement` null (the parser's `ActOnNullStmt` fallback is not
attached), and Sema's deprecation diagnostic asks for the same source range before the statement
is attached.  This file runs the generated function on a fake declaration with a null
`Statement`: the generated load at `this+72` yields null and the generated `Stmt::getEndLoc` call
is the SIGSEGV point.  The valid statement is the control.
-/

namespace Diff

open Cpp GenTopLevel

/-- The `Decl`/`Stmt` boundary of `getSourceRange`. -/
def topExt (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZNK5clang4Decl11getLocationEv", [_, sret] => do
      store sret (.int 4 false) (.int 0x111)
      pure sret
  | "_ZNK5clang4Stmt9getEndLocEv", [stmt, sret] => do
      if samePtr stmt .null then
        fault "getSourceRange: null Statement"
      else
        store sret (.int 4 false) (.int 0x222)
        pure sret
  | "_ZN5clang11SourceRangeC1ENS_14SourceLocationES1_", [sret, a, b] => do
      memcpy sret a 4
      memcpy (← ptrAdd sret 4) b 4
      pure sret
  | "__assert_fail", _ => pure .unit
  | _, _ => fault s!"unmodeled top-level ext: {name} / {args.length}"

def topCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | .ext name => topExt name args
  | _ => GenTopLevel.run (fun _ => topExt) 1000 f args

/-- Run the generated `getSourceRange` on a `TopLevelStmtDecl` whose `Statement` is null or a
valid `Stmt` pointer. -/
def topRangeRun (nullStmt : Bool) : Option String :=
  let go : M String := do
    let this ← alloc 80 "TopLevelStmtDecl"
    memset this 0 80
    store (← ptrAdd this 72) .ptr (if nullStmt then .null else .ptr 0 0x8000)
    let sret ← alloc 8 "SourceRange"
    memset sret 0 8
    let _ ← GenTopLevel.«clang::TopLevelStmtDecl::getSourceRange()» topCall 1000 [this, sret]
    pure "ok"
  match ((go.run).run ({} : World)).1 with
  | .ok s => some s
  | .error (.fault m) => some ("fault: " ++ m)
  | _ => none

#eval topRangeRun true
#eval topRangeRun false

/-- **C28/C67 crash point on generated source**: with a null `Statement`, the generated
`getSourceRange` calls `Stmt::getEndLoc` on null and faults. -/
theorem gen_getSourceRange_null_statement :
    topRangeRun true = some "fault: getSourceRange: null Statement" := by
  decide +kernel

/-- The control: a valid statement yields a source range. -/
theorem gen_getSourceRange_valid_statement :
    topRangeRun false = some "ok" := by
  decide +kernel

end Diff
