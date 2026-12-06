import GenReturnStmt.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C28 braced control: a top-level `return` inside a compound is dropped

`Sema::BuildReturnStmt` returns `StmtError()` when there is no function/method context
(`SemaStmt.cpp:4088-4115`).  The parser drops that `return` and keeps the rest of the compound,
so a top-level braced statement

```
{ printf("AAA"); return 0; printf("BBB"); }
```

runs both writes.  Inside a real function the return is retained and stops before `BBB`.

This is the reduced generated no-function bail from `SemaStmt.cpp`.
-/

namespace Diff

open Cpp GenReturnStmt

def returnStmtExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected return-stmt ext: {name} / {args.length}"

def returnStmtCall (f : Fn) (args : List Val) : M Val :=
  GenReturnStmt.run returnStmtExt 1000 f args

/-- `true` is the top-level braced form; `false` is the same shape in a function. -/
def bracedReturnRun (topLevel : Bool) : Option Int :=
  let go : M Int := do
    let f := if topLevel then
      Fn.«determinismo::topLevelBraced()»
    else
      Fn.«determinismo::functionBraced()»
    let r ← returnStmtCall f []
    r.toInt
  match ((go.run).run ({} : World)).1 with
  | .ok n => some n
  | _ => none

/-- **C28 braced control on generated source**: the top-level no-function return is rejected and
the following write still runs (2 writes); inside a function the return is retained (1 write). -/
theorem gen_braced_return_falls_through :
    bracedReturnRun true = some 2 ∧
    bracedReturnRun false = some 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
