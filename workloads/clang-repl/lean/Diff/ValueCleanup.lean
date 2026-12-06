import GenValueCleanup.Run
import Diff.Overload

/-!
# C119: value printing strips `ExprWithCleanups` and leaves the cleanup flag to Sema

`InterpreterValuePrinter.cpp:532-534` removes the `ExprWithCleanups` wrapper before building
the printed expression; the `WithAlloc` branch then calls `ActOnFinishFullExpr` at 612-613.
The generated slice is the actual source statements.  The external Sema model is explicit:
`ActOnFinishFullExpr` emits a destructor only when `Sema::NeedsCleanups` is set, and the
generated strip does not set it.

So a temporary whose cleanup was already consumed (`NeedsCleanups = 0`) reaches
`ActOnFinishFullExpr` without a destructor; restoring the flag before the call emits it.
-/

namespace Diff

open Cpp GenValueCleanup

/-- External `ActOnFinishFullExpr`: emits the destructor iff `Sema::NeedsCleanups` is set.
Records the expression it received, so the harness can check that the strip happened. -/
def vcExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  match name, args with
  | "semaFinishFullExpr", [sema, e] => do
      let needs ← (← load sema (.int 4 false)).toInt
      if needs != 0 then
        store (← ptrAdd sema 4) (.int 4 false) (.int 1)
        store sema (.int 4 false) (.int 0)
      let seen ← global "vcSeen" 8
      store seen .ptr e
      pure (.int 0)
  | _, _ => fault s!"unexpected value-cleanup ext: {name} / {args.length}"

def vcCall (f : Fn) (args : List Val) : M Val := GenValueCleanup.run vcExt 2000 f args

/-- `ewc`: the expression has an `ExprWithCleanups` wrapper; `needs`: the Sema cleanup flag at
the `ActOnFinishFullExpr` call.  Returns `(destructorEmitted, finishReceivedTheSubexpr)`. -/
def vcRun (ewc : Bool) (needs : Int) : Option (Int × Bool) :=
  let go : M (Int × Bool) := do
    let inner ← alloc 8 "Expr"
    memset inner 0 8
    let argExpr ←
      if ewc then do
        let w ← alloc 16 "ExprWithCleanups"
        memset w 0 16
        store w (.int 4 true) (.int 1)
        store (← ptrAdd w 8) .ptr inner
        pure w
      else pure inner
    let sema ← alloc 8 "Sema"
    memset sema 0 8
    store sema (.int 4 false) (.int needs)
    let seen ← global "vcSeen" 8
    store seen .ptr .null
    let _ ← vcCall Fn.«clang::buildValueCall(Expr *, Sema &)» [argExpr, sema]
    let dtor ← (← load (← ptrAdd sema 4) (.int 4 false)).toInt
    let e ← load seen .ptr
    let stripped := if ewc then samePtr e inner else false
    pure (dtor, stripped)
  match ((go.run).run ({} : World)).1 with
  | .ok r => some r
  | .error (.fault m) => dbg_trace "FAULT {m}"; none
  | _ => none

/-- **C119 on the generated value-printing slice**: the strip reaches `ActOnFinishFullExpr`
with the subexpression, but the destructor is emitted only when the external cleanup flag is
set; with the consumed flag (`0`) it is not. -/
theorem gen_value_cleanup_needs_flag :
    vcRun true 0 = some (0, true) ∧
    vcRun true 1 = some (1, true) ∧
    vcRun false 1 = some (1, false) := by
  decide +kernel

end Diff
