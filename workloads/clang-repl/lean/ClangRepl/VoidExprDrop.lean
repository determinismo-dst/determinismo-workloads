import ClangRepl.Driver

/-!
# C96: a top-level void expression without a semicolon is not evaluated

```
int n = 0;
void f(){ ++n; }
f()
f();
n
1
```

The first `f()` is silently dropped: `n` prints `(int) 1`, not 2. With `f();` the call
runs and `n` prints 2. The same happens to `(void)printf("X")`,
`static_cast<void>(printf("X"))`, `f(), f()`, `true ? f() : f()`, and a void lambda call;
non-void calls and `{ f(); }` run normally. Most seriously, `exit(0)` and `abort()` are
silently ignored without the semicolon, while `exit(0);` exits and `abort();` raises
SIGABRT. Native C++ runs the call in every form.

Root cause: `InterpreterValuePrinter.cpp:427-429` handles a `void` expression by returning
`InterfaceKind::NoAlloc` without appending `E` to the synthesized
`__clang_Interpreter_SetValueNoAlloc` call. `convertExprToValue` therefore builds a call
that has no argument evaluating `E`, and the parsed top-level expression is never a
subexpression of the code that runs. The semicolon form bypasses `convertExprToValue`
(only a top-level stmt with `isSemiMissing()` is converted) and is emitted as an ordinary
statement.
-/

namespace ClangRepl.VoidExprDrop

/-- Return type of the top-level expression. -/
inductive Ret where
  | void
  | integer
  deriving Repr, DecidableEq

/-- Shapes that reach the top-level statement path. -/
inductive Form where
  | exprNoSemi (ret : Ret)
  | exprSemi (ret : Ret)
  | block (ret : Ret)
  deriving Repr, DecidableEq

/-- Whether the top-level form is evaluated. Only the no-semicolon void expression is dropped. -/
def runs : Form → Bool
  | .exprNoSemi .void => false
  | .exprNoSemi .integer => true
  | .exprSemi _ => true
  | .block _ => true

/-- Number of `++n` executions for a sequence of forms. -/
def increments : List Form → Nat
  | [] => 0
  | f :: fs => (if runs f then 1 else 0) + increments fs

/-- A void call without the semicolon is dropped. -/
theorem void_expr_no_semi_dropped : runs (.exprNoSemi .void) = false := rfl

/-- A void call with the semicolon runs. -/
theorem void_expr_semi_runs : runs (.exprSemi .void) = true := rfl

/-- A non-void expression without the semicolon still runs. -/
theorem int_expr_no_semi_runs : runs (.exprNoSemi .integer) = true := rfl

/-- A braced void statement runs. -/
theorem void_block_runs : runs (.block .void) = true := rfl

/-- The two spellings differ. -/
theorem semi_differs : runs (.exprNoSemi .void) ≠ runs (.exprSemi .void) := by
  decide

/-- The reported sequence increments `n` once. -/
theorem mixed_increments :
    increments [.exprNoSemi .void, .exprSemi .void] = 1 := rfl

/-- Both semicolons increment `n` twice. -/
theorem control_increments :
    increments [.exprSemi .void, .exprSemi .void] = 2 := rfl

/-- The driver hands the void-call line to `ParseAndExecute`. -/
theorem void_line_action :
    ClangRepl.step [] "f()".toList =
      .act (.parseAndExecute "f()".toList) := by
  decide

end ClangRepl.VoidExprDrop
