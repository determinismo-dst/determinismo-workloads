import ClangRepl.Driver

/-!
# C62: a failed namespace definition removes the earlier namespace

```
namespace N { int x = 1; }
namespace N { int y = ; }
N::x
1
```

The first input defines `N::x`. The second is a failed extension of `N` (here a parse error;
a redefinition or any semantic error works too). Clang-repl rolls the failed PTU back and in
doing so removes the `NamespaceDecl` for `N` from its parent scope, so `N` is no longer declared:
`N::x` reports `use of undeclared identifier 'N'` and prints nothing. A later successful
`namespace N { int z = 3; }` creates a fresh `N` containing only `z`; `N::x` stays gone.

A successful extension keeps `N::x`, a failed unrelated input or a failed expression that
mentions `N` keeps it, and a failed class redefinition keeps the earlier class. Native C++
compiles the one-TU sequence and keeps `N::x` after the failed extension.
-/

namespace ClangRepl.NamespaceRollback

/-- The erroring input. -/
inductive Input where
  | extendOk
  | extendError
  | unrelatedError
  deriving Repr, DecidableEq

/-- The lookup state for `N::x`. -/
inductive State where
  | hasX
  | freshN
  | lost
  deriving Repr, DecidableEq

/-- What the next lookup state is after the input. -/
def afterInput : Input → State
  | .extendOk => .hasX
  | .extendError => .lost
  | .unrelatedError => .hasX

/-- Re-declaring `N` after the loss creates a fresh namespace. -/
def afterRedeclare : State → State
  | .hasX => .hasX
  | .freshN => .freshN
  | .lost => .freshN

/-- Native one-TU state: the earlier `N::x` survives the failed extension. -/
def nativeState : State := .hasX

/-- A failed namespace definition loses `N`. -/
theorem namespace_error_loses : afterInput .extendError = .lost := rfl

/-- A successful extension keeps `N::x`. -/
theorem namespace_ok_keeps : afterInput .extendOk = .hasX := rfl

/-- A failed unrelated input keeps `N::x`. -/
theorem unrelated_error_keeps : afterInput .unrelatedError = .hasX := rfl

/-- Re-declaring `N` after the loss creates a fresh namespace without `x`. -/
theorem redeclare_creates_fresh :
    afterRedeclare (afterInput .extendError) = .freshN := rfl

/-- Native keeps the earlier namespace. -/
theorem native_keeps : nativeState = .hasX := rfl

/-- The namespace-error loss differs from a harmless error. -/
theorem error_differs : afterInput .extendError ≠ afterInput .unrelatedError := by
  decide

/-- The driver hands the failed extension to `ParseAndExecute`. -/
theorem extend_line_action :
    ClangRepl.step [] "namespace N { int y = ; }".toList =
      .act (.parseAndExecute "namespace N { int y = ; }".toList) := by
  decide

end ClangRepl.NamespaceRollback
