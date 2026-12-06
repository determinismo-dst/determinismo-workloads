import ClangRepl.Driver

/-!
# C57: each PTU opens a fresh anonymous namespace

```
namespace { int x = 1; }
namespace { int x = 2; }
x
1
```

Within one translation unit, all `namespace { ... }` definitions denote the same unnamed
namespace, so the second `x` is a redefinition: native clang++ rejects it and the first `x`
remains usable. clang-repl instead treats the second PTU's unnamed namespace as a fresh scope,
accepts the duplicate, and the later `x` is ambiguous between two candidate `x`s (and fails to
parse). The same two definitions in one PTU are correctly rejected as a redefinition.

Reopening the unnamed namespace with a *different* name works in both, and the members of all
blocks are visible together; the bug is specific to the same name across PTU boundaries.
-/

namespace ClangRepl.AnonymousNamespace

/-- Whether the second `namespace { ... }` reopens the same unnamed namespace. -/
inductive Scope where
  | reopened
  | fresh
  deriving Repr, DecidableEq

/-- The result of looking up `x` after the duplicate definition. -/
inductive Lookup where
  | value (n : Nat)
  | ambiguous
  deriving Repr, DecidableEq

/-- Native clang++ reopens the same unnamed namespace within a TU. -/
def nativeScope : Scope := .reopened

/-- clang-repl gives each PTU's unnamed namespace definition a fresh scope. -/
def replScope : Scope := .fresh

/-- A duplicate `x` is a redefinition in a shared unnamed namespace. -/
def reportsRedefinition : Scope → Bool
  | .reopened => true
  | .fresh => false

/-- Looking up `x` after the duplicate definition. -/
def lookupX : Scope → Lookup
  | .reopened => .value 1
  | .fresh => .ambiguous

/-- Reopening the unnamed namespace with a different member works. -/
def differentNames : Lookup := .value 3

/-- Native reports the redefinition. -/
theorem native_redefinition : reportsRedefinition nativeScope = true := rfl

/-- clang-repl silently accepts the duplicate. -/
theorem repl_accepts_duplicate : reportsRedefinition replScope = false := rfl

/-- Native keeps the first `x` usable. -/
theorem native_x_ok : lookupX nativeScope = .value 1 := rfl

/-- clang-repl makes the later `x` ambiguous. -/
theorem repl_x_ambiguous : lookupX replScope = .ambiguous := rfl

/-- The REPL's lookup differs from native. -/
theorem repl_differs : lookupX replScope ≠ lookupX nativeScope := by
  decide

/-- A different-name reopen still works. -/
theorem different_names_ok : differentNames = .value 3 := rfl

/-- The driver hands the second namespace definition to `ParseAndExecute`. -/
theorem second_line_action :
    ClangRepl.step [] "namespace { int x = 2; }".toList =
      .act (.parseAndExecute "namespace { int x = 2; }".toList) := by
  decide

end ClangRepl.AnonymousNamespace
