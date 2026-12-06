import ClangRepl.Driver

/-!
# C67: using a deprecated function/variable/method at top level crashes

```
[[deprecated]] int f(){ return 7; }
f()
1
```

Sema's deprecation path calls `ShouldDiagnoseAvailabilityInContext`, which asks the enclosing
`TopLevelStmtDecl` for its source range; `TopLevelStmtDecl::getSourceRange()` recurses and the
process SIGSEGVs before the warning or the value line. A deprecated variable, member function,
and function template crash the same way, and `-Wno-deprecated-declarations` does not help. A
deprecated *type* (`struct [[deprecated]] S; S s;`) only warns and works, as does a
non-deprecated function. Native clang++ warns and returns 7.
-/

namespace ClangRepl.DeprecatedContext

/-- The kind of deprecated entity used at top level. -/
inductive Use where
  | function
  | variable
  | method
  | templateFn
  | type
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | crash
  deriving Repr, DecidableEq

/-- Top-level use of a deprecated entity. -/
def result : Use → Outcome
  | .function => .crash
  | .variable => .crash
  | .method => .crash
  | .templateFn => .crash
  | .type => .value 1

/-- A non-deprecated function control. -/
def plainFunction : Outcome := .value 7

/-- Native one-TU use warns and returns 7. -/
def nativeFunction : Outcome := .value 7

/-- A deprecated function use crashes. -/
theorem deprecated_function_crashes : result .function = .crash := rfl

/-- A deprecated variable use crashes. -/
theorem deprecated_variable_crashes : result .variable = .crash := rfl

/-- A deprecated member function use crashes. -/
theorem deprecated_method_crashes : result .method = .crash := rfl

/-- A deprecated function template use crashes. -/
theorem deprecated_template_crashes : result .templateFn = .crash := rfl

/-- A deprecated type use only warns and works. -/
theorem deprecated_type_ok : result .type = .value 1 := rfl

/-- A non-deprecated function works. -/
theorem plain_function_ok : plainFunction = .value 7 := rfl

/-- Native one-TU use works. -/
theorem native_ok : nativeFunction = .value 7 := rfl

/-- The crash differs from the plain-function result. -/
theorem crash_differs : result .function ≠ plainFunction := by
  decide

/-- The driver hands the call to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "f()".toList = .act (.parseAndExecute "f()".toList) := by
  decide

end ClangRepl.DeprecatedContext
