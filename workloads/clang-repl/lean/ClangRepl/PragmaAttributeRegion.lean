import ClangRepl.Driver

/-!
# C75: `#pragma clang attribute`/`assume_nonnull` regions cannot span PTUs

```
#pragma clang attribute push(__attribute__((noinline)), apply_to=function)
int f(){ return 7; }
#pragma clang attribute pop
f()
1
```

Native clang++ accepts the push/function/pop sequence and returns 7. In clang-repl each input line is
a separate file for pragma-region accounting, so the push is reported as `unterminated '#pragma
clang attribute push' at end of file`, the function inside the region is lost (`f` is
undeclared), and the pop cannot match. A same-line `_Pragma` push/function/pop sequence works.
`#pragma clang assume_nonnull begin`/`end` has the same problem: begin reports `was not ended
within this file`, end reports `not currently inside`, while same-line `_Pragma`s work. Native
accepts both.
-/

namespace ClangRepl.PragmaAttributeRegion

/-- How the pragma region is written. -/
inductive Form where
  | separateLines
  | sameLinePragma
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | rejected
  deriving Repr, DecidableEq

/-- The function defined inside a `#pragma clang attribute push` region. -/
def pushValue : Form → Outcome
  | .separateLines => .rejected
  | .sameLinePragma => .value 7

/-- An `assume_nonnull begin`/`end` region: zero is a successful no-op. -/
def assumeValue : Form → Outcome
  | .separateLines => .rejected
  | .sameLinePragma => .value 0

/-- Native one-TU attribute push. -/
def nativePush : Outcome := .value 7

/-- Native one-TU assume_nonnull. -/
def nativeAssume : Outcome := .value 0

/-- The separate-line push region is rejected and loses `f`. -/
theorem separate_push_rejected : pushValue .separateLines = .rejected := rfl

/-- A same-line `_Pragma` push region works. -/
theorem same_line_push_ok : pushValue .sameLinePragma = .value 7 := rfl

/-- Native accepts the separate-line push region. -/
theorem native_push_ok : nativePush = .value 7 := rfl

/-- The separate-line and same-line push results differ. -/
theorem push_differs : pushValue .separateLines ≠ pushValue .sameLinePragma := by
  decide

/-- The separate-line assume_nonnull region is rejected. -/
theorem separate_assume_rejected : assumeValue .separateLines = .rejected := rfl

/-- Same-line assume_nonnull `_Pragma`s work. -/
theorem same_line_assume_ok : assumeValue .sameLinePragma = .value 0 := rfl

/-- Native accepts the separate-line assume_nonnull region. -/
theorem native_assume_ok : nativeAssume = .value 0 := rfl

/-- The separate-line and same-line assume results differ. -/
theorem assume_differs : assumeValue .separateLines ≠ assumeValue .sameLinePragma := by
  decide

/-- The driver hands the push line to `ParseAndExecute`. -/
theorem push_line_action :
    ClangRepl.step [] "#pragma clang attribute push(__attribute__((noinline)), apply_to=function)".toList =
      .act (.parseAndExecute
        "#pragma clang attribute push(__attribute__((noinline)), apply_to=function)".toList) := by
  decide

end ClangRepl.PragmaAttributeRegion
