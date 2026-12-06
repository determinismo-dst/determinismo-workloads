import ClangRepl.Driver

/-!
# C87: a temporary `std::ostringstream` misses libc++ stream/string helpers

```
#include <sstream>
std::ostringstream().str().size()
1
```

A top-level temporary `std::ostringstream` used for its value-returning `.str().size()` emits its
construction/str calls but not the inline libc++ stream/string helpers; the JIT reports
`Symbols not found` and the `(unsigned long) 0` line is lost. A named
`std::ostringstream os; os.str().size()` and the same temporary inside a function body work.
`std::istringstream` and `std::stringstream` temporaries fail the same way. Native
clang++/libc++ returns 0. This is the C44/C83/C86 temporary-helper family for stream objects.
-/

namespace ClangRepl.OStringStreamTemp

/-- How the output stream is used. -/
inductive Use where
  | tempStream
  | namedStream
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary stream misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempStream => .missing "ostringstream helpers"
  | .namedStream => .value 0
  | .functionBody => .value 0

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 0

/-- The temporary ostringstream misses the helpers. -/
theorem temp_stream_missing :
    result .tempStream = .missing "ostringstream helpers" := rfl

/-- A named ostringstream works. -/
theorem named_stream_ok : result .namedStream = .value 0 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 0 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempStream ≠ result .namedStream := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 0 := rfl

/-- The driver hands the ostringstream expression to `ParseAndExecute`. -/
theorem stream_line_action :
    ClangRepl.step [] "std::ostringstream().str().size()".toList =
      .act (.parseAndExecute "std::ostringstream().str().size()".toList) := by
  decide

end ClangRepl.OStringStreamTemp
