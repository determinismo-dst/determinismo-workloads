import ClangRepl.Driver

/-!
# C88: a temporary `std::stringstream` misses libc++ stream/string helpers

```
#include <sstream>
std::stringstream().str().size()
1
```

A top-level temporary `std::stringstream` used for its value-returning `.str().size()` emits its
construction/str calls but not the inline libc++ stream/string helpers; the JIT reports
`Symbols not found` and the `(unsigned long) 0` line is lost. A named
`std::stringstream ss; ss.str().size()` and the same temporary inside a function body work.
`std::istringstream` and `std::ostringstream` temporaries fail the same way. Native
clang++/libc++ returns 0. This is the C44/C83/C86/C87 temporary-helper family for stream objects.
-/

namespace ClangRepl.SStringStreamTemp

/-- How the stringstream is used. -/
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
  | .tempStream => .missing "stringstream helpers"
  | .namedStream => .value 0
  | .functionBody => .value 0

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 0

/-- The temporary stringstream misses the helpers. -/
theorem temp_stream_missing :
    result .tempStream = .missing "stringstream helpers" := rfl

/-- A named stringstream works. -/
theorem named_stream_ok : result .namedStream = .value 0 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 0 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempStream ≠ result .namedStream := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 0 := rfl

/-- The driver hands the stringstream expression to `ParseAndExecute`. -/
theorem stream_line_action :
    ClangRepl.step [] "std::stringstream().str().size()".toList =
      .act (.parseAndExecute "std::stringstream().str().size()".toList) := by
  decide

end ClangRepl.SStringStreamTemp
