import ClangRepl.Driver

/-!
# C86: a temporary `istringstream` misses libc++ stream/string helpers

```
#include <sstream>
std::istringstream("42").get()
1
```

A top-level temporary `std::istringstream` used for its value-returning `.get()` emits its
construction/get calls but not the inline libc++ stream/string helpers
(`basic_streambuf::setg`, string storage, and related code); the JIT reports `Symbols not found`
and the `(int) 52` line is lost. A named `std::istringstream is("42"); is.get()` and the same
temporary inside a function body work. `std::ostringstream` and `std::stringstream` temporaries
fail the same way. Native clang++/libc++ returns 52. This is the C44/C83 temporary-helper family
for stream objects.
-/

namespace ClangRepl.IStringStreamTemp

/-- How the input stream is used. -/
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
  | .tempStream => .missing "istringstream helpers"
  | .namedStream => .value 52
  | .functionBody => .value 52

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 52

/-- The temporary istringstream misses the helpers. -/
theorem temp_stream_missing :
    result .tempStream = .missing "istringstream helpers" := rfl

/-- A named istringstream works. -/
theorem named_stream_ok : result .namedStream = .value 52 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 52 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempStream ≠ result .namedStream := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 52 := rfl

/-- The driver hands the istringstream expression to `ParseAndExecute`. -/
theorem stream_line_action :
    ClangRepl.step [] "std::istringstream(\"42\").get()".toList =
      .act (.parseAndExecute "std::istringstream(\"42\").get()".toList) := by
  decide

end ClangRepl.IStringStreamTemp
