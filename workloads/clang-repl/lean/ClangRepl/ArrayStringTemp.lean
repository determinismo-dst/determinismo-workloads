import ClangRepl.Driver

/-!
# C92: a temporary `array<std::string,1>` misses libc++ helpers

```
#include <array>
#include <string>
std::array<std::string,1>{std::string("hi")}[0].size()
1
```

A top-level temporary `std::array<std::string,1>` used for its value-returning
`[0].size()` emits its construction/index calls but not the inline libc++ array/string helpers;
the JIT reports `Symbols not found` and the `(unsigned long) 2` line is lost. A named array and
the same temporary inside a function body work. Native clang++/libc++ returns 2. This is the
C44/C66/C76/C81/C89/C91 temporary-helper family for tuple/array vocabulary types with string
payloads.
-/

namespace ClangRepl.ArrayStringTemp

/-- How the array is used. -/
inductive Use where
  | tempArray
  | namedArray
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary array misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempArray => .missing "array helpers"
  | .namedArray => .value 2
  | .functionBody => .value 2

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 2

/-- The temporary array misses the helpers. -/
theorem temp_array_missing :
    result .tempArray = .missing "array helpers" := rfl

/-- A named array works. -/
theorem named_array_ok : result .namedArray = .value 2 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 2 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempArray ≠ result .namedArray := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 2 := rfl

/-- The driver hands the array expression to `ParseAndExecute`. -/
theorem array_line_action :
    ClangRepl.step []
      "std::array<std::string,1>{std::string(\"hi\")}[0].size()".toList =
      .act (.parseAndExecute
        "std::array<std::string,1>{std::string(\"hi\")}[0].size()".toList) := by
  decide

end ClangRepl.ArrayStringTemp
