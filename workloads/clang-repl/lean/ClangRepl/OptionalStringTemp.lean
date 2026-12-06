import ClangRepl.Driver

/-!
# C90: a temporary `optional<std::string>` misses libc++ helpers

```
#include <optional>
#include <string>
std::optional<std::string>(std::string("hi")).value().size()
1
```

A top-level temporary `std::optional<std::string>` used for its value-returning
`.value().size()` emits its construction/value calls but not the inline libc++ optional/string
helpers; the JIT reports `Symbols not found` and the `(unsigned long) 2` line is lost. A named
optional and the same temporary inside a function body work. Temporary `std::tuple<std::string>`
and `std::array<std::string,1>` fail the same way while named/function-body forms work. Native
clang++/libc++ returns 2. This is the C44/C76/C81/C89 temporary-helper family for vocabulary
types with string payloads.
-/

namespace ClangRepl.OptionalStringTemp

/-- How the optional is used. -/
inductive Use where
  | tempOptional
  | namedOptional
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary optional misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempOptional => .missing "optional helpers"
  | .namedOptional => .value 2
  | .functionBody => .value 2

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 2

/-- The temporary optional misses the helpers. -/
theorem temp_optional_missing :
    result .tempOptional = .missing "optional helpers" := rfl

/-- A named optional works. -/
theorem named_optional_ok : result .namedOptional = .value 2 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 2 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempOptional ≠ result .namedOptional := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 2 := rfl

/-- The driver hands the optional expression to `ParseAndExecute`. -/
theorem optional_line_action :
    ClangRepl.step []
      "std::optional<std::string>(std::string(\"hi\")).value().size()".toList =
      .act (.parseAndExecute
        "std::optional<std::string>(std::string(\"hi\")).value().size()".toList) := by
  decide

end ClangRepl.OptionalStringTemp
