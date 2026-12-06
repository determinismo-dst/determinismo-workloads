import ClangRepl.Driver

/-!
# C81: a temporary `expected<std::string,int>` misses libc++ helpers

```
#include <expected>
#include <string>
std::expected<std::string,int>(std::string("hi")).value().size()
1
```

A top-level temporary `std::expected<std::string,int>` used for its value-returning
`.value().size()` emits the construction/value calls but not the inline libc++ expected/string
helpers (`expected::value`, `bad_expected_access`, string storage, and related code); the JIT
reports `Symbols not found` and the `(unsigned long) 2` line is lost. A named expected
(`std::expected<std::string,int> e(std::string("hi")); e.value().size()`) and the same
temporary inside a function body work. A temporary `std::pmr::string` fails the same way while
named/function-body forms work. Native clang++/libc++ returns 2. This is the C44/C72/C76
temporary-helper family for expected/pmr strings.
-/

namespace ClangRepl.ExpectedStringTemp

/-- How the expected object is used. -/
inductive Use where
  | tempExpected
  | namedExpected
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary expected misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempExpected => .missing "expected helpers"
  | .namedExpected => .value 2
  | .functionBody => .value 2

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 2

/-- The temporary expected misses the helpers. -/
theorem temp_expected_missing :
    result .tempExpected = .missing "expected helpers" := rfl

/-- A named expected works. -/
theorem named_expected_ok : result .namedExpected = .value 2 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 2 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempExpected ≠ result .namedExpected := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 2 := rfl

/-- The driver hands the expected expression to `ParseAndExecute`. -/
theorem expected_line_action :
    ClangRepl.step []
      "std::expected<std::string,int>(std::string(\"hi\")).value().size()".toList =
      .act (.parseAndExecute
        "std::expected<std::string,int>(std::string(\"hi\")).value().size()".toList) := by
  decide

end ClangRepl.ExpectedStringTemp
