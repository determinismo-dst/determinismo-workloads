import ClangRepl.Driver

/-!
# C89: a temporary `variant<std::string,int>` misses libc++ helpers

```
#include <variant>
#include <string>
std::get<std::string>(std::variant<std::string,int>(std::string("hi"))).size()
1
```

A top-level temporary `std::variant<std::string,int>` used for its value-returning
`std::get<...>().size()` emits its construction/get calls but not the inline libc++
variant/string helpers; the JIT reports `Symbols not found` and the `(unsigned long) 2` line is
lost. A named variant and the same temporary inside a function body work. A temporary
`std::optional<std::string>`, `std::tuple<std::string>`, or `std::array<std::string,1>` fails
the same way while named/function-body forms work. Native clang++/libc++ returns 2. This is the
C44/C76/C81 temporary-helper family for vocabulary types with string payloads.
-/

namespace ClangRepl.VariantStringTemp

/-- How the variant is used. -/
inductive Use where
  | tempVariant
  | namedVariant
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary variant misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempVariant => .missing "variant helpers"
  | .namedVariant => .value 2
  | .functionBody => .value 2

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 2

/-- The temporary variant misses the helpers. -/
theorem temp_variant_missing :
    result .tempVariant = .missing "variant helpers" := rfl

/-- A named variant works. -/
theorem named_variant_ok : result .namedVariant = .value 2 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 2 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempVariant ≠ result .namedVariant := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 2 := rfl

/-- The driver hands the variant expression to `ParseAndExecute`. -/
theorem variant_line_action :
    ClangRepl.step []
      "std::get<std::string>(std::variant<std::string,int>(std::string(\"hi\"))).size()".toList =
      .act (.parseAndExecute
        "std::get<std::string>(std::variant<std::string,int>(std::string(\"hi\"))).size()".toList) := by
  decide

end ClangRepl.VariantStringTemp
