import ClangRepl.Driver

/-!
# C82: a temporary `std::pmr::string` misses libc++ pmr/string helpers

```
#include <memory_resource>
#include <string>
std::pmr::string(std::pmr::string("hi")).size()
1
```

A top-level temporary `std::pmr::string` used for its value-returning `.size()` emits its
construction/size calls but not the inline libc++ pmr/string helpers; the JIT reports `Symbols
not found` and the `(unsigned long) 2` line is lost. A named `std::pmr::string s("hi");
s.size()` and the same temporary inside a function body work. Native clang++/libc++ returns 2.
This is the C44/C72/C81 temporary-helper family for allocator-aware strings.
-/

namespace ClangRepl.PmrStringTemp

/-- How the pmr string is used. -/
inductive Use where
  | tempPmr
  | namedPmr
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary pmr string misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempPmr => .missing "pmr::string helpers"
  | .namedPmr => .value 2
  | .functionBody => .value 2

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 2

/-- The temporary pmr string misses the helpers. -/
theorem temp_pmr_missing :
    result .tempPmr = .missing "pmr::string helpers" := rfl

/-- A named pmr string works. -/
theorem named_pmr_ok : result .namedPmr = .value 2 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 2 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempPmr ≠ result .namedPmr := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 2 := rfl

/-- The driver hands the pmr string expression to `ParseAndExecute`. -/
theorem pmr_line_action :
    ClangRepl.step [] "std::pmr::string(std::pmr::string(\"hi\")).size()".toList =
      .act (.parseAndExecute
        "std::pmr::string(std::pmr::string(\"hi\")).size()".toList) := by
  decide

end ClangRepl.PmrStringTemp
