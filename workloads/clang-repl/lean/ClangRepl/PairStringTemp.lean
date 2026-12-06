import ClangRepl.Driver

/-!
# C94: a temporary `pair<std::string,int>` misses libc++ pair helpers

```
#include <utility>
#include <string>
std::pair<std::string,int>(std::string("hi"),1).first.size()
1
```

A top-level temporary `std::pair<std::string,int>` used for its value-returning
`.first.size()` emits its construction/first calls but not the inline libc++ pair/string
helpers; the JIT reports `Symbols not found` and the `(unsigned long) 2` line is lost. A named
pair and the same temporary inside a function body work. Native clang++/libc++ returns 2. This
is the C44/C76/C89/C91/C92 temporary-helper family for vocabulary types with string payloads.
-/

namespace ClangRepl.PairStringTemp

/-- How the pair is used. -/
inductive Use where
  | tempPair
  | namedPair
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary pair misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempPair => .missing "pair helpers"
  | .namedPair => .value 2
  | .functionBody => .value 2

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 2

/-- The temporary pair misses the helpers. -/
theorem temp_pair_missing :
    result .tempPair = .missing "pair helpers" := rfl

/-- A named pair works. -/
theorem named_pair_ok : result .namedPair = .value 2 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 2 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempPair ≠ result .namedPair := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 2 := rfl

/-- The driver hands the pair expression to `ParseAndExecute`. -/
theorem pair_line_action :
    ClangRepl.step []
      "std::pair<std::string,int>(std::string(\"hi\"),1).first.size()".toList =
      .act (.parseAndExecute
        "std::pair<std::string,int>(std::string(\"hi\"),1).first.size()".toList) := by
  decide

end ClangRepl.PairStringTemp
