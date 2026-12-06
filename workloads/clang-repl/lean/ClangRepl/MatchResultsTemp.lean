import ClangRepl.Driver

/-!
# C84: a temporary `std::match_results` misses libc++ regex helpers

```
#include <regex>
#include <string>
std::match_results<std::string::const_iterator>{}.empty()
1
```

A top-level temporary `std::match_results` used for its value-returning `.empty()` emits its
construction/empty call but not the inline libc++ regex/vector helpers (`sub_match` storage,
allocator deallocate, and related code); the JIT reports `Symbols not found` and the
`(bool) true` line is lost. A named match_results (`std::match_results<...> m; m.empty()`) and
the same temporary inside a function body work. Native clang++/libc++ returns true. A temporary
`recursive_directory_iterator` shows the same helper miss. This is the C44/C77/C80/C83
temporary-helper family for regex/filesystem objects.
-/

namespace ClangRepl.MatchResultsTemp

/-- How the match_results object is used. -/
inductive Use where
  | tempResults
  | namedResults
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (b : Bool)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary match_results misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempResults => .missing "match_results helpers"
  | .namedResults => .value true
  | .functionBody => .value true

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value true

/-- The temporary match_results misses the helpers. -/
theorem temp_results_missing :
    result .tempResults = .missing "match_results helpers" := rfl

/-- A named match_results works. -/
theorem named_results_ok : result .namedResults = .value true := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value true := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempResults ≠ result .namedResults := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value true := rfl

/-- The driver hands the match_results expression to `ParseAndExecute`. -/
theorem results_line_action :
    ClangRepl.step [] "std::match_results<std::string::const_iterator>{}.empty()".toList =
      .act (.parseAndExecute
        "std::match_results<std::string::const_iterator>{}.empty()".toList) := by
  decide

end ClangRepl.MatchResultsTemp
