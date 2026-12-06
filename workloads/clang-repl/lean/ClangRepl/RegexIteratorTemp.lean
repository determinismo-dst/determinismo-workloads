import ClangRepl.Driver

/-!
# C80: a temporary sregex_iterator misses libc++ match helpers

```
#include <regex>
#include <string>
std::string s = "a1 b2"; std::regex re("[a-z][0-9]");
(*std::sregex_iterator(s.begin(), s.end(), re)).str().size()
1
```

A top-level temporary `std::sregex_iterator` is dereferenced to get the first match. The
expression emits the iterator/match calls but not the inline libc++ regex/vector helpers; the
JIT reports `Symbols not found` for the match/vector machinery and the `(unsigned long) 2` line
is lost. A named `std::sregex_iterator it(...); (*it).str().size()` and the same dereference
inside a function body work. `std::sregex_token_iterator` fails the same way. Native
clang++/libc++ returns 2. A temporary `std::pmr::string` and `std::expected<std::string,int>`
also miss helper definitions while named/function-body forms work.
-/

namespace ClangRepl.RegexIteratorTemp

/-- How the regex iterator is used. -/
inductive Use where
  | tempIterator
  | namedIterator
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary iterator misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempIterator => .missing "regex_iterator helpers"
  | .namedIterator => .value 2
  | .functionBody => .value 2

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 2

/-- The temporary iterator misses the helpers. -/
theorem temp_iterator_missing :
    result .tempIterator = .missing "regex_iterator helpers" := rfl

/-- A named iterator works. -/
theorem named_iterator_ok : result .namedIterator = .value 2 := rfl

/-- The same dereference inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 2 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempIterator ≠ result .namedIterator := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 2 := rfl

/-- The driver hands the regex iterator expression to `ParseAndExecute`. -/
theorem iterator_line_action :
    ClangRepl.step [] "(*std::sregex_iterator(s.begin(), s.end(), re)).str().size()".toList =
      .act (.parseAndExecute
        "(*std::sregex_iterator(s.begin(), s.end(), re)).str().size()".toList) := by
  decide

end ClangRepl.RegexIteratorTemp
