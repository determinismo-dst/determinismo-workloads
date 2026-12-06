import ClangRepl.Driver

/-!
# C85: a temporary recursive_directory_iterator misses libc++ helpers

```
#include <filesystem>
std::filesystem::path p("/tmp");
(*std::filesystem::recursive_directory_iterator(p)).path().string().size() != 0
1
```

With a named path, a top-level temporary `recursive_directory_iterator(p)` is dereferenced. The
expression emits the iterator/entry path calls but not the inline libc++ iterator/string
definitions; the JIT reports `Symbols not found` for
`recursive_directory_iterator::~recursive_directory_iterator`, `directory_entry::path`, and
related helpers, and the `(bool) true` line is lost. A named iterator
(`recursive_directory_iterator it(p); (*it).path()...`) and the same expression inside a
function body work, as does a range-for. Native clang++/libc++ returns true. This is the
C77/C83/C84 temporary-helper family for the recursive iterator.
-/

namespace ClangRepl.RecursiveIteratorTemp

/-- How the iterator is used. -/
inductive Use where
  | tempIterator
  | namedIterator
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (b : Bool)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary recursive iterator misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempIterator => .missing "recursive_directory_iterator helpers"
  | .namedIterator => .value true
  | .functionBody => .value true

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value true

/-- The temporary iterator misses the helpers. -/
theorem temp_iterator_missing :
    result .tempIterator = .missing "recursive_directory_iterator helpers" := rfl

/-- A named iterator works. -/
theorem named_iterator_ok : result .namedIterator = .value true := rfl

/-- The same dereference inside a function body works. -/
theorem function_body_ok : result .functionBody = .value true := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempIterator ≠ result .namedIterator := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value true := rfl

/-- The driver hands the recursive iterator expression to `ParseAndExecute`. -/
theorem iterator_line_action :
    ClangRepl.step []
      "(*std::filesystem::recursive_directory_iterator(p)).path().string().size()".toList =
      .act (.parseAndExecute
        "(*std::filesystem::recursive_directory_iterator(p)).path().string().size()".toList) := by
  decide

end ClangRepl.RecursiveIteratorTemp
