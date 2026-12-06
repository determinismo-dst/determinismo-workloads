import ClangRepl.Driver

/-!
# C77: a temporary directory_iterator misses libc++ iterator helpers

```
#include <filesystem>
std::filesystem::path p("/tmp");
(*std::filesystem::directory_iterator(p)).path().string().size() != 0
1
```

With a named path (so C50's path temporary is not involved), a top-level temporary
`directory_iterator(p)` is dereferenced. The expression emits the iterator's
construction/destruction and the entry path/string helpers, but the inline libc++ definitions are
not emitted: the JIT reports `Symbols not found` for `directory_iterator::~directory_iterator`,
`path::string`, and related helpers, and the `(bool) true` line is lost. A named
`directory_iterator it(p); (*it).path()...` and the same expression inside a function body work,
as does a range-for over the iterator. Native clang++/libc++ returns true.
-/

namespace ClangRepl.DirectoryIteratorTemp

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

/-- A temporary iterator misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempIterator => .missing "directory_iterator helpers"
  | .namedIterator => .value true
  | .functionBody => .value true

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value true

/-- The temporary iterator misses the helpers. -/
theorem temp_iterator_missing :
    result .tempIterator = .missing "directory_iterator helpers" := rfl

/-- A named iterator works. -/
theorem named_iterator_ok : result .namedIterator = .value true := rfl

/-- The same dereference inside a function body works. -/
theorem function_body_ok : result .functionBody = .value true := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempIterator ≠ result .namedIterator := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value true := rfl

/-- The driver hands the iterator expression to `ParseAndExecute`. -/
theorem iterator_line_action :
    ClangRepl.step [] "(*std::filesystem::directory_iterator(p)).path()".toList =
      .act (.parseAndExecute
        "(*std::filesystem::directory_iterator(p)).path()".toList) := by
  decide

end ClangRepl.DirectoryIteratorTemp
