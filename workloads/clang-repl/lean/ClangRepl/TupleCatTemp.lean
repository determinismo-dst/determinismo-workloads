import ClangRepl.Driver

/-!
# C66: a top-level `std::tuple_cat` misses libc++ tuple helpers

```
#include <tuple>
#include <string>
std::tuple<std::string> a{"hi"}; std::tuple<int> b{2};
std::get<0>(std::tuple_cat(a,b)).size()
1
```

The `std::tuple_cat` call returns a tuple temporary that the value printer captures, so CodeGen
needs the inline libc++ tuple constructors/destructors and `__tuple_cat` helpers in the current
PTU. They are not emitted: the JIT reports `Symbols not found` for
`tuple<...>::~tuple`, `__tuple_cat`, `forward_as_tuple`, `__tuple_leaf`, string helpers, and so
on, and the `(unsigned long) 2` value line is lost. The same call inside a real function body
works, and a named tuple with `std::get` works. Native clang++/libc++ prints 2. This is the
C44/C50/C53 temporary-helper family for `std::tuple_cat`.
-/

namespace ClangRepl.TupleCatTemp

/-- How the tuple is used. -/
inductive Use where
  | topLevel
  | functionBody
  | namedTuple
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- The tuple_cat result: top-level misses helpers; function-body and named forms work. -/
def result : Use → Outcome
  | .topLevel => .missing "__tuple_cat"
  | .functionBody => .value 2
  | .namedTuple => .value 2

/-- Native one-TU tuple_cat works. -/
def nativeResult : Outcome := .value 2

/-- The top-level tuple_cat misses the helpers. -/
theorem top_level_missing : result .topLevel = .missing "__tuple_cat" := rfl

/-- The same call in a function body works. -/
theorem function_body_ok : result .functionBody = .value 2 := rfl

/-- A named tuple with `std::get` works. -/
theorem named_tuple_ok : result .namedTuple = .value 2 := rfl

/-- The top-level and function-body results differ. -/
theorem top_level_differs : result .topLevel ≠ result .functionBody := by
  decide

/-- Native one-TU tuple_cat works. -/
theorem native_ok : nativeResult = .value 2 := rfl

/-- The driver hands the tuple_cat expression to `ParseAndExecute`. -/
theorem tuple_cat_line_action :
    ClangRepl.step [] "std::get<0>(std::tuple_cat(a,b)).size()".toList =
      .act (.parseAndExecute "std::get<0>(std::tuple_cat(a,b)).size()".toList) := by
  decide

end ClangRepl.TupleCatTemp
