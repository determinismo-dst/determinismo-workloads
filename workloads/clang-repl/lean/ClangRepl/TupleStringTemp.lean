import ClangRepl.Driver

/-!
# C91: a temporary `tuple<std::string>` misses libc++ tuple helpers

```
#include <tuple>
#include <string>
std::get<0>(std::tuple<std::string>(std::string("hi"))).size()
1
```

A top-level temporary `std::tuple<std::string>` used for its value-returning
`std::get<0>(...).size()` emits its construction/get calls but not the inline libc++ tuple/string
helpers; the JIT reports `Symbols not found` and the `(unsigned long) 2` line is lost. A named
tuple and the same temporary inside a function body work. A temporary
`std::array<std::string,1>` fails the same way while named/function-body forms work. Native
clang++/libc++ returns 2. This is the C44/C66/C76/C81/C89 temporary-helper family for tuple/array
vocabulary types with string payloads.
-/

namespace ClangRepl.TupleStringTemp

/-- How the tuple is used. -/
inductive Use where
  | tempTuple
  | namedTuple
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary tuple misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempTuple => .missing "tuple helpers"
  | .namedTuple => .value 2
  | .functionBody => .value 2

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 2

/-- The temporary tuple misses the helpers. -/
theorem temp_tuple_missing :
    result .tempTuple = .missing "tuple helpers" := rfl

/-- A named tuple works. -/
theorem named_tuple_ok : result .namedTuple = .value 2 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 2 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempTuple ≠ result .namedTuple := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 2 := rfl

/-- The driver hands the tuple expression to `ParseAndExecute`. -/
theorem tuple_line_action :
    ClangRepl.step []
      "std::get<0>(std::tuple<std::string>(std::string(\"hi\"))).size()".toList =
      .act (.parseAndExecute
        "std::get<0>(std::tuple<std::string>(std::string(\"hi\"))).size()".toList) := by
  decide

end ClangRepl.TupleStringTemp
