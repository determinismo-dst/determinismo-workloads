import ClangRepl.Driver

/-!
# C95: a temporary `valarray<int>` misses libc++ valarray helpers

```
#include <valarray>
std::valarray<int>{1,2,3}.sum()
1
```

A top-level temporary `std::valarray<int>` used for its value-returning `.sum()` emits its
construction/sum calls but not the inline libc++ valarray helpers; the JIT reports
`Symbols not found` and the `(int) 6` line is lost. A named valarray and the same temporary
inside a function body work. Native clang++/libc++ returns 6. This is the
C44/C76/C89/C91/C92/C94 temporary-helper family for value-returning container temporaries.
-/

namespace ClangRepl.ValarrayTemp

/-- How the valarray is used. -/
inductive Use where
  | tempValarray
  | namedValarray
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary valarray misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempValarray => .missing "valarray helpers"
  | .namedValarray => .value 6
  | .functionBody => .value 6

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 6

/-- The temporary valarray misses the helpers. -/
theorem temp_valarray_missing :
    result .tempValarray = .missing "valarray helpers" := rfl

/-- A named valarray works. -/
theorem named_valarray_ok : result .namedValarray = .value 6 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 6 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempValarray ≠ result .namedValarray := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 6 := rfl

/-- The driver hands the valarray expression to `ParseAndExecute`. -/
theorem valarray_line_action :
    ClangRepl.step [] "std::valarray<int>{1,2,3}.sum()".toList =
      .act (.parseAndExecute "std::valarray<int>{1,2,3}.sum()".toList) := by
  decide

end ClangRepl.ValarrayTemp
