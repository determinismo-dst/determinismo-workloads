import ClangRepl.Driver

/-!
# C101: a temporary `std::shared_ptr` misses libc++ helpers at top level

```
#include <memory>
std::shared_ptr<int>(new int(3)).use_count()
```

A temporary `std::shared_ptr<int>` constructed directly from a raw pointer fails to
materialize the inline libc++ `__shared_ptr_pointer`, `__compressed_pair`, deleter, and
`__libcpp_deallocate` helpers, so the JIT reports `Symbols not found` and the
`(long) 1` line is lost. A named `std::shared_ptr<int> sp(new int(3)); sp.use_count()`,
the same temporary inside a function body, and `std::make_shared<int>(4).use_count()` all
work. The bare temporary prints an address but reports the missing `D2` destructor. Native
clang++/libc++ prints 1. This is the C44/C52/C93 temporary-helper family for
`std::shared_ptr`.
-/

namespace ClangRepl.SharedPtrTemp

/-- How the shared_ptr is used. -/
inductive Use where
  | tempShared
  | namedShared
  | tempInFunction
  | makeShared
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- The temporary direct form misses helpers; the other forms work. -/
def result : Use → Outcome
  | .tempShared => .missing "shared_ptr helpers"
  | .namedShared => .value 1
  | .tempInFunction => .value 1
  | .makeShared => .value 1

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 1

/-- The temporary direct shared_ptr misses the helpers. -/
theorem temp_shared_missing :
    result .tempShared = .missing "shared_ptr helpers" := rfl

/-- A named shared_ptr works. -/
theorem named_shared_ok : result .namedShared = .value 1 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .tempInFunction = .value 1 := rfl

/-- `std::make_shared` works. -/
theorem make_shared_ok : result .makeShared = .value 1 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempShared ≠ result .namedShared := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 1 := rfl

/-- The driver hands the shared_ptr expression to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "std::shared_ptr<int>(new int(3)).use_count()".toList =
      .act (.parseAndExecute
        "std::shared_ptr<int>(new int(3)).use_count()".toList) := by
  decide

end ClangRepl.SharedPtrTemp
