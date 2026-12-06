import ClangRepl.Driver

/-!
# C102: a temporary `std::weak_ptr` misses libc++ helpers at top level

```
#include <memory>
std::shared_ptr<int> sp(new int(3));
std::weak_ptr<int>(sp).use_count()
1
```

A top-level temporary `std::weak_ptr<int>` constructed from a shared_ptr fails to
materialize the inline libc++ `weak_ptr`/`__shared_weak_count`/`__libcpp_relaxed_load`
helpers, so the JIT reports `Symbols not found` and the `(long) 1` line is lost.
`.expired()`, `.lock().use_count()`, and a default `std::weak_ptr<int>{}` temporary fail the
same way. A named `std::weak_ptr<int> wp(sp); wp.use_count()` and the same temporary inside a
function body work; the bare temporary prints an address but reports the missing `D2`
destructor. Native clang++/libc++ works. This is the C44/C52/C93/C101 temporary-helper family
for `std::weak_ptr`.
-/

namespace ClangRepl.WeakPtrTemp

/-- How the weak_ptr is used. -/
inductive Use where
  | tempWeak
  | namedWeak
  | tempInFunction
  | tempDefault
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- The temporary forms miss helpers; the named and function-body forms work. -/
def result : Use → Outcome
  | .tempWeak => .missing "weak_ptr helpers"
  | .namedWeak => .value 1
  | .tempInFunction => .value 1
  | .tempDefault => .missing "weak_ptr helpers"

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 1

/-- The temporary weak_ptr misses the helpers. -/
theorem temp_weak_missing :
    result .tempWeak = .missing "weak_ptr helpers" := rfl

/-- A named weak_ptr works. -/
theorem named_weak_ok : result .namedWeak = .value 1 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .tempInFunction = .value 1 := rfl

/-- A default temporary weak_ptr misses them too. -/
theorem default_temp_missing :
    result .tempDefault = .missing "weak_ptr helpers" := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempWeak ≠ result .namedWeak := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 1 := rfl

/-- The driver hands the weak_ptr expression to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "std::weak_ptr<int>(sp).use_count()".toList =
      .act (.parseAndExecute "std::weak_ptr<int>(sp).use_count()".toList) := by
  decide

end ClangRepl.WeakPtrTemp
