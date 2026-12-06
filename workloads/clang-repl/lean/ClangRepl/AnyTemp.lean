import ClangRepl.Driver

/-!
# C54: a temporary `std::any` misses libc++ any/storage helpers

```
#include <any>
std::any_cast<int>(std::any(7))
```

fails to materialize libc++ any helpers (`__any_imp::_SmallHandler`, `_Storage`, `_call`,
`bad_any_cast`, ...). A named `std::any` works. The same top-level temporary pattern fails for
`std::weak_ptr<int>(std::make_shared<int>(7)).lock().use_count()` (shared-count/vtable helpers)
and `std::pmr::vector<int>{1,2,3}.size()` (pmr/memory_resource helpers); the named forms work.
Native clang++/libc++ returns 7.

This is the C44/C53 temporary-helper family extended to any/weak_ptr/pmr.
-/

namespace ClangRepl.AnyTemp

/-- The type and whether it is a temporary or named object. -/
inductive Use where
  | tempAny
  | namedAny
  | tempWeak
  | namedWeak
  | tempPmr
  | namedPmr
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing
  deriving Repr, DecidableEq

/-- Temporaries miss the helpers; named objects work. -/
def result : Use → Outcome
  | .tempAny => .missing
  | .namedAny => .value 7
  | .tempWeak => .missing
  | .namedWeak => .value 2
  | .tempPmr => .missing
  | .namedPmr => .value 3

/-- The temporary any misses the helpers. -/
theorem temp_any_missing : result .tempAny = .missing := rfl

/-- A named any works. -/
theorem named_any_ok : result .namedAny = .value 7 := rfl

/-- The temporary weak_ptr misses them. -/
theorem temp_weak_missing : result .tempWeak = .missing := rfl

/-- A named weak_ptr works. -/
theorem named_weak_ok : result .namedWeak = .value 2 := rfl

/-- The temporary pmr vector misses them. -/
theorem temp_pmr_missing : result .tempPmr = .missing := rfl

/-- A named pmr vector works. -/
theorem named_pmr_ok : result .namedPmr = .value 3 := rfl

/-- The driver hands the temporary any expression to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "std::any_cast<int>(std::any(7))".toList =
      .act (.parseAndExecute "std::any_cast<int>(std::any(7))".toList) := by
  decide

end ClangRepl.AnyTemp
