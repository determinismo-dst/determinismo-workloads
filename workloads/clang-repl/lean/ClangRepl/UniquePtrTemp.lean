import ClangRepl.Driver

/-!
# C52: a temporary `std::unique_ptr` misses libc++ helpers at top level

```
#include <memory>
std::unique_ptr<int>(new int(7)).get() != 0
```

fails to materialize libc++ unique_ptr helpers:

```
Symbols not found: [ __ZNSt3__110unique_ptrIiNS_14default_deleteIiEEED1...,
__compressed_pair..., __value_init_tag, __clang_call_terminate, ... ]
```

A named `std::unique_ptr`, the same temporary inside a real function body, and the native
clang++/libc++ control work. `std::make_unique<int>(7)` and `std::unique_ptr<int[]>` temporaries
fail the same way; the bare temporary prints an address but reports the missing `D2`
destructor. This is the C44/C50/C51 temporary-helper family for `std::unique_ptr`.
-/

namespace ClangRepl.UniquePtrTemp

/-- How the unique_ptr is used. -/
inductive Use where
  | tempUnique
  | namedUnique
  | tempInFunction
  | makeUnique
  | tempArray
  deriving Repr, DecidableEq

inductive Outcome where
  | value (b : Bool)
  | missing
  deriving Repr, DecidableEq

/-- The result: temporaries miss the helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempUnique => .missing
  | .namedUnique => .value true
  | .tempInFunction => .value true
  | .makeUnique => .missing
  | .tempArray => .missing

/-- The temporary unique_ptr misses the helpers. -/
theorem temp_unique_missing : result .tempUnique = .missing := rfl

/-- A named unique_ptr works. -/
theorem named_unique_ok : result .namedUnique = .value true := rfl

/-- A temporary inside a function body works. -/
theorem fnbody_ok : result .tempInFunction = .value true := rfl

/-- `std::make_unique` temporaries miss them. -/
theorem make_unique_missing : result .makeUnique = .missing := rfl

/-- Array unique_ptr temporaries miss them. -/
theorem temp_array_missing : result .tempArray = .missing := rfl

/-- The driver hands the temporary expression to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "std::unique_ptr<int>(new int(7)).get() != 0".toList =
      .act (.parseAndExecute "std::unique_ptr<int>(new int(7)).get() != 0".toList) := by
  decide

end ClangRepl.UniquePtrTemp
