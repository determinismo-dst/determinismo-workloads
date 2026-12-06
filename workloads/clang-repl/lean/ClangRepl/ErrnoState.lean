import ClangRepl.Driver

/-!
# C70: JIT symbol resolution clobbers `errno` between inputs

```
#include <cerrno>
errno = 42;
errno
1
```

`errno` is set to 42 in one PTU but the next PTU reads 2 (ENOENT): the JIT performs its own
symbol lookups before running the input, and those lookups set `errno`. Setting `errno` to 0 or
123 has the same result, and `errno == 42` is false. Setting and reading in one input, storing
the value in the same input, and reading within a function body all keep 42. Native code reads
42. This is the `errno` counterpart of C69 (`dlerror`).
-/

namespace ClangRepl.ErrnoState

/-- Where the `errno` read is relative to the assignment. -/
inductive Placement where
  | samePtu
  | laterPtu
  deriving Repr, DecidableEq

/-- The `errno` value after setting it to 42. -/
def errnoValue : Placement → Nat
  | .samePtu => 42
  | .laterPtu => 2

/-- Native one-TU value. -/
def nativeValue : Nat := 42

/-- A value stored in the same input. -/
def storedValue : Nat := 42

/-- A value read inside a function body. -/
def functionValue : Nat := 42

/-- Setting and reading in one input keeps 42. -/
theorem same_ptu_42 : errnoValue .samePtu = 42 := rfl

/-- A later input sees the JIT's ENOENT. -/
theorem later_ptu_2 : errnoValue .laterPtu = 2 := rfl

/-- The later and same-input values differ. -/
theorem later_differs : errnoValue .laterPtu ≠ errnoValue .samePtu := by
  decide

/-- Native one-TU reads 42. -/
theorem native_42 : nativeValue = 42 := rfl

/-- A same-input store reads 42. -/
theorem stored_42 : storedValue = 42 := rfl

/-- A function-body read sees its own 42. -/
theorem function_42 : functionValue = 42 := rfl

/-- The driver hands the `errno` expression to `ParseAndExecute`. -/
theorem errno_line_action :
    ClangRepl.step [] "errno".toList = .act (.parseAndExecute "errno".toList) := by
  decide

end ClangRepl.ErrnoState
