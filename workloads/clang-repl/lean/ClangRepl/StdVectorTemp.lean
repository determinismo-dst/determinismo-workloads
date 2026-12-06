import ClangRepl.Driver

/-!
# C44: a temporary `std::vector` misses libc++ inline helpers at top level

```
#include <vector>
std::vector<int>{1,2,3}.size()
```

fails to materialize:

```
JIT session error: Symbols not found: [ __unwrap_range_impl..., __to_address...,
__unwrap_iter_impl... ]
```

The top-level `__stmts__` path emits the temporary vector's construction/destruction calls but
does not emit the inline libc++ template helpers they use. A named vector and the same
temporary inside a real function body work:

```
std::vector<int> v{1,2,3}; v.size()      -> 3
int g(){ return std::vector<int>{1,2,3}.size(); } g() -> 3
```

`std::vector<S>` with a user destructor fails the same way (`__advance`,
`_AllocatorDestroyRangeReverse`, `__libcpp_numeric_limits`), while a named vector<S> works.
The native clang++/libc++ control runs. This is the libc++-template counterpart of C43.
-/

namespace ClangRepl.StdVectorTemp

/-- How the vector is used. -/
inductive Use where
  | namedVector
  | tempVector
  | tempInFunction
  deriving Repr, DecidableEq

/-- The top-level temporary path needs the inline helpers. -/
def needsHelpers : Use → Bool
  | .namedVector => false
  | .tempVector => true
  | .tempInFunction => true

/-- Whether those helpers are emitted/linked on the path. -/
def helpersEmitted : Use → Bool
  | .namedVector => true
  | .tempVector => false
  | .tempInFunction => true

def ok (u : Use) : Bool :=
  !needsHelpers u || helpersEmitted u

/-- A top-level temporary vector misses the helpers. -/
theorem temp_vector_missing : ok .tempVector = false := by
  decide

/-- A named vector works. -/
theorem named_vector_ok : ok .namedVector = true := by
  decide

/-- A temporary inside a function body works. -/
theorem function_body_ok : ok .tempInFunction = true := by
  decide

/-- The top-level temporary and named paths differ. -/
theorem temp_differs_from_named : ok .tempVector ≠ ok .namedVector := by
  decide

/-- The driver hands the temporary vector expression to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "std::vector<int>{1,2,3}.size()".toList =
      .act (.parseAndExecute "std::vector<int>{1,2,3}.size()".toList) := by
  decide

end ClangRepl.StdVectorTemp
