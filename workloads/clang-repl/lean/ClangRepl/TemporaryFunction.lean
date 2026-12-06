import ClangRepl.Driver

/-!
# C51: a temporary `std::function` fails at top level

```
#include <functional>
std::function<int(int)>([](int x){ return x + 1; })(1)
```

SIGSEGVs in the Itanium mangler (the C41 lambda-template issue): the lambda type is a template
argument to the `std::function` constructor at top level.

With a **free function** or a **const functor**, the temporary does not crash but fails to
materialize libc++ `__function` helpers (`__base`, `__allocator_destructor`, tuple machinery).
A **named** `std::function` and the same temporary inside a real function body work. Native
clang++/libc++ returns 2.
-/

namespace ClangRepl.TemporaryFunction

/-- What the temporary `std::function` is constructed from. -/
inductive Arg where
  | lambda
  | freeFn
  | functor
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | crash
  | missing
  deriving Repr, DecidableEq

/-- Calling a temporary `std::function` at top level. -/
def callTemp : Arg → Outcome
  | .lambda => .crash
  | .freeFn => .missing
  | .functor => .missing

/-- A named `std::function` works. -/
def callNamed : Outcome := .value 2

/-- The same temporary inside a real function body works. -/
def callFnBody : Outcome := .value 2

/-- The lambda temporary crashes in the mangler. -/
theorem lambda_temp_crashes : callTemp .lambda = .crash := rfl

/-- A free-function temporary misses the helpers. -/
theorem free_temp_missing : callTemp .freeFn = .missing := rfl

/-- A functor temporary misses the helpers. -/
theorem functor_temp_missing : callTemp .functor = .missing := rfl

/-- A named `std::function` works. -/
theorem named_ok : callNamed = .value 2 := rfl

/-- A function-body temporary works. -/
theorem fnbody_ok : callFnBody = .value 2 := rfl

/-- The driver hands the temporary call to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "std::function<int(int)>([](int x){ return x + 1; })(1)".toList =
      .act (.parseAndExecute
        "std::function<int(int)>([](int x){ return x + 1; })(1)".toList) := by
  decide

end ClangRepl.TemporaryFunction
