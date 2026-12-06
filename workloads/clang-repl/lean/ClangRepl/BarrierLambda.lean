import ClangRepl.Driver

/-!
# C46: a global `std::barrier` with a lambda completion crashes in a later PTU

```
#include <barrier>
#include <cstdio>
std::barrier b(1, []{ puts("C"); });
b.arrive_and_wait();
```

SIGSEGVs when `arrive_and_wait()` runs in a later PTU: the completion function pointer in the
barrier object is invalid. This is the same lambda-template identity issue as C45. A named
functor completion, a function pointer, no completion, the same lambda with the arrival in one
PTU, and a lambda barrier inside a real function body all work. Native clang++/libc++ prints
`C` and exits 0.

```
struct C { void operator()(){ puts("C"); } };
std::barrier<C> b(1, C{}); b.arrive_and_wait();   -> C
void f(){ puts("C"); } std::barrier<decltype(&f)> b(1, &f); ... -> C
std::barrier b(1); b.arrive_and_wait();          -> ok
std::barrier b(1, []{ puts("C"); }); b.arrive_and_wait();  (one PTU) -> C
```
-/

namespace ClangRepl.BarrierLambda

/-- The barrier's completion function kind. -/
inductive Completion where
  | lambda
  | functor
  | fnptr
  | none
  deriving Repr, DecidableEq

/-- Whether the completion type has a stable identity across PTUs. -/
def stableIdentity : Completion → Bool
  | .lambda => false
  | .functor => true
  | .fnptr => true
  | .none => true

inductive Outcome where
  | ok
  | crash
  deriving Repr, DecidableEq

/-- Arriving with a completion; `samePtu` means the barrier and the arrival were built in one
PTU. -/
def arrive (c : Completion) (samePtu : Bool) : Outcome :=
  if samePtu then .ok
  else if stableIdentity c then .ok else .crash

/-- A lambda completion used from a later PTU crashes. -/
theorem lambda_cross_ptu_crashes : arrive .lambda false = .crash := rfl

/-- A named functor completion works. -/
theorem functor_ok : arrive .functor false = .ok := rfl

/-- A function-pointer completion works. -/
theorem fnptr_ok : arrive .fnptr false = .ok := rfl

/-- No completion works. -/
theorem none_ok : arrive .none false = .ok := rfl

/-- The same lambda in one PTU works. -/
theorem lambda_same_ptu_ok : arrive .lambda true = .ok := rfl

/-- The driver hands `b.arrive_and_wait()` to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "b.arrive_and_wait()".toList =
      .act (.parseAndExecute "b.arrive_and_wait()".toList) := by
  decide

end ClangRepl.BarrierLambda
