import ClangRepl.Driver

/-!
# C106: a failed overload redefinition removes the earlier overload

```
int f(int x){ return 1; }
int f(double x){ return 2; }
f(1)
f(1.0)
int f(int x){ return unknown; }
f(1)
f(1.0)
1
```

The rejected `f(int)` redefinition changes overload resolution: `f(1)` now prints 2
(the `f(double)` overload) instead of 1. `CleanUpPTU`'s mixed lookup branch
(`IncrementalParser.cpp:203-214`) removes the current-PTU `f(int)` redeclaration; the earlier
`f(int)` definition is hidden behind that redeclaration and is not a separate lookup entry,
while the earlier `f(double)` entry remains. The model below formalizes the mechanism and the
invariant "a failed input preserves prior overload resolution"; resolving the `int` call after
the failed redefinition yields a counterexample (2 instead of 1). The real binary confirms it.
This is the overload-set counterpart of C97.
-/

namespace ClangRepl.OverloadRedefLoss

/-- The overload selected by the call argument. -/
inductive Sig where
  | int
  | double
  deriving Repr, DecidableEq

/-- The present overloads after a failed redefinition. -/
structure Overloads where
  intPresent : Bool
  doublePresent : Bool
  deriving Repr, DecidableEq

/-- Both overloads are defined. -/
def initial : Overloads := ⟨true, true⟩

/-- A failed redefinition of one signature removes that signature's prior entry; the other
overload remains in the lookup result. -/
def failedRedef : Sig → Overloads → Overloads
  | .int, o => { o with intPresent := false }
  | .double, o => { o with doublePresent := false }

/-- Overload resolution for an `int` or `double` call. -/
def resolve : Sig → Overloads → Nat
  | .int, o => if o.intPresent then 1 else if o.doublePresent then 2 else 0
  | .double, o => if o.doublePresent then 2 else if o.intPresent then 1 else 0

/-- The invariant: a failed input must preserve the prior overload resolution. -/
def preserves (s : Sig) : Bool :=
  resolve s (failedRedef s initial) == resolve s initial

/-- The failed int redefinition removes the int overload. -/
theorem failed_int_removes_int :
    (failedRedef .int initial).intPresent = false := rfl

/-- The int call now resolves to the double overload. -/
theorem failed_int_call_resolves_double :
    resolve .int (failedRedef .int initial) = 2 := rfl

/-- The failed double redefinition removes the double overload. -/
theorem failed_double_removes_double :
    (failedRedef .double initial).doublePresent = false := rfl

/-- The double call now resolves to the int overload. -/
theorem failed_double_call_resolves_int :
    resolve .double (failedRedef .double initial) = 1 := rfl

/-- The control int resolution. -/
theorem control_int : resolve .int initial = 1 := rfl

/-- The control double resolution. -/
theorem control_double : resolve .double initial = 2 := rfl

/-- The failed int redefinition violates the preservation invariant. -/
theorem failed_int_violates : preserves .int = false := rfl

/-- The driver hands the overload call to `ParseAndExecute`. -/
theorem overload_line_action :
    ClangRepl.step [] "f(1)".toList =
      .act (.parseAndExecute "f(1)".toList) := by
  decide

end ClangRepl.OverloadRedefLoss
