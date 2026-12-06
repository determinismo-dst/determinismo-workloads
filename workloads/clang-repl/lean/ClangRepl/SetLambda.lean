import ClangRepl.Driver

/-!
# C47: a global `std::set` with a lambda comparator crashes after inserts

```
#include <set>
auto cmp = [](int a, int b){ return a < b; };
std::set<int, decltype(cmp)> s(cmp);
s.insert(1); s.insert(2);
s.size()
```

SIGSEGVs when the insert PTU and the size PTU see different `s` objects (the C45/C46 lambda
identity issue). Within one PTU the insert and size work; a function-body access works; a
named functor comparator and the default comparator work; native clang++/libc++ returns 2.

The same lambda identity issue affects `std::map` (later `size()`/`m[1]` SIGSEGV) and
`std::unordered_map` with lambda hash/equality (SIGABRT).
-/

namespace ClangRepl.SetLambda

/-- The comparator kind. -/
inductive Cmp where
  | lambda
  | functor
  deriving Repr, DecidableEq

def stableIdentity : Cmp → Bool
  | .lambda => false
  | .functor => true

inductive Outcome where
  | value (n : Nat)
  | crash
  deriving Repr, DecidableEq

/-- The set size after two inserts; `samePtu` means inserts and size share one PTU. -/
def sizeAfterInsert (c : Cmp) (samePtu : Bool) : Outcome :=
  if samePtu then .value 2
  else match c with
    | .lambda => .crash
    | .functor => .value 2

/-- A lambda-comparator set crashes when the size is read in a later PTU. -/
theorem lambda_cross_ptu_crashes : sizeAfterInsert .lambda false = .crash := rfl

/-- A named functor works. -/
theorem functor_ok : sizeAfterInsert .functor false = .value 2 := rfl

/-- The lambda set works within one PTU. -/
theorem lambda_same_ptu_ok : sizeAfterInsert .lambda true = .value 2 := rfl

/-- The driver hands `s.size()` to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "s.size()".toList = .act (.parseAndExecute "s.size()".toList) := by
  decide

end ClangRepl.SetLambda
