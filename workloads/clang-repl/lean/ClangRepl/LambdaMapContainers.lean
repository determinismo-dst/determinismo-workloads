import ClangRepl.Driver

/-!
# C48/C49: lambda-template global maps

## C48: `std::map` with a lambda comparator

```
#include <map>
auto cmp = [](int a, int b){ return a < b; };
std::map<int,int,decltype(cmp)> m(cmp);
m[1]=2; m[2]=3;
m.size()
```

SIGSEGVs when the inserts and the later `size()` see different `m` objects (the C45/C46/C47
lambda identity issue). A **const-callable** named functor works; the same lambda with the
inserts and size in one PTU, and a function-body read, work; native clang++/libc++ returns 2.

A non-const functor is not a REPL bug: libc++'s `diagnose_if` warns that the comparator lacks a
viable const call operator, and the subsequent helper materialization failure follows from that
invalid comparator.

## C49: `std::unordered_map` with a lambda hash

```
#include <unordered_map>
auto h = [](int x){ return (unsigned long)x; };
std::unordered_map<int,int,decltype(h)> m(0,h);
m[1]=2;
m.size()
```

aborts with `libc++abi: terminating due to uncaught exception of type std::overflow_error:
__next_prime overflow` when the later insert/size uses the duplicate object. A const hash
functor, the same lambda within one PTU, and a function-body access work; native returns 1.
-/

namespace ClangRepl.LambdaMapContainers

/-- The associative container. -/
inductive Container where
  | map
  | unorderedMap
  deriving Repr, DecidableEq

/-- The comparator/hash kind. -/
inductive Cmp where
  | lambda
  | constFunctor
  deriving Repr, DecidableEq

/-- The expected size after the inserts. -/
def expectedSize : Container → Nat
  | .map => 2
  | .unorderedMap => 1

inductive Outcome where
  | value (n : Nat)
  | crash
  | abort
  deriving Repr, DecidableEq

/-- The later size/insert; `samePtu` means the container and use are in one PTU. -/
def sizeAfterInsert (c : Container) (cmp : Cmp) (samePtu : Bool) : Outcome :=
  if samePtu then .value (expectedSize c)
  else match cmp with
    | .constFunctor => .value (expectedSize c)
    | .lambda =>
      match c with
      | .map => .crash
      | .unorderedMap => .abort

/-- Map + lambda comparator crashes in a later PTU. -/
theorem map_lambda_crashes :
    sizeAfterInsert .map .lambda false = .crash := rfl

/-- Unordered map + lambda hash aborts in a later PTU. -/
theorem unordered_lambda_aborts :
    sizeAfterInsert .unorderedMap .lambda false = .abort := rfl

/-- A const functor map works. -/
theorem map_functor_ok :
    sizeAfterInsert .map .constFunctor false = .value 2 := rfl

/-- A const hash functor works. -/
theorem unordered_functor_ok :
    sizeAfterInsert .unorderedMap .constFunctor false = .value 1 := rfl

/-- Map + lambda works within one PTU. -/
theorem map_lambda_same_ptu_ok :
    sizeAfterInsert .map .lambda true = .value 2 := rfl

/-- Unordered map + lambda works within one PTU. -/
theorem unordered_lambda_same_ptu_ok :
    sizeAfterInsert .unorderedMap .lambda true = .value 1 := rfl

end ClangRepl.LambdaMapContainers
