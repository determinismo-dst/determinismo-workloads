import ClangRepl.Driver

/-!
# C103: a lambda-deleter temporary smart pointer crashes the Itanium mangler

```
#include <memory>
std::shared_ptr<int>(new int(3), [](int* p){ delete p; }).use_count()
1
```

A top-level temporary `std::shared_ptr<int>` constructed with a lambda deleter SIGSEGVs in
`CXXNameMangler::mangleUnqualifiedName` (the stack shows repeated mangleUnqualifiedName /
manglePrefix / mangleNestedName frames) while naming the constructor specialization's lambda
closure type. The lambda has no enclosing function context at top level. A named shared_ptr
with the same deleter and the same temporary inside a function body work; native clang++
prints 1. `std::unique_ptr<int, void(*)(int*)>(new int(3), lambda)` crashes the same way.
This is the C16/C41 top-level-lambda mangler root for smart-pointer constructor templates;
a free-function deleter instead hits the C101 missing-helper path.
-/

namespace ClangRepl.CustomDeleterMangler

/-- How the custom-deleter smart pointer is used. -/
inductive Use where
  | tempCustom
  | namedCustom
  | tempInFunction
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | manglerCrash
  deriving Repr, DecidableEq

/-- The temporary form crashes the mangler; named and function-body forms work. -/
def result : Use → Outcome
  | .tempCustom => .manglerCrash
  | .namedCustom => .value 1
  | .tempInFunction => .value 1

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 1

/-- The temporary custom-deleter shared_ptr crashes the mangler. -/
theorem temp_custom_crashes :
    result .tempCustom = .manglerCrash := rfl

/-- A named custom-deleter shared_ptr works. -/
theorem named_custom_ok : result .namedCustom = .value 1 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .tempInFunction = .value 1 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempCustom ≠ result .namedCustom := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 1 := rfl

/-- The driver hands the custom-deleter expression to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step []
      "std::shared_ptr<int>(new int(3), [](int* p){ delete p; }).use_count()".toList =
      .act (.parseAndExecute
        "std::shared_ptr<int>(new int(3), [](int* p){ delete p; }).use_count()".toList) := by
  decide

end ClangRepl.CustomDeleterMangler
