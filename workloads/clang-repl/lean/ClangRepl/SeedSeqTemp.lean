import ClangRepl.Driver

/-!
# C78: a temporary `std::seed_seq` misses libc++ helper symbols

```
#include <random>
std::seed_seq{1,2,3}.size()
1
```

A top-level temporary `std::seed_seq` used for its value-returning `.size()` emits the
construction/size call but not the inline libc++ helpers (`allocator<unsigned>`, `min`, and
related code); the JIT reports `Symbols not found` and the `(unsigned long) 3` line is lost. A
named `std::seed_seq s{1,2,3}; s.size()` and the same temporary inside a function body work. A
temporary `.generate(a, a+3)` side-effect call works (it does not return the temporary's value).
Native clang++/libc++ returns 3. This is the C44/C53 temporary-helper family for `std::seed_seq`.
-/

namespace ClangRepl.SeedSeqTemp

/-- How the seed sequence is used. -/
inductive Use where
  | tempValue
  | namedValue
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary value-returning use misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempValue => .missing "seed_seq helpers"
  | .namedValue => .value 3
  | .functionBody => .value 3

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 3

/-- The temporary seed_seq misses the helpers. -/
theorem temp_value_missing : result .tempValue = .missing "seed_seq helpers" := rfl

/-- A named seed_seq works. -/
theorem named_value_ok : result .namedValue = .value 3 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 3 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempValue ≠ result .namedValue := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 3 := rfl

/-- The driver hands the seed_seq expression to `ParseAndExecute`. -/
theorem seed_line_action :
    ClangRepl.step [] "std::seed_seq{1,2,3}.size()".toList =
      .act (.parseAndExecute "std::seed_seq{1,2,3}.size()".toList) := by
  decide

end ClangRepl.SeedSeqTemp
