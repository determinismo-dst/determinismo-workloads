import ClangRepl.Driver

/-!
# C64: a C tentative definition and a later initialized definition are two objects

```
int x;
int x = 5;
x
1
```

In C, `int x;` is a tentative definition; a later `int x = 5;` in the same translation unit is
the definition of the same object, so `x` is 5. clang-repl emits the tentative definition as a
real definition in its PTU, so the later initialized definition is rejected as a duplicate
(`error: In incr_module_2, duplicate definition of symbol '_x'`) and the read sees the
zero-initialized tentative object: `x` prints 0. Arrays and struct objects fail the same way.
Putting both definitions in one input, defining `x = 5` directly, or assigning `x = 5` after the
tentative definition works. Native clang 23 prints 5 (and the array/struct elements 1 and 7).
-/

namespace ClangRepl.TentativeDefinition

/-- How the definition is split across inputs. -/
inductive Form where
  | initializedAlone
  | tentativeThenInitializedSamePtu
  | tentativeThenInitializedLater
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | duplicate (sym : String)
  deriving Repr, DecidableEq

/-- The value read from the object. -/
def readValue : Form → Outcome
  | .initializedAlone => .value 5
  | .tentativeThenInitializedSamePtu => .value 5
  | .tentativeThenInitializedLater => .value 0

/-- Whether a duplicate-definition error is emitted. -/
def duplicateError : Form → Bool
  | .tentativeThenInitializedLater => true
  | .initializedAlone => false
  | .tentativeThenInitializedSamePtu => false

/-- Native one-TU value. -/
def nativeValue : Nat := 5

/-- The later initialized definition reads the zero-initialized tentative object. -/
theorem later_definition_reads_zero :
    readValue .tentativeThenInitializedLater = .value 0 := rfl

/-- Both definitions in one input read 5. -/
theorem same_ptu_reads_five :
    readValue .tentativeThenInitializedSamePtu = .value 5 := rfl

/-- An initialized definition alone reads 5. -/
theorem initialized_alone_ok : readValue .initializedAlone = .value 5 := rfl

/-- The later definition is reported as a duplicate. -/
theorem later_duplicate_error :
    duplicateError .tentativeThenInitializedLater = true := rfl

/-- The same-input form is not a duplicate. -/
theorem same_ptu_no_error :
    duplicateError .tentativeThenInitializedSamePtu = false := rfl

/-- The two reads differ. -/
theorem reads_differ :
    readValue .tentativeThenInitializedLater ≠
      readValue .tentativeThenInitializedSamePtu := by
  decide

/-- Native one-TU C reads 5. -/
theorem native_reads_five : nativeValue = 5 := rfl

/-- The driver hands the initialized definition to `ParseAndExecute`. -/
theorem definition_line_action :
    ClangRepl.step [] "int x = 5;".toList =
      .act (.parseAndExecute "int x = 5;".toList) := by
  decide

end ClangRepl.TentativeDefinition
