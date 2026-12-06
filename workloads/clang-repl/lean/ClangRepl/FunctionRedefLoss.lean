import ClangRepl.Driver

/-!
# C97: a failed function redefinition removes the earlier function from lookup

```
int f(){ return 1; }
f()
int f(){ return 2; }
f()
1
```

The first call prints `(int) 1`. The redefinition is rejected, but the second `f()` then
reports `use of undeclared identifier 'f'`: the earlier function is gone from lookup. A
failed class redefinition (even one with a static `f`) and a failed variable redefinition
keep the earlier entity, and a successful overload set keeps working.

Root cause: `IncrementalParser::CleanUpPTU` (`IncrementalParser.cpp:194-217`) erases a
lookup key when every entry in the name's `DeclContextLookupResult` belongs to the failed
PTU. For a function, a redefinition is a redeclaration, so the lookup representative is the
new `FunctionDecl` from the current PTU; the previous definition is not a separate lookup
entry. `RemoveAll` stays true, the key is erased, and the prior function becomes invisible.
A record or variable redefinition leaves the previous entity as the lookup representative,
so `RemoveAll` is false and the name survives.
-/

namespace ClangRepl.FunctionRedefLoss

/-- The entity whose failed redefinition is followed by a use. -/
inductive Entity where
  | function
  | record
  | variable
  deriving Repr, DecidableEq

/-- The lookup result for the name after the failed PTU. `true` marks an entry owned by the
failed PTU; `false` marks an entry from an earlier PTU. -/
def lookupEntries : Entity → List Bool
  | .function => [true]
  | .record => [false]
  | .variable => [false]

/-- `CleanUpPTU` erases the key only when every lookup entry is from the failed PTU. -/
def survives (entries : List Bool) : Bool :=
  entries.any (fun fromCurrent => !fromCurrent)

/-- Result of using the name after the failed redefinition. -/
inductive Outcome where
  | value (n : Nat)
  | undeclared
  deriving Repr, DecidableEq

/-- A surviving function keeps its value; an erased name is undeclared. -/
def callAfter (e : Entity) : Outcome :=
  if survives (lookupEntries e) then .value 1 else .undeclared

/-- The failed function redefinition erases `f`. -/
theorem failed_function_redefinition_loses :
    callAfter .function = .undeclared := rfl

/-- The failed record redefinition keeps the earlier record. -/
theorem failed_record_redefinition_keeps :
    callAfter .record = .value 1 := rfl

/-- The failed variable redefinition keeps the earlier variable. -/
theorem failed_variable_redefinition_keeps :
    callAfter .variable = .value 1 := rfl

/-- Function and record recovery differ. -/
theorem function_differs :
    callAfter .function ≠ callAfter .record := by
  decide

/-- An all-current lookup result is erased. -/
theorem cleanup_all_current_erases : survives [true] = false := rfl

/-- A lookup result with a prior entry is kept. -/
theorem cleanup_prior_keeps : survives [false] = true := rfl

/-- The driver hands the call line to `ParseAndExecute`. -/
theorem function_line_action :
    ClangRepl.step [] "f()".toList =
      .act (.parseAndExecute "f()".toList) := by
  decide

end ClangRepl.FunctionRedefLoss
