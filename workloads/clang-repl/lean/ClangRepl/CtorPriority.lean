import ClangRepl.Driver

/-!
# C68: constructor/destructor priorities are ignored across PTUs

```
__attribute__((constructor(300))) void c3(){ printf("c3\n"); }
__attribute__((constructor(200))) void c2(){ printf("c2\n"); }
printf("body\n");
```

Each PTU's constructors run when that PTU is materialized, so a later definition runs after an
earlier one regardless of priority: the REPL prints `c3`, `c2`, `body` while native clang++ runs
priority 200 before 300 (`c2`, `c3`, `body`). Destructors are the reverse: the REPL prints
`body`, `d2`, `d3` instead of native's `body`, `d3`, `d2`. `__attribute__((init_priority(...)))`
objects show the same order. Putting both constructors/destructors in one PTU sorts them
correctly, so priorities work only within a module.
-/

namespace ClangRepl.CtorPriority

/-- How the two priority functions are split across inputs. -/
inductive Form where
  | separatePtus
  | samePtu
  deriving Repr, DecidableEq

/-- Constructor output for `c3` (priority 300) then `c2` (priority 200). -/
def ctorOrder : Form → List String
  | .separatePtus => ["c3", "c2", "body"]
  | .samePtu => ["c2", "c3", "body"]

/-- Destructor output for `d3` (priority 300) then `d2` (priority 200). -/
def dtorOrder : Form → List String
  | .separatePtus => ["body", "d2", "d3"]
  | .samePtu => ["body", "d3", "d2"]

/-- Native one-TU constructor order. -/
def nativeCtor : List String := ["c2", "c3", "body"]

/-- Native one-TU destructor order. -/
def nativeDtor : List String := ["body", "d3", "d2"]

/-- Separate PTUs run constructors in definition order. -/
theorem separate_ctor_swapped :
    ctorOrder .separatePtus = ["c3", "c2", "body"] := rfl

/-- A single PTU sorts constructors by priority. -/
theorem same_ptu_ctor_ok :
    ctorOrder .samePtu = ["c2", "c3", "body"] := rfl

/-- Separate PTUs run destructors in reverse definition order. -/
theorem separate_dtor_swapped :
    dtorOrder .separatePtus = ["body", "d2", "d3"] := rfl

/-- A single PTU sorts destructors by priority. -/
theorem same_ptu_dtor_ok :
    dtorOrder .samePtu = ["body", "d3", "d2"] := rfl

/-- The split and single-PTU constructor orders differ. -/
theorem ctor_differs : ctorOrder .separatePtus ≠ ctorOrder .samePtu := by
  decide

/-- Native matches the single-PTU constructor order. -/
theorem native_ctor_ok : nativeCtor = ctorOrder .samePtu := rfl

/-- Native matches the single-PTU destructor order. -/
theorem native_dtor_ok : nativeDtor = dtorOrder .samePtu := rfl

/-- The driver hands the body print to `ParseAndExecute`. -/
theorem body_line_action :
    ClangRepl.step [] "printf(\"body\\n\");".toList =
      .act (.parseAndExecute "printf(\"body\\n\");".toList) := by
  decide

end ClangRepl.CtorPriority
