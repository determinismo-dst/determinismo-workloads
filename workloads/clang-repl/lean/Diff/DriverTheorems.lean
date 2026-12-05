import Diff.Driver

/-!
# The translated driver's behavior

`Gen.«main(int, const char **)»` runs the whole translated `ClangRepl.cpp` loop. These theorems
record the calls it makes on a given line script. They use `native_decide`: the decision procedure
is Lean's compiled code (the same evaluation as `#eval`), because kernel reduction over the whole
`main` is far too slow. The `Value`/printer theorems in `Diff/Value.lean` and `Diff/Print.lean`
remain kernel-checked.
-/

namespace Diff

/-- The translated driver sends a blank line to `ParseAndExecute` as the empty input: the trimmed
line is appended to `Input` and nothing skips it (ClangRepl.cpp 387-418). -/
theorem driver_blank : runScript [" ", "%quit"] = some ["run:"] := by
  native_decide

/-- `%undo` is turned into `Interpreter::Undo(1)`. -/
theorem driver_undo : runScript ["%undo", "%quit"] = some ["undo"] := by
  native_decide

/-- A continued `#define`: the driver drops the `\`, adds a newline because the line starts with
`#`, and the next line is part of the same input (ClangRepl.cpp 378-385). -/
theorem driver_define_continuation :
    runScript ["#define TWO \\", "2", "%quit"] = some ["run:#define TWO \n2"] := by
  native_decide

end Diff
