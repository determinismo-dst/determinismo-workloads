import Diff.Driver
import Diff.Reduced

/-!
# The translated driver's behavior

The three driver behaviors are proved by the kernel about `Diff.reducedRun`, the translation of
`ReducedDriver.cpp` — a reduced copy of `ClangRepl.cpp`'s loop (trim, backslash continuation, the
`%` commands, `ParseAndExecute`) with the line editor and interpreter external. The reduction is
needed because kernel reduction over the full translated `main` does not fit in memory; the full
`main` remains available in `Diff/Driver.lean` as `runScriptFull`, an executable cross-check.

No `native_decide` is used here: each proof is `decide +kernel` over the generated reduced driver.
-/

namespace Diff

/-- A blank line reaches `ParseAndExecute` as the empty input. -/
theorem driver_blank : reducedRun [" ", "%quit"] = some ["run:"] :=
  reduced_blank

/-- `%undo` becomes `Interpreter::Undo(1)`. -/
theorem driver_undo : reducedRun ["%undo", "%quit"] = some ["undo"] :=
  reduced_undo

/-- A continued `#define`: the backslash is dropped, a newline is added because the line starts
with `#`, and the next line is part of the same input. -/
theorem driver_define_continuation :
    reducedRun ["#define TWO \\", "2", "%quit"] = some ["run:#define TWO \n2"] :=
  reduced_define_continuation

end Diff
