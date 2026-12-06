import Diff.ReplLoop

/-!
# The translated driver's behavior

These are the driver behaviors proved by the kernel about `Diff.replLoopRun`, which runs the
translation of `cpp2lean/slices/ReplLoopSlice.cpp` — the actual `ClangRepl.cpp` lines 373-422
(`std::string Input;` and the interactive loop), extracted mechanically by
`cpp2lean/extract-repl-loop.py`.  The line editor, interpreter, and libstdc++ `std::string`
operations are explicit external models; `llvm::StringRef` is translated from LLVM's headers.

No `native_decide` is used: each proof is `decide +kernel`.
-/

namespace Diff

/-- A blank line reaches `ParseAndExecute` as the empty input. -/
theorem driver_blank : replLoopRun [" ", "%quit"] = some ["run:"] :=
  repl_loop_blank

/-- `%undo` becomes `Interpreter::Undo(1)`. -/
theorem driver_undo : replLoopRun ["%undo", "%quit"] = some ["undo"] :=
  repl_loop_undo

/-- A continued `#define`: the backslash is dropped, a newline is added because the line starts
with `#`, and the next line is part of the same input. -/
theorem driver_define_continuation :
    replLoopRun ["#define TWO \\", "2", "%quit"] = some ["run:#define TWO \n2"] :=
  repl_loop_define

/-- `%help` prints the help text. -/
theorem driver_help : replLoopRun ["%help", "%quit"] = some ["help"] :=
  repl_loop_help

/-- A bare `%lib` is recognized as the no-argument form. -/
theorem driver_lib_noarg : replLoopRun ["%lib", "%quit"] = some ["lib-noarg"] :=
  repl_loop_lib_noarg

/-- An unknown `%` command is rejected. -/
theorem driver_bad_percent : replLoopRun ["%nope", "%quit"] = some ["bad"] :=
  repl_loop_bad_percent

/-- The actual loop's actions for the `undo-after-blank-line` case. -/
theorem driver_blank_undo :
    rlLogActions ((replLoopRun
      ["int a = 1; a", "", "%undo", "a"]).getD []) =
      ClangRepl.actions ["int a = 1; a", "", "%undo", "a"] :=
  repl_loop_blank_undo

/-- The actual loop's actions for the `define-continued-on-next-line` case. -/
theorem driver_define_case :
    rlLogActions ((replLoopRun
      ["#define TWO \\", "2", "int y = TWO;", "y + 40"]).getD []) =
      ClangRepl.actions ["#define TWO \\", "2", "int y = TWO;", "y + 40"] :=
  repl_loop_define_case

/-- The actual loop's actions for a blank line are exactly the hand driver's `actions`. -/
theorem driver_refines_blank :
    rlLogActions ((replLoopRun [" ", "%quit"]).getD []) = ClangRepl.actions [" ", "%quit"] :=
  repl_loop_refines_blank

/-- The actual loop's actions for `%undo` are exactly the hand driver's `actions`. -/
theorem driver_refines_undo :
    rlLogActions ((replLoopRun ["%undo", "%quit"]).getD []) =
      ClangRepl.actions ["%undo", "%quit"] :=
  repl_loop_refines_undo

/-- The actual loop's actions for the two-line `#define` are exactly the hand driver's
`actions`. -/
theorem driver_refines_define :
    rlLogActions ((replLoopRun ["#define TWO \\", "2", "%quit"]).getD []) =
      ClangRepl.actions ["#define TWO \\", "2", "%quit"] :=
  repl_loop_refines_define

end Diff
