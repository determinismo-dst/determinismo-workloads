import Diff.ReplLoop

/-!
# General driver laws on the generated loop

Concrete but input-independent facts about `replLoopRun`: the empty input stream returns no
actions, `%quit` stops the loop, and a `%quit` after an input drops the remaining lines.
-/

namespace Diff

/-- No lines: the loop reads `nullopt` immediately. -/
theorem repl_loop_nil : replLoopRun [] = some [] := by
  decide +kernel

/-- `%quit` as the first line stops before any action. -/
theorem repl_loop_quit : replLoopRun ["%quit"] = some [] := by
  decide +kernel

/-- `%quit` stops the loop even when more lines follow. -/
theorem repl_loop_quit_tail : replLoopRun ["%quit", "1"] = some [] := by
  decide +kernel

/-- A line before `%quit` is executed, then the loop stops. -/
theorem repl_loop_one_quit : replLoopRun ["1", "%quit"] = some ["run:1"] := by
  decide +kernel

/-- A blank line is one input, not a skipped line. -/
theorem repl_loop_blank_quit : replLoopRun ["", "%quit"] = some ["run:"] := by
  decide +kernel

end Diff
