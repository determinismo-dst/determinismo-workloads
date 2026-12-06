import ClangRepl.Driver

/-!
# C105: Ctrl-C does not clear the pending line at the interactive prompt

On a real PTY, type `123`, press Ctrl-C, then Enter: the REPL executes the still-pending
line and prints `(int) 123`; the next `2` prints `(int) 2`. Ctrl-U (kill line) clears it and
only `(int) 2` is printed. `LineEditor.cpp` binds Tab, Ctrl-R, Ctrl-W, and delete, but not
Ctrl-C; libedit leaves the line in raw mode, so `^C` is ignored. The pipe-based harness cannot
see this; the case uses a PTY byte script.
-/

namespace ClangRepl.InteractiveCtrlC

/-- The line-editing action. -/
inductive Action where
  | ctrlC
  | ctrlU
  deriving Repr, DecidableEq

/-- The pending line after the action. -/
def pending : Action → Option String
  | .ctrlC => some "123"
  | .ctrlU => none

/-- What Enter prints: the pending line, if any. -/
def onEnter (a : Action) : Option String := pending a

/-- The next typed line is appended when the pending line survived. -/
def nextLine (a : Action) (s : String) : String :=
  match pending a with
  | some p => p ++ s
  | none => s

/-- Ctrl-C keeps the line. -/
theorem ctrl_c_keeps : pending .ctrlC = some "123" := rfl

/-- Ctrl-U clears the line. -/
theorem ctrl_u_clears : pending .ctrlU = none := rfl

/-- Enter after Ctrl-C prints the stale line. -/
theorem ctrl_c_prints : onEnter .ctrlC = some "123" := rfl

/-- Enter after Ctrl-U prints nothing. -/
theorem ctrl_u_prints_nothing : onEnter .ctrlU = none := rfl

/-- The two actions leave different line state. -/
theorem actions_differ : pending .ctrlC ≠ pending .ctrlU := by
  decide

/-- A following `2` is appended to the stale line. -/
theorem ctrl_c_concats : nextLine .ctrlC "2" = "1232" := rfl

/-- A following `2` starts a fresh line after Ctrl-U. -/
theorem ctrl_u_next : nextLine .ctrlU "2" = "2" := rfl

/-- The driver hands the pending line to `ParseAndExecute` on Enter. -/
theorem ctrl_c_line_action :
    ClangRepl.step [] "123".toList =
      .act (.parseAndExecute "123".toList) := by
  decide

end ClangRepl.InteractiveCtrlC
