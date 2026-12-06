import Diff.ReplLoop
import Diff.RuntimeModels

/-!
# C105: Ctrl-C leaves the pending line in the line editor, so Enter runs it

The interactive prompt is `llvm::LineEditor::readLine`.  `LineEditor.cpp` binds several control
keys but not Ctrl-C; libedit leaves the pending line in the buffer, so a following Enter returns
`123` and the generated driver loop runs it.  Ctrl-U clears the buffer and returns no line.

The line-editor behavior is the shared external model in `Diff/RuntimeModels.lean`; the driver
loop, `%quit`, and the `ParseAndExecute` calls are the generated `ClangRepl.cpp` slice.
-/

namespace Diff

inductive CtrlAction where
  | ctrlC
  | ctrlU
  deriving Repr, DecidableEq

/-- The shared line-editor model receives `123`, the control key, Enter, then `2`, Enter, `%quit`.
The second line proves the editor state: after Ctrl-C the buffer still holds `123`, while Ctrl-U
has killed it. -/
def ctrlKeys : CtrlAction → List Runtime.Key
  | .ctrlC =>
      [Runtime.Key.text "123", Runtime.Key.ctrlC, Runtime.Key.enter,
       Runtime.Key.text "2", Runtime.Key.enter, Runtime.Key.quit]
  | .ctrlU =>
      [Runtime.Key.text "123", Runtime.Key.ctrlU, Runtime.Key.enter,
       Runtime.Key.text "2", Runtime.Key.enter, Runtime.Key.quit]

/-- Ctrl-C leaves the pending line, so the editor returns `123` then `2`; Ctrl-U clears `123`, so
only `2` is submitted. -/
theorem ctrl_c_line_model :
    Runtime.LineEditor.readLines (ctrlKeys .ctrlC) = ["123", "2", "%quit"] ∧
    Runtime.LineEditor.readLines (ctrlKeys .ctrlU) = ["2", "%quit"] :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **C105 on the generated driver loop and shared line-editor model**: after Ctrl-C + Enter the
pending `123` reaches `ParseAndExecute` and `2` is the next line; after Ctrl-U the `123` never
reaches the driver and only `2` runs. -/
theorem gen_ctrl_c_keeps_line :
    replLoopRun (Runtime.LineEditor.readLines (ctrlKeys .ctrlC)) =
      some ["run:123", "run:2"] ∧
    replLoopRun (Runtime.LineEditor.readLines (ctrlKeys .ctrlU)) = some ["run:2"] :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
