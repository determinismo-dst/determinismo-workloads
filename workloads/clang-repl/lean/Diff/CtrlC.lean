import Diff.ReplLoop

/-!
# C105: Ctrl-C leaves the pending line in the line editor, so Enter runs it

The interactive prompt is `llvm::LineEditor::readLine`.  `LineEditor.cpp` binds several control
keys but not Ctrl-C; libedit leaves the pending line in the buffer, so a following Enter returns
`123` and the generated driver loop runs it.  Ctrl-U clears the buffer and returns no line.

The line-editor behavior is the explicit external model below; the driver loop, `%quit`, and the
`ParseAndExecute` calls are the generated `ClangRepl.cpp` slice.
-/

namespace Diff

/-- What the line editor returns after a control key and Enter. -/
inductive CtrlAction where
  | ctrlC
  | ctrlU
  deriving Repr, DecidableEq

/-- The line-editor buffer: Ctrl-C keeps `123`; Ctrl-U clears it. -/
def lineEditorLines : CtrlAction → List String
  | .ctrlC => ["123", "%quit"]
  | .ctrlU => ["%quit"]

/-- **C105 on the generated driver loop**: after Ctrl-C + Enter the pending `123` reaches
`ParseAndExecute`; after Ctrl-U there is no line to run. -/
theorem gen_ctrl_c_keeps_line :
    replLoopRun (lineEditorLines .ctrlC) = some ["run:123"] ∧
    replLoopRun (lineEditorLines .ctrlU) = some [] :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
