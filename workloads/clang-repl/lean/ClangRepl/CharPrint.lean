import ClangRepl.Driver

/-!
# C104: a scalar `char` value is printed unescaped

```
char c = 10;
c
1
```

The value printer writes the raw byte between single quotes
(`InterpreterValuePrinter.cpp:267-278`), so a newline becomes a literal newline inside the
quotes and the value line is split: `(char) '` then `'`. A quote prints `(char) '''`, a
backslash prints `(char) '\'`, NUL and non-ASCII bytes are emitted raw, and only printable
characters like `'A'` look right. C++ character literals require escapes (`'\n'`, `'\''`,
`'\\'`, `'\0'`, `'\xNN'`); the printable control prints `(char) 'A'`.
-/

namespace ClangRepl.CharPrint

/-- Scalar char cases. -/
inductive Case where
  | printable
  | newline
  | quote
  | backslash
  deriving Repr, DecidableEq

/-- What the REPL actually emits. -/
def raw : Case → String
  | .printable => "'A'"
  | .newline => "'\n'"
  | .quote => "'''"
  | .backslash => "'\\'"

/-- The escaped C++ character-literal spelling. -/
def escaped : Case → String
  | .printable => "'A'"
  | .newline => "'\\n'"
  | .quote => "'\\''"
  | .backslash => "'\\\\'"

/-- A newline is emitted literally inside the quotes. -/
theorem newline_not_escaped : raw .newline = "'\n'" := rfl

/-- The escaped spelling differs. -/
theorem newline_differs : raw .newline ≠ escaped .newline := by
  decide

/-- A quote is not escaped. -/
theorem quote_not_escaped : raw .quote = "'''" := rfl

/-- The escaped quote differs. -/
theorem quote_differs : raw .quote ≠ escaped .quote := by
  decide

/-- A backslash is not escaped. -/
theorem backslash_not_escaped : raw .backslash = "'\\'" := rfl

/-- A printable character is fine. -/
theorem printable_ok : raw .printable = escaped .printable := rfl

/-- The driver hands the char value line to `ParseAndExecute`. -/
theorem char_line_action :
    ClangRepl.step [] "c".toList =
      .act (.parseAndExecute "c".toList) := by
  decide

end ClangRepl.CharPrint
