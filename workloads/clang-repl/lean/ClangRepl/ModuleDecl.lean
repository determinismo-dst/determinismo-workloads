import ClangRepl.Driver

/-!
# C30: every incremental PTU is an included file, so module declarations are rejected

`Preprocessor::EnterSourceFileWithLexer` (clang/lib/Lex/PPLexerChange.cpp 105-115) pushes the
current lexer onto `IncludeMacroStack` whenever a new file is entered while one is current.
`IncrementalParser::Parse` calls

```
if (PP.EnterSourceFile(FID, /*DirLookup=*/nullptr, NewLoc))
```

while the previous PTU is still stopped at `annot_repl_input_end`, not EOF, so the previous
lexer is still current and the stack is non-empty: even the first PTU is entered on top of the
main `<<< inputs >>>` file. `PPDirectives.cpp:4452` then rejects a module declaration:

```
if (!IncludeMacroStack.empty()) {
  Diag(StartLoc, diag::err_pp_module_decl_in_header)
      << SourceRange(StartLoc, End);
}
```

Observed with `-Xcc -std=c++20`:

```
export module M;
```

`input_line_1:1:8: error: module declaration must not come from an #include directive`

A real main file has an empty `IncludeMacroStack`, so the same declaration is accepted there.
A second module-purview PTU also emits `__ZGIW1M` again (the module initializer), so the JIT
reports `duplicate definition of symbol '__ZGIW1M'`.
-/

namespace ClangRepl.ModuleDecl

/-- The preprocessor's include stack. -/
structure PP where
  includeStack : List String := []
  deriving Repr, DecidableEq

/-- `EnterSourceFileWithLexer`: entering a new file while a lexer is current pushes the old
one. -/
def enterIncremental (pp : PP) : PP :=
  { pp with includeStack := "previous" :: pp.includeStack }

/-- A real main file starts with an empty include stack. -/
def mainFile : PP := {}

/-- `PPDirectives.cpp:4452`: a module declaration is allowed only when the include stack is
empty. -/
def moduleDeclAllowed (pp : PP) : Bool := pp.includeStack.isEmpty

/-- Entering an incremental PTU always leaves a non-empty include stack. -/
theorem ptu_include_stack_nonempty (pp : PP) :
    (enterIncremental pp).includeStack ≠ [] := by
  simp [enterIncremental]

/-- Every incremental PTU rejects a module declaration. -/
theorem module_rejected_in_ptu (pp : PP) :
    moduleDeclAllowed (enterIncremental pp) = false := by
  simp [moduleDeclAllowed, enterIncremental]

/-- Even the first PTU is entered on top of the main file, so it rejects too. -/
theorem first_ptu_rejects : moduleDeclAllowed (enterIncremental mainFile) = false :=
  module_rejected_in_ptu mainFile

/-- A real main file with an empty include stack accepts the declaration. -/
theorem module_allowed_in_main : moduleDeclAllowed mainFile = true := rfl

/-- The driver hands `export module M;` to `ParseAndExecute`. -/
theorem module_line_action :
    ClangRepl.step [] "export module M;".toList =
      .act (.parseAndExecute "export module M;".toList) := by
  decide

end ClangRepl.ModuleDecl
