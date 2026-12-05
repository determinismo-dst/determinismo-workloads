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

/-! ## C31: a module interface spanning PTUs re-emits `__ZGIW1M`

After the module declaration, the module purview persists in the shared `Sema`; every later
PTU is code-generated as part of module M and emits the same module initializer. The JIT's
symbol table accepts the first definition and rejects the rest:

```
error: In incr_module_2, duplicate definition of symbol '__ZGIW1M'
```

This is independent of the C30 include-stack rejection: even a plain `int f(){...}` PTU after
`export module M;` re-emits the symbol. A single PTU, or multiple non-module PTUs, is fine. -/

/-- The Itanium name of the module initializer for a module name. -/
def moduleInitSymbol (name : String) : String :=
  "__ZGIW" ++ toString name.length ++ name

theorem moduleInitSymbol_M : moduleInitSymbol "M" = "__ZGIW1M" := by
  decide

/-- The JIT's duplicate-symbol diagnostic. -/
def dupError (s : String) : String :=
  "duplicate definition of symbol '" ++ s ++ "'"

/-- Insert a symbol into the JIT's symbol table. -/
def insertSymbol (syms : List String) (s : String) : Except String (List String) :=
  if s ∈ syms then .error (dupError s) else .ok (s :: syms)

/-- Insert all symbols a PTU defines. -/
def insertAll (syms : List String) : List String → Except String (List String)
  | [] => .ok syms
  | s :: rest =>
    match insertSymbol syms s with
    | .error e => .error e
    | .ok syms' => insertAll syms' rest

/-- Run a sequence of PTUs, each with the symbols it defines. -/
def runPtus (syms : List String) : List (List String) → Except String (List String)
  | [] => .ok syms
  | defs :: rest =>
    match insertAll syms defs with
    | .error e => .error e
    | .ok syms' => runPtus syms' rest

/-- The first module initializer is accepted. -/
theorem first_init_ok : insertSymbol [] "__ZGIW1M" = .ok ["__ZGIW1M"] := rfl

/-- The second definition of the same module initializer is rejected. -/
theorem duplicate_init_rejected :
    insertSymbol ["__ZGIW1M"] "__ZGIW1M" = .error (dupError "__ZGIW1M") := rfl

/-- A single module PTU is fine. -/
theorem single_module_ptu_ok :
    runPtus [] [["__ZGIW1M"]] = .ok ["__ZGIW1M"] := rfl

/-- Two module-purview PTUs with the same initializer fail. -/
theorem two_module_ptus_duplicate :
    runPtus [] [["__ZGIW1M"], ["__ZGIW1M"]] =
      .error (dupError "__ZGIW1M") := rfl

/-- Multiple non-module PTUs define no module initializer and are fine. -/
theorem two_plain_ptus_ok : runPtus [] [[], []] = .ok [] := rfl

end ClangRepl.ModuleDecl
