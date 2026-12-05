import ClangRepl.Driver

/-!
# C26: an unclosed `{` at the end of an input spins forever in `ParseCompoundStatementBody`

`clang/lib/Parse/ParseStmt.cpp` (llvmorg-23.1.0) parses a compound statement with

```
while (!tryParseMisplacedModuleImport() && Tok.isNot(tok::r_brace) &&
       Tok.isNot(tok::eof)) {
  ...
  R = ParseStatementOrDeclaration(Stmts, SubStmtCtx);
  ...
}
```

In incremental mode the preprocessor ends each input with `tok::annot_repl_input_end`, not
`tok::eof` (`clang/lib/Lex/PPLexerChange.cpp`, `if (getLangOpts().IncrementalExtensions)`).
`ParseStatementOrDeclaration` on that token diagnoses `expected expression` and returns an
invalid statement without making the loop's condition false, so the loop turns forever. The
diagnostic engine stops printing at `-ferror-limit` with
`fatal error: too many errors emitted, stopping now`, but the parser loop keeps spinning at
100% CPU. The driver never returns from `Interpreter::ParseAndExecute`, so it never reads the
next line; `}` and `%quit` cannot recover it.

Sampled stack of the real binary on the single line `int f() {`:

```
clang::Interpreter::ParseAndExecute
clang::IncrementalParser::ParseOrWrapTopLevelDecl
clang::Parser::ParseCompoundStatementBody
clang::Parser::ParseStatementOrDeclaration
clang::Parser::ParseExprStatement
clang::Parser::ParseExpression
```

Observed: 19 lines `<<< inputs >>>:1:1: error: expected expression`, then the fatal line, then
silence and ~100% CPU forever. `struct S {` spins in the sibling `ParseCXXMemberSpecification`
loop and `namespace N {` in `ParseInnerNamespace`; the same missing end-token check recurs.
-/

namespace ClangRepl.BraceHang

/-- The tokens that matter to the compound-statement loop. `replEnd` is
`tok::annot_repl_input_end`, which the incremental preprocessor emits at the end of every input. -/
inductive Tok where
  | rbrace
  | eof
  | replEnd
  | other (s : String)
  deriving Repr, DecidableEq

/-- The diagnostic limit (`-ferror-limit`, default 20). -/
def errorLimit : Nat := 20

/-- The loop state: the current token and how many `expected expression` diagnostics have been
emitted. -/
structure LoopState where
  tok : Tok
  errors : Nat := 0
  deriving Repr, DecidableEq

/-- One turn of `ParseCompoundStatementBody`'s loop. `}` and `eof` stop it; every other token is
parsed as a statement, which emits one diagnostic and leaves the token in place (the loop's
condition only looks at `rbrace`/`eof`). -/
def bodyStep : LoopState → Option LoopState
  | ⟨.rbrace, _⟩ => none
  | ⟨.eof, _⟩ => none
  | ⟨t, e⟩ => some ⟨t, e + 1⟩

/-- `n` turns of the loop, or `none` if it stopped on `}`/`eof`. -/
def bodyRun : Nat → LoopState → Option LoopState
  | 0, s => some s
  | n + 1, s =>
    match bodyStep s with
    | none => none
    | some s' => bodyRun n s'

@[simp] theorem bodyStep_rbrace (e : Nat) : bodyStep ⟨.rbrace, e⟩ = none := rfl

@[simp] theorem bodyStep_eof (e : Nat) : bodyStep ⟨.eof, e⟩ = none := rfl

@[simp] theorem bodyStep_replEnd (e : Nat) :
    bodyStep ⟨.replEnd, e⟩ = some ⟨.replEnd, e + 1⟩ := rfl

/-- **The incremental end token never stops the loop.** After any number `n` of turns the loop is
still running, still at `annot_repl_input_end`, and has emitted `n` more diagnostics. -/
theorem bodyRun_replEnd (n e : Nat) :
    bodyRun n ⟨.replEnd, e⟩ = some ⟨.replEnd, e + n⟩ := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    simp only [bodyRun, bodyStep_replEnd]
    rw [ih (e + 1)]
    simp [Nat.add_comm, Nat.add_left_comm]

/-- No amount of fuel makes the loop exit while the current token is `annot_repl_input_end`. -/
theorem bodyRun_replEnd_ne_none (n e : Nat) :
    bodyRun n ⟨.replEnd, e⟩ ≠ none := by
  rw [bodyRun_replEnd]
  simp

/-- Once the error limit is reached (in the observed default run, 19 printed `expected
expression` lines and then the fatal error-limit line) the loop is still running. The real
`DiagnosticsEngine` suppresses further output, but nothing changes the loop condition. -/
theorem spins_after_error_limit (n : Nat) :
    bodyRun n ⟨.replEnd, errorLimit⟩ = some ⟨.replEnd, errorLimit + n⟩ :=
  bodyRun_replEnd n errorLimit

/-- The diagnostics are unbounded: for every `n` the loop has emitted at least `n` of them and
has not exited. -/
theorem unbounded_diagnostics (n : Nat) :
    ∃ s, bodyRun n ⟨.replEnd, 0⟩ = some s ∧ s.errors = n := by
  refine ⟨⟨.replEnd, n⟩, ?_, rfl⟩
  simpa using bodyRun_replEnd n 0

/-- The driver's line loop hands `int f() {` to `ParseAndExecute` as one complete input
(ClangRepl.cpp 376-421). Since that call cannot return (`bodyRun_replEnd`), the driver never
reads the lines after it, including `%quit`. -/
theorem brace_line_action :
    ClangRepl.step [] "int f() {".toList = .act (.parseAndExecute "int f() {".toList) := by
  decide

/-! ## The sibling brace loops

The same loop condition — `!tryParseMisplacedModuleImport() && Tok.isNot(r_brace) &&
Tok.isNot(eof)` — occurs in the class member-specification loop, the namespace body loop, and
the C struct/union body loop. None of them stops on `annot_repl_input_end`, so all of them spin
the same way; only the diagnostic text differs. The real binary confirms each with a different
sampled stack. -/

/-- `ParseCXXMemberSpecification` (ParseDeclCXX.cpp 3691). `struct S {` hangs here, emitting
`expected member name or ';' after declaration specifiers`. -/
theorem memberSpec_replEnd (n e : Nat) :
    bodyRun n ⟨.replEnd, e⟩ = some ⟨.replEnd, e + n⟩ :=
  bodyRun_replEnd n e

/-- `ParseInnerNamespace` (ParseDeclCXX.cpp 231). `namespace N {` hangs here, emitting
`expected expression` from the `ParseExternalDeclaration` in its body. -/
theorem innerNamespace_replEnd (n e : Nat) :
    bodyRun n ⟨.replEnd, e⟩ = some ⟨.replEnd, e + n⟩ :=
  bodyRun_replEnd n e

/-- The C struct/union body loop, `ParseStructUnionBody` (ParseDecl.cpp 4936). The default
clang-repl front end is C++, which uses the member-specification loop, but the C loop has the
same missing end-token check. -/
theorem structUnionBody_replEnd (n e : Nat) :
    bodyRun n ⟨.replEnd, e⟩ = some ⟨.replEnd, e + n⟩ :=
  bodyRun_replEnd n e

/-- The driver hands `struct S {` to `ParseAndExecute`. -/
theorem struct_line_action :
    ClangRepl.step [] "struct S {".toList = .act (.parseAndExecute "struct S {".toList) := by
  decide

/-- The driver hands `namespace N {` to `ParseAndExecute`. -/
theorem namespace_line_action :
    ClangRepl.step [] "namespace N {".toList =
      .act (.parseAndExecute "namespace N {".toList) := by
  decide

end ClangRepl.BraceHang
