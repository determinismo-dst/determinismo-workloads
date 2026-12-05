import ClangRepl.Driver

/-!
# C29: an expression statement inside a namespace body crashes Sema

`namespace N { 42; }` is not valid C++ (a namespace body may contain only declarations), but
clang-repl should diagnose it and recover. Instead it SIGSEGVs, with no diagnostic:

```
#4 clang::Sema::forRedeclarationInCurContext() const
#5 clang::Sema::HandleDeclarator(...)
#6 clang::Sema::ActOnDeclarator(...)
#7 clang::Parser::ParseDeclarationAfterDeclaratorAndAttributes(...)
#8 clang::Parser::ParseDeclGroup(...)
...
#11 clang::Parser::ParseExternalDeclaration(...)
#12 clang::Parser::ParseTopLevelDecl(...)
#13 clang::IncrementalParser::ParseOrWrapTopLevelDecl()
```

The namespace body is parsed with `ParseExternalDeclaration`. A token that does not start a
declaration takes the top-level-statement path, whose finish hook `ActOnFinishTopLevelStmtDecl`
pops the DeclContext the namespace had installed. The parser then retries the same token as a
declaration; `HandleDeclarator` calls `forRedeclarationInCurContext()`, which dereferences the
now-null `CurContext`.

Without the semicolon (`namespace N { 42 }`) the statement parse fails before the finish hook,
so the parser emits a diagnostic and recovers. A real declaration
(`namespace N { int x = 1; }`) works. The same crash occurs for `1 + 1;`, `"x";`, an anonymous
namespace, a nested namespace, and an `extern "C" { 42; }` block.
-/

namespace ClangRepl.NamespaceRecovery

/-- The first item of a namespace body: a declaration, a semicolon-terminated expression, or the
same expression without the semicolon. -/
inductive Body where
  | decl (name : String)
  | stmtSemi
  | stmtNoSemi
  deriving Repr, DecidableEq

/-- Sema's current DeclContext and the declarations parsed so far. -/
structure State where
  curContext : Option String := some "TU"
  decls : List String := []
  deriving Repr, DecidableEq

/-- A declaration needs a current DeclContext: `HandleDeclarator` calls
`forRedeclarationInCurContext()`, which dereferences it. -/
def parseDecl (s : State) (name : String) : Option State :=
  match s.curContext with
  | some _ => some { s with decls := name :: s.decls }
  | none => none

/-- Parse the namespace body. A semicolon-terminated expression runs the top-level-statement
finish hook, which pops the namespace context; retrying it as a declaration then fails. Without
the semicolon the statement parse fails first, so the parser recovers with a diagnostic. -/
def parseBody : Body → Option State
  | .decl name => some { curContext := some "TU", decls := [name] }
  | .stmtSemi =>
    -- `ActOnFinishTopLevelStmtDecl` popped the namespace's DeclContext.
    parseDecl { curContext := none } "<expression>"
  | .stmtNoSemi => some { curContext := some "TU" }

/-- The namespace body either parses (with a state) or crashes Sema. -/
inductive Outcome where
  | ok (s : State)
  | crash
  deriving Repr, DecidableEq

def runBody (b : Body) : Outcome :=
  match parseBody b with
  | some s => .ok s
  | none => .crash

/-- `namespace N { 42; }` crashes: after the top-level-statement finish hook, `CurContext` is
null and the retried declaration dereferences it. -/
theorem ns_stmt_crashes : runBody .stmtSemi = .crash := rfl

/-- The semicolon is essential: `namespace N { 42 }` is diagnosed and recovers. -/
theorem ns_stmt_no_semi_recovers :
    runBody .stmtNoSemi = .ok { curContext := some "TU" } := rfl

/-- A real declaration parses normally. -/
theorem ns_decl_ok :
    runBody (.decl "int x = 1;") =
      .ok { curContext := some "TU", decls := ["int x = 1;"] } := rfl

/-- The crash is exactly the null context left by the statement path. -/
theorem stmt_has_no_context : parseBody .stmtSemi = none := rfl

/-- The driver hands `namespace N { 42; }` to `ParseAndExecute`. -/
theorem ns_stmt_line_action :
    ClangRepl.step [] "namespace N { 42; }".toList =
      .act (.parseAndExecute "namespace N { 42; }".toList) := by
  decide

end ClangRepl.NamespaceRecovery
