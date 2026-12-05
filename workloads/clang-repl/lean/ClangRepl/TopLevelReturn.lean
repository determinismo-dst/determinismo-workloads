import ClangRepl.Driver

/-!
# C28: a top-level `return` leaves `TopLevelStmtDecl::Statement` null

`Parser::ParseTopLevelStmtDecl` (clang/lib/Parse/ParseStmt.cpp 5805-5830) parses one top-level
statement, then calls

```
TopLevelStmtDecl *TLSD = Actions.ActOnStartTopLevelStmtDecl(getCurScope());
StmtResult R = ParseStatementOrDeclaration(Stmts, SubStmtCtx);
Actions.ActOnFinishTopLevelStmtDecl(TLSD, R.get());
if (!R.isUsable())
  R = Actions.ActOnNullStmt(Tok.getLocation());
```

`Sema::ActOnFinishTopLevelStmtDecl` (clang/lib/Sema/SemaDecl.cpp 21224) only attaches a
statement when it is non-null:

```
if (Statement)
  D->setStmt(Statement);
```

A top-level `return` is rejected by Sema (a return outside a function), so `R.get()` is null
when `ActOnFinishTopLevelStmtDecl` runs. The parser's `ActOnNullStmt` fallback is assigned to
the local `R` *afterwards* and never reaches `TLSD`, whose `Statement` stays null.

`CodeGenModule::EmitTopLevelStmt` then calls `D->getBeginLoc()`, and
`TopLevelStmtDecl::getSourceRange` (clang/lib/AST/Decl.cpp 5883) does

```
return SourceRange(getLocation(), Statement->getEndLoc());
```

with `Statement == nullptr` -> SIGSEGV. The real binary faults deterministically at

```
#4 clang::TopLevelStmtDecl::getSourceRange() const
#6 clang::CodeGen::CodeGenModule::EmitTopLevelStmt(clang::TopLevelStmtDecl const*)
```

for `return 0;`, `return;`, `if (0) return 0;`, `while (0) return 0;`, and `for (;;) return 0;`.
A braced `{ return 0; }` produces a usable `CompoundStmt`, so `Statement` is non-null and there
is no crash (the inner return is simply not run).
-/

namespace ClangRepl.TopLevelReturn

/-- What `ParseStatementOrDeclaration` hands back for a top-level input. `invalid` is the
`StmtResult` whose `get()` is null (Sema rejected a top-level `return`). -/
inductive StmtResult where
  | usable (stmt : String)
  | invalid
  deriving Repr, DecidableEq

/-- The `TopLevelStmtDecl`'s `Statement` field after `ActOnFinishTopLevelStmtDecl`. -/
structure TopLevelDecl where
  stmt : Option String := none
  deriving Repr, DecidableEq

/-- `Sema::ActOnFinishTopLevelStmtDecl`: only a non-null statement is attached. -/
def finish (d : TopLevelDecl) : StmtResult → TopLevelDecl
  | .usable s => { d with stmt := some s }
  | .invalid => d

/-- `ParseTopLevelStmtDecl`: the `ActOnNullStmt` fallback is assigned to the local `R` after
`ActOnFinishTopLevelStmtDecl`, so it never reaches the declaration. -/
def parseTopLevel (r : StmtResult) : TopLevelDecl :=
  finish {} r

/-- `CodeGenModule::EmitTopLevelStmt` calls `D->getBeginLoc()`; for a declaration whose
`Statement` is null, `TopLevelStmtDecl::getSourceRange` dereferences it. -/
def emitTopLevel (d : TopLevelDecl) : String :=
  match d.stmt with
  | some _ => "ok"
  | none => "crash"

/-- The top-level shapes that matter to the crash. -/
inductive Input where
  | topReturn
  | unreachableReturn
  | bracedReturn
  | plain
  deriving Repr, DecidableEq

/-- Sema's result: a top-level `return`, and an `if` whose body is a top-level `return`, are
invalid; a compound statement and an ordinary statement are usable. -/
def parseInput : Input → StmtResult
  | .topReturn => .invalid
  | .unreachableReturn => .invalid
  | .bracedReturn => .usable "compound"
  | .plain => .usable "stmt"

/-- A bare top-level `return` leaves `Statement = null` and crashes CodeGen. -/
theorem top_return_crashes :
    emitTopLevel (parseTopLevel (parseInput .topReturn)) = "crash" := rfl

/-- The same for an unreachable `return` inside a top-level `if`: Sema still rejects the body,
so the whole top-level statement is invalid. -/
theorem unreachable_return_crashes :
    emitTopLevel (parseTopLevel (parseInput .unreachableReturn)) = "crash" := rfl

/-- A braced `{ return 0; }` is a usable compound statement; it does not crash. -/
theorem braced_return_survives :
    emitTopLevel (parseTopLevel (parseInput .bracedReturn)) = "ok" := rfl

/-- An ordinary top-level statement is usable. -/
theorem plain_survives :
    emitTopLevel (parseTopLevel (parseInput .plain)) = "ok" := rfl

/-- The fallback does not repair the declaration: an invalid result still leaves `stmt = none`. -/
theorem invalid_leaves_none (r : StmtResult) (h : r = .invalid) :
    (parseTopLevel r).stmt = none := by
  subst h
  rfl

/-- Hence any invalid top-level statement crashes CodeGen, regardless of whether its body would
have executed. -/
theorem invalid_crashes (r : StmtResult) (h : r = .invalid) :
    emitTopLevel (parseTopLevel r) = "crash" := by
  subst h
  rfl

/-! ## The braced case: accepted but the `return` is ignored

`{ return 0; }` is a usable `CompoundStmt`, so `Statement` is non-null and CodeGen does not
crash. The inner `ReturnStmt` is not executed as a return, however: the real binary printed
both `a` and `b` for `{ write(2,"a\n",2); return 0; write(2,"b\n",2); }`, and the statement
after the compound also ran. The model below makes that execution contrast explicit. -/

/-- A statement in the execution model. -/
inductive ExecStmt where
  | write (s : String)
  | ret
  | compound (ss : List ExecStmt)
  deriving Repr

/-- A function body either falls off the end (`normal`) or returns (`returned`). -/
inductive Outcome where
  | normal (out : List String)
  | returned (out : List String)
  deriving Repr, DecidableEq

/-- Execute a function body: `ret` stops the sequence and reports `returned`. -/
def runFunction (acc : List String) : List ExecStmt → Outcome
  | [] => .normal acc
  | .write s :: rest => runFunction (acc ++ [s]) rest
  | .ret :: _ => .returned acc
  | .compound ss :: rest =>
    match runFunction acc ss with
    | .returned out => .returned out
    | .normal out => runFunction out rest

/-- Execute top-level statements: a `ret` inside a (braced) compound is silently skipped and
execution falls through, as the real binary does. A bare top-level `ret` never reaches here: it
crashes in CodeGen (`top_return_crashes`). -/
def runTop (acc : List String) : List ExecStmt → List String
  | [] => acc
  | .write s :: rest => runTop (acc ++ [s]) rest
  | .ret :: rest => runTop acc rest
  | .compound ss :: rest => runTop (runTop acc ss) rest

/-- `{ a; return 0; b; }` prints both `a` and `b`: the braced return is ignored. -/
theorem braced_return_does_not_return :
    runTop [] [.compound [.write "a", .ret, .write "b"]] = ["a", "b"] := by
  simp [runTop]

/-- The statement after the braced return's compound also runs. -/
theorem braced_return_does_not_stop_next :
    runTop [] [.compound [.ret], .write "after"] = ["after"] := by
  simp [runTop]

/-- The same fall-through inside the compound after an `if (1) return;`-shaped body. -/
theorem braced_if_return_falls_through :
    runTop [] [.compound [.ret, .write "b"]] = ["b"] := by
  simp [runTop]

/-- A real function return stops: `{ a; return; b; }` inside a function prints only `a`. -/
theorem function_return_stops :
    runFunction [] [.write "a", .ret, .write "b"] = .returned ["a"] := by
  simp [runFunction]

/-- A return inside a nested compound also stops the whole function. -/
theorem function_return_stops_nested :
    runFunction [] [.write "a", .compound [.ret, .write "b"], .write "c"] =
      .returned ["a"] := by
  simp [runFunction]

/-- The driver hands `return 0;` to `ParseAndExecute`. -/
theorem return_line_action :
    ClangRepl.step [] "return 0;".toList = .act (.parseAndExecute "return 0;".toList) := by
  decide

/-- The driver hands `if (0) return 0;` to `ParseAndExecute`. -/
theorem unreachable_return_line_action :
    ClangRepl.step [] "if (0) return 0;".toList =
      .act (.parseAndExecute "if (0) return 0;".toList) := by
  decide

end ClangRepl.TopLevelReturn
