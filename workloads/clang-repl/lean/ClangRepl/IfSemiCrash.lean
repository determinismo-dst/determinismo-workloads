import ClangRepl.Driver

/-!
# C99: a top-level `if` with a missing body semicolon SIGSEGVs in `convertExprToValue`

```
if (1) 2
1
```

`if (1) 2` is malformed (the body expression lacks its semicolon), but incremental parsing
accepts it as an `IfStmt` and marks the `TopLevelStmtDecl` as semi-missing at the end of the
input. `InProcessPrintingASTConsumer::HandleTopLevelDecl`
(`IncrementalAction.cpp:143-153`) then does `cast<Expr>(TLSD->getStmt())` without checking
the statement kind and passes the `IfStmt` to `convertExprToValue`, which treats it as an
`Expr` and SIGSEGVs. `if (1) 2;` and `if (1) { }` are fine; `if (1) f()` and
`if (1) x=1` crash the same way. This is a distinct non-`Expr` cast from C28's null
`return` statement and C96's valid void expression.
-/

namespace ClangRepl.IfSemiCrash

/-- A top-level statement shape relevant to the value-printing conversion. -/
structure TopStmt where
  semiMissing : Bool
  isExpr : Bool
  deriving Repr, DecidableEq

/-- Conversion is valid only when the statement is an expression or the semicolon is present. -/
def convertible (s : TopStmt) : Bool :=
  !s.semiMissing || s.isExpr

inductive Outcome where
  | executes
  | value
  | crashes
  deriving Repr, DecidableEq

/-- The `if (1) 2` shape: non-Expr, semi-missing. -/
def ifNoSemi : TopStmt := ⟨true, false⟩

/-- The `if (1) 2;` shape: non-Expr, complete. -/
def ifSemi : TopStmt := ⟨false, false⟩

/-- The `if (1) { }` shape: non-Expr, complete compound body. -/
def ifBlock : TopStmt := ⟨false, false⟩

/-- A complete expression line, the C96 path. -/
def intExprNoSemi : TopStmt := ⟨true, true⟩

/-- The conversion outcome. -/
def run : TopStmt → Outcome
  | ⟨true, false⟩ => .crashes
  | ⟨true, true⟩ => .value
  | ⟨false, _⟩ => .executes

/-- The malformed `if` crashes. -/
theorem if_no_semi_crashes : run ifNoSemi = .crashes := rfl

/-- The semicolon form executes. -/
theorem if_semi_executes : run ifSemi = .executes := rfl

/-- A compound body executes. -/
theorem if_block_executes : run ifBlock = .executes := rfl

/-- A valid expression line is converted, not crashed. -/
theorem int_expr_survives : run intExprNoSemi = .value := rfl

/-- The malformed and complete `if` forms differ. -/
theorem if_forms_differ : run ifNoSemi ≠ run ifSemi := by
  decide

/-- A non-Expr semi-missing statement is not convertible. -/
theorem non_expr_semi_missing_not_convertible : convertible ifNoSemi = false := rfl

/-- The driver hands the malformed line to `ParseAndExecute`. -/
theorem if_line_action :
    ClangRepl.step [] "if (1) 2".toList =
      .act (.parseAndExecute "if (1) 2".toList) := by
  decide

end ClangRepl.IfSemiCrash
