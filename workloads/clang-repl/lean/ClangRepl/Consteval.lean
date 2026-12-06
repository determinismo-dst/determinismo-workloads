import ClangRepl.Driver

/-!
# C32: a top-level discarded-value `consteval` call references a non-existent symbol

A `consteval` function is an immediate function: it has no runtime definition. In a constant
context the call is evaluated and folded. The same is true inside a real function body, where
clang folds `f();` and emits no `__Z1fv` reference (native clang++ -S shows no call).

clang-repl's top-level `__stmts__` path does not constant-evaluate a discarded-value call. For

```
consteval int f(){ return 1; }
f();
```

CodeGen emits a runtime call to `__Z1fv`, but no such symbol exists, so the JIT fails:

```
JIT session error: Symbols not found: [ __Z1fv ]
error: Failed to materialize symbols: { (main, { ____orc_init_func.incr_module_2, ... }) }
```

The same function works in an initializer (`int x = f();`), in `static_assert(f() == 1)`, and
inside a function (`void g(){ f(); }`). `(void)f();`, `f(), 1;`, and `x = f();` at top level
fail the same way.
-/

namespace ClangRepl.Consteval

/-- Where a `consteval` call appears. -/
inductive Context where
  /-- `int x = f();`, `static_assert(f() == 1)`, or a real function body: clang folds it. -/
  | constant
  /-- A discarded-value expression statement in the top-level `__stmts__` wrapper. -/
  | topLevelStmt
  deriving Repr, DecidableEq

/-- The symbol a call references, if it is not folded. -/
def referencedSymbol : Context → Option String
  | .constant => none
  | .topLevelStmt => some "__Z1fv"

/-- The referenced symbols of one call. -/
def refs (c : Context) : List String :=
  match referencedSymbol c with
  | some s => [s]
  | none => []

/-- Immediate functions have no runtime definition. -/
def emittedSymbols : List String := []

def notFound (s : String) : String :=
  "Symbols not found: [ " ++ s ++ " ]"

/-- JIT materialization: fail on the first referenced symbol that was not emitted. -/
def materialize (refs defined : List String) : Except String Unit :=
  match refs.find? (fun s => !defined.contains s) with
  | some s => .error (notFound s)
  | none => .ok ()

/-- The constant paths do not reference a runtime symbol. -/
theorem constant_folded : referencedSymbol .constant = none := rfl

/-- The top-level statement path references `__Z1fv`. -/
theorem topLevelStmt_references_f : referencedSymbol .topLevelStmt = some "__Z1fv" := rfl

/-- The constant path materializes fine. -/
theorem constant_materializes : materialize (refs .constant) emittedSymbols = .ok () := rfl

/-- The top-level statement path fails with the real JIT diagnostic. -/
theorem topLevelStmt_symbol_error :
    materialize (refs .topLevelStmt) emittedSymbols =
      .error (notFound "__Z1fv") := rfl

/-- The driver hands `f();` to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "f();".toList = .act (.parseAndExecute "f();".toList) := by
  decide

/-! ## The same failure in other top-level positions

The `__stmts__` path folds a call in some positions and emits a runtime reference in others.
The table below is measured on clang-repl 23.1.0 (macOS arm64). In particular:
`if (f())`, `switch (f())`, a `for` initializer, a lambda body, a real function body, an
initializer, `static_assert`, and a short-circuited expression fold; loop conditions,
statements, case bodies, assignments, casts, comma expressions, and function templates do not.
-/

/-- A top-level position of an immediate call. -/
inductive Position where
  | whileCond | forCond | doWhileCond
  | ifCond | switchCond | forInit
  | exprStmt | ifBody | compound | caseBody
  | assignRhs | voidCast | comma | templateCall
  | lambdaBody | functionBody | initializer | staticAssert | shortCircuit
  deriving Repr, DecidableEq

/-- Whether the top-level `__stmts__` path constant-folds a `consteval` call in this position. -/
def foldsAt : Position → Bool
  | .whileCond => false
  | .forCond => false
  | .doWhileCond => false
  | .ifCond => true
  | .switchCond => true
  | .forInit => true
  | .exprStmt => false
  | .ifBody => false
  | .compound => false
  | .caseBody => false
  | .assignRhs => false
  | .voidCast => false
  | .comma => false
  | .templateCall => false
  | .lambdaBody => true
  | .functionBody => true
  | .initializer => true
  | .staticAssert => true
  | .shortCircuit => true

/-- The symbols a call references in a position. -/
def refsAt (p : Position) (sym : String) : List String :=
  if foldsAt p then [] else [sym]

/-- A loop condition is not folded: `while (f())` references `__Z1fv`. -/
theorem while_cond_not_folded : refsAt .whileCond "__Z1fv" = ["__Z1fv"] := rfl

/-- An `if` condition is folded. -/
theorem if_cond_folded : refsAt .ifCond "__Z1fv" = [] := rfl

/-- A function body is folded. -/
theorem function_body_folded : refsAt .functionBody "__Z1fv" = [] := rfl

/-- A consteval function template is not folded: `id(7)` references its mangled instantiation. -/
theorem template_call_not_folded :
    refsAt .templateCall "__Z2idIiET_S0_" = ["__Z2idIiET_S0_"] := rfl

/-- `while (f())` fails to materialize `__Z1fv`. -/
theorem while_cond_symbol_error :
    materialize (refsAt .whileCond "__Z1fv") emittedSymbols =
      .error (notFound "__Z1fv") := rfl

/-- `id(7)` fails to materialize `__Z2idIiET_S0_`. -/
theorem template_call_symbol_error :
    materialize (refsAt .templateCall "__Z2idIiET_S0_") emittedSymbols =
      .error (notFound "__Z2idIiET_S0_") := rfl

end ClangRepl.Consteval
