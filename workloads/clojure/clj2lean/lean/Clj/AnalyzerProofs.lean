import CompilerAnalyzeGen

/-! Kernel-checked semantic preservation for the fuel-indexed analyzer.

The generated analyzer in `CompilerAnalyzeGen` is a total function: every method and
constructor takes a `Nat` fuel argument, every direct call passes its predecessor, and the
mutual block terminates structurally on that argument.  Because it is a real `def` (not a
`partial def`), its equations are available to the kernel and can be used in proofs.

This module starts the semantic-preservation development.  It defines the analyzer entry
point used by the probes, a source fragment of literal forms, the corresponding total
literal-expression semantics, and proves that successful analysis of any literal preserves
its value.  The fragment deliberately avoids the translated `while` loops (whose `forIn`
encoding is opaque to kernel reduction); compound-form semantics need those loops lowered to
a reducible total recursion first.
-/

namespace Clj

open CompilerAnalyzeGen

/-- The initial compiler state used by the analyzer probes: the `clojure.core` namespace and
the `java.lang` imports that `RT.init` installs. -/
def analyzerInit : CState :=
  match StateT.run Clj.ARun.importJavaLang ({ currentNSName := "clojure.core" } : CState) with
  | .ok (_, s) => s
  | .error _ => { currentNSName := "clojure.core" }

/-- Analyze one top-level form at `EVAL` context and discard the resulting compiler state.
This is the result observed by the analyzer differential and by the core corpus probe. -/
def analyzeExpr (fuel : Nat) (form : Value) : Option Value :=
  match StateT.run
      (Compiler_analyze_2 (CompilerAnalyzeGen.javaCall 1000000) fuel
        [Value.kw "EVAL", form]) analyzerInit with
  | .ok (e, _) => some e
  | .error _ => none

/-- Source-level literal forms. -/
inductive SimpleLiteralForm where
  | nil
  | bool (b : Bool)
  | str (s : String)
  | kw (k : String)
  deriving Repr, DecidableEq

namespace SimpleLiteralForm

/-- The value denoted by a source literal (literal forms evaluate to themselves). -/
def toValue : SimpleLiteralForm → Value
  | .nil => .nil
  | .bool b => .bool b
  | .str s => .str s
  | .kw k => .kw k

end SimpleLiteralForm

/-- Total semantics of the analyzed literal expression classes.  `LiteralExpr` subclasses
carry their value in a constructor-specific field; this is exactly the field the generated
`val`/`eval` methods read. -/
def evalLiteralExpr : Value → Option Value
  | e@(.jobj "clojure.lang.Compiler.NilExpr" _) => some .nil
  | e@(.jobj "clojure.lang.Compiler.BooleanExpr" _) => some (jgetD e "val")
  | e@(.jobj "clojure.lang.Compiler.StringExpr" _) => some (jgetD e "str")
  | e@(.jobj "clojure.lang.Compiler.KeywordExpr" _) => some (jgetD e "k")
  | _ => none

/-! ## The total dispatcher at zero fuel -/

theorem javaCall_zero (recv : Value) (name : String) (args : List Value) :
    CompilerAnalyzeGen.javaCall 0 recv name args = (ARun.err .fuel) := by
  rfl

theorem javaCallAt_zero (call : Value → String → List Value → ARun Value)
    (cls : String) (recv : Value) (name : String) (args : List Value) :
    CompilerAnalyzeGen.javaCallAt call 0 cls recv name args = none := by
  rfl

theorem analyzeExpr_zero (form : Value) : analyzeExpr 0 form = none := by
  rfl

/-! ## Analysis equations for the literal fragment -/

theorem analyze_nil :
    analyzeExpr 64 Value.nil = some (.jobj "clojure.lang.Compiler.NilExpr" []) := by
  rfl

theorem analyze_bool (b : Bool) :
    analyzeExpr 64 (.bool b) =
      some (.jobj "clojure.lang.Compiler.BooleanExpr" [("val", .bool b)]) := by
  cases b <;> rfl

theorem analyze_str (s : String) :
    analyzeExpr 64 (.str s) =
      some (.jobj "clojure.lang.Compiler.StringExpr" [("str", .str s)]) := by
  rfl

theorem analyze_kw (k : String) :
    analyzeExpr 64 (.kw k) =
      some (.jobj "clojure.lang.Compiler.KeywordExpr" [("k", .kw k)]) := by
  rfl

/-! ## Semantic preservation -/

/-- **Conditional semantic preservation for literals.**  If the fuel-indexed analyzer
succeeds on a source literal, the analyzed expression evaluates back to exactly that source
value.  This is the literal fragment of analyzer soundness; it is proved from the total
generated analyzer's equations, with no assumptions or extra axioms. -/
theorem analyzer_preserves_literal_semantics
    (f : SimpleLiteralForm) (e : Value)
    (h : analyzeExpr 64 f.toValue = some e) :
    evalLiteralExpr e = some f.toValue := by
  cases f with
  | nil =>
      simp only [SimpleLiteralForm.toValue, analyze_nil, Option.some.injEq] at h
      subst h
      rfl
  | bool b =>
      simp only [SimpleLiteralForm.toValue, analyze_bool, Option.some.injEq] at h
      subst h
      rfl
  | str s =>
      simp only [SimpleLiteralForm.toValue, analyze_str, Option.some.injEq] at h
      subst h
      rfl
  | kw k =>
      simp only [SimpleLiteralForm.toValue, analyze_kw, Option.some.injEq] at h
      subst h
      rfl

/-- The analyzer succeeds on every literal and preserves its value. -/
theorem analyzer_literal_sound (f : SimpleLiteralForm) :
    ∃ e, analyzeExpr 64 f.toValue = some e ∧ evalLiteralExpr e = some f.toValue := by
  cases f with
  | nil => exact ⟨_, analyze_nil, rfl⟩
  | bool b => exact ⟨_, analyze_bool b, by cases b <;> rfl⟩
  | str s => exact ⟨_, analyze_str s, rfl⟩
  | kw k => exact ⟨_, analyze_kw k, rfl⟩

#print axioms javaCall_zero
#print axioms javaCallAt_zero
#print axioms analyzeExpr_zero
#print axioms analyze_nil
#print axioms analyze_bool
#print axioms analyze_str
#print axioms analyze_kw
#print axioms analyzer_preserves_literal_semantics
#print axioms analyzer_literal_sound

end Clj
