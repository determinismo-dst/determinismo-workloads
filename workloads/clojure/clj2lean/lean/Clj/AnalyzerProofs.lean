import CompilerAnalyzeGen

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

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
  | .jobj "clojure.lang.Compiler.NilExpr" _ => some .nil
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
    analyzeExpr 1000000 Value.nil = some (.jobj "clojure.lang.Compiler.NilExpr" []) := by
  rfl

theorem analyze_bool (b : Bool) :
    analyzeExpr 1000000 (.bool b) =
      some (.jobj "clojure.lang.Compiler.BooleanExpr" [("val", .bool b)]) := by
  cases b <;> rfl

theorem analyze_str (s : String) :
    analyzeExpr 1000000 (.str s) =
      some (.jobj "clojure.lang.Compiler.StringExpr" [("str", .str s)]) := by
  rfl

theorem analyze_kw (k : String) :
    analyzeExpr 1000000 (.kw k) =
      some (.jobj "clojure.lang.Compiler.KeywordExpr" [("k", .kw k)]) := by
  rfl

/-! ## Semantic preservation -/

/-- **Conditional semantic preservation for literals.**  If the fuel-indexed analyzer
succeeds on a source literal, the analyzed expression evaluates back to exactly that source
value.  This is the literal fragment of analyzer soundness; it is proved from the total
generated analyzer's equations, with no assumptions or extra axioms. -/
theorem analyzer_preserves_literal_semantics
    (f : SimpleLiteralForm) (e : Value)
    (h : analyzeExpr 1000000 f.toValue = some e) :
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
    ∃ e, analyzeExpr 1000000 f.toValue = some e ∧ evalLiteralExpr e = some f.toValue := by
  cases f with
  | nil => exact ⟨_, analyze_nil, rfl⟩
  | bool b => exact ⟨_, analyze_bool b, by cases b <;> rfl⟩
  | str s => exact ⟨_, analyze_str s, rfl⟩
  | kw k => exact ⟨_, analyze_kw k, rfl⟩

/-! ## Empty collection literals

The empty vector/map/set/list parsers take the no-iteration branch, so they are
kernel-reducible even though the non-empty parsers still need loop invariants.
-/

inductive EmptyCollectionForm where
  | list
  | vector
  | map
  | set
  deriving Repr, DecidableEq

namespace EmptyCollectionForm

def toValue : EmptyCollectionForm → Value
  | .list => .lst []
  | .vector => .vec []
  | .map => .mapv []
  | .set => .setv []

end EmptyCollectionForm

/-- Semantics of the analyzed `EmptyExpr`: its `coll` field is the empty collection. -/
def evalEmptyExpr : Value → Option Value
  | e@(.jobj "clojure.lang.Compiler.EmptyExpr" _) => some (jgetD e "coll")
  | _ => none

def emptyExpr (coll : Value) : Value :=
  .jobj "clojure.lang.Compiler.EmptyExpr" [("coll", coll)]

theorem analyze_empty_list :
    analyzeExpr 1000000 (Value.lst []) = some (emptyExpr (Value.lst [])) := by
  rfl

theorem analyze_empty_vector :
    analyzeExpr 1000000 (Value.vec []) = some (emptyExpr (Value.vec [])) := by
  rfl

theorem analyze_empty_map :
    analyzeExpr 1000000 (Value.mapv []) = some (emptyExpr (Value.mapv [])) := by
  rfl

theorem analyze_empty_set :
    analyzeExpr 1000000 (Value.setv []) = some (emptyExpr (Value.setv [])) := by
  rfl

/-- **Conditional semantic preservation for empty collection literals.** -/
theorem analyzer_preserves_empty_collection_semantics (f : EmptyCollectionForm) (e : Value)
    (h : analyzeExpr 1000000 f.toValue = some e) :
    evalEmptyExpr e = some f.toValue := by
  cases f with
  | list =>
      simp only [EmptyCollectionForm.toValue, analyze_empty_list, Option.some.injEq] at h
      subst h
      rfl
  | vector =>
      simp only [EmptyCollectionForm.toValue, analyze_empty_vector, Option.some.injEq] at h
      subst h
      rfl
  | map =>
      simp only [EmptyCollectionForm.toValue, analyze_empty_map, Option.some.injEq] at h
      subst h
      rfl
  | set =>
      simp only [EmptyCollectionForm.toValue, analyze_empty_set, Option.some.injEq] at h
      subst h
      rfl

/-- The analyzer succeeds on every empty collection and preserves its value. -/
theorem analyzer_empty_collection_sound (f : EmptyCollectionForm) :
    ∃ e, analyzeExpr 1000000 f.toValue = some e ∧ evalEmptyExpr e = some f.toValue := by
  cases f with
  | list => exact ⟨_, analyze_empty_list, rfl⟩
  | vector => exact ⟨_, analyze_empty_vector, rfl⟩
  | map => exact ⟨_, analyze_empty_map, rfl⟩
  | set => exact ⟨_, analyze_empty_set, rfl⟩

/-! ## Non-empty boolean collections

The constant-collection path does not need the full `RT.init` state: an empty core namespace
is sufficient and makes the generated `VectorExpr`/`SetExpr`/`MapExpr` constant branch
kernel-reducible.  The full analyzer differential separately confirms that the probe's
`RT.init` state produces the same AST.
-/

def analyzerEmpty : CState := { currentNSName := "clojure.core" }

def analyzeExprEmpty (fuel : Nat) (form : Value) : Option Value :=
  match StateT.run
      (Compiler_analyze_2 (CompilerAnalyzeGen.javaCall 1000000) fuel
        [Value.kw "EVAL", form]) analyzerEmpty with
  | .ok (e, _) => some e
  | .error _ => none

def constantExpr (v : Value) : Value :=
  .jobj "clojure.lang.Compiler.ConstantExpr" [("v", v), ("id", .long 0)]

/-- Semantics of an analyzed constant expression: its `v` field. -/
def evalConstantExpr : Value → Option Value
  | e@(.jobj "clojure.lang.Compiler.ConstantExpr" _) => some (jgetD e "v")
  | _ => none

inductive NonemptyBoolCollection where
  | vector (b : Bool)
  | set (b : Bool)
  | map (b : Bool)
  deriving Repr, DecidableEq

namespace NonemptyBoolCollection

def toValue : NonemptyBoolCollection → Value
  | .vector b => .vec [.bool b]
  | .set b => .setv [.bool b]
  | .map b => .mapv [(.kw "a", .bool b)]

end NonemptyBoolCollection

theorem analyze_nonempty_vector (b : Bool) :
    analyzeExprEmpty 1000000 (.vec [.bool b]) =
      some (constantExpr (.vec [.bool b])) := by
  cases b <;> (with_unfolding_all rfl)

theorem analyze_nonempty_set (b : Bool) :
    analyzeExprEmpty 1000000 (.setv [.bool b]) =
      some (constantExpr (.setv [.bool b])) := by
  cases b <;> (with_unfolding_all rfl)

theorem analyze_nonempty_map (b : Bool) :
    analyzeExprEmpty 1000000 (.mapv [(.kw "a", .bool b)]) =
      some (constantExpr (.mapv [(.kw "a", .bool b)])) := by
  cases b <;> (with_unfolding_all rfl)

/-- **Conditional semantic preservation for non-empty boolean collections.** -/
theorem analyzer_preserves_nonempty_collection_semantics
    (f : NonemptyBoolCollection) (e : Value)
    (h : analyzeExprEmpty 1000000 f.toValue = some e) :
    evalConstantExpr e = some f.toValue := by
  cases f with
  | vector b =>
      simp only [NonemptyBoolCollection.toValue, analyze_nonempty_vector,
        Option.some.injEq] at h
      subst h
      rfl
  | set b =>
      simp only [NonemptyBoolCollection.toValue, analyze_nonempty_set,
        Option.some.injEq] at h
      subst h
      rfl
  | map b =>
      simp only [NonemptyBoolCollection.toValue, analyze_nonempty_map,
        Option.some.injEq] at h
      subst h
      rfl

/-- The analyzer succeeds on every non-empty boolean collection and preserves its value. -/
theorem analyzer_nonempty_collection_sound (f : NonemptyBoolCollection) :
    ∃ e, analyzeExprEmpty 1000000 f.toValue = some e ∧
      evalConstantExpr e = some f.toValue := by
  cases f with
  | vector b => exact ⟨_, analyze_nonempty_vector b, by cases b <;> rfl⟩
  | set b => exact ⟨_, analyze_nonempty_set b, by cases b <;> rfl⟩
  | map b => exact ⟨_, analyze_nonempty_map b, by cases b <;> rfl⟩

/-! ## Boolean conditional expressions

The shallow `if` form has no translated `while` loop on its analysis path, so its AST is
kernel-reducible when the test and branches are boolean literals.  This gives the first
compound-form semantic-preservation theorem.
-/

/-- Total boolean-expression semantics for the analyzed `BooleanExpr`/`IfExpr` fragment. -/
def evalBoolExprFuel : Nat → Value → Option Bool
  | 0, _ => none
  | n + 1, e =>
      match e with
      | .jobj "clojure.lang.Compiler.BooleanExpr" _ =>
          match jgetD e "val" with
          | .bool b => some b
          | _ => none
      | .jobj "clojure.lang.Compiler.IfExpr" _ =>
          match evalBoolExprFuel n (jgetD e "testExpr") with
          | some true => evalBoolExprFuel n (jgetD e "thenExpr")
          | some false => evalBoolExprFuel n (jgetD e "elseExpr")
          | none => none
      | _ => none

def evalBoolExpr (e : Value) : Option Bool := evalBoolExprFuel 1000 e

def boolIfForm (t a b : Bool) : Value :=
  .lst [.sym "if", .bool t, .bool a, .bool b]

def boolExpr (b : Bool) : Value :=
  .jobj "clojure.lang.Compiler.BooleanExpr" [("val", .bool b)]

def boolIfExpr (t a b : Value) : Value :=
  .jobj "clojure.lang.Compiler.IfExpr"
    [("testExpr", t), ("thenExpr", a), ("elseExpr", b),
     ("line", .long 0), ("column", .long 0)]

theorem analyze_bool_if (t a b : Bool) :
    analyzeExpr 1000000 (boolIfForm t a b) =
      some (boolIfExpr (boolExpr t) (boolExpr a) (boolExpr b)) := by
  cases t <;> cases a <;> cases b <;> rfl

/-- **Conditional semantic preservation for boolean conditionals.**  Successful analysis of
an `if` over boolean literals yields an expression whose boolean semantics is the source
conditional's value. -/
theorem analyzer_preserves_bool_if_semantics (t a b : Bool) (e : Value)
    (h : analyzeExpr 1000000 (boolIfForm t a b) = some e) :
    evalBoolExpr e = some (if t then a else b) := by
  rw [analyze_bool_if] at h
  injection h with he
  subst he
  cases t <;> cases a <;> cases b <;> rfl

/-- The analyzer succeeds on every boolean `if` and preserves the conditional value. -/
theorem analyzer_bool_if_sound (t a b : Bool) :
    ∃ e, analyzeExpr 1000000 (boolIfForm t a b) = some e ∧
      evalBoolExpr e = some (if t then a else b) := by
  exact ⟨_, analyze_bool_if t a b, by
    cases t <;> cases a <;> cases b <;> rfl⟩

/-! ## Two-expression `do` bodies

The translated `BodyExprParser.parse` contains parser loops.  They are now backed by the total
`Clj.loopForInFuel` instance, so the two-expression boolean body reduces in the kernel and its
sequencing semantics can be proved.  The empty/arbitrary-length body still needs a loop
invariant over the parser's index state.
-/

/-- Semantics of a two-expression `BodyExpr` whose expressions are booleans: the body's value
is the value of its last expression. -/
def evalBoolDo2 (e : Value) : Option Bool :=
  match e with
  | .jobj "clojure.lang.Compiler.BodyExpr" _ =>
      match asVec (jgetD e "exprs") with
      | [_, last] => evalBoolExprFuel 1000 last
      | _ => none
  | _ => none

def boolDo2Form (a b : Bool) : Value :=
  .lst [.sym "do", .bool a, .bool b]

def boolBodyExpr (xs : List Value) : Value :=
  .jobj "clojure.lang.Compiler.BodyExpr" [("exprs", .vec xs)]

theorem analyze_bool_do2 (a b : Bool) :
    analyzeExpr 1000000 (boolDo2Form a b) =
      some (boolBodyExpr [boolExpr a, boolExpr b]) := by
  cases a <;> cases b <;> rfl

/-- **Conditional semantic preservation for two-expression `do` bodies.** -/
theorem analyzer_preserves_bool_do2_semantics (a b : Bool) (e : Value)
    (h : analyzeExpr 1000000 (boolDo2Form a b) = some e) :
    evalBoolDo2 e = some b := by
  rw [analyze_bool_do2] at h
  injection h with he
  subst he
  cases a <;> cases b <;> rfl

/-- The analyzer succeeds on every two-expression boolean `do` and preserves the last value. -/
theorem analyzer_bool_do2_sound (a b : Bool) :
    ∃ e, analyzeExpr 1000000 (boolDo2Form a b) = some e ∧ evalBoolDo2 e = some b := by
  exact ⟨_, analyze_bool_do2 a b, by
    cases a <;> cases b <;> rfl⟩

/-! ## Three-expression `do` bodies

A three-expression body makes the translated `BodyExprParser` loop execute one more
iteration than the two-expression fragment.  It is still proved by kernel reduction rather
than by a general loop invariant; the arbitrary-length body remains open.
-/

/-- Semantics of a three-expression `BodyExpr` whose expressions are booleans: the body's
value is the value of its last expression. -/
def evalBoolDo3 (e : Value) : Option Bool :=
  match e with
  | .jobj "clojure.lang.Compiler.BodyExpr" _ =>
      match asVec (jgetD e "exprs") with
      | [_, _, last] => evalBoolExprFuel 1000 last
      | _ => none
  | _ => none

def boolDo3Form (a b c : Bool) : Value :=
  .lst [.sym "do", .bool a, .bool b, .bool c]

theorem analyze_bool_do3 (a b c : Bool) :
    analyzeExpr 1000000 (boolDo3Form a b c) =
      some (boolBodyExpr [boolExpr a, boolExpr b, boolExpr c]) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **Conditional semantic preservation for three-expression `do` bodies.** -/
theorem analyzer_preserves_bool_do3_semantics (a b c : Bool) (e : Value)
    (h : analyzeExpr 1000000 (boolDo3Form a b c) = some e) :
    evalBoolDo3 e = some c := by
  rw [analyze_bool_do3] at h
  injection h with he
  subst he
  cases a <;> cases b <;> cases c <;> rfl

/-- The analyzer succeeds on every three-expression boolean `do` and preserves the last
value. -/
theorem analyzer_bool_do3_sound (a b c : Bool) :
    ∃ e, analyzeExpr 1000000 (boolDo3Form a b c) = some e ∧ evalBoolDo3 e = some c := by
  exact ⟨_, analyze_bool_do3 a b c, by
    cases a <;> cases b <;> cases c <;> rfl⟩

#print axioms javaCall_zero
#print axioms javaCallAt_zero
#print axioms analyzeExpr_zero
#print axioms analyze_nil
#print axioms analyze_bool
#print axioms analyze_str
#print axioms analyze_kw
#print axioms analyzer_preserves_literal_semantics
#print axioms analyzer_literal_sound
#print axioms analyze_empty_list
#print axioms analyze_empty_vector
#print axioms analyze_empty_map
#print axioms analyze_empty_set
#print axioms analyzer_preserves_empty_collection_semantics
#print axioms analyzer_empty_collection_sound
#print axioms analyze_nonempty_vector
#print axioms analyze_nonempty_set
#print axioms analyze_nonempty_map
#print axioms analyzer_preserves_nonempty_collection_semantics
#print axioms analyzer_nonempty_collection_sound
#print axioms analyze_bool_if
#print axioms analyzer_preserves_bool_if_semantics
#print axioms analyzer_bool_if_sound
#print axioms analyze_bool_do2
#print axioms analyzer_preserves_bool_do2_semantics
#print axioms analyzer_bool_do2_sound
#print axioms analyze_bool_do3
#print axioms analyzer_preserves_bool_do3_semantics
#print axioms analyzer_bool_do3_sound

end Clj
