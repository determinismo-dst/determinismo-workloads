/-!
# clang-repl's interpreter: parsing, partial translation units, execution, undo

Replicated from llvm-project `llvmorg-23.1.0` (ea7d852a70e8):
- `clang/lib/Interpreter/Interpreter.cpp`: `Parse` (540-572), `Execute` (594-616),
  `ParseAndExecute` (618-635), `Undo` (667-691), `markUserCodeStart` (530-533),
  `getEffectivePTUSize` (535-538), `create` (442-460: the runtime prelude, then the marker).
- `clang/lib/Interpreter/IncrementalParser.cpp`: `Parse` (110-174: the input's name
  `input_line_<InputCount++>`), `ParseOrWrapTopLevelDecl` (52-108), `CleanUpPTU` (194-259, the
  C++ path), `withdrawMostRecentTU` (176-192), `RegisterPTU` (261-281).
- `clang/lib/Interpreter/IncrementalAction.cpp`: `GenModule` (98-121: CodeGen's module released,
  a new one started), `InProcessPrintingASTConsumer::HandleTopLevelDecl` (134-156).
- `clang/lib/Interpreter/OrcIncrementalExecutor.cpp`: `addModule` (60-66, a resource tracker per
  PTU), `removeModule` (68-78), `runCtors` (86-88).

**Not replicated: Clang itself.** What the parser and Sema do with an input is an *oracle*: a
script of top-level items (`Item`), in source order. A declaration enters the translation unit's
lookup table as Sema acts on it (`Sema::PushOnScopeChains`); a diagnostic error sets
`DiagnosticsEngine::hasErrorOccurred`; after an error, CodeGen takes no more declarations
(`CodeGeneratorImpl::HandleTopLevelDecl` returns early once an unrecoverable error occurred,
clang/lib/CodeGen/ModuleBuilder.cpp) and value printing is skipped (IncrementalAction.cpp 140-141).
The lookup table (`StoredDeclsMap`) is flattened to its named declarations with their
translation units: `CleanUpPTU`'s C++ path (erase a key whose declarations all belong to the
unit, otherwise remove those that do) is then "drop the unit's declarations". The C path
(`IdResolver`, the extern "C" context) is not replicated. ORC is not replicated: a module's
initializers either run or fail (an unresolved symbol), at the `initialize` after it is added.
-/

namespace ClangRepl.Interp

/-- What the parser hands on for one top-level item of an input (the oracle). `α` is what value
printing captures. -/
inductive Item (α : Type) where
  /-- A declaration named `name`. `initFails`: its initializer needs a symbol the JIT cannot
  resolve, so running the module's constructors fails (`Jit->initialize`). `effect`: what its
  initializer prints when it runs. -/
  | decl (name : String) (initFails : Bool := false) (effect : List String := [])
  /-- A statement with its semicolon: a `TopLevelStmtDecl`, run as a global initializer. -/
  | stmt (effect : List String := [])
  /-- An expression without its semicolon (`isSemiMissing`): value printing captures `v`. -/
  | value (v : α)
  /-- An expression without its semicolon whose conversion to a `Value` fails: Sema reports an
  error (for instance a deleted constructor in the synthesized placement new, Interpreter
  `convertExprToValue`, InterpreterValuePrinter.cpp 600-610) and the consumer rejects the decl. -/
  | reject
  /-- A diagnostic error (a parse or semantic error). -/
  | error
  deriving Repr, Inhabited

/-- A declaration in the translation unit's lookup table, with the partial translation unit it was
parsed in (`D->getTranslationUnitDecl()`, IncrementalParser.cpp 204). -/
structure Decl where
  name : String
  tu : Nat
  deriving Repr, DecidableEq

/-- What CodeGen emitted for one item: a global initializer and what it prints when it runs. -/
structure Init (α : Type) where
  tu : Nat
  effect : List String
  fails : Bool
  value : Option α
  deriving Repr

/-- A partial translation unit (`PartialTranslationUnit`): its `TranslationUnitDecl` and the
module CodeGen released for it (`RegisterPTU`). -/
structure PTU (α : Type) where
  tu : Nat
  inits : List (Init α)
  deriving Repr

/-- The interpreter's state. -/
structure State (α : Type) where
  /-- `Interpreter::PTUs` (a `std::list`): each registered unit, oldest first. -/
  ptus : List (PTU α) := []
  /-- `InitPTUSize`, set once by `markUserCodeStart` after the runtime prelude. -/
  initPTUSize : Nat := 0
  /-- `IncrementalParser::InputCount`: the `n` of the next `input_line_<n>`. -/
  inputCount : Nat := 0
  /-- The `TranslationUnitDecl` redeclaration chain; the last is `C.getTranslationUnitDecl()`. -/
  tus : List Nat := [0]
  nextTU : Nat := 1
  /-- The translation unit's lookup table, flattened. -/
  lookup : List Decl := []
  /-- `DiagnosticsEngine::hasErrorOccurred()`. -/
  errorOccurred : Bool := false
  /-- What CodeGen has emitted and not yet released into a module: `GenModule` releases it. -/
  pending : List (Init α) := []
  /-- The JIT, once created (`CreateExecutor`): the units with a resource tracker
  (`ResourceTrackers`, keyed by the PTU). -/
  trackers : Option (List Nat) := none
  /-- `LastValue`. -/
  lastValue : Option α := none
  deriving Repr

/-- What comes out: the effects of running initializers, value printing, and errors. -/
inductive Out (α : Type) where
  | effect (s : String)
  | printed (v : α)
  | error (msg : String)
  deriving Repr

variable {α : Type}

/-- `CleanUpPTU` (IncrementalParser.cpp 194-259) on unit `t`: its declarations leave the lookup
table, and `withdrawMostRecentTU` (176-192) makes the previous unit current again (only when there
is one). -/
def cleanUpPTU (s : State α) (t : Nat) : State α :=
  { s with lookup := s.lookup.filter (·.tu != t),
           tus := if s.tus.length ≥ 2 then s.tus.dropLast else s.tus }

theorem cleanUpPTU_tus (s : State α) (t : Nat) (h : s.tus.length ≥ 2) :
    (cleanUpPTU s t).tus = s.tus.dropLast := by
  simp [cleanUpPTU, h]

theorem cleanUpPTU_lookup (s : State α) (t : Nat) : (cleanUpPTU s t).lookup = s.lookup.filter (·.tu != t) := rfl
theorem cleanUpPTU_ptus (s : State α) (t : Nat) : (cleanUpPTU s t).ptus = s.ptus := rfl

/-- The parse loop over the items (IncrementalParser.cpp 78-84), with the consumer
(`InProcessPrintingASTConsumer::HandleTopLevelDecl`, IncrementalAction.cpp 134-156, then
CodeGen). The flag: the consumer rejected a decl, and the loop stopped there. -/
def parseItems (t : Nat) : State α → List (Item α) → State α × Bool
  | s, [] => (s, false)
  | s, it :: rest =>
    match it with
    | .decl n f eff =>
      let s := { s with lookup := s.lookup ++ [Decl.mk n t] }
      let s := if s.errorOccurred then s else { s with pending := s.pending ++ [Init.mk t eff f none] }
      parseItems t s rest
    | .stmt eff =>
      let s := if s.errorOccurred then s else { s with pending := s.pending ++ [Init.mk t eff false none] }
      parseItems t s rest
    | .value v =>
      -- After an error, value printing is skipped (140-141), and CodeGen takes nothing.
      let s := if s.errorOccurred then s else { s with pending := s.pending ++ [Init.mk t [] false (some v)] }
      parseItems t s rest
    | .reject =>
      if s.errorOccurred then parseItems t s rest
      -- 145-151: `convertExprToValue` fails after Sema reported an error; `return false`, and
      -- ParseOrWrapTopLevelDecl returns at once (80-83): no `CleanUpPTU`, no `Reset`.
      else ({ s with errorOccurred := true }, true)
    | .error => parseItems t { s with errorOccurred := true } rest

/-- The start of a parse: 116 (`"input_line_" << InputCount++`) and 62
(`C.addTranslationUnitDecl()`: a new unit, now the current one). -/
def openTU (s : State α) : State α :=
  { s with inputCount := s.inputCount + 1, tus := s.tus ++ [s.nextTU], nextTU := s.nextTU + 1 }

@[simp] theorem openTU_lookup (s : State α) : (openTU s).lookup = s.lookup := rfl
@[simp] theorem openTU_errorOccurred (s : State α) : (openTU s).errorOccurred = s.errorOccurred := rfl
@[simp] theorem openTU_ptus (s : State α) : (openTU s).ptus = s.ptus := rfl
@[simp] theorem openTU_tus (s : State α) : (openTU s).tus = s.tus ++ [s.nextTU] := rfl
@[simp] theorem openTU_pending (s : State α) : (openTU s).pending = s.pending := rfl
@[simp] theorem openTU_nextTU (s : State α) : (openTU s).nextTU = s.nextTU + 1 := rfl
@[simp] theorem openTU_initPTUSize (s : State α) : (openTU s).initPTUSize = s.initPTUSize := rfl

/-- `IncrementalParser::Parse` and `ParseOrWrapTopLevelDecl` (IncrementalParser.cpp 52-174):
the unit's number, or the error. -/
def parse (s : State α) (sc : List (Item α)) : State α × Except String Nat :=
  match parseItems s.nextTU (openTU s) sc with
  | (s', true) => (s', .error "Parsing failed. The consumer rejected a decl")
  | (s', false) =>
    if s'.errorOccurred then
      -- 87-93: `CleanUpPTU`, `Diags.Reset(/*soft=*/true)`, `Diags.getClient()->clear()`.
      ({ cleanUpPTU s' s.nextTU with errorOccurred := false }, .error "Parsing failed.")
    else (s', .ok s.nextTU)

/-- `RegisterPTU` (IncrementalParser.cpp 261-281) with `GenModule` (IncrementalAction.cpp 98-121):
CodeGen's module, with everything emitted since the last one, goes to the new unit. -/
def registerPTU (s : State α) (t : Nat) : State α :=
  { s with ptus := s.ptus ++ [PTU.mk t s.pending], pending := [] }

/-- `Interpreter::Parse` (540-572): parse, then register. -/
def iparse (s : State α) (sc : List (Item α)) : State α × Except String Nat :=
  match parse s sc with
  | (s, .error e) => (s, .error e)
  | (s, .ok t) => (registerPTU s t, .ok t)

/-- Running a module's initializers (`addModule` then `runCtors`, OrcIncrementalExecutor.cpp
60-66 and 86-88): their effects in order, the value captured, or the first failure. -/
def runInits : List (Init α) → List (Out α) × Option α × Bool
  | [] => ([], none, false)
  | i :: rest =>
    if i.fails then ([.error "Failed to materialize symbols"], none, true)
    else
      let (o, v, f) := runInits rest
      (i.effect.map .effect ++ o, (match v with | some v => some v | none => i.value), f)

/-- `Interpreter::Execute` (594-616): create the JIT if needed, add the unit's module (a resource
tracker for it), run the constructors. -/
def execute (s : State α) (p : PTU α) : State α × List (Out α) × Bool :=
  let tr := (s.trackers.getD []) ++ [p.tu]
  let (o, v, f) := runInits p.inits
  let s := { s with trackers := some tr, lastValue := match v with | some v => some v | none => s.lastValue }
  (s, o, f)

/-- `Interpreter::ParseAndExecute` (618-635) without an out-value (the REPL's call): parse,
execute, and print `LastValue` if valid, then clear it. -/
def parseAndExecute (s : State α) (sc : List (Item α)) : State α × List (Out α) :=
  match iparse s sc with
  | (s, .error e) => (s, [.error e])
  | (s, .ok _) =>
    match s.ptus.getLast? with
    | none => (s, [])
    | some p =>
      let (s, o, failed) := execute s p
      if failed then (s, o)
      else
        match s.lastValue with
        | some v => ({ s with lastValue := none }, o ++ [.printed v])
        | none => (s, o)

/-- `getEffectivePTUSize` (535-538). -/
def effective (s : State α) : Nat := s.ptus.length - s.initPTUSize

/-- `Interpreter::Undo(N)` (667-691). -/
def undo (s : State α) (n : Nat) : State α × Except String Unit :=
  if effective s = 0 then (s, .error "Operation failed. No input left to undo")
  else if n > effective s then
    (s, .error s!"Operation failed. Wanted to undo {n} inputs, only have {effective s}.")
  else (undoN s n, .ok ())
where
  undoN (s : State α) : Nat → State α
    | 0 => s
    | k + 1 =>
      match s.ptus.getLast? with
      | none => s
      | some p =>
        -- 682-688: `removeModule`, `CleanUpPTU(PTUs.back().TUPart)`, `PTUs.pop_back()`
        let tr := s.trackers.map (·.filter (· != p.tu))
        undoN { cleanUpPTU { s with trackers := tr } p.tu with ptus := s.ptus.dropLast } k

/-- `Interpreter::create` (442-460): the runtime prelude parsed and executed, then
`markUserCodeStart`. -/
def create (prelude : List (Item α)) : State α :=
  let (s, _) := parseAndExecute ({} : State α) prelude
  { s with initPTUSize := s.ptus.length }

/-! ## Theorems -/

/-- No item rejected by the consumer. -/
def noReject : List (Item α) → Bool
  | [] => true
  | .reject :: _ => false
  | _ :: rest => noReject rest

/-- Some item is a diagnostic error. -/
def hasError : List (Item α) → Bool
  | [] => false
  | .error :: _ => true
  | _ :: rest => hasError rest

/-- The names an input declares, in order. -/
def declNames : List (Item α) → List String
  | [] => []
  | .decl n _ _ :: rest => n :: declNames rest
  | _ :: rest => declNames rest

/-- The parse loop changes only the lookup table, CodeGen's pending module and the error flag. -/
theorem parseItems_frame (t : Nat) : ∀ (s : State α) (sc : List (Item α)),
    ∃ l p e, (parseItems t s sc).1 = { s with lookup := l, pending := p, errorOccurred := e }
  | s, [] => ⟨s.lookup, s.pending, s.errorOccurred, rfl⟩
  | s, it :: rest => by
    cases it with
    | decl n f eff =>
      simp only [parseItems]
      split
      · obtain ⟨l, p, e, h⟩ := parseItems_frame t { s with lookup := s.lookup ++ [Decl.mk n t] } rest
        exact ⟨l, p, e, by rw [h]⟩
      · obtain ⟨l, p, e, h⟩ := parseItems_frame t
          { s with lookup := s.lookup ++ [Decl.mk n t], pending := s.pending ++ [Init.mk t eff f none] } rest
        exact ⟨l, p, e, by rw [h]⟩
    | stmt eff =>
      simp only [parseItems]
      split
      · obtain ⟨l, p, e, h⟩ := parseItems_frame t s rest
        exact ⟨l, p, e, h⟩
      · obtain ⟨l, p, e, h⟩ := parseItems_frame t { s with pending := s.pending ++ [Init.mk t eff false none] } rest
        exact ⟨l, p, e, by rw [h]⟩
    | value v =>
      simp only [parseItems]
      split
      · obtain ⟨l, p, e, h⟩ := parseItems_frame t s rest
        exact ⟨l, p, e, h⟩
      · obtain ⟨l, p, e, h⟩ := parseItems_frame t { s with pending := s.pending ++ [Init.mk t [] false (some v)] } rest
        exact ⟨l, p, e, by rw [h]⟩
    | reject =>
      simp only [parseItems]
      split
      · exact parseItems_frame t s rest
      · exact ⟨s.lookup, s.pending, true, rfl⟩
    | error =>
      simp only [parseItems]
      obtain ⟨l, p, e, h⟩ := parseItems_frame t { s with errorOccurred := true } rest
      exact ⟨l, p, e, by rw [h]⟩

/-- **What the parse loop does without a rejection**: the input's declarations are added to the
lookup table, under its unit, and the error flag records whether there was an error. -/
theorem parseItems_noReject (t : Nat) : ∀ (s : State α) (sc : List (Item α)), noReject sc = true →
    (parseItems t s sc).2 = false ∧
    (parseItems t s sc).1.lookup = s.lookup ++ (declNames sc).map (Decl.mk · t) ∧
    (parseItems t s sc).1.errorOccurred = (s.errorOccurred || hasError sc)
  | s, [], _ => by simp [parseItems, declNames, hasError]
  | s, it :: rest, h => by
    cases it with
    | decl n f eff =>
      simp only [noReject] at h
      simp only [parseItems]
      split
      · obtain ⟨h1, h2, h3⟩ := parseItems_noReject t _ rest h
        refine ⟨h1, ?_, ?_⟩
        · rw [h2]; simp [declNames]
        · rw [h3]; simp [hasError]
      · obtain ⟨h1, h2, h3⟩ := parseItems_noReject t _ rest h
        refine ⟨h1, ?_, ?_⟩
        · rw [h2]; simp [declNames]
        · rw [h3]; simp [hasError]
    | stmt eff =>
      simp only [noReject] at h
      simp only [parseItems]
      split
      · obtain ⟨h1, h2, h3⟩ := parseItems_noReject t _ rest h
        exact ⟨h1, by rw [h2]; simp [declNames], by rw [h3]; simp [hasError]⟩
      · obtain ⟨h1, h2, h3⟩ := parseItems_noReject t _ rest h
        exact ⟨h1, by rw [h2]; simp [declNames], by rw [h3]; simp [hasError]⟩
    | value v =>
      simp only [noReject] at h
      simp only [parseItems]
      split
      · obtain ⟨h1, h2, h3⟩ := parseItems_noReject t _ rest h
        exact ⟨h1, by rw [h2]; simp [declNames], by rw [h3]; simp [hasError]⟩
      · obtain ⟨h1, h2, h3⟩ := parseItems_noReject t _ rest h
        exact ⟨h1, by rw [h2]; simp [declNames], by rw [h3]; simp [hasError]⟩
    | reject => simp [noReject] at h
    | error =>
      simp only [noReject] at h
      simp only [parseItems]
      obtain ⟨h1, h2, h3⟩ := parseItems_noReject t _ rest h
      exact ⟨h1, by rw [h2]; simp [declNames], by rw [h3]; simp [hasError]⟩

/-- The state's own invariant: every declaration's unit is older than the next one. -/
def WF (s : State α) : Prop := (∀ d ∈ s.lookup, d.tu < s.nextTU) ∧ s.tus ≠ [] ∧ s.initPTUSize ≤ s.ptus.length

/-- **A failed parse leaves the lookup table and the units as they were** (IncrementalParser.cpp
87-93): the input's declarations are removed again, its unit withdrawn, the error flag reset. -/
theorem parse_error_restores (s : State α) (hs : WF s) (he : s.errorOccurred = false)
    (sc : List (Item α)) (hn : noReject sc = true) (herr : hasError sc = true) :
    (parse s sc).2 = .error "Parsing failed." ∧ (parse s sc).1.lookup = s.lookup ∧
      (parse s sc).1.ptus = s.ptus ∧ (parse s sc).1.tus = s.tus ∧ (parse s sc).1.errorOccurred = false := by
  obtain ⟨h1, h2, h3⟩ := parseItems_noReject s.nextTU (openTU s) sc hn
  obtain ⟨l, p, e, hfr⟩ := parseItems_frame s.nextTU (openTU s) sc
  simp only [openTU_errorOccurred, he, Bool.false_or, herr, openTU_lookup] at h3 h2
  unfold parse
  cases hp : parseItems s.nextTU (openTU s) sc with
  | mk p1 p2 =>
    rw [hp] at h1 h2 h3 hfr
    simp only at h1 h2 h3 hfr
    subst h1
    dsimp only
    rw [if_pos h3]
    refine ⟨rfl, ?_, ?_, ?_, rfl⟩
    · simp only [cleanUpPTU]
      rw [h2, List.filter_append]
      have hold : s.lookup.filter (fun d => d.tu != s.nextTU) = s.lookup := by
        apply List.filter_eq_self.mpr
        intro d hd
        have := hs.1 d hd
        simp only [bne_iff_ne, ne_eq]; omega
      have hnew : (List.map (fun x => Decl.mk x s.nextTU) (declNames sc)).filter
          (fun d => d.tu != s.nextTU) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        obtain ⟨x, -, rfl⟩ := List.mem_map.mp hd
        simp
      rw [hold, hnew, List.append_nil]
    · simp only [cleanUpPTU]; rw [hfr]; rfl
    · have hl : (openTU s).tus.length ≥ 2 := by
        have := hs.2.1
        simp only [openTU_tus, List.length_append, List.length_singleton]
        cases h : s.tus with
        | nil => exact absurd h this
        | cons a l => simp
      show (cleanUpPTU p1 s.nextTU).tus = s.tus
      rw [cleanUpPTU_tus _ _ (by rw [hfr]; exact hl), hfr]
      show (openTU s).tus.dropLast = s.tus
      simp

/-- A successful parse: the input's declarations added under its unit, the unit current. -/
theorem parse_ok (s : State α) (he : s.errorOccurred = false) (sc : List (Item α)) (hn : noReject sc = true)
    (herr : hasError sc = false) :
    ∃ p1, parse s sc = (p1, .ok s.nextTU) ∧ p1.lookup = s.lookup ++ (declNames sc).map (Decl.mk · s.nextTU) ∧
      p1.ptus = s.ptus ∧ p1.tus = s.tus ++ [s.nextTU] ∧ p1.nextTU = s.nextTU + 1 ∧
      p1.initPTUSize = s.initPTUSize ∧ p1.errorOccurred = false := by
  obtain ⟨h1, h2, h3⟩ := parseItems_noReject s.nextTU (openTU s) sc hn
  obtain ⟨l, p, e, hfr⟩ := parseItems_frame s.nextTU (openTU s) sc
  simp only [openTU_errorOccurred, he, Bool.false_or, herr, openTU_lookup] at h3 h2
  unfold parse
  cases hp : parseItems s.nextTU (openTU s) sc with
  | mk p1 p2 =>
    rw [hp] at h1 h2 h3 hfr
    simp only at h1 h2 h3 hfr
    subst h1
    refine ⟨p1, ?_, h2, ?_, ?_, ?_, ?_, h3⟩
    · dsimp only; rw [if_neg (by simp [h3])]
    · rw [hfr]; rfl
    · rw [hfr]; rfl
    · rw [hfr]; rfl
    · rw [hfr]; rfl

/-- `execute` touches only the JIT's trackers and `LastValue`. -/
theorem execute_frame (s : State α) (p : PTU α) :
    (execute s p).1 = { s with trackers := (execute s p).1.trackers, lastValue := (execute s p).1.lastValue } := rfl

/-- After a successful parse, `ParseAndExecute` touches only the JIT's trackers and `LastValue`. -/
theorem parseAndExecute_frame (s : State α) (sc : List (Item α)) (s' : State α) (t : Nat)
    (h : iparse s sc = (s', .ok t)) :
    ∃ tr lv, (parseAndExecute s sc).1 = { s' with trackers := tr, lastValue := lv } := by
  unfold parseAndExecute
  rw [h]
  dsimp only
  split
  · exact ⟨s'.trackers, s'.lastValue, rfl⟩
  · rename_i p hp
    generalize hx : execute s' p = x
    obtain ⟨xs, xo, xf⟩ := x
    have hxs : xs = { s' with trackers := xs.trackers, lastValue := xs.lastValue } := by
      have := execute_frame s' p; rw [hx] at this; exact this
    dsimp only
    split
    · exact ⟨xs.trackers, xs.lastValue, hxs⟩
    · split
      · refine ⟨xs.trackers, none, ?_⟩
        rw [hxs]
      · exact ⟨xs.trackers, xs.lastValue, hxs⟩

/-- **A successful input**: one more unit, registered, with its declarations in the lookup table.
Its module is executed; that changes only the JIT and `LastValue`. -/
theorem parseAndExecute_ok (s : State α) (he : s.errorOccurred = false) (sc : List (Item α))
    (hn : noReject sc = true) (herr : hasError sc = false) :
    (parseAndExecute s sc).1.lookup = s.lookup ++ (declNames sc).map (Decl.mk · s.nextTU) ∧
      (∃ q : PTU α, q.tu = s.nextTU ∧ (parseAndExecute s sc).1.ptus = s.ptus ++ [q]) ∧
      (parseAndExecute s sc).1.tus = s.tus ++ [s.nextTU] ∧ (parseAndExecute s sc).1.nextTU = s.nextTU + 1 ∧
      (parseAndExecute s sc).1.initPTUSize = s.initPTUSize ∧ (parseAndExecute s sc).1.errorOccurred = false := by
  obtain ⟨p1, hp, h2, h3, h4, h5, h6, h7⟩ := parse_ok s he sc hn herr
  have hi : iparse s sc = (registerPTU p1 s.nextTU, .ok s.nextTU) := by unfold iparse; rw [hp]
  obtain ⟨tr, lv, hf⟩ := parseAndExecute_frame s sc _ _ hi
  rw [hf]
  exact ⟨by simp [registerPTU, h2], ⟨PTU.mk s.nextTU p1.pending, rfl, by simp [registerPTU, h3]⟩,
    by simp [registerPTU, h4], by simp [registerPTU, h5], by simp [registerPTU, h6], by simp [registerPTU, h7]⟩

/-- The invariant holds after a successful input. -/
theorem wf_parseAndExecute_ok (s : State α) (hs : WF s) (he : s.errorOccurred = false) (sc : List (Item α))
    (hn : noReject sc = true) (herr : hasError sc = false) : WF (parseAndExecute s sc).1 := by
  obtain ⟨k1, ⟨q, -, k2⟩, k3, k4, k5, -⟩ := parseAndExecute_ok s he sc hn herr
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rw [k1] at hd
    rw [k4]
    rcases List.mem_append.mp hd with hd | hd
    · have := hs.1 d hd; omega
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hd; simp
  · rw [k3]; simp
  · rw [k5, k2]; have := hs.2.2; simp; omega

/-- **`Undo` undoes a successful input** (Interpreter.cpp 667-691): its module removed, its
declarations out of the lookup table (`CleanUpPTU`), its unit withdrawn, its PTU popped. The
lookup table, the PTUs and the units are as before the input. -/
theorem undo_after_input (s : State α) (hs : WF s) (he : s.errorOccurred = false) (sc : List (Item α))
    (hn : noReject sc = true) (herr : hasError sc = false) :
    (undo (parseAndExecute s sc).1 1).2 = .ok () ∧ (undo (parseAndExecute s sc).1 1).1.lookup = s.lookup ∧
      (undo (parseAndExecute s sc).1 1).1.ptus = s.ptus ∧ (undo (parseAndExecute s sc).1 1).1.tus = s.tus := by
  obtain ⟨k1, ⟨q, hqt, k2⟩, k3, -, k5, -⟩ := parseAndExecute_ok s he sc hn herr
  generalize (parseAndExecute s sc).1 = s1 at k1 k2 k3 k5 ⊢
  have heff : effective s1 = s.ptus.length + 1 - s.initPTUSize := by
    unfold effective; rw [k2, k5]; simp
  have hle := hs.2.2
  unfold undo
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  simp only [undo.undoN]
  rw [k2]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  refine ⟨by trivial, ?_, ?_, ?_⟩
  · simp only [cleanUpPTU_lookup]
    rw [k1, hqt, List.filter_append]
    have hold : s.lookup.filter (fun d => d.tu != s.nextTU) = s.lookup := by
      apply List.filter_eq_self.mpr
      intro d hd
      have := hs.1 d hd
      simp only [bne_iff_ne, ne_eq]; omega
    have hnew : (List.map (fun x => Decl.mk x s.nextTU) (declNames sc)).filter
        (fun d => d.tu != s.nextTU) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro d hd
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hd
      simp
    rw [hold, hnew, List.append_nil]
  · show (s.ptus ++ [q]).dropLast = s.ptus
    simp
  · have hl : s1.tus.length ≥ 2 := by
      rw [k3]
      have := hs.2.1
      cases h : s.tus with
      | nil => exact absurd h this
      | cons a l => simp
    rw [cleanUpPTU_tus]
    · show s1.tus.dropLast = s.tus
      rw [k3]; simp
    · exact hl

/-- **An empty input is a unit of its own** (Interpreter.cpp 618-635 with IncrementalParser.cpp
261-281): it registers a PTU like any other input, so `effective` grows by one. -/
theorem empty_input_registers (s : State α) (he : s.errorOccurred = false) :
    (∃ q : PTU α, (parseAndExecute s []).1.ptus = s.ptus ++ [q]) ∧ (parseAndExecute s []).1.lookup = s.lookup := by
  obtain ⟨k1, ⟨q, -, k2⟩, -⟩ := parseAndExecute_ok s he [] rfl rfl
  exact ⟨⟨q, k2⟩, by rw [k1]; simp [declNames]⟩

/-- **`%undo` after an empty input undoes the empty input.** After an input that declares
something and then an empty one, undoing one input leaves the declarations of the first: the
lookup table is the one after the first input. ClangRepl.rst: "The ``%undo`` command undoes the
previous input." -/
theorem undo_after_blank (s : State α) (hs : WF s) (he : s.errorOccurred = false) (sc : List (Item α))
    (hn : noReject sc = true) (herr : hasError sc = false) :
    (undo (parseAndExecute (parseAndExecute s sc).1 []).1 1).1.lookup = (parseAndExecute s sc).1.lookup ∧
      (undo (parseAndExecute (parseAndExecute s sc).1 []).1 1).2 = .ok () := by
  have hwf := wf_parseAndExecute_ok s hs he sc hn herr
  obtain ⟨-, -, -, -, -, he1⟩ := parseAndExecute_ok s he sc hn herr
  obtain ⟨h1, h2, -, -⟩ := undo_after_input (parseAndExecute s sc).1 hwf he1 [] rfl rfl
  exact ⟨h2, h1⟩

/-- After an error, the parse loop hands CodeGen nothing more. -/
theorem parseItems_pending_of_error (t : Nat) : ∀ (s : State α) (sc : List (Item α)), s.errorOccurred = true →
    (parseItems t s sc).1.pending = s.pending ∧ (parseItems t s sc).1.errorOccurred = true
  | s, [], h => ⟨rfl, h⟩
  | s, it :: rest, h => by
    cases it with
    | decl n f eff =>
      simp only [parseItems, h, ↓reduceIte]
      exact parseItems_pending_of_error t _ rest (by simp [h])
    | stmt eff =>
      simp only [parseItems, h, ↓reduceIte]
      exact parseItems_pending_of_error t _ rest (by simp [h])
    | value v =>
      simp only [parseItems, h, ↓reduceIte]
      exact parseItems_pending_of_error t _ rest (by simp [h])
    | reject =>
      simp only [parseItems, h, ↓reduceIte]
      exact parseItems_pending_of_error t _ rest (by simp [h])
    | error =>
      simp only [parseItems]
      exact parseItems_pending_of_error t _ rest rfl

/-- The parse loop over a prefix without rejections, then the rest. -/
theorem parseItems_append (t : Nat) : ∀ (s : State α) (pre l : List (Item α)), noReject pre = true →
    parseItems t s (pre ++ l) = parseItems t (parseItems t s pre).1 l
  | s, [], l, _ => rfl
  | s, it :: pre, l, h => by
    cases it with
    | decl n f eff =>
      simp only [noReject] at h
      simp only [List.cons_append, parseItems]
      split <;> exact parseItems_append t _ pre l h
    | stmt eff =>
      simp only [noReject] at h
      simp only [List.cons_append, parseItems]
      split <;> exact parseItems_append t _ pre l h
    | value v =>
      simp only [noReject] at h
      simp only [List.cons_append, parseItems]
      split <;> exact parseItems_append t _ pre l h
    | reject => simp [noReject] at h
    | error =>
      simp only [noReject] at h
      simp only [List.cons_append, parseItems]
      exact parseItems_append t _ pre l h

/-- **A rejected value poisons the next input** (IncrementalAction.cpp 145-151 with
IncrementalParser.cpp 78-93). When value printing's conversion fails (Sema reported an error and
the consumer returns false), `ParseOrWrapTopLevelDecl` returns at once: no `CleanUpPTU` and no
`Diags.Reset`. So the declarations before the rejected expression stay in the lookup table, though
the input failed and was never registered (so `%undo` cannot reach them), and the error flag stays
set: the next input, whatever it is, fails with "Parsing failed." The REPL's own test
(clang/test/Interpreter/fail.cpp) has a valid input after a failed one succeed. -/
theorem reject_poisons_next (s : State α) (he : s.errorOccurred = false) (pre post sc2 : List (Item α))
    (hn : noReject pre = true) (herr : hasError pre = false) (hn2 : noReject sc2 = true) :
    let s1 := (parse s (pre ++ .reject :: post)).1
    (parse s (pre ++ .reject :: post)).2 = .error "Parsing failed. The consumer rejected a decl" ∧
      s1.ptus = s.ptus ∧
      (∀ n ∈ declNames pre, Decl.mk n s.nextTU ∈ s1.lookup) ∧
      (parse s1 sc2).2 = .error "Parsing failed." ∧
      (∀ n ∈ declNames pre, Decl.mk n s.nextTU ∈ (parse s1 sc2).1.lookup) := by
  intro s1
  have happ := parseItems_append s.nextTU (openTU s) pre (.reject :: post) hn
  obtain ⟨g1, g2, g3⟩ := parseItems_noReject s.nextTU (openTU s) pre hn
  obtain ⟨l, p, e, hfr⟩ := parseItems_frame s.nextTU (openTU s) pre
  simp only [openTU_errorOccurred, he, Bool.false_or, herr, openTU_lookup] at g2 g3
  have hrej : parseItems s.nextTU (openTU s) (pre ++ .reject :: post) =
      ({ (parseItems s.nextTU (openTU s) pre).1 with errorOccurred := true }, true) := by
    rw [happ]; simp only [parseItems, g3]; rfl
  have hp1 : parse s (pre ++ .reject :: post) =
      ({ (parseItems s.nextTU (openTU s) pre).1 with errorOccurred := true },
        .error "Parsing failed. The consumer rejected a decl") := by
    unfold parse; rw [hrej]
  have hs1 : s1 = { (parseItems s.nextTU (openTU s) pre).1 with errorOccurred := true } := by
    show (parse s (pre ++ .reject :: post)).1 = _; rw [hp1]
  have hmem : ∀ n ∈ declNames pre, Decl.mk n s.nextTU ∈ s1.lookup := by
    intro n hn'
    rw [hs1]; show Decl.mk n s.nextTU ∈ (parseItems s.nextTU (openTU s) pre).1.lookup
    rw [g2]; exact List.mem_append_right _ (List.mem_map_of_mem hn')
  have hnext : s1.nextTU = s.nextTU + 1 := by rw [hs1]; show (parseItems _ _ pre).1.nextTU = _; rw [hfr]; rfl
  have he1 : s1.errorOccurred = true := by rw [hs1]
  obtain ⟨f1, -, f3⟩ := parseItems_noReject s1.nextTU (openTU s1) sc2 hn2
  simp only [openTU_errorOccurred, he1, Bool.true_or] at f3
  obtain ⟨l2, p2, e2, hfr2⟩ := parseItems_frame s1.nextTU (openTU s1) sc2
  have hp2 : parse s1 sc2 = ({ cleanUpPTU (parseItems s1.nextTU (openTU s1) sc2).1 s1.nextTU with errorOccurred := false },
      .error "Parsing failed.") := by
    unfold parse
    cases hq : parseItems s1.nextTU (openTU s1) sc2 with
    | mk q1 q2 =>
      rw [hq] at f1 f3; simp only at f1 f3; subst f1
      dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd f3 h)]
  refine ⟨by rw [hp1], ?_, hmem, by rw [hp2], ?_⟩
  · rw [hs1]; show (parseItems _ _ pre).1.ptus = _; rw [hfr]; rfl
  · intro n hn'
    rw [hp2]
    show Decl.mk n s.nextTU ∈ ((parseItems s1.nextTU (openTU s1) sc2).1.lookup.filter (·.tu != s1.nextTU))
    obtain ⟨f1', f2', -⟩ := parseItems_noReject s1.nextTU (openTU s1) sc2 hn2
    rw [f2', List.filter_append]
    apply List.mem_append_left
    simp only [openTU_lookup]
    apply List.mem_filter.mpr
    refine ⟨hmem n hn', ?_⟩
    rw [hnext]; simp

/-- **Statements before an error run with the next input** (IncrementalParser.cpp 87-93 with
IncrementalAction.cpp 98-121). CodeGen takes each top-level item as the parser hands it on; a
later error stops it, and `CleanUpPTU` removes the input's declarations, but what CodeGen already
emitted stays in its module. `GenModule` releases that module with the next successful input, so
the failed input's earlier statements run then. clang/test/Interpreter/fail.cpp: after
`1aap = 42; i = 5;` (an error) the value of `i` is unchanged. -/
theorem statement_before_error_runs_later (s : State α) (he : s.errorOccurred = false) (hp0 : s.pending = [])
    (hl0 : s.lastValue = none) (e1 e2 : String) (rest : List (Item α)) (hn : noReject rest = true) :
    (parse s (.stmt [e1] :: .error :: rest)).2 = .error "Parsing failed." ∧
      (parseAndExecute (parse s (.stmt [e1] :: .error :: rest)).1 [.stmt [e2]]).2 = [.effect e1, .effect e2] := by
  have hn' : noReject (Item.stmt (α := α) [e1] :: .error :: rest) = true := by simp [noReject, hn]
  have hp : parse s (.stmt [e1] :: .error :: rest) =
      ({ cleanUpPTU (parseItems s.nextTU (openTU s) (.stmt [e1] :: .error :: rest)).1 s.nextTU with
          errorOccurred := false }, .error "Parsing failed.") := by
    obtain ⟨f1, -, f3⟩ := parseItems_noReject s.nextTU (openTU s) _ hn'
    simp only [hasError, Bool.or_true] at f3
    unfold parse
    cases hq : parseItems s.nextTU (openTU s) (.stmt [e1] :: .error :: rest) with
    | mk q1 q2 =>
      rw [hq] at f1 f3; simp only at f1 f3; subst f1
      dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd f3 h)]
  refine ⟨by rw [hp], ?_⟩
  rw [hp]
  have hpend : (parseItems s.nextTU (openTU s) (.stmt [e1] :: .error :: rest)).1.pending =
      [Init.mk s.nextTU [e1] false none] ∧
      (parseItems s.nextTU (openTU s) (.stmt [e1] :: .error :: rest)).1.lastValue = none := by
    simp only [parseItems, openTU_errorOccurred, he, Bool.false_eq_true, ↓reduceIte, openTU_pending, hp0,
      List.nil_append]
    obtain ⟨h1, h2⟩ := parseItems_pending_of_error s.nextTU
      { openTU s with pending := [Init.mk s.nextTU [e1] false none], errorOccurred := true } rest rfl
    obtain ⟨l, p, e, hfr⟩ := parseItems_frame s.nextTU
      { openTU s with pending := [Init.mk s.nextTU [e1] false none], errorOccurred := true } rest
    refine ⟨h1, ?_⟩
    rw [hfr]; exact hl0
  generalize hs1 : { cleanUpPTU (parseItems s.nextTU (openTU s) (.stmt [e1] :: .error :: rest)).1 s.nextTU with
      errorOccurred := false } = s1
  have g1 : s1.pending = [Init.mk s.nextTU [e1] false none] := by rw [← hs1]; exact hpend.1
  have g2 : s1.errorOccurred = false := by rw [← hs1]
  have g3 : s1.lastValue = none := by rw [← hs1]; exact hpend.2
  simp only [parseAndExecute, iparse, parse, parseItems, openTU_errorOccurred, g2, Bool.false_eq_true,
    ↓reduceIte, openTU_pending, g1, registerPTU, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    execute, runInits, List.map_cons, List.map_nil, List.singleton_append, List.cons_append, List.nil_append]
  simp [g3, openTU]

end ClangRepl.Interp
