import ClangRepl.Driver

/-!
# C100: a valid `#pragma weak alias = target` SIGSEGVs in `GenModule`

```
extern "C" int target();
#pragma weak alias = target
1
```

Native clang++ and clang compile and run the same pragma, with `alias()` returning the
target's value. In clang-repl the pragma input SIGSEGVs (exit -11, no stdout) once the target
is declared. `#pragma weak target` (no alias) works, and the alias form with no declared
target only warns `weak identifier 'target' never declared`.

Root cause: `Sema::ActOnPragmaWeakAlias` (`SemaDecl.cpp:21271-21287`) looks up the target and
calls `DeclApplyPragmaWeak`; for an alias, that clones the target into a new `NamedDecl` with
`AliasAttr` and `WeakAttr` and pushes it onto `WeakTopLevelDecl`
(`SemaDeclAttr.cpp:8799-8814`). `IncrementalParser::ParseOrWrapTopLevelDecl`
(`IncrementalParser.cpp:96-100`) hands every weak top-level decl to the AST consumer, and
the subsequent `IncrementalAction::GenModule()` SIGSEGVs on the cloned alias decl. The pragma
does not need to be followed by a call for the crash.
-/

namespace ClangRepl.WeakPragmaAlias

/-- The weak pragma form. -/
inductive Pragma where
  | none
  | weakOnly
  | weakAlias
  deriving Repr, DecidableEq

/-- Whether the target identifier was declared before the pragma. -/
inductive TargetState where
  | declared
  | undeclared
  deriving Repr, DecidableEq

inductive Outcome where
  | works
  | warns
  | crashesInGenModule
  deriving Repr, DecidableEq

/-- The weak-alias path only clones a decl when the target is found. -/
def pushesAliasDecl : Pragma → TargetState → Bool
  | .weakAlias, .declared => true
  | _, _ => false

/-- Observed outcome for each pragma/target combination. -/
def run : Pragma → TargetState → Outcome
  | .none, _ => .works
  | .weakAlias, .declared => .crashesInGenModule
  | .weakAlias, .undeclared => .warns
  | .weakOnly, .declared => .works
  | .weakOnly, .undeclared => .warns

/-- The declared-target alias form crashes. -/
theorem weak_alias_declared_crashes :
    run .weakAlias .declared = .crashesInGenModule := rfl

/-- The simple weak form works. -/
theorem weak_only_declared_works :
    run .weakOnly .declared = .works := rfl

/-- An undeclared target only warns. -/
theorem weak_alias_undeclared_warns :
    run .weakAlias .undeclared = .warns := rfl

/-- No pragma works. -/
theorem no_pragma_works : run .none .declared = .works := rfl

/-- The alias and simple weak forms differ. -/
theorem alias_differs_from_weak :
    run .weakAlias .declared ≠ run .weakOnly .declared := by
  decide

/-- The alias path pushes a cloned decl exactly when the target is declared. -/
theorem alias_decl_pushed :
    pushesAliasDecl .weakAlias .declared = true := rfl

/-- The driver hands the pragma line to `ParseAndExecute`. -/
theorem alias_line_action :
    ClangRepl.step [] "#pragma weak alias = target".toList =
      .act (.parseAndExecute "#pragma weak alias = target".toList) := by
  decide

end ClangRepl.WeakPragmaAlias
