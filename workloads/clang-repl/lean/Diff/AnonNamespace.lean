import GenAnonNamespace.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C57: each PTU's anonymous namespace is a fresh translation unit

`Sema::ActOnStartNamespaceDef` reuses `TU->getAnonymousNamespace()` when it is present; otherwise
it creates a new anonymous `NamespaceDecl` and installs it.  An incremental PTU has a fresh
`TranslationUnitDecl`, so the second `namespace { int x = 2; }` creates a new anonymous namespace
instead of reopening the first one.  The duplicate `x` is therefore accepted, and later lookup is
ambiguous.  Within one TU the existing anonymous namespace is reused and the duplicate is a
redefinition.

This is the reduced generated identity branch from `SemaDeclCXX.cpp:12060-12120`.
-/

namespace Diff

open Cpp GenAnonNamespace

def anonExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected anon-namespace ext: {name} / {args.length}"

def anonCall (f : Fn) (args : List Val) : M Val := GenAnonNamespace.run anonExt 1000 f args

/-- `true` starts on a fresh TU (new PTU); `false` starts on a TU that already has an anonymous
namespace (same TU).  Returns whether a new anonymous namespace was created. -/
def anonRun (fresh : Bool) : Option Int :=
  let go : M Int := do
    let f := if fresh then
      Fn.«determinismo::anonOnFreshTU()»
    else
      Fn.«determinismo::anonOnExistingTU()»
    let r ← anonCall f []
    r.toInt
  match ((go.run).run ({} : World)).1 with
  | .ok n => some n
  | _ => none

/-- **C57 on generated source**: a fresh TU creates a new anonymous namespace; a TU that already
has one reuses it, so only the same-TU duplicate is a redefinition. -/
theorem gen_anon_namespace_fresh_tu :
    anonRun true = some 1 ∧ anonRun false = some 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
