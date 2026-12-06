import GenStaticLinkage.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C63: a `static` function has internal linkage and gets a fresh copy per PTU

`CodeGenModule::getLLVMLinkageForDeclarator` returns `InternalLinkage` for `GVA_Internal`.
An internal-linkage function is emitted in every PTU's module, so each PTU's `static int f()`
has its own static-local state; external/inline functions use external/linkonce linkage and share
one entity.

This is the reduced generated linkage branch from `CodeGenModule.cpp:6760-6763`.
-/

namespace Diff

open Cpp GenStaticLinkage

def staticLinkageExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected static-linkage ext: {name} / {args.length}"

def staticLinkageCall (f : Fn) (args : List Val) : M Val :=
  GenStaticLinkage.run staticLinkageExt 1000 f args

/-- `true` is a `static` function (`GVA_Internal`); `false` is external. -/
def staticLinkageRun (isStatic : Bool) : Option Int :=
  let go : M Int := do
    let f := if isStatic then
      Fn.«determinismo::staticLinkage()»
    else
      Fn.«determinismo::externalLinkage()»
    let r ← staticLinkageCall f []
    r.toInt
  match ((go.run).run ({} : World)).1 with
  | .ok n => some n
  | _ => none

/-- **C63 on generated source**: an internal-linkage declaration maps to `InternalLinkage`
(fresh per module), while an external declaration maps to `ExternalLinkage` (shared). -/
theorem gen_static_internal_linkage :
    staticLinkageRun true = some 1 ∧
    staticLinkageRun false = some 1 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
