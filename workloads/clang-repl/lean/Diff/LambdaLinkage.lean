import GenLambdaLinkage.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C45/C46: a top-level lambda's closure type has internal linkage

`Decl::getLVForDecl` returns internal linkage for a lambda with no lambda mangling number:

```
if (Record->isLambda()) {
  if (Record->hasKnownLambdaInternalLinkage() ||
      !Record->getLambdaManglingNumber())
    return LinkageInfo::internal();
  ...
}
```

Namespace-scope globals whose type is such a lambda (`auto cmp = [...]`, and the
`priority_queue`/`set`/`map`/`barrier`/`unordered_map` objects parameterized by `decltype(cmp)`)
therefore get internal linkage and are emitted again in every PTU.  The later PTU sees a different
object, so pushes/inserts are lost or the duplicate object is used.  A numbered lambda inside a
function/ODR context, or a named functor, has external linkage and stays shared.

This is the reduced generated linkage branch from `Decl.cpp:1515-1525`.
-/

namespace Diff

open Cpp GenLambdaLinkage

def lambdaLinkageExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected lambda-linkage ext: {name} / {args.length}"

def lambdaLinkageCall (f : Fn) (args : List Val) : M Val :=
  GenLambdaLinkage.run lambdaLinkageExt 1000 f args

/-- 0: top-level lambda (mangling number 0); 1: numbered lambda; 2: named functor. -/
def lambdaLinkageRun (which : Nat) : Option Int :=
  let go : M Int := do
    let f := match which with
      | 0 => Fn.«determinismo::topLevelLambda()»
      | 1 => Fn.«determinismo::numberedLambda()»
      | _ => Fn.«determinismo::namedFunctor()»
    let r ← lambdaLinkageCall f []
    r.toInt
  match ((go.run).run ({} : World)).1 with
  | .ok n => some n
  | _ => none

/-- **C45/C46 on generated source**: a top-level lambda type has internal linkage (fresh per
PTU), while a numbered lambda or a named functor has external linkage (shared). -/
theorem gen_lambda_type_internal_linkage :
    lambdaLinkageRun 0 = some 1 ∧
    lambdaLinkageRun 1 = some 0 ∧
    lambdaLinkageRun 2 = some 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Diff
