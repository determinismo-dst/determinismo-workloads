import GenTentative.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C64: a tentative definition is emitted as a real definition in its PTU

`CodeGenModule::EmitTentativeDefinition` emits a zero-initialized definition when the module has
no definition yet and the variable must be emitted; if a definition already exists it does
nothing, and otherwise the declaration is deferred.  In clang-repl each PTU has a fresh module,
so `int x;` emits its own zero-initialized `x`; the later `int x = 5;` is a duplicate definition
and the read resolves to the earlier zero object.

This is the reduced generated emission branch from `CodeGenModule.cpp:6170-6191`.
-/

namespace Diff

open Cpp GenTentative

def tentativeExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected tentative ext: {name} / {args.length}"

def tentativeCall (f : Fn) (args : List Val) : M Val := GenTentative.run tentativeExt 1000 f args

/-- 0: fresh module, must emit; 1: definition already exists; 2: no reference, deferred. -/
def tentativeRun (which : Nat) : Option Int :=
  let go : M Int := do
    let f := match which with
      | 0 => Fn.«determinismo::tentativeOnFresh()»
      | 1 => Fn.«determinismo::tentativeOnExisting()»
      | _ => Fn.«determinismo::tentativeDeferred()»
    let r ← tentativeCall f []
    r.toInt
  match ((go.run).run ({} : World)).1 with
  | .ok n => some n
  | _ => none

/-- **C64 on generated source**: a fresh PTU's module emits the zero-initialized tentative
definition; a module that already has the definition does not, and an unreferenced one is
deferred. -/
theorem gen_tentative_definition_emitted_per_ptu :
    tentativeRun 0 = some 1 ∧
    tentativeRun 1 = some 0 ∧
    tentativeRun 2 = some 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Diff
