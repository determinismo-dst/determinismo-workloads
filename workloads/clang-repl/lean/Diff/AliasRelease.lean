import Diff.Pending
import Diff.Overload

/-!
# The generated `IncrementalAction::GenModule` dereferences a null released module

After an invalid `ifunc`/`#pragma weak alias` diagnostic, CodeGen's `ReleaseModule()` can return
a null `unique_ptr<llvm::Module>`.  The generated `GenModule` stores it and calls
`M->getContext()` without a null check; the real binary faults at exactly that load
(`IncrementalAction::GenModule+172`).

`CodeGenerator::ReleaseModule()` is the external CodeGen boundary here; the missing null check and
the `getContext` dereference are the generated C++.
-/

namespace Diff

open Cpp Gen

def aliasExt (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZN5clang13CodeGenerator13ReleaseModuleEv", [_, sret] => do
      store sret .ptr .null
      pure sret
  | "_ZNK4llvm6Module10getContextEv", [m] => do
      if samePtr m .null then
        fault "GenModule: null module from ReleaseModule"
      else
        pure (.ptr 0 0x5000)
  | _, _ => pendingExt (fun s a => Gen.run pendingExt 30000 (Fn.ofName s) a) name args

def aliasCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | .ext name => aliasExt name args
  | _ => Gen.run pendingExt 30000 f args

/-- Run the generated `GenModule` with a null `ReleaseModule()` result. -/
def nullReleaseRun : Option String :=
  let go : M String := do
    let action ← mkAction
    let sret ← alloc 8 "moduleU"
    let _ ← Gen.«clang::IncrementalAction::GenModule()» aliasCall 30000 [action, sret]
    pure "ok"
  match (go.run).run ({} : World) with
  | (.ok s, _) => some s
  | (.error (.fault m), _) => some ("fault: " ++ m)
  | _ => none

/-- **The generated `GenModule` crashes on a null `ReleaseModule` result**: it calls
`M->getContext()` on the null module. -/
theorem gen_genModule_null_release :
    nullReleaseRun = some "fault: GenModule: null module from ReleaseModule" := by
  decide +kernel

end Diff
