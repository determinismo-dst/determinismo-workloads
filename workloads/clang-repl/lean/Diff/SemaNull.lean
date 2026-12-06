import GenSemaNull.Run
import Diff.Print
import Diff.Overload

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-!
# C29: a null `CurContext` is dereferenced by `forRedeclarationInCurContext`

`namespace N { 42; }` takes the top-level-statement path.  Its finish hook pops the namespace's
`DeclContext`; the parser then retries the token as a declaration and `HandleDeclarator` calls
`Sema::forRedeclarationInCurContext`, which does

```
if (cast<Decl>(CurContext)->getOwningModuleForLinkage())
```

with `CurContext == nullptr`.

This file runs the extracted `Sema::PopDeclContext` and
`Sema::forRedeclarationInCurContext` bodies.  The `DeclContext::getLexicalParent` boundary is the
model that leaves the context null; the generated dereference is the crash point.
-/

namespace Diff

open Cpp GenSemaNull

/-- Readable aliases for the external symbols at this boundary. -/
def mGetLexicalParent := "_ZN5clang11DeclContext16getLexicalParentEv"
def mCastConvert := "_ZN4llvm16cast_convert_valIN5clang4DeclEPNS1_11DeclContextES4_E4doitES4_"
def mGetOwningModule := "_ZNK5clang4Decl25getOwningModuleForLinkageEv"

def snExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  if name == mGetLexicalParent then
    fakePtr "parent"
  else if name == mCastConvert then
    match args with
    | [v] => pure v
    | _ => fault "castConvert: bad args"
  else if name == mGetOwningModule then
    match args with
    | [v] =>
        if samePtr v .null then
          fault "forRedeclaration: null CurContext"
        else
          pure (.int 0)
    | _ => fault "getOwningModule: bad args"
  else if name == "__assert_fail" then
    pure .unit
  else
    pure (.int 0)

def snCall (f : Fn) (args : List Val) : M Val := GenSemaNull.run snExt 100 f args

/-- Leave a context whose lexical parent is null, pop it, then ask for the redeclaration kind.
`parentNull = false` is the control with a real parent context. -/
def semaNullRun (parentNull : Bool) : Option String :=
  let go : M String := do
    let sema ← alloc 624 "Sema"
    memset sema 0 624
    let ctx ← alloc 16 "DeclContext"
    memset ctx 0 16
    let parent ← alloc 16 "parent"
    memset parent 0 16
    let w ← get
    set { w with extState :=
      [("parent", if parentNull then Val.null else parent)] ++ w.extState }
    store (← ptrAdd sema 616) .ptr ctx
    let _ ← snCall Fn.«clang::Sema::PopDeclContext()» [sema]
    let k ← snCall Fn.«clang::Sema::forRedeclarationInCurContext()» [sema]
    let kk ← k.toInt
    pure ("kind=" ++ toString kk)
  match (go.run).run ({} : World) with
  | (.ok s, _) => some s
  | (.error (.fault m), _) => some ("fault: " ++ m)
  | _ => none

/-- **C29 on generated source**: after the context is popped to null, the generated
`forRedeclarationInCurContext` dereferences `CurContext` and faults; with a real parent it returns
`ForExternalRedeclaration` (2). -/
theorem gen_forRedeclaration_null_context :
    semaNullRun true = some "fault: forRedeclaration: null CurContext" ∧
    semaNullRun false = some "kind=2" :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
