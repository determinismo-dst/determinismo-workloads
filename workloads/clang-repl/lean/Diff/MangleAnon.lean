import GenMangleAnon.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C16: an immediately invoked top-level lambda crashes in the anonymous-entity mangling branch

`CXXNameMangler::mangleUnqualifiedName` handles an anonymous entity by casting the declaration to
`TagDecl` and then asking for its typedef name:

```
const TagDecl *TD = cast<TagDecl>(ND);
if (const TypedefNameDecl *D = TD->getTypedefNameForAnonDecl()) {
  ...
  mangleSourceName(D->getDeclName().getAsIdentifierInfo());
}
```

For the top-level `__stmts__` lambda call, the declaration reaching this branch is not a tag
declaration; the unchecked cast and typedef dereference fault.  The real binary stops at
`mangleUnqualifiedName+2016`, which maps to this line via the object file's debug line table.

This is the reduced generated branch from `ItaniumMangle.cpp:1617-1624`.
-/

namespace Diff

open Cpp GenMangleAnon

def mangleAnonExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected mangle-anon ext: {name} / {args.length}"

def mangleAnonCall (f : Fn) (args : List Val) : M Val :=
  GenMangleAnon.run mangleAnonExt 1000 f args

/-- `true` is a real tag declaration (typedef absent); `false` is the non-tag declaration that
reaches the anonymous-entity branch in the immediate-lambda case. -/
def mangleAnonRun (isTag : Bool) : Option String :=
  let go : M String := do
    let r ← mangleAnonCall Fn.«determinismo::mangleOne(_Bool)»
      [.int (if isTag then 1 else 0)]
    let n ← r.toInt
    pure ("ok=" ++ toString n)
  match (go.run).run ({} : World) with
  | (.ok s, _) => some s
  | (.error (.fault m), _) => some ("fault: " ++ m)
  | _ => none

/-- **C16 on generated source**: a real tag declaration reaches the typedef fallback, while the
non-tag immediate-lambda declaration follows the unchecked cast and typedef dereference and
faults. -/
theorem gen_mangle_anon_non_tag_crash :
    mangleAnonRun true = some "ok=1" ∧
    mangleAnonRun false = some "fault: load: null or integer address 42" :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
