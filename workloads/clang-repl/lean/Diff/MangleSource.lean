import GenMangleSource.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C41: the member-template top-level lambda crashes in `mangleSourceName`

For `S{}.call([]{ return 7; })` the Itanium mangler reaches `mangleSourceName` with a null
`IdentifierInfo`; the real binary faults at `mangleSourceName+16` (`ldr x8, [x1, #0x10]`).
The null identifier is the context-less top-level lambda's name.

This is the reduced generated dereference from `ItaniumMangle.cpp`'s `mangleSourceName`.
-/

namespace Diff

open Cpp GenMangleSource

def mangleSourceExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected mangle-source ext: {name} / {args.length}"

def mangleSourceCall (f : Fn) (args : List Val) : M Val :=
  GenMangleSource.run mangleSourceExt 1000 f args

/-- `true` carries a valid `IdentifierInfo`; `false` is the null identifier that reaches
`mangleSourceName` in the member-template case. -/
def mangleSourceRun (present : Bool) : Option String :=
  let go : M String := do
    let r ← mangleSourceCall Fn.«determinismo::sourceNameOne(_Bool)»
      [.int (if present then 1 else 0)]
    let n ← r.toInt
    pure ("ok=" ++ toString n)
  match (go.run).run ({} : World) with
  | (.ok s, _) => some s
  | (.error (.fault m), _) => some ("fault: " ++ m)
  | _ => none

/-- **C41 on generated source**: a valid identifier is mangled, while the null identifier from the
member-template top-level lambda faults in `mangleSourceName`. -/
theorem gen_mangle_source_null_identifier :
    mangleSourceRun true = some "ok=1" ∧
    mangleSourceRun false = some "fault: load: null or integer address 16" :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The bad-pointer variant seen for a lambda temporary's mangled name. -/
def mangleSourceBadRun : Option String :=
  let go : M String := do
    let r ← mangleSourceCall Fn.«determinismo::sourceNameBad()» []
    let n ← r.toInt
    pure ("ok=" ++ toString n)
  match (go.run).run ({} : World) with
  | (.ok s, _) => some s
  | (.error (.fault m), _) => some ("fault: " ++ m)
  | _ => none

/-- **C51/C103 on generated source**: an invalid (non-null) identifier pointer from the lambda
temporary's mangled name also faults in `mangleSourceName`. -/
theorem gen_mangle_source_bad_identifier :
    mangleSourceBadRun = some "fault: load: null or integer address 4276561" := by
  decide +kernel

end Diff
