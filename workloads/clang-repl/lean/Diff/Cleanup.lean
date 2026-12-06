import GenCleanup.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C62: `CleanUpPTU` erases a lookup key whose declarations belong to the failed TU

`IncrementalParser::CleanUpPTU` collects a lookup-map key for erasure when every declaration in
its `StoredDeclsList` belongs to `MostRecentTU`; otherwise it removes only the matching
declarations.  A failed namespace extension leaves the namespace's lookup entry owned by the
failed TU, so the key is erased and the earlier `N` disappears.

This is the reduced generated lookup loop from `IncrementalParser.cpp:195-219`, with a
one-entry map model.  The `TU` comparison, `RemoveAll` branch, and key erasure are the generated
C++.
-/

namespace Diff

open Cpp GenCleanup

def cleanupMapExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected cleanup ext: {name} / {args.length}"

def cleanupMapCall (f : Fn) (args : List Val) : M Val := GenCleanup.run cleanupMapExt 30000 f args

/-- Run the generated cleanup on one lookup key whose only declaration has `DeclTU`; the map's
failed-TU pointer is `MostRecentTU`.  Returns the number of erased keys. -/
def cleanupMapRun (sameTU : Bool) : Option Int :=
  let go : M Int := do
    let p := Val.ptr 0 0x9000
    let other := Val.ptr 0 0x9001
    let r ← cleanupMapCall Fn.«determinismo::cleanupOne(void *, void *)»
      [p, if sameTU then p else other]
    r.toInt
  match ((go.run).run ({} : World)).1 with
  | .ok n => some n
  | _ => none

/-- **C62 on generated source**: when the only declaration under a lookup key belongs to the
failed TU, `RemoveAll` holds and the key is erased; when it belongs to an earlier TU, the key
survives. -/
theorem gen_cleanup_erases_failed_tu_key :
    cleanupMapRun true = some 1 ∧ cleanupMapRun false = some 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
