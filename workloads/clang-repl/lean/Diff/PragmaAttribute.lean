import GenPragmaAttribute.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C75: an unterminated `#pragma clang attribute push` is diagnosed at the end of a PTU

`Sema::DiagnoseUnterminatedPragmaAttribute` reports `err_pragma_attribute_no_pop_eof` when the
pragma-attribute stack is still non-empty.  Each clang-repl input is a separate file for pragma
region accounting, so a push on one line is unterminated at the end of that PTU; the following
function/pop lines are not inside the region and are lost.  A same-line `_Pragma` sequence is
balanced at the end of the input and works.

This is the reduced generated check from `SemaAttr.cpp:1286-1290`.
-/

namespace Diff

open Cpp GenPragmaAttribute

def pragmaAttrExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected pragma-attribute ext: {name} / {args.length}"

def pragmaAttrCall (f : Fn) (args : List Val) : M Val :=
  GenPragmaAttribute.run pragmaAttrExt 1000 f args

/-- Run the generated unterminated-pragma-attribute check; `pushed` leaves one region open. -/
def pragmaAttrRun (pushed : Bool) : Option Int :=
  let go : M Int := do
    let r ← pragmaAttrCall Fn.«determinismo::diagnoseOne(_Bool)»
      [.int (if pushed then 1 else 0)]
    r.toInt
  match ((go.run).run ({} : World)).1 with
  | .ok n => some n
  | _ => none

/-- **C75 on generated source**: a leftover attribute-push region is rejected at the PTU
boundary; a balanced same-line region produces no diagnostic. -/
theorem gen_pragma_attribute_unterminated :
    pragmaAttrRun true = some 1 ∧ pragmaAttrRun false = some 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
