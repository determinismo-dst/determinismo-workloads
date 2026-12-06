import GenPragmaPack.Run
import Diff.Print

set_option maxRecDepth 20000

/-!
# C56: an unterminated `#pragma pack(push, ...)` is diagnosed at the end of a PTU

`Sema::DiagnoseUnterminatedPragmaAlignPack` walks the still-pushed `AlignPackStack` entries and
emits `warn_pragma_pack_no_pop_eof`.  The incremental input ends with the stack still pushed, so
the warning is emitted at the PTU boundary; under `-Werror` it becomes an error and the following
declaration is rejected.

This is the reduced generated stack walk from `SemaAttr.cpp:632-655`; the diagnostic severity is
the external `DiagWarning` policy.
-/

namespace Diff

open Cpp GenPragmaPack

def pragmaExt (_call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  fault s!"unexpected pragma ext: {name} / {args.length}"

def pragmaCall (f : Fn) (args : List Val) : M Val := GenPragmaPack.run pragmaExt 1000 f args

/-- Run the generated unterminated-pack check: `pushed` is a leftover pack entry, `werror`
promotes its warning to an error. -/
def pragmaRun (pushed werror : Bool) : Option Int :=
  let go : M Int := do
    let r ← pragmaCall Fn.«determinismo::diagnoseOne(_Bool, _Bool)»
      [.int (if pushed then 1 else 0), .int (if werror then 1 else 0)]
    r.toInt
  match ((go.run).run ({} : World)).1 with
  | .ok n => some n
  | _ => none

/-- **C56 on generated source**: a leftover pack entry warns at the end of the PTU; with
`-Werror` the diagnostic is promoted and the input is rejected.  An empty stack produces
nothing; without `-Werror` the same leftover is only a warning. -/
theorem gen_pragma_pack_werror_rejected :
    pragmaRun true true = some 1 ∧
    pragmaRun true false = some 0 ∧
    pragmaRun false true = some 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Diff
