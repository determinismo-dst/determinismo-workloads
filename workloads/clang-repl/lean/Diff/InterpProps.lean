import Diff.Undo

/-!
# Properties of the generated interpreter state functions

`getEffectivePTUSize` reads `PTUs.size() - InitPTUSize` (with its assertion), and
`markUserCodeStart` writes the current PTU count into `InitPTUSize`. These are properties of the
generated `Gen.«...»` functions on fake interpreter objects.
-/

namespace Diff

open Cpp Gen

/-- A fake interpreter with a list header whose size is `size` and `InitPTUSize = init`. -/
def mkInterpSized (size init : Nat) : M Val := do
  let interp ← alloc 96 "Interpreter"
  memset interp 0 96
  store (← ptrAdd interp 56) .ptr (← ptrAdd interp 56)
  store (← ptrAdd interp 64) .ptr (← ptrAdd interp 56)
  store (← ptrAdd interp 72) (.int 8 false) (.int size)
  store (← ptrAdd interp 80) (.int 4 false) (.int init)
  pure interp

def genEffective (size init : Nat) : Option Int :=
  let go : M Int := do
    let interp ← mkInterpSized size init
    (← undoCall Fn.«clang::Interpreter::getEffectivePTUSize()» [interp]).toInt
  match ((go.run).run {}).1 with
  | .ok n => some n
  | _ => none

/-- With three PTUs and `InitPTUSize = 1`, the effective size is `2`. -/
theorem gen_effective_3_1 : genEffective 3 1 = some 2 := by
  decide +kernel

/-- With two PTUs and `InitPTUSize = 2`, the effective size is `0`. -/
theorem gen_effective_2_2 : genEffective 2 2 = some 0 := by
  decide +kernel

/-- `markUserCodeStart` writes the current list size into `InitPTUSize`; afterwards the effective
size is zero. Here the list has two nodes and starts with `InitPTUSize = 0`. -/
def genMarkEffective (tus : List Val) : Option Int :=
  let go : M Int := do
    let interp ← mkInterp tus 0 .null
    let _ ← undoCall Fn.«clang::Interpreter::markUserCodeStart()» [interp]
    (← undoCall Fn.«clang::Interpreter::getEffectivePTUSize()» [interp]).toInt
  match ((go.run).run {}).1 with
  | .ok n => some n
  | _ => none

theorem gen_markUserCodeStart_two :
    genMarkEffective [.fn "a", .fn "b"] = some 0 := by
  decide +kernel

end Diff
