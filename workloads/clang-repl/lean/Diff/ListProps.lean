import Diff.Undo

/-!
# Properties of the generated `std::list<PartialTranslationUnit>`

These are property theorems about the generated code itself, by kernel evaluation:
`size`, `back`, and `pop_back` on the fake libstdc++ list built by `buildList`. They are not
refinement infrastructure; each states a concrete behavior of `Gen.«...»`.
-/

namespace Diff

open Cpp Gen

/-- The TU names in a list, for the fragment-encoded TU values used here. -/
def tuNames : List Val → List String
  | [] => []
  | .fn s :: rest => s :: tuNames rest
  | _ :: rest => "" :: tuNames rest

/-- `std::list<PartialTranslationUnit>::size()` on a list of `tus`. -/
def genListSize (tus : List Val) : Option Int :=
  let go : M Int := do
    let interp ← mkInterp tus 0 .null
    let lst ← ptrAdd interp 56
    let r ← undoCall Fn.«std::list<clang::PartialTranslationUnit>::size()» [lst]
    r.toInt
  match ((go.run).run {}).1 with
  | .ok n => some n
  | _ => none

/-- `std::list<PartialTranslationUnit>::back()` (the `TUPart` pointer it returns). -/
def genListBack (tus : List Val) : Option Val :=
  let go : M Val := do
    let interp ← mkInterp tus 0 .null
    let lst ← ptrAdd interp 56
    let p ← undoCall Fn.«std::list<clang::PartialTranslationUnit>::back()» [lst]
    load p .ptr
  match ((go.run).run {}).1 with
  | .ok v => some v
  | _ => none

/-- `pop_back` followed by reading the list back. -/
def genListPopBack (tus : List Val) : Option (Int × List Val) :=
  let go : M (Int × List Val) := do
    let interp ← mkInterp tus 0 .null
    let lst ← ptrAdd interp 56
    let _ ← undoCall Fn.«std::list<clang::PartialTranslationUnit>::pop_back()» [lst]
    let n ← (← load (← ptrAdd lst 16) (.int 8 false)).toInt
    pure (n, ← readList lst n.toNat)
  match ((go.run).run {}).1 with
  | .ok r => some r
  | _ => none

/-- `std::list<PartialTranslationUnit>::empty()`. -/
def genListEmpty (tus : List Val) : Option Bool :=
  let go : M Bool := do
    let interp ← mkInterp tus 0 .null
    let lst ← ptrAdd interp 56
    let r ← undoCall Fn.«std::list<clang::PartialTranslationUnit>::empty()» [lst]
    truthy r
  match ((go.run).run {}).1 with
  | .ok b => some b
  | _ => none

/-- Two fragment-encoded PTUs. -/
def ab : List Val := [.fn "a", .fn "b"]

/-- The generated `size()` on two nodes is `2`. -/
theorem gen_list_size_two : genListSize ab = some 2 := by
  decide +kernel

/-- The generated `back()` returns the second (last) TU. -/
theorem gen_list_back_two :
    (genListBack ab).map (fun v => match v with | .fn s => s | _ => "") = some "b" := by
  decide +kernel

/-- The generated `pop_back()` removes the last node and decrements the size. -/
theorem gen_list_pop_back_two :
    (genListPopBack ab).map (fun r => (r.1, tuNames r.2)) = some (1, ["a"]) := by
  decide +kernel

/-- A third property: `pop_back` on a three-node list leaves the first two in order. -/
theorem gen_list_pop_back_three :
    (genListPopBack [.fn "a", .fn "b", .fn "c"]).map
      (fun r => (r.1, tuNames r.2)) = some (2, ["a", "b"]) := by
  decide +kernel

/-- The generated `size()` on an empty list is `0`. -/
theorem gen_list_size_empty : genListSize [] = some 0 := by
  decide +kernel

/-- The generated `size()` on three nodes is `3`. -/
theorem gen_list_size_three : genListSize [.fn "a", .fn "b", .fn "c"] = some 3 := by
  decide +kernel

/-- The generated `back()` on three nodes returns the third. -/
theorem gen_list_back_three :
    (genListBack [.fn "a", .fn "b", .fn "c"]).map
      (fun v => match v with | .fn s => s | _ => "") = some "c" := by
  decide +kernel

/-- `pop_back` on one node leaves the empty list. -/
theorem gen_list_pop_back_one :
    (genListPopBack [.fn "a"]).map (fun r => (r.1, tuNames r.2)) = some (0, []) := by
  decide +kernel

/-- The generated `empty()` is false on two nodes and true on none. -/
theorem gen_list_empty_two : genListEmpty ab = some false := by
  decide +kernel

theorem gen_list_empty_nil : genListEmpty [] = some true := by
  decide +kernel

end Diff
