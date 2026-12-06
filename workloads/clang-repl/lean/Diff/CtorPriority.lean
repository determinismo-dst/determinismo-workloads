import Diff.Pending

/-!
# C68: constructor priorities are applied per PTU, not across the session

`Interpreter::Execute` calls `IncrementalExecutor::addModule` and then `runCtors` for each PTU.
The constructors of a PTU run when that PTU is materialized, so two constructor PTUs run in input
order (`c3` then `c2`) rather than by their global priorities.  Only a single PTU's constructor
list is sorted by priority.

This runs the generated `Interpreter::Execute` for one or two PTUs.  The executor's `runCtors`
is the external CodeGen/LLVM boundary; it records the constructor list of that PTU.  The
per-PTU ordering is the generated `Execute` control flow.
-/

namespace Diff

open Cpp Gen

/-- `runCtors` for the current PTU records its constructor ids, then succeeds. -/
def ctorExt (name : String) (args : List Val) : M Val := do
  match name, args with
  | "_ZNK5clang19IncrementalExecutor8runCtorsEv", [_, err] => do
      let st ← get
      let count := match st.extState.lookup "ctorCount" with
        | some (.int n) => n
        | _ => 0
      let c0 := match st.extState.lookup "ctor0" with
        | some (.int n) => n
        | _ => 0
      let c1 := match st.extState.lookup "ctor1" with
        | some (.int n) => n
        | _ => 0
      if count >= 1 then event "ctor" [.int c0]
      if count >= 2 then event "ctor" [.int c1]
      store err .ptr .null
      pure .unit
  | _, _ => pendingExt (fun s a => Gen.run pendingExt 30000 (Fn.ofName s) a) name args

def ctorCall (f : Fn) (args : List Val) : M Val :=
  match f with
  | .ext name => ctorExt name args
  | _ => Gen.run pendingExt 30000 f args

/-- Run the generated `Execute` once, with the PTU's constructor ids supplied to `runCtors`. -/
def executeCtorPtus (ctors : List Int) : M Unit := do
  let w ← get
  set { w with extState :=
    [("ctorCount", Val.int (Int.ofNat ctors.length)), ("ctor0", Val.int (ctors.getD 0 0)),
     ("ctor1", Val.int (ctors.getD 1 0))] ++ w.extState }
  let interp ← alloc 96 "Interpreter"
  memset interp 0 96
  let exec ← alloc 16 "Executor"
  memset exec 0 16
  store (← ptrAdd interp 32) .ptr exec
  let ptu ← alloc 16 "PTU"
  memset ptu 0 16
  store (← ptrAdd ptu 8) .ptr (.ptr 0 0x9000)
  let err ← alloc 8 "Error"
  let _ ← Gen.«clang::Interpreter::Execute(PartialTranslationUnit &)» ctorCall 30000 [interp, err, ptu]
  pure ()

/-- Separate PTUs run constructors in input order; a single PTU's list is priority-sorted.
The ids are `c3 = 3`, `c2 = 2`, body = 0. -/
def ctorRun (samePtu : Bool) : Option (List Int) :=
  let go : M (List Int) := do
    if samePtu then
      executeCtorPtus [2, 3]
    else do
      executeCtorPtus [3]
      executeCtorPtus [2]
    event "ctor" [.int 0]
    let es := (← get).events.toList.filter (fun e => e.what == "ctor")
    es.mapM fun e => match e.args with
      | [v] => v.toInt
      | _ => pure (-1)
  match ((go.run).run ({} : World)).1 with
  | .ok r => some r
  | _ => none

/-- **C68 on generated source**: two constructor PTUs run `c3` then `c2` (the body print comes
last); putting both constructors in one PTU runs the priority-sorted `c2`, `c3`. -/
theorem gen_ctor_priority_per_ptu :
    ctorRun false = some [3, 2, 0] ∧
    ctorRun true = some [2, 3, 0] :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
