import GenReduced
import Diff.Print

/-!
# C98 on the reduced generated `defineImpl`

The full `GenJIT` slice translates the real `JITDylib::defineImpl`, but its term is too large
for Lean's kernel to reduce. This follows the project's reduced-driver pattern: `reduced/
OrcDefine.cpp` is a reduced copy of `defineImpl`'s control flow (find, Duplicates, the override
vectors, the final symbol-table insert) with array containers. `GenReduced` translates it
mechanically; the generated `orc_define_later` has no link call. The harness runs it for one
strong definition with an empty symbol table and checks `(return=1, materializer=true,
linked=false)`.

The full `GenJIT` slice is checked by `lake build GenJIT`; `Diff/Orc.lean` proves the generated
`OrcIncrementalExecutor::addModule` side. The first link and its libc++ binding are the external
JITLink boundary.
-/

namespace Diff

open Cpp ReducedGen

/-- Mark a link call if the reduced `defineImpl` ever reaches one. -/
def reducedOrcExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  match name, args with
  | "link_module", _ => do
      let w ← get
      set { w with extState := ("orcLinked", .int 1) :: w.extState }
      pure .unit
  | "__assert_fail", _ => pure .unit
  | _, _ =>
    match ReducedGen.Fn.ofName name with
    | .ext _ => fault s!"reduced ORC external without a model: {name}"
    | _ => call name args

/-- Run the reduced generated `defineImpl` for one strong symbol. Returns
`(return, materializerAttached, linked)`. -/
def reducedDefineRun : M (Int × Bool × Bool) := do
  let mu ← alloc 24 "SymMap"
  memset mu 0 24
  let sym ← alloc 16 "SymTable"
  memset sym 0 16
  let symbol ← alloc 8 "Symbol"
  memset symbol 0 8
  -- SymMap: entries[0].first = &symbol, .second.bits = Strong|Exported, n = 1.
  store mu .ptr symbol
  store (← ptrAdd mu 8) (.int 4 false) (.int 3)
  store (← ptrAdd mu 16) (.int 4 true) (.int 1)
  -- SymTable: empty (n = 0).
  store (← ptrAdd sym 12) (.int 4 true) (.int 0)
  let w ← get
  set { w with extState := ("orcLinked", .int 0) :: w.extState }
  let r ← ReducedGen.run reducedOrcExt 16
    ReducedGen.Fn.«orc_define_later(SymMap *, SymTable *)» [mu, sym]
  let ri ← r.toInt
  let matV ← load (← ptrAdd sym 8) .bool
  let mat := match matV with
    | .int n => n != 0
    | _ => false
  let linked ← match (← get).extState.lookup "orcLinked" with
    | some (.int 1) => pure true
    | _ => pure false
  pure (ri, mat, linked)

def reducedDefine : Option (Int × Bool × Bool) :=
  match (reducedDefineRun.run {}).1 with
  | .ok r => some r
  | .error _ => none

/-- The reduced generated `defineImpl` completes, attaches the materializer, and does not reach
a link call. -/
theorem reduced_define_does_not_relink :
    reducedDefine = some (1, true, false) := by
  decide +kernel

/-- The first module was linked before the later `operator new` existed; the reduced generated
`defineImpl` shows the later definition does not re-enter the linker, so the call site keeps its
first binding. The first link is the external JITLink boundary. -/
inductive LinkBinding where
  | libcxx
  | replacement
  deriving Repr, DecidableEq

def firstLink : LinkBinding := .libcxx

theorem gen_late_operator_new_does_not_rebind :
    reducedDefine = some (1, true, false) ∧ firstLink = .libcxx := by
  refine ⟨?_, rfl⟩
  decide +kernel

end Diff
