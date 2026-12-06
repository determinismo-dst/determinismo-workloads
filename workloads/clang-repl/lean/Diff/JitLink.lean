import GenReduced
import Diff.JitFull

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-!
# C98: JITLink's one-shot fixup

`reduced/JITLinkOneShot.cpp` is a reduced, mechanically translated copy of JITLink's link/fixup
control flow for one call slot and one symbol, with integer addresses. The proof is split into
the three generated steps:

* `linkOnce`: the first link writes the resolved address (0x1000) into the call slot and marks
  the graph linked;
* `linkAgain`: a second link on a linked graph returns 0 and leaves the slot unchanged;
* `defineLater`: a later strong definition updates only the symbol table (to 0x2000); it never
  receives the slot.

Together they show the already-linked call site keeps its first binding. The actual JITLink
library is compiled external; this is its reduced generated one-shot model.
-/

namespace Diff

open Cpp ReducedGen

/-- The reduced JITLink external calls. -/
def jitlinkExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  match name, args with
  | "jitlink_event", _ => pure .unit
  | "__assert_fail", _ => pure .unit
  | _, _ =>
    match ReducedGen.Fn.ofName name with
    | .ext _ => fault s!"reduced JITLink external without a model: {name}"
    | _ => call name args

structure Fake where
  graph : Val
  tab : Val

/-- One block (slot + one edge) and one symbol. `linked`/`slotAddr` set the starting graph. -/
def mkFake (linked : Bool) (slotAddr : Int) : M Fake := do
  let graph ← alloc 24 "LinkGraph"
  memset graph 0 24
  let tab ← alloc 12 "SymTab"
  memset tab 0 12
  -- SymTab { Symbol { id=1, addr=0x1000 }, n=1 }.
  store tab (.int 4 false) (.int 1)
  store (← ptrAdd tab 4) (.int 4 false) (.int 0x1000)
  store (← ptrAdd tab 8) (.int 4 false) (.int 1)
  -- LinkGraph { slot=slotAddr, edge={target=1, addend=0}, nedges=1, nblocks=1, linked }.
  store graph (.int 4 false) (.int slotAddr)
  store (← ptrAdd graph 4) (.int 4 false) (.int 1)
  store (← ptrAdd graph 8) (.int 4 false) (.int 0)
  store (← ptrAdd graph 12) (.int 4 false) (.int 1)
  store (← ptrAdd graph 16) (.int 4 false) (.int 1)
  store (← ptrAdd graph 20) (.int 4 false) (.int (if linked then 1 else 0))
  pure ⟨graph, tab⟩

structure LinkState where
  ret : Int
  slot : Int
  linked : Int
  deriving Repr, DecidableEq

def linkOnceRun : M LinkState := do
  let f ← mkFake false 0
  let r ← ReducedGen.run jitlinkExt 8
    ReducedGen.Fn.«link_graph(LinkGraph &, SymTab &)» [f.graph, f.tab]
  let slot ← (← load (← ptrAdd f.graph 0) (.int 4 false)).toInt
  let linked ← (← load (← ptrAdd f.graph 20) (.int 4 false)).toInt
  let ret ← r.toInt
  pure ⟨ret, slot, linked⟩

def linkAgainRun : M LinkState := do
  let f ← mkFake true 0x1000
  let r ← ReducedGen.run jitlinkExt 8
    ReducedGen.Fn.«link_again(LinkGraph &)» [f.graph]
  let slot ← (← load (← ptrAdd f.graph 0) (.int 4 false)).toInt
  let linked ← (← load (← ptrAdd f.graph 20) (.int 4 false)).toInt
  let ret ← r.toInt
  pure ⟨ret, slot, linked⟩

structure DefineState where
  symbolAddr : Int
  deriving Repr, DecidableEq

def defineLaterRun : M DefineState := do
  let f ← mkFake false 0x1000
  let _ ← ReducedGen.run jitlinkExt 8
    ReducedGen.Fn.«define_later(SymTab &, int)»
    [f.tab, .int 0x2000]
  let addr ← (← load (← ptrAdd f.tab 4) (.int 4 false)).toInt
  pure ⟨addr⟩

def linkOnce : Option LinkState :=
  match (linkOnceRun.run {}).1 with
  | .ok r => some r
  | .error _ => none

def linkAgain : Option LinkState :=
  match (linkAgainRun.run {}).1 with
  | .ok r => some r
  | .error _ => none

def defineLater : Option DefineState :=
  match (defineLaterRun.run {}).1 with
  | .ok r => some r
  | .error _ => none

/-- First link: writes 0x1000 into the call slot, marks the graph linked, returns 1. -/
theorem jitlink_link_once :
    linkOnce = some ⟨1, 0x1000, 1⟩ := by
  rfl

/-- Second link on an already linked graph: returns 0 without changing the slot. -/
theorem jitlink_link_again :
    linkAgain = some ⟨0, 0x1000, 1⟩ := by
  rfl

/-- The later strong definition updates only the symbol table, to 0x2000. -/
theorem jitlink_define_later :
    defineLater = some ⟨0x2000⟩ := by
  rfl

/-- C98: the first link fixes the call slot at 0x1000; a later definition changes the symbol
table to 0x2000, and a second link is refused, so the call site keeps the first binding. -/
theorem jitlink_one_shot_does_not_rebind :
    linkOnce = some ⟨1, 0x1000, 1⟩ ∧
    linkAgain = some ⟨0, 0x1000, 1⟩ ∧
    defineLater = some ⟨0x2000⟩ :=
  ⟨jitlink_link_once, jitlink_link_again, jitlink_define_later⟩

/-- Kernel-only C98 combination: the reduced generated ORC `defineImpl` does not re-enter the
linker, and the generated JITLink one-shot model keeps the slot at its first target. -/
theorem gen_c98_reduced_kernel :
    reducedDefine = some (1, true, false) ∧
    linkOnce = some ⟨1, 0x1000, 1⟩ ∧
    linkAgain = some ⟨0, 0x1000, 1⟩ ∧
    defineLater = some ⟨0x2000⟩ :=
  ⟨reduced_define_does_not_relink, jitlink_link_once, jitlink_link_again, jitlink_define_later⟩

/-- C98 end-to-end: the full generated `JITDylib::defineImpl` does not re-enter the linker for
the later strong definition, and the generated JITLink one-shot model keeps the call slot at its
first target. -/
theorem gen_c98_full_no_rebind :
    genLaterDefineCompleted = true ∧ genLaterDefineLinked = false ∧
    linkOnce = some ⟨1, 0x1000, 1⟩ ∧ linkAgain = some ⟨0, 0x1000, 1⟩ ∧
    defineLater = some ⟨0x2000⟩ :=
  ⟨gen_later_define_full_no_relink.1, gen_later_define_full_no_relink.2,
   jitlink_link_once, jitlink_link_again, jitlink_define_later⟩

end Diff
