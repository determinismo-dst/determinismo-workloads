import Diff.JitLinkPhase3Model

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

namespace Diff

open Cpp GenJITLink

/-- Run the actual `JITLinkerBase::linkPhase3` and inspect the resulting state.  The graph starts
in the caller's `unique_ptr<LinkGraph>` and is moved into the linker's `G` member (the real
`JITLinkerBase` constructor's ownership transfer), so the pre-link caller handle is consumed too. -/
def phase3Run : M (Int × Int × Bool × Bool × Bool) := do
  let g ← mkGraph
  let ctx ← mkContext
  let graphU ← alloc 8 "graphU"
  store graphU .ptr g
  let lk ← mkLinker .null ctx
  let _ ← uptrMove (← ptrAdd lk 16) graphU
  let self ← alloc 8 "self"
  store self .ptr lk
  -- A successful (empty) AsyncLookupResult: Expected storage is 32 bytes, flag at +24 = 0.
  let lr ← alloc 32 "Expected"
  memset lr 0 32
  let _ ← «llvm::jitlink::JITLinkerBase::linkPhase3(std::unique_ptr<JITLinkerBase>, Expected<AsyncLookupResult>)»
    p3Call 4000 [lk, self, lr]
  let sb ← load (← ptrAdd g 216) .ptr
  let sec ← load (← ptrAdd sb 16) .ptr
  let bb ← load (← ptrAdd sec 32) .ptr
  let blk ← load bb .ptr
  let contentPtr ← load (← ptrAdd blk 24) .ptr
  let content ← (← load contentPtr (.int 8 false)).toInt
  let c ← global "phase3FixupCount" 8
  let count ← (← load c (.int 8 false)).toInt
  let selfP ← load self .ptr
  let selfNull ← valEq selfP .null
  let graphP ← load (← ptrAdd lk 16) .ptr
  let graphNull ← valEq graphP .null
  let graphUP ← load graphU .ptr
  let graphUNull ← valEq graphUP .null
  pure (content, count, selfNull, graphNull, graphUNull)

def phase3Result : Option (Int × Int × Bool × Bool × Bool) :=
  match (phase3Run.run {}).1 with
  | .ok v => some v
  | .error _ => none

/-- The actual `JITLinkerBase::linkPhase3` (with the actual `MachOJITLinker_x86_64`
`fixUpBlocks` and `x86_64::applyFixup`) applies the Pointer64 fixup exactly once, and consumes
the graph ownership: the pre-link caller handle, the linker's `Self` handle, and its graph
member are all null after the ownership move and phase-4 destruction. -/
theorem jitlink_real_phase3_one_shot :
    phase3Result = some (0x1000, 1, true, true, true) := by
  decide +kernel

end Diff
