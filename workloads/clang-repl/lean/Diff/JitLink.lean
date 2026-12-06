import Diff.JitCore
import Diff.JitLinkReal
import Diff.JitLinkPhase3

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-!
# C98: the real JITLink one-shot link

This is the C98 case theorem on the real source path:

* `coreDefine = some true`: the actual release `Core.cpp` `defineImpl` body (`GenJITCore`)
  completes for a later strong definition without a link/materialization call.
* `applyFixupOk = true`: the actual `x86_64::applyFixup` writes the Pointer64 call slot.
* `phase3Result = some (0x1000, 1, true, true, true)`: the actual `JITLinkerBase::linkPhase3`
  (`GenJITLink`) runs the actual `MachOJITLinker_x86_64::fixUpBlocks`/`x86_64::applyFixup`
  once, writing 0x1000; and the `unique_ptr<jitlink::JITLinkerBase>`/graph ownership is consumed
  (`Self`, the linker's `G`, and the pre-link caller's `unique_ptr<LinkGraph>` are null after the
  ownership move and phase-4 destruction), so no graph remains to relink.  There is no runtime
  "already linked" flag in JITLink: the one-shot guarantee is this ownership transfer, which the
  harness models with `std::unique_ptr` move/destructor stubs.

The reduced `JITLinkOneShot` model was removed: the first-link fixup and the second-link
impossibility are both on the actual JITLink source path.
-/

namespace Diff

/-- C98: a later definition does not re-enter the linker; the first real JITLink link applies
the fixup once and consumes the graph, so the call site keeps its first binding. -/
theorem gen_c98_kernel :
    coreDefine = some true ∧ applyFixupOk = true ∧
    phase3Result = some (0x1000, 1, true, true, true) :=
  ⟨core_define_does_not_relink, jitlink_real_applyFixup_pointer64,
   jitlink_real_phase3_one_shot⟩

end Diff
