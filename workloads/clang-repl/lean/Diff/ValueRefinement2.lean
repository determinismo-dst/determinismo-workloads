import Diff.ValueRefinement

/-!
# Kernel checks for the generated/hand `Value` refinement

The proof lives in `Diff/ValueRefinement.lean`: `SimCore` now carries the world and the
generated object/storage facts, `op_construct_success_frame` is the success/no-fault lemma,
and `op_construct_simCore` no longer takes the conditional `_hrun` hypothesis.
-/

namespace Diff

#print axioms op_construct_success
#print axioms op_construct_success_frame
#print axioms op_construct_simCore

end Diff
