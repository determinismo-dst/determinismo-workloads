import Diff.ValueRefinement

/-!
# Kernel checks for the generated/hand `Value` refinement

The proof lives in `Diff/ValueRefinement.lean`: `SimCore` is the construct-level relation,
`SimFull` adds storage refcounts/liveness/destructor-event correspondence, and
`eval_release_freed_fault` is the checked generated `Release` fault lemma.
-/

namespace Diff

#print axioms op_construct_success
#print axioms op_construct_success_frame
#print axioms op_construct_simCore
#print axioms eval_release_freed_fault
#print axioms simFull_release_fault_of_freed

end Diff
