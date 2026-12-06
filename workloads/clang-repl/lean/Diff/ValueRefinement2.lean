import Diff.ValueRefinement

/-!
# Kernel checks for the generated/hand `Value` refinement

The proof lives in `Diff/ValueRefinement.lean`.  Besides the construct proof and `SimFull`, this
file checks the generated `Release` fault and the scope-frame lemmas used by the live-release
path (`eval_store_int4_scopes`, `eval_free_ptr_zero_scopes`, `eval_scope_ok`, `eval_body_ok`).
-/

namespace Diff

#print axioms op_construct_success
#print axioms op_construct_success_frame
#print axioms op_construct_simCore
#print axioms eval_release_freed_fault
#print axioms simFull_release_fault_of_freed
#print axioms eval_store_int4_scopes
#print axioms eval_free_ptr_zero_scopes
#print axioms eval_body_ok
#print axioms eval_scope_ok
#print axioms decode_intCells4
#print axioms eval_load_intCells4_zero
#print axioms eval_store_int4_base
#print axioms eval_release_gt_one
#print axioms extract_cons
#print axioms eval_memcmp_first_diff
#print axioms eval_body_ret_scope
#print axioms eval_scope_ret_scope
#print axioms eval_getPayload2_body
#print axioms eval_gl14_cached

#print axioms wrap4_false_idem
#print axioms wrap4_false_eq
#print axioms run_isAlive_64
#print axioms run_getPayload2_63
#print axioms run_ext_63
#print axioms eval_memcmp_ext
#print axioms eval_gl14_cached_scope
#print axioms eval_memcmp_first_diff_scope
#print axioms world_scopes2
#print axioms eval_memcmp_ext_scope
#print axioms world_scopes_self
#print axioms eval_memcmp_ext_direct
#print axioms eval_gl14_cached_record
#print axioms eval_memcmp_ext_direct_record
#print axioms eval_memcmp_first_diff_record
#print axioms getD_singleton_val
#print axioms list_getD_singleton
#print axioms eval_isAlive_inner
#print axioms eval_seq_pure
end Diff
