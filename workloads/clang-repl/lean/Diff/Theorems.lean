import Diff.Value
import Diff.ValueSim
import Diff.ValueRefinement
import Diff.ScopeFrame
import Diff.Print
import Diff.Overload
import Diff.ListProps
import Diff.InterpProps
import Diff.MoreUndoProps
import Diff.ReplLoop
import Diff.DriverLaws
import Diff.RuntimeLaws
import Diff.DriverTheorems
import Diff.Undo
import Diff.UndoRefine3
import Diff.Seam
import Diff.Pending
import Diff.Reject
import Diff.ParseWrap
import Diff.RejectLeak
import Diff.AtExit
import Diff.Orc
import Diff.ExecuteError
import Diff.VoidExpr
import Diff.IfSemi
import Diff.TopLevelDecl
import Diff.BraceHang
import Diff.MemberLoop
import Diff.SemaNull
import Diff.Deferred
import Diff.SectionProt
import Diff.CtorPriority
import Diff.Cleanup
import Diff.ModuleDecl
import Diff.PragmaPack
import Diff.PragmaAttribute
import Diff.AnonNamespace
import Diff.AliasRelease
import Diff.Tentative
import Diff.StaticLinkage
import Diff.LambdaLinkage
import Diff.MangleAnon
import Diff.MangleSource
import Diff.JitState
import Diff.JitLink
import Diff.OutputOrder
import Diff.UncaughtThrow
import Diff.CtrlC
import Diff.ReturnStmt

/-!
# Theorems about the translated Value.cpp

The hand replica's theorems about `Value` (`ClangRepl.Value`), proved again, this time about the
code cpp2lean generated from Value.cpp and Value.h: the program Clang compiles, on a byte-level
heap, not a reading of it. Each is checked by Lean's kernel evaluating the generated functions
(`decide +kernel`: no compiled code is trusted, no `native_decide`).

A value is made the way `Value(In, Ty)` makes one for an object (Value.cpp 150-163):
`IsManuallyAlloc = true`, `setPtr(ValueStorage::CreatePayload(Dtor, AllocSize, Elements))`. The
JIT's work (constructing the object) is writing its bytes; a destructor the JIT compiled is a
function pointer whose calls are recorded. Everything else is the translated C++.
-/

namespace Diff

open Cpp Gen

/-- What the generated code does on a list of operations: the fault that stopped it (if any),
and the destructor calls as (destructor, storage, offset in the payload). -/
def scenario (ops : List ClangRepl.Value.Op) : Option String × List (Nat × Nat × Nat) :=
  let go : M CSide := do
    let mut c ← start 2
    for o in ops do
      c ← op c o
    pure c
  match (go.run).run {} with
  | (.ok c, w) => (none, genDtors w c)
  | (.error (.fault m), _) => (some m, [])
  | (.error _, _) => (some "stopped", [])

/-- A storage's `RefCnt` after the operations, read from the generated heap. -/
def refCnt (ops : List ClangRepl.Value.Op) (k : Nat) : Option Int :=
  let go : M Int := do
    let mut c ← start 2
    for o in ops do
      c ← op c o
    (← load (.ptr c.storages[k]! 0) (.int 4 false)).toInt
  match ((go.run).run {}).1 with
  | .ok n => some n
  | .error _ => none

/-- A byte of a storage's payload after the operations. -/
def payloadByte (ops : List ClangRepl.Value.Op) (k : Nat) (off : Int) : Option Int :=
  let go : M Int := do
    let mut c ← start 2
    for o in ops do
      c ← op c o
    (← load (.ptr c.storages[k]! (payloadOffset + off)) (.int 1 false)).toInt
  match ((go.run).run {}).1 with
  | .ok n => some n
  | .error _ => none

/-- An object that writes its first byte is destroyed once, at offset 0 of the payload. The hand
replica's `object_destroyed`. -/
theorem gen_object_destroyed :
    scenario [.create 0 true (some 7) 8 1, .construct 0 [(0, 1)], .destroy 0] = (none, [(7, 0, 0)]) := by
  decide +kernel

/-- **C8 in the translated code**: an object whose construction writes no byte is never
destroyed (`IsAlive`, Value.cpp 76-78, finds the canary intact). The hand replica's
`empty_class_not_destroyed`. -/
theorem gen_empty_class_not_destroyed :
    scenario [.create 0 true (some 7) 1 1, .destroy 0] = (none, []) := by
  decide +kernel

/-- **C9 in the translated code**: an object whose bytes are the canary's is never destroyed. -/
theorem gen_canary_object_not_destroyed :
    scenario [.create 0 true (some 7) 8 1,
      .construct 0 [(0, 0x4c), (1, 0x37), (2, 0xad), (3, 0x8f), (4, 0x2d), (5, 0x23), (6, 0x95), (7, 0x91)],
      .destroy 0] = (none, []) := by
  decide +kernel

/-- **C10 in the translated code**: two one-byte objects are destroyed at offsets 0 and 4
(`CreatePayload` raised `AllocSize` to 8, `Release` steps by `AllocSize / Elements`). -/
theorem gen_small_array_wrong_offsets :
    scenario [.create 0 true (some 7) 2 2, .construct 0 [(0, 1), (1, 2)], .destroy 0] =
      (none, [(7, 0, 0), (7, 0, 4)]) := by
  decide +kernel

/-- And offset 4 holds the canary's fifth byte, 45 (`0x2d`): what the second destructor sees. -/
theorem gen_small_array_second_reads_canary :
    payloadByte [.create 0 true (some 7) 2 2, .construct 0 [(0, 1), (1, 2)]] 0 4 = some 45 := by
  decide +kernel

/-- **A two-dimensional array is never destroyed** (Value.cpp 137-156): for `D a2[1][1]`, the
generated type computation selects no destructor (`DtorTy` is the element type one level down, an
array), so `ValueStorage::CreatePayload` gets a null `DtorF`; the generated `Release` then calls no
destructor even though the object's bytes were written. -/
theorem gen_two_dimensional_array_not_destroyed :
    scenario [.create 0 true none 4 1, .construct 0 [(0, 7)], .destroy 0] = (none, []) := by
  decide +kernel

/-- A copy raises the count to 2. -/
theorem gen_copy_counts : refCnt [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyCtor 1 0] 0 = some 2 := by
  decide +kernel

/-- A storage shared by a copy is destroyed when its last owner goes, not before. -/
theorem gen_shared_storage_destroyed_last :
    scenario [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyCtor 1 0, .destroy 0] = (none, []) ∧
    scenario [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyCtor 1 0, .destroy 0, .destroy 1] =
      (none, [(1, 0, 0)]) := by
  decide +kernel

/-- A move assignment releases the old storage and takes the other's; the moved-from value owns
nothing. A self move assignment does nothing (its `this != &RHS` test, Value.cpp 203). -/
theorem gen_move_assign :
    scenario [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .create 1 true (some 2) 8 1,
      .construct 1 [(0, 1)], .moveAssign 0 1, .destroy 0, .destroy 1] = (none, [(1, 0, 0), (2, 1, 0)]) ∧
    scenario [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .moveAssign 0 0, .destroy 0] =
      (none, [(1, 0, 0)]) := by
  decide +kernel

/-- **C12 in the translated code**: a self copy-assignment of a value that solely owns its
storage reads freed memory. `operator=(const Value &)` (Value.cpp 186-200) releases (the count
reaches 0, the destructor runs, `delete[]`), then `Retain` loads the count from the freed block.
The hand replica's `self_copy_assign_uaf`. -/
theorem gen_self_copy_assign_uaf :
    scenario [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyAssign 0 0] =
      (some "load: block 15 (new[]) already freed", []) := by
  decide +kernel

/-- The hand replica and the generated code agree, state for state, on these sequences
(`Diff.diff`: slots, `IsManuallyAlloc`, storages, counts, frees, destructor calls, and the use
after free at the same operation). The search in `DiffMain` checks every sequence up to a length. -/
theorem gen_refines_cases :
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .destroy 0] = none ∧
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyCtor 1 0, .destroy 0, .destroy 1] = none ∧
    diff 2 [.create 0 true (some 7) 2 2, .construct 0 [(0, 1), (1, 2)], .destroy 0] = none ∧
    diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(0, 1)], .copyAssign 0 0] = none := by
  decide +kernel

-- ListProps.lean: properties of the generated std::list
#print axioms gen_list_size_two
#print axioms gen_list_back_two
#print axioms gen_list_pop_back_two
#print axioms gen_list_pop_back_three
#print axioms gen_list_size_empty
#print axioms gen_list_size_three
#print axioms gen_list_back_three
#print axioms gen_list_pop_back_one
#print axioms gen_list_empty_two
#print axioms gen_list_empty_nil

-- MoreUndoProps.lean: longer generated Undo lists
#print axioms gen_undo_three_one
#print axioms gen_undo_three_two
#print axioms gen_undo_three_three
#print axioms gen_undo_three_four_error
#print axioms gen_undo_three_zero
#print axioms gen_undo_four_four

-- InterpProps.lean: generated PTU-size state functions
#print axioms gen_effective_3_1
#print axioms gen_effective_2_2
#print axioms gen_markUserCodeStart_two

-- DriverTheorems.lean: the actual translated ClangRepl.cpp loop slice
#print axioms driver_blank
#print axioms driver_undo
#print axioms driver_define_continuation
#print axioms driver_define_case
#print axioms driver_help
#print axioms driver_lib_noarg
#print axioms driver_bad_percent
#print axioms driver_refines_blank
#print axioms driver_refines_undo
#print axioms driver_refines_define

-- Undo.lean: the translated `Interpreter::Undo` on a real libstdc++ list
#print axioms gen_undo_empty_error
#print axioms gen_undo_one_pops
#print axioms gen_undo_two_pops_last
#print axioms gen_undo_two_pops_both
#print axioms gen_undo_user_one_of_two
#print axioms gen_undo_too_many_keeps_list
#print axioms gen_undo_prelude_only_error
#print axioms gen_undo_zero_noop
#print axioms gen_undo_exec_one_pops
#print axioms gen_undo_exec_two_pops_last
#print axioms gen_undo_exec_remove_error_keeps_list
#print axioms gen_undo_twice_empties
#print axioms gen_undo_third_errors
#print axioms gen_undo_keeps_pending

-- Seam.lean: C13/C14's actual session states on the generated code
#print axioms c13_pre_ptus
#print axioms c13_failed_input_added_no_ptu
#print axioms c13_hand_undo
#print axioms c13_generated_undo
#print axioms c13_generated_ok
#print axioms c14_pre_ptus
#print axioms c14_hand_pending_kept
#print axioms c14_hand_pending_still_A
#print axioms c14_generated_pending_kept
#print axioms c14_generated_undo
#print axioms c13_parse_error_registers_no_ptu
#print axioms gen_c13_undo_after_failed_input
#print axioms gen_c14_undo_does_not_clear_pending
#print axioms driver_blank_undo
#print axioms blank_pre_ptus
#print axioms blank_post_ptus
#print axioms blank_generated_undo
#print axioms gen_undo_after_blank_line
#print axioms gen_module_releases_pending
#print axioms gen_register_stores_pending
#print axioms gen_execute_adds_pending
#print axioms gen_statement_before_error_runs_later
#print axioms gen_reject_value_returns_false
#print axioms gen_after_error_skips
#print axioms gen_rejected_value_handles
#print axioms pw_reject_returns_error
#print axioms pw_next_diag_error
#print axioms pw_after_reset_ok
#print axioms gen_rejected_value_fails_next_input
#print axioms gen_c20_undo_leaves_dangling_destructor
#print axioms gen_c20_array_dangling_destructor
#print axioms gen_c20_virtual_dangling_destructor
#print axioms gen_c20_static_local_dangling_destructor
#print axioms gen_c22_undo_dangles_atexit
#print axioms gen_c27_exit_skips_atexit
#print axioms gen_c24_undo_reuses_code
#print axioms gen_c23_thread_reuses_code
#print axioms gen_parseAndExecute_addModule_error
#print axioms gen_parseAndExecute_addModule_ok
#print axioms gen_visitBuiltin_void_drops_expr
#print axioms gen_visitBuiltin_float_keeps_expr
#print axioms gen_ifSemi_passes_nonExpr
#print axioms gen_ifSemi_semicolon_skips
#print axioms gen_getSourceRange_null_statement
#print axioms gen_getSourceRange_valid_statement
#print axioms gen_compound_body_repl_end_hangs
#print axioms gen_inner_namespace_repl_end_hangs
#print axioms gen_member_spec_repl_end_hangs
#print axioms gen_forRedeclaration_null_context
#print axioms gen_deferred_print_reads_destroyed
#print axioms gen_section_prot_custom_text_rw
#print axioms gen_ctor_priority_per_ptu
#print axioms gen_cleanup_erases_failed_tu_key
#print axioms gen_module_decl_rejected_in_ptu
#print axioms gen_pragma_pack_werror_rejected
#print axioms gen_pragma_attribute_unterminated
#print axioms gen_anon_namespace_fresh_tu
#print axioms gen_genModule_null_release
#print axioms gen_tentative_definition_emitted_per_ptu
#print axioms gen_static_internal_linkage
#print axioms gen_lambda_type_internal_linkage
#print axioms gen_mangle_anon_non_tag_crash
#print axioms gen_mangle_source_null_identifier
#print axioms gen_mangle_source_bad_identifier
#print axioms gen_jit_lookup_clobbers_state
#print axioms gen_value_print_five
#print axioms gen_printf_pipe_order
#print axioms gen_uncaught_throw_terminates
#print axioms gen_ctrl_c_keeps_line
#print axioms gen_braced_return_falls_through
#print axioms gen_reject_decl_leak

-- Case theorems from Diff/Print.lean, Diff/Overload.lean and Diff/JitLink.lean.
#print axioms gen_charPtr_bad_fault
#print axioms gen_charPtr_hello
#print axioms gen_charPtr_empty
#print axioms gen_failed_int_redef_changes_resolution
#print axioms gen_float16_bfloat16_silent
#print axioms gen_function_redef_loses
#print axioms gen_longDouble_integral_format
#print axioms gen_setValue_char16
#print axioms gen_setValue_char8
#print axioms gen_setValue_fp16
#print axioms gen_setValue_int128
#print axioms gen_setValue_wchar
#print axioms gen_valueData_nullptr
#print axioms gen_value_print_atomic
#print axioms gen_value_print_bitint
#print axioms gen_value_print_char
#print axioms gen_value_print_complex
#print axioms gen_value_print_vector
#print axioms gen_c98_kernel

#print axioms repl_loop_nil
#print axioms repl_loop_quit
#print axioms repl_loop_quit_tail
#print axioms repl_loop_one_quit
#print axioms repl_loop_blank_quit
#print axioms Runtime.LineEditor.run_nil
#print axioms Runtime.LineEditor.readLines_nil
#print axioms Runtime.LineEditor.step_text
#print axioms Runtime.LineEditor.step_ctrlC
#print axioms Runtime.LineEditor.step_ctrlU
#print axioms Runtime.LineEditor.step_quit
#print axioms Runtime.LineEditor.step_enter_blank
#print axioms Runtime.LineEditor.step_enter_nonempty
#print axioms Runtime.LineEditor.readLines_quit
#print axioms Runtime.LineEditor.readLines_text_enter
#print axioms Runtime.LineEditor.ctrlC_keeps
#print axioms Runtime.LineEditor.ctrlU_clears
#print axioms Runtime.LineEditor.run_append
#print axioms Runtime.Stdout.flush_pending
#print axioms Runtime.Stdout.flush_shown
#print axioms Runtime.Stdout.flush_idem
#print axioms Runtime.Stdout.exit_flush
#print axioms Runtime.Stdout.effect_value_comm
#print axioms Runtime.Stdout.flush_effect
#print axioms Runtime.Stdout.effect_flush
#print axioms Runtime.Stdout.value_effect_exit
#print axioms Runtime.evalInput_uncaught
#print axioms Runtime.evalInput_caught
#print axioms Runtime.evalInput_total

#print axioms value_diff_nil
#print axioms value_diff_create_destroy
#print axioms value_diff_copy_destroy
#print axioms value_diff_small_array
#print axioms value_diff_self_copy_assign
#print axioms value_diff_move_destroy
#print axioms value_diff_clear
#print axioms value_diff_copy_assign
#print axioms value_diff_move_assign
#print axioms value_diff_builtin_clear
#print axioms value_diff_release_one_no_dtor
#print axioms value_diff_release_one_dtor
#print axioms value_diff_release_three_dtor

#print axioms sim_start_zero
#print axioms sim_start_one
#print axioms sim_start_two
#print axioms sim_initial
#print axioms value_diff_out_of_range_construct
#print axioms well_formed_create
#print axioms well_formed_construct
#print axioms out_of_range_construct_not_well_formed

#print axioms step_construct_slots
#print axioms step_construct_slot
#print axioms step_construct_heap_length
#print axioms op_construct_simCore

#print axioms op_construct_success
#print axioms op_construct_success_frame
#print axioms eval_release_freed_fault
#print axioms decode_intCells4
#print axioms wrap4_false_idem
#print axioms wrap4_false_eq
#print axioms eval_load_intCells4_zero
#print axioms eval_store_int4_base
#print axioms eval_release_gt_one
#print axioms eval_load_ptrCells
#print axioms eval_free_ptr_zero_live
#print axioms eval_release_one_no_dtor
#print axioms eval_release_one_dead
#print axioms eval_dtor_loop_inc
#print axioms eval_dtor_loop_trace
#print axioms eval_idx_body
#print axioms eval_idx_body'
#print axioms eval_idx_scope
#print axioms eval_assert_elements
#print axioms eval_assert_refcnt
#print axioms eval_assert_refcnt_arg
#print axioms eval_assert_refcnt_raw
#print axioms eval_stride_body
#print axioms eval_stride_body_gen
#print axioms strideStoreWorld_eq
#print axioms eval_stride_scope
#print axioms eval_stride_scope_gen
#print axioms eval_stride_scope_gen_raw
#print axioms eval_stride_value
#print axioms strideWorld_size
#print axioms strideWorld_mem_sb
#print axioms strideWorld_mem_ms
#print axioms strideBlock_size
#print axioms strideBlock_live
#print axioms strideBlock_extract
#print axioms eval_assert_elements'
#print axioms eval_local_store_int8_bind
#print axioms eval_local_store_int8
#print axioms loopWorld_zero
#print axioms array_set!_eq_self
#print axioms loopEvents_succ
#print axioms eval_dtor_loop_cond_false
#print axioms eval_dtor_loop_cond_true
#print axioms eval_dtor_loop_cond_truthy
#print axioms eval_dtor_loop_body
#print axioms eval_dtor_loop_cond
#print axioms run_getPayload_succ
#print axioms truthy_ofBool
#print axioms idxCells_succ
#print axioms idxCells_extract
#print axioms idxCells_size
#print axioms eval_runCleanups_free
#print axioms eval_scope_ok_cleanups
#print axioms eval_local
#print axioms eval_alloc
#print axioms eval_getPayload_body
#print axioms eval_callPtr_jitDtor
#print axioms eval_ext_dtor
#print axioms eval_strLit_cached
#print axioms eval_store_int8_base
#print axioms eval_load_int8
#print axioms wrap8_false_eq
#print axioms decode_intCells8
#print axioms extract_cons
#print axioms eval_memcmp_first_diff
#print axioms run_ext_63
#print axioms eval_memcmp_ext
#print axioms eval_memcmp_ext_direct
#print axioms world_scopes2
#print axioms world_scopes
#print axioms world_scopes_self
#print axioms eval_memcmp_ext_scope
#print axioms eval_getPayload2_body
#print axioms getD_singleton_val
#print axioms list_getD_singleton
#print axioms eval_isAlive_inner
#print axioms eval_isAlive
#print axioms eval_isAlive_gen
#print axioms eval_dtor_check_true
#print axioms eval_dtor_branch_true
#print axioms eval_isAlive_inner_gen
#print axioms eval_memcmp_ext_any_record
#print axioms eval_memcmp_ext_any
#print axioms eval_isAlive_false_inner
#print axioms eval_memcmp_eq_record
#print axioms eval_memcmp_eq
#print axioms memcmp_go_eq
#print axioms run_isAlive_64
#print axioms run_getPayload2_63
#print axioms eval_gl14_cached
#print axioms eval_gl14_cached_scope
#print axioms eval_gl14_cached_record
#print axioms eval_memcmp_ext_direct_record
#print axioms eval_memcmp_first_diff_record
#print axioms eval_memcmp_first_diff_scope
#print axioms eval_body_ret_scope
#print axioms eval_scope_ret_scope
#print axioms eval_setCells_scopes
#print axioms eval_store_int4_scopes
#print axioms eval_free_ptr_zero_scopes
#print axioms eval_body_ok
#print axioms eval_seq_pure
#print axioms eval_map_pure
#print axioms eval_truthy_ofBool_true
#print axioms eval_map_ofBool_exact_nat
#print axioms eval_map_ofBool_exact
#print axioms eval_scope_ok
#print axioms simFull_release_fault_of_freed

#print axioms eval_block_scopes
#print axioms eval_load_scopes
#print axioms eval_load_int4_scopes
#print axioms eval_load_ptr_scopes
#print axioms eval_load_bool_scopes
#print axioms eval_loop_zero
#print axioms eval_loop_cond_false
#print axioms eval_loop_step_true
#print axioms eval_loop_trace
#print axioms eval_loop_trace_fuel
#print axioms eval_map_scopes
#print axioms eval_int_toInt_scopes
#print axioms eval_toInt_scopes
#print axioms eval_toInt_match_scopes

end Diff
#print axioms Diff.buildNodes_nil_general
