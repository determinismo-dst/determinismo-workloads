import Diff.UndoRefine27
import Diff.UndoRefine26
import Diff.UndoRefine25
import Diff.UndoRefine24
import Diff.UndoRefine23
import Diff.UndoRefine22
import Diff.UndoRefine21
import Diff.UndoRefine20
import Diff.UndoRefine19
import Diff.UndoRefine18
import Diff.UndoRefine17
import Diff.UndoRefine16
import Diff.UndoRefine15
import Diff.UndoRefine14
import Diff.UndoRefine13
import Diff.UndoRefine12
import Diff.UndoRefine11
import Diff.UndoRefine10
import Diff.UndoRefine9
import Diff.UndoRefine8
import Diff.UndoRefine7
import Diff.UndoRefine6
import Diff.UndoRefine5
import Diff.UndoRefine4
import ClangRepl

/-! Every theorem of the replica, with the axioms it rests on (`lake env lean Theorems.lean`).
Each should print at most `propext`, `Classical.choice` and `Quot.sound`: no `sorryAx`, no
`Lean.ofReduceBool` (no `native_decide`). -/

-- Driver.lean
#print axioms ClangRepl.trim_nil
#print axioms ClangRepl.dropWhile_all
#print axioms ClangRepl.trim_spaces
#print axioms ClangRepl.step_blank
#print axioms ClangRepl.run_blank
#print axioms ClangRepl.trim_of_ends
#print axioms ClangRepl.step_directive_cont
#print axioms ClangRepl.run_define_two_lines

-- Interp.lean
#print axioms ClangRepl.Interp.cleanUpPTU_tus
#print axioms ClangRepl.Interp.cleanUpPTU_lookup
#print axioms ClangRepl.Interp.cleanUpPTU_ptus
#print axioms ClangRepl.Interp.openTU_lookup
#print axioms ClangRepl.Interp.openTU_errorOccurred
#print axioms ClangRepl.Interp.openTU_ptus
#print axioms ClangRepl.Interp.openTU_tus
#print axioms ClangRepl.Interp.openTU_pending
#print axioms ClangRepl.Interp.openTU_nextTU
#print axioms ClangRepl.Interp.openTU_initPTUSize
#print axioms ClangRepl.Interp.parseItems_frame
#print axioms ClangRepl.Interp.parseItems_noReject
#print axioms ClangRepl.Interp.parse_error_restores
#print axioms ClangRepl.Interp.parse_ok
#print axioms ClangRepl.Interp.execute_frame
#print axioms ClangRepl.Interp.parseAndExecute_frame
#print axioms ClangRepl.Interp.parseAndExecute_ok
#print axioms ClangRepl.Interp.wf_parseAndExecute_ok
#print axioms ClangRepl.Interp.undo_after_input
#print axioms ClangRepl.Interp.empty_input_registers
#print axioms ClangRepl.Interp.undo_after_blank
#print axioms ClangRepl.Interp.parseItems_pending_of_error
#print axioms ClangRepl.Interp.parseItems_append
#print axioms ClangRepl.Interp.reject_poisons_next
#print axioms ClangRepl.Interp.statement_before_error_runs_later

-- Value.lean
#print axioms ClangRepl.Value.dtorEvents_noUAF
#print axioms ClangRepl.Value.slot_eq
#print axioms ClangRepl.Value.slot_none_of_ge
#print axioms ClangRepl.Value.owners_setSlot
#print axioms ClangRepl.Value.setSlot_heap
#print axioms ClangRepl.Value.setSlot_events
#print axioms ClangRepl.Value.setSlot_slots_length
#print axioms ClangRepl.Value.slot_setSlot
#print axioms ClangRepl.Value.retain_live
#print axioms ClangRepl.Value.release_live
#print axioms ClangRepl.Value.release_slots
#print axioms ClangRepl.Value.retain_slots
#print axioms ClangRepl.Value.owners_release
#print axioms ClangRepl.Value.owners_retain
#print axioms ClangRepl.Value.slot_lt
#print axioms ClangRepl.Value.owners_pos
#print axioms ClangRepl.Value.owners_two
#print axioms ClangRepl.Value.owned_live
#print axioms ClangRepl.Value.getElem?_heap_set
#print axioms ClangRepl.Value.inv_release_drop
#print axioms ClangRepl.Value.inv_set_plain
#print axioms ClangRepl.Value.inv_copy_into
#print axioms ClangRepl.Value.inv_transfer
#print axioms ClangRepl.Value.inv_create
#print axioms ClangRepl.Value.inv_payload
#print axioms ClangRepl.Value.own_none
#print axioms ClangRepl.Value.own_reset
#print axioms ClangRepl.Value.own_plain
#print axioms ClangRepl.Value.setSlot_setSlot
#print axioms ClangRepl.Value.setSlot_release
#print axioms ClangRepl.Value.slot_release
#print axioms ClangRepl.Value.inv_step
#print axioms ClangRepl.Value.inv_empty
#print axioms ClangRepl.Value.refcount_sound
#print axioms ClangRepl.Value.self_copy_assign_uaf
#print axioms ClangRepl.Value.storageOf_array2
#print axioms ClangRepl.Value.empty_class_not_destroyed
#print axioms ClangRepl.Value.object_destroyed
#print axioms ClangRepl.Value.canary_object_not_destroyed
#print axioms ClangRepl.Value.small_array_wrong_offsets
#print axioms ClangRepl.Value.small_array_second_reads_canary
#print axioms ClangRepl.Value.dtorEvents_small

-- Print.lean
#print axioms ClangRepl.Print.print_half_silent
#print axioms ClangRepl.Print.print_char16_crash
#print axioms ClangRepl.Print.print_char32_crash
#print axioms ClangRepl.Print.print_fp16_crash
#print axioms ClangRepl.Print.print_int128_crash
#print axioms ClangRepl.Print.print_wideChar_crash
#print axioms ClangRepl.Print.print_nullptr
#print axioms ClangRepl.Print.print_int
#print axioms ClangRepl.Print.longDouble_mismatched
#print axioms ClangRepl.Print.longDouble_ok
#print axioms ClangRepl.Print.double_ok
#print axioms ClangRepl.Print.float_ok
#print axioms ClangRepl.Print.print_longDouble_one
#print axioms ClangRepl.Print.print_longDouble_half
#print axioms ClangRepl.Print.print_bad_charPtr
#print axioms ClangRepl.Print.print_charArray_hides
#print axioms ClangRepl.Print.print_tau
#print axioms ClangRepl.Print.print_float_inf
#print axioms ClangRepl.Print.print_longDouble_inf
#print axioms ClangRepl.Print.print_null_charPtr

-- Session.lean
#print axioms ClangRepl.Session.undo_documented
#print axioms ClangRepl.Session.undo_after_blank_line
#print axioms ClangRepl.Session.fail_documented
#print axioms ClangRepl.Session.stmt_before_error_runs_later
#print axioms ClangRepl.Session.reject_fails_next
#print axioms ClangRepl.Session.reject_control
#print axioms ClangRepl.Session.define_continuation
#print axioms ClangRepl.Session.help_documented
#print axioms ClangRepl.Session.lib_noarg_documented
#print axioms ClangRepl.Session.bad_percent_documented
#print axioms ClangRepl.Session.help_keeps_declarations

-- Ptu.lean (C13/C14's general mechanism)
#print axioms ClangRepl.Interp.parseItems_ptus
#print axioms ClangRepl.Interp.parse_error_ptus
#print axioms ClangRepl.Interp.iparse_error_ptus
#print axioms ClangRepl.Interp.undo_one_ptus
#print axioms ClangRepl.Interp.undo_after_error_ptus
#print axioms ClangRepl.Interp.undoN_ptus
#print axioms ClangRepl.Interp.undo_ptus
#print axioms ClangRepl.Interp.parseItems_stmt_error_pending
#print axioms ClangRepl.Interp.parse_error_pending
#print axioms ClangRepl.Interp.iparse_error_pending
#print axioms ClangRepl.Interp.undoN_pending
#print axioms ClangRepl.Interp.undo_pending
#print axioms ClangRepl.Interp.next_input_runs_failed_stmt

-- Session.lean, round 2
#print axioms ClangRepl.Session.undo_after_failed_input
#print axioms ClangRepl.Session.undo_does_not_clear_pending

-- RuntimeProps.lean: C18-C20 models
#print axioms ClangRepl.RuntimeProps.c18_value_before_buffered_effect
#print axioms ClangRepl.RuntimeProps.c18_flush_restores_order
#print axioms ClangRepl.RuntimeProps.c18_exit_flushes_all_pending
#print axioms ClangRepl.RuntimeProps.c19_uncaught_terminates
#print axioms ClangRepl.RuntimeProps.c19_caught_continues
#print axioms ClangRepl.RuntimeProps.c20_undo_keeps_dtors
#print axioms ClangRepl.RuntimeProps.c20_undo_drops_ptu
#print axioms ClangRepl.RuntimeProps.c20_undo_creates_dangling
#print axioms ClangRepl.RuntimeProps.c20_exit_runs_dangling
#print axioms ClangRepl.RuntimeProps.c22_registration_survives_undo
#print axioms ClangRepl.RuntimeProps.c22_repro
#print axioms ClangRepl.RuntimeProps.c22_undo_alone_ok
#print axioms ClangRepl.RuntimeProps.c22_no_registration_ok
#print axioms ClangRepl.RuntimeProps.c22_reuse_user_code_ok
#print axioms ClangRepl.RuntimeProps.c21_thread_local_missing
#print axioms ClangRepl.RuntimeProps.c21_plain_local_ok
#print axioms ClangRepl.RuntimeProps.c20_scalar_variant
#print axioms ClangRepl.RuntimeProps.c20_array_variant
#print axioms ClangRepl.RuntimeProps.c20_virtual_variant
#print axioms ClangRepl.RuntimeProps.c20_static_local_variant
#print axioms Diff.buildNodes_singleton_general
#print axioms ClangRepl.RuntimeProps.c23_thread_survives_undo
#print axioms ClangRepl.RuntimeProps.c23_same_address
#print axioms ClangRepl.RuntimeProps.c23_reuse_swaps_running_code
#print axioms Diff.buildNodes_head_nonempty
#print axioms Diff.buildNodes_cons_spec_of_tail
#print axioms Diff.spine_nil
#print axioms Diff.spine_singleton
#print axioms Diff.spine_cons_of_tail
#print axioms Diff.buildNodes_spine
#print axioms Diff.eval_store_int
#print axioms Diff.NodesRep_frame_size
#print axioms Diff.buildList_spec
#print axioms Diff.readList_NodesRep
#print axioms Diff.readList_spine
#print axioms Diff.buildList_readList
#print axioms Diff.unhook_singleton
#print axioms Diff.unhook_single
#print axioms Diff.unhook_load_frame
#print axioms Diff.NodesRep.lastPrev
#print axioms Diff.unhook_two
#print axioms Diff.NodesRep.lastNext
#print axioms Diff.lastOr_cons_cons
#print axioms Diff.lastOr_default_irrel
#print axioms Diff.unhook_three
#print axioms Diff.NodesRep.lastLinks
#print axioms Diff.unhook_snoc_node
#print axioms Diff.lastOr_cons_eq
#print axioms Diff.unhook_snoc_sentinel
#print axioms Diff.PtrLiveAt_mem_congr
#print axioms Diff.NodesRep_mem_congr
#print axioms Diff.undoExt_unhook_sentinel
#print axioms Diff.NodesRep_size_store
#print axioms Diff.eval_free_ptr
#print axioms Diff.NodesRep_free_other
#print axioms Diff.erase_unhook_sem
#print axioms Diff.unhook_PtrLiveAt_other
#print axioms Diff.NodesRep.lastLinks_any
#print axioms Diff.erase_unhook_sem_live
#print axioms Diff.lastOr_mem_or
#print axioms Diff.erase_sem
#print axioms ClangRepl.Print.print_bitInt_one
#print axioms ClangRepl.Print.print_bitInt_cast
#print axioms ClangRepl.Print.bitInt_prints_address
#print axioms ClangRepl.RuntimeProps.c24_undo_keeps_code
#print axioms ClangRepl.RuntimeProps.c24_reuse_garbage
#print axioms ClangRepl.RuntimeProps.c24_reuse_crash
#print axioms ClangRepl.BraceHang.bodyRun_replEnd
#print axioms ClangRepl.BraceHang.bodyRun_replEnd_ne_none
#print axioms ClangRepl.BraceHang.spins_after_error_limit
#print axioms ClangRepl.BraceHang.unbounded_diagnostics
#print axioms ClangRepl.BraceHang.brace_line_action
#print axioms ClangRepl.BraceHang.memberSpec_replEnd
#print axioms ClangRepl.BraceHang.innerNamespace_replEnd
#print axioms ClangRepl.BraceHang.structUnionBody_replEnd
#print axioms ClangRepl.BraceHang.struct_line_action
#print axioms ClangRepl.BraceHang.namespace_line_action
#print axioms ClangRepl.RuntimeProps.c27_quit_runs_atexit
#print axioms ClangRepl.RuntimeProps.c27_exit_skips_atexit
#print axioms ClangRepl.RuntimeProps.c27_exit_skips_static_dtor
#print axioms ClangRepl.RuntimeProps.c27_exit_differs_from_quit
#print axioms ClangRepl.RuntimeProps.c27_exit_leaves_pending
#print axioms ClangRepl.TopLevelReturn.top_return_crashes
#print axioms ClangRepl.TopLevelReturn.unreachable_return_crashes
#print axioms ClangRepl.TopLevelReturn.braced_return_survives
#print axioms ClangRepl.TopLevelReturn.plain_survives
#print axioms ClangRepl.TopLevelReturn.invalid_leaves_none
#print axioms ClangRepl.TopLevelReturn.invalid_crashes
#print axioms ClangRepl.TopLevelReturn.return_line_action
#print axioms ClangRepl.TopLevelReturn.unreachable_return_line_action
#print axioms ClangRepl.TopLevelReturn.braced_return_does_not_return
#print axioms ClangRepl.TopLevelReturn.braced_return_does_not_stop_next
#print axioms ClangRepl.TopLevelReturn.braced_if_return_falls_through
#print axioms ClangRepl.TopLevelReturn.function_return_stops
#print axioms ClangRepl.TopLevelReturn.function_return_stops_nested
#print axioms ClangRepl.NamespaceRecovery.ns_stmt_crashes
#print axioms ClangRepl.NamespaceRecovery.ns_stmt_no_semi_recovers
#print axioms ClangRepl.NamespaceRecovery.ns_decl_ok
#print axioms ClangRepl.NamespaceRecovery.stmt_has_no_context
#print axioms ClangRepl.NamespaceRecovery.ns_stmt_line_action
#print axioms ClangRepl.ModuleDecl.ptu_include_stack_nonempty
#print axioms ClangRepl.ModuleDecl.module_rejected_in_ptu
#print axioms ClangRepl.ModuleDecl.first_ptu_rejects
#print axioms ClangRepl.ModuleDecl.module_allowed_in_main
#print axioms ClangRepl.ModuleDecl.module_line_action
#print axioms ClangRepl.ModuleDecl.moduleInitSymbol_M
#print axioms ClangRepl.ModuleDecl.first_init_ok
#print axioms ClangRepl.ModuleDecl.duplicate_init_rejected
#print axioms ClangRepl.ModuleDecl.single_module_ptu_ok
#print axioms ClangRepl.ModuleDecl.two_module_ptus_duplicate
#print axioms ClangRepl.ModuleDecl.two_plain_ptus_ok
#print axioms ClangRepl.LongDouble.arm64_size
#print axioms ClangRepl.LongDouble.arm64_mantissa
#print axioms ClangRepl.LongDouble.arm64_longDouble_is_double
#print axioms ClangRepl.LongDouble.arm64_c5_not_applicable
#print axioms ClangRepl.LongDouble.x86_c5_applicable
#print axioms ClangRepl.LongDouble.arm64_conversion_is_double
#print axioms ClangRepl.Consteval.constant_folded
#print axioms ClangRepl.Consteval.topLevelStmt_references_f
#print axioms ClangRepl.Consteval.constant_materializes
#print axioms ClangRepl.Consteval.topLevelStmt_symbol_error
#print axioms ClangRepl.Consteval.call_line_action
#print axioms ClangRepl.Print.atomic_prints_address
#print axioms ClangRepl.Print.print_atomic
#print axioms ClangRepl.LambdaCapture.top_dynamic_zero
#print axioms ClangRepl.LambdaCapture.top_const_two
#print axioms ClangRepl.LambdaCapture.top_const_five
#print axioms ClangRepl.LambdaCapture.top_mixed_zero
#print axioms ClangRepl.LambdaCapture.top_ref_kept
#print axioms ClangRepl.LambdaCapture.top_dynamic_ref
#print axioms ClangRepl.LambdaCapture.fn_dynamic_two
#print axioms ClangRepl.LambdaCapture.top_differs_from_fn
#print axioms ClangRepl.LambdaCapture.call_line_action
#print axioms ClangRepl.SectionMapping.custom_text_defined
#print axioms ClangRepl.SectionMapping.jit_default_text_ok
#print axioms ClangRepl.SectionMapping.jit_custom_text_bus
#print axioms ClangRepl.SectionMapping.jit_data_bus
#print axioms ClangRepl.SectionMapping.native_custom_text_ok
#print axioms ClangRepl.SectionMapping.jit_differs_from_native
#print axioms ClangRepl.SectionMapping.call_line_action
#print axioms ClangRepl.Ifunc.cpp_unmangled_rejected
#print axioms ClangRepl.Ifunc.cpp_mangled_accepted
#print axioms ClangRepl.Ifunc.c_linkage_accepted
#print axioms ClangRepl.Ifunc.buggy_genmodule_crashes
#print axioms ClangRepl.Ifunc.correct_genmodule_diagnoses
#print axioms ClangRepl.Ifunc.valid_ifunc_works
#print axioms ClangRepl.Ifunc.native_cpp_diagnoses
#print axioms ClangRepl.Ifunc.call_line_action
#print axioms ClangRepl.Consteval.while_cond_not_folded
#print axioms ClangRepl.Consteval.if_cond_folded
#print axioms ClangRepl.Consteval.function_body_folded
#print axioms ClangRepl.Consteval.template_call_not_folded
#print axioms ClangRepl.Consteval.while_cond_symbol_error
#print axioms ClangRepl.Consteval.template_call_symbol_error
#print axioms ClangRepl.Print.print_char8_crash
#print axioms ClangRepl.Print.print_char8_array
#print axioms ClangRepl.Print.complex_prints_address
#print axioms ClangRepl.Print.print_complex
#print axioms ClangRepl.Print.vector_prints_address
#print axioms ClangRepl.Print.print_vector
#print axioms ClangRepl.TargetClones.feature_clone_duplicate
#print axioms ClangRepl.TargetClones.default_clone_ok
#print axioms ClangRepl.TargetClones.plain_ok
#print axioms ClangRepl.TargetClones.feature_clone_reemitted
#print axioms ClangRepl.TargetClones.call_line_action
#print axioms ClangRepl.MemberLambdaMangle.member_template_lambda_top_crashes
#print axioms ClangRepl.MemberLambdaMangle.free_template_lambda_ok
#print axioms ClangRepl.MemberLambdaMangle.member_template_function_ok
#print axioms ClangRepl.MemberLambdaMangle.member_template_lambda_in_function_ok
#print axioms ClangRepl.MemberLambdaMangle.call_line_action
#print axioms ClangRepl.TemporaryLifetime.printDuring_ptr
#print axioms ClangRepl.TemporaryLifetime.printAfter_ptr_garbage
#print axioms ClangRepl.TemporaryLifetime.printAfter_lvalue
#print axioms ClangRepl.TemporaryLifetime.printAfter_copied
#print axioms ClangRepl.TemporaryLifetime.deferred_differs_from_native
#print axioms ClangRepl.TemporaryLifetime.call_line_action
#print axioms ClangRepl.TemporaryDtor.member_inline_missing
#print axioms ClangRepl.TemporaryDtor.object_only_ok
#print axioms ClangRepl.TemporaryDtor.lvalue_ok
#print axioms ClangRepl.TemporaryDtor.out_of_line_ok
#print axioms ClangRepl.TemporaryDtor.defaulted_ok
#print axioms ClangRepl.TemporaryDtor.function_body_ok
#print axioms ClangRepl.TemporaryDtor.call_line_action
#print axioms ClangRepl.StdVectorTemp.temp_vector_missing
#print axioms ClangRepl.StdVectorTemp.named_vector_ok
#print axioms ClangRepl.StdVectorTemp.function_body_ok
#print axioms ClangRepl.StdVectorTemp.temp_differs_from_named
#print axioms ClangRepl.StdVectorTemp.call_line_action
#print axioms ClangRepl.LambdaGlobalTemplate.lambda_loses_pushes
#print axioms ClangRepl.LambdaGlobalTemplate.functor_keeps_pushes
#print axioms ClangRepl.LambdaGlobalTemplate.fnptr_keeps_pushes
#print axioms ClangRepl.LambdaGlobalTemplate.lambda_same_ptu_ok
#print axioms ClangRepl.LambdaGlobalTemplate.lambda_top_after_push_crashes
#print axioms ClangRepl.LambdaGlobalTemplate.call_line_action
#print axioms ClangRepl.BarrierLambda.lambda_cross_ptu_crashes
#print axioms ClangRepl.BarrierLambda.functor_ok
#print axioms ClangRepl.BarrierLambda.fnptr_ok
#print axioms ClangRepl.BarrierLambda.none_ok
#print axioms ClangRepl.BarrierLambda.lambda_same_ptu_ok
#print axioms ClangRepl.BarrierLambda.call_line_action
#print axioms ClangRepl.SetLambda.lambda_cross_ptu_crashes
#print axioms ClangRepl.SetLambda.functor_ok
#print axioms ClangRepl.SetLambda.lambda_same_ptu_ok
#print axioms ClangRepl.SetLambda.call_line_action
#print axioms ClangRepl.LambdaMapContainers.map_lambda_crashes
#print axioms ClangRepl.LambdaMapContainers.unordered_lambda_aborts
#print axioms ClangRepl.LambdaMapContainers.map_functor_ok
#print axioms ClangRepl.LambdaMapContainers.unordered_functor_ok
#print axioms ClangRepl.LambdaMapContainers.map_lambda_same_ptu_ok
#print axioms ClangRepl.LambdaMapContainers.unordered_lambda_same_ptu_ok
#print axioms ClangRepl.FsPathTemp.temp_path_missing
#print axioms ClangRepl.FsPathTemp.named_path_ok
#print axioms ClangRepl.FsPathTemp.file_size_temp_missing
#print axioms ClangRepl.FsPathTemp.file_size_named_ok
#print axioms ClangRepl.FsPathTemp.call_line_action
#print axioms ClangRepl.TemporaryFunction.lambda_temp_crashes
#print axioms ClangRepl.TemporaryFunction.free_temp_missing
#print axioms ClangRepl.TemporaryFunction.functor_temp_missing
#print axioms ClangRepl.TemporaryFunction.named_ok
#print axioms ClangRepl.TemporaryFunction.fnbody_ok
#print axioms ClangRepl.TemporaryFunction.call_line_action
#print axioms ClangRepl.UniquePtrTemp.temp_unique_missing
#print axioms ClangRepl.UniquePtrTemp.named_unique_ok
#print axioms ClangRepl.UniquePtrTemp.fnbody_ok
#print axioms ClangRepl.UniquePtrTemp.make_unique_missing
#print axioms ClangRepl.UniquePtrTemp.temp_array_missing
#print axioms ClangRepl.UniquePtrTemp.call_line_action
#print axioms ClangRepl.StdContainerTemp.temp_list_missing
#print axioms ClangRepl.StdContainerTemp.list_ok
#print axioms ClangRepl.StdContainerTemp.temp_deque_missing
#print axioms ClangRepl.StdContainerTemp.deque_ok
#print axioms ClangRepl.StdContainerTemp.temp_stack_missing
#print axioms ClangRepl.StdContainerTemp.stack_ok
#print axioms ClangRepl.StdContainerTemp.call_line_action
#print axioms ClangRepl.AnyTemp.temp_any_missing
#print axioms ClangRepl.AnyTemp.named_any_ok
#print axioms ClangRepl.AnyTemp.temp_weak_missing
#print axioms ClangRepl.AnyTemp.named_weak_ok
#print axioms ClangRepl.AnyTemp.temp_pmr_missing
#print axioms ClangRepl.AnyTemp.named_pmr_ok
#print axioms ClangRepl.AnyTemp.call_line_action
#print axioms ClangRepl.ForwardGlobalInit.forward_init_fails
#print axioms ClangRepl.ForwardGlobalInit.defined_before_ok
#print axioms ClangRepl.ForwardGlobalInit.later_definition_does_not_recover
#print axioms ClangRepl.ForwardGlobalInit.pointer_init_ok
#print axioms ClangRepl.ForwardGlobalInit.lazy_static_ok
#print axioms ClangRepl.ForwardGlobalInit.use_line_action
#print axioms ClangRepl.PragmaPack.line_werror_rejected
#print axioms ClangRepl.PragmaPack.line_warn_packed
#print axioms ClangRepl.PragmaPack.line_suppressed_packed
#print axioms ClangRepl.PragmaPack.same_line_ok
#print axioms ClangRepl.PragmaPack.native_ok
#print axioms ClangRepl.PragmaPack.werror_changes_result
#print axioms ClangRepl.PragmaPack.size_line_action
#print axioms ClangRepl.AnonymousNamespace.native_redefinition
#print axioms ClangRepl.AnonymousNamespace.repl_accepts_duplicate
#print axioms ClangRepl.AnonymousNamespace.native_x_ok
#print axioms ClangRepl.AnonymousNamespace.repl_x_ambiguous
#print axioms ClangRepl.AnonymousNamespace.repl_differs
#print axioms ClangRepl.AnonymousNamespace.different_names_ok
#print axioms ClangRepl.AnonymousNamespace.second_line_action
#print axioms ClangRepl.OutOfLineDtor.standalone_out_earlier_duplicate
#print axioms ClangRepl.OutOfLineDtor.standalone_out_later_value_no_dtor
#print axioms ClangRepl.OutOfLineDtor.standalone_same_ptu_ok
#print axioms ClangRepl.OutOfLineDtor.member_out_earlier_ok
#print axioms ClangRepl.OutOfLineDtor.inline_member_missing
#print axioms ClangRepl.OutOfLineDtor.named_ok
#print axioms ClangRepl.OutOfLineDtor.fnbody_ok
#print axioms ClangRepl.OutOfLineDtor.duplicate_differs
#print axioms ClangRepl.OutOfLineDtor.use_line_action
#print axioms ClangRepl.VirtualRTTI.out_of_line_earlier_duplicate
#print axioms ClangRepl.VirtualRTTI.inline_key_ok
#print axioms ClangRepl.VirtualRTTI.same_ptu_ok
#print axioms ClangRepl.VirtualRTTI.class_only_ok
#print axioms ClangRepl.VirtualRTTI.pointer_only_ok
#print axioms ClangRepl.VirtualRTTI.duplicate_differs
#print axioms ClangRepl.VirtualRTTI.native_ok
#print axioms ClangRepl.VirtualRTTI.object_line_action
#print axioms ClangRepl.VirtualKeyFunction.key_after_missing
#print axioms ClangRepl.VirtualKeyFunction.key_before_ok
#print axioms ClangRepl.VirtualKeyFunction.later_does_not_recover
#print axioms ClangRepl.VirtualKeyFunction.implicit_dtor_ok
#print axioms ClangRepl.VirtualKeyFunction.heap_after_missing
#print axioms ClangRepl.VirtualKeyFunction.native_ok
#print axioms ClangRepl.VirtualKeyFunction.use_line_action
#print axioms ClangRepl.VirtualRTTI.typeid_out_of_line_duplicate
#print axioms ClangRepl.VirtualRTTI.typeid_inline_ok
#print axioms ClangRepl.VirtualRTTI.typeid_same_ptu_ok
#print axioms ClangRepl.VirtualRTTI.typeid_duplicate_differs
#print axioms ClangRepl.VirtualRTTI.typeid_native_ok
#print axioms ClangRepl.VirtualRTTI.typeid_line_action
