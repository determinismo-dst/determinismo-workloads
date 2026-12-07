# Property catalog

The project's checked theorems, by area.  `lake env lean Theorems.lean` prints every entry with
its axioms; the expected axioms are only `propext`, `Classical.choice`, `Quot.sound`.

Current total: **1000 axiom checks** (118 cases, 64 distinct case theorems, 235 general laws).

## Driver and session

Hand model (`ClangRepl/Driver.lean`, `ClangRepl/Laws.lean`):

- `run_nil`, `run_act`, `run_cont`, `run_quit` — the loop's step/action cases;
- `step_quit`, `step_undo`, `step_help`, `step_lib_noarg` — command recognition;
- `actions_nil`, `actions_quit`, `actions_blank`, `actions_undo`;
- `Session.session_nil`, `Session.session_append`, `Session.outputs_nil`.

Generated loop (`Diff/DriverLaws.lean`, `Diff/ReplLoop.lean`):

- `repl_loop_nil`, `repl_loop_quit`, `repl_loop_quit_tail`, `repl_loop_one_quit`,
  `repl_loop_blank_quit`;
- `repl_loop_refines_blank`, `repl_loop_refines_undo`, `repl_loop_refines_define`.

## Runtime models (`Diff/RuntimeLaws.lean`)

- line editor: `run_nil`, `readLines_nil`, `step_text`, `step_ctrlC`, `step_ctrlU`,
  `step_quit`, `step_enter_blank`, `step_enter_nonempty`, `readLines_quit`,
  `readLines_text_enter`, `ctrlC_keeps`, `ctrlU_clears`, `run_append`;
- libc stdout: `flush_pending`, `flush_shown`, `flush_idem`, `exit_flush`, `effect_flush`,
  `value_effect_exit`, `effect_value_comm`, `flush_effect`;
- libc++abi: `evalInput_uncaught`, `evalInput_caught`, `evalInput_total`.

## Interpreter, PTUs, cleanup

`ClangRepl/Interp.lean`, `ClangRepl/Ptu.lean`, `ClangRepl/Laws.lean`:

- `parse_error_restores`, `parse_ok`, `wf_parseAndExecute_ok`;
- `parse_error_ptus`, `iparse_error_ptus`, `undo_one_ptus`, `undo_after_error_ptus`,
  `undo_ptus`, `undoN_ptus`;
- `parse_error_pending`, `iparse_error_pending`, `undo_pending`, `parseItems_pending_of_error`;
- `undo_zero`, `undo_too_many`, `undo_no_input`;
- `registerPTU_ptus`, `registerPTU_pending`, `registerPTU_lookup`, `registerPTU_errorOccurred`;
- `cleanUpPTU_lookup`, `cleanUpPTU_tus`, `cleanUpPTU_ptus`, `cleanUpPTU_lookup_idem`,
  `cleanUpPTU_pending`, `cleanUpPTU_errorOccurred`, `cleanUpPTU_inputCount`,
  `cleanUpPTU_nextTU`;
- `execute_ptus`, `execute_lookup`, `execute_pending`, `execute_tus`, `execute_inputCount`,
  `execute_nextTU`, `execute_initPTUSize`;
- `cleanUpPTU_trackers`, `cleanUpPTU_lastValue`;
- `empty_input_registers`, `undo_after_blank`.

Generated slices:

- `parse_error_registers_no_ptu`, `parse_ok_registers_ptu`;
- `gen_register_stores_pending`, `gen_execute_adds_pending`,
  `gen_execute_addModule_error_skips_ctors`, `gen_execute_addModule_ok_runs_ctors`.

## Value and lifetime

`ClangRepl/Value.lean`:

- `Inv` preservation: `inv_empty`, `inv_create`, `inv_copy_into`, `inv_transfer`,
  `inv_release_drop`, `inv_set_plain`, `inv_step`;
- ownership/liveness: `owned_live`, `owners_pos`, `owners_two`, `owners_retain`,
  `owners_release`, `retain_live`, `release_live`;
- structural: `step_slots_length`, `run_slots_length`, `step_heap_length`,
  `step_heap_length_ge`, `run_heap_length_ge`, `run_heap_length_le`,
  `step_events_append`, `run_events_append`;
- global soundness: `refcount_sound` (all sequences without self copy-assignment),
  `refcount_sound_or_self_copy` (all sequences, with the self copy-assignment boundary),
  `self_copy_assign_uaf`, `self_copy_assign_breaks_inv`;
- destructor behavior: `dtorEvents_noUAF`, `dtorEvents_none`, `dtorEvents_not_alive`,
  `dtorEvents_length`, `dtorEvents_get`, `dtorEvents_eq_map_range`, `object_destroyed`,
  `empty_class_not_destroyed`, `canary_object_not_destroyed`.

Generated `Value` code (`Diff/Value.lean`, `Diff/Theorems.lean`):

- the translated operations and the `value-diff` comparison over 168,420 sequences of length
  four and the first 1,000,000 of length five (executable cross-check);
- `eval_block_scopes`, `eval_load_scopes`, `eval_load_int4_scopes`, `eval_load_ptr_scopes`,
  `eval_load_bool_scopes`, `eval_map_scopes`, `eval_toInt_scopes`,
  `eval_toInt_match_scopes`, `eval_int_toInt_scopes` — scope-frame laws for
  `Cpp.block` and `Val.toInt`;
- scope/wrapper building blocks `eval_setCells_scopes`, `eval_store_int4_scopes`,
  `eval_free_ptr_zero_scopes`, `eval_body_ok`, `eval_scope_ok`;
- `run_isAlive_64`, `run_getPayload2_63`, `run_ext_63` fuel-step equations;
- `getD_singleton_val`, `list_getD_singleton` — the generated pointer argument;
- `eval_isAlive_inner` — the memcmp/valEq inner body of generated `IsAlive`;
- `eval_isAlive` — the full generated `IsAlive` through the outer `Cpp.body`/scope wrappers;
- `memcmp_go_eq`, `eval_memcmp_eq`, `eval_memcmp_eq_record` — `memcmp` of equal known bytes is
  zero;
- `eval_isAlive_false_inner`, `eval_isAlive_false` — the full generated `IsAlive` when the
  payload's first eight bytes equal the canary;
- `run_ext_succ`, `run_getPayload2_succ`, `run_isAlive_succ`, `eval_memcmp_ext_gen`,
  `eval_memcmp_ext_gen_scope`, `eval_memcmp_ext_gen_record`, `eval_isAlive_false_inner_gen`,
  `eval_isAlive_false_gen` — the same at arbitrary call depth;
- `eval_load_ptrCells` — a generated `.ptr` load from the eight pointer fragments;
- `eval_free_ptr_zero_live` — the generated `free` of a live non-null block start;
- `eval_release_one_no_dtor` — the full generated `Release` at `RefCnt = 1` when the destructor
  is null: decrement, null check, `deleteBlock`, and the freed world;
- `eval_release_one_dead` — the same last release with a non-null destructor but a payload
  whose first eight bytes equal the canary, so the generated `IsAlive` skips the destructor loop;
- `eval_alloc`, `eval_local`, `eval_scope_ok_cleanups`, `eval_runCleanups_free` — allocation,
  local-construction, non-empty scope cleanup, and the generated free cleanup;
- `idxCells`, `idxBlock`, `idxCells_size`, `idxCells_extract`, `idxCells_succ` — the generated
  eight-byte loop index block and its cells;
- `dtorEvent`, `truthy_ofBool`, `run_getPayload_succ`, `eval_dtor_loop_cond`,
  `eval_dtor_loop_body`, `eval_dtor_loop_inc` — the generated destructor loop condition, body
  (getPayload, index-times-stride address, JIT dtor event), and increment;
- `eval_dtor_loop_cond_truthy`, `eval_dtor_loop_cond_true`, `eval_dtor_loop_cond_false`,
  `loopEvents_succ`, `eval_dtor_loop_trace` — the traced loop: `n` iterations under
  `eval_loop_trace_fuel`, with the index block and the `dtor` event trace updated at each step;
- `decode_intCells8`, `wrap8_false_eq`, `eval_load_int8`, `eval_store_int8_base` — the generated
  eight-byte integer load/store at arbitrary offsets;
- `eval_getPayload_body` — the generated `getPayload()` returning `this + 32`;
- `eval_strLit_cached` — a cached string-literal global;
- `eval_ext_dtor`, `eval_callPtr_jitDtor` — the external JIT destructor call, recording its
  `dtor` event with the destructor number and payload address;
- `eval_gl14_cached_record`, `eval_memcmp_ext_direct_record`, `eval_memcmp_first_diff_record` —
  the exact-record-literal forms used by `eval_isAlive`;
- `eval_memcmp_ext`, `eval_memcmp_ext_direct`, `eval_memcmp_ext_scope`, `world_scopes2`,
  `world_scopes`, `world_scopes_self` — external memcmp and the
  record-literal/scope-update normalization;
- `eval_gl14_cached_scope`, `eval_memcmp_first_diff_scope` — scope-framed canary/memcmp lemmas;
- `eval_getPayload2_body`, `eval_gl14_cached`, `extract_cons`, `eval_memcmp_first_diff`,
  `eval_body_ret_scope`, `eval_scope_ret_scope` —
  first-byte memcmp and `.ret` wrapper building blocks for `IsAlive`;
- `eval_release_gt_one` — the actual generated `ValueStorage::Release` on a live block with
  `RefCnt > 1`: decrements the 4-byte refcount and returns the explicit `releaseGtOneWorld`;
  side condition `hglobals`: the assert's string literal is already cached, otherwise the
  generated `strLit` allocates and changes the world;
- `SimFull` (refcount/freed/dtor/event layer) and the generated `Release`-on-freed fault lemmas
  `eval_release_freed_fault`, `simFull_release_fault_of_freed`; the symbolic live-block
  releases with no destructor or an untouched payload (`eval_release_one_no_dtor`,
  `eval_release_one_dead`); the traced live destructor loop is checked separately
  (`eval_dtor_loop_trace`), while its scope/cleanup composition and clear/destroy are still open;
- `SimCore` and the construct success/no-fault proof: `op_construct_success`,
  `op_construct_success_frame`, `op_construct_simCore` (no run hypothesis), plus
  `step_construct_slots`, `step_construct_slot`, `step_construct_heap_length`;
  the remaining operation/refcount/event layers are still open;
- the simulation relation `Sim` (the propositional form of `compare`) and initial-state checks
  `sim_start_zero`, `sim_start_one`, `sim_start_two`, `sim_initial`;
- `well_formed_create`, `well_formed_construct`, `out_of_range_construct_not_well_formed` —
  the executable `WellFormedOp` predicate for bounds and element counts;
- `value_diff_out_of_range_construct` — the raw `Op` model is **not** refined for every value:
  out-of-range `construct` is a hand no-op but a generated fault, so the general transfer needs
  a well-formedness condition;
- `value_diff_release_one_no_dtor`, `value_diff_release_one_dtor`,
  `value_diff_release_three_dtor` — the generated/hand agreement for the `RefCnt = 1`
  last-release path, without a destructor and with one or three destructor events;
- kernel-checked canonical agreement: `value_diff_nil`, `value_diff_create_destroy`,
  `value_diff_copy_destroy`, `value_diff_small_array`, `value_diff_self_copy_assign`,
  `value_diff_move_destroy`, `value_diff_clear`, `value_diff_copy_assign`,
  `value_diff_move_assign`, `value_diff_builtin_clear`;
- the generated concrete lifetime/destructor theorems listed in `Diff/Theorems.lean`.

## Printer

`Diff/Print.lean`:

- `gen_charPtr_null`, `gen_charPtr_bad`, `gen_charPtr_bad_fault`;
- `gen_charPtr_hello`, `gen_charPtr_empty` — valid C strings print in quotes;
- `gen_valueData_int_one`, `gen_valueData_int_neg`, `gen_valueData_bool_true`,
  `gen_valueData_bool_false`, `gen_valueData_char_newline`, `gen_valueData_char_A`,
  `gen_valueData_char_quote`, `gen_valueData_char_backslash`, `gen_valueData_nullptr`;
- `gen_value_print_int`, `gen_value_print_char`, `gen_value_print_atomic`,
  `gen_value_print_bitint`, `gen_value_print_complex`, `gen_value_print_vector`;
- `printfPipeOrdered_spec`, `gen_printf_pipe_order`, `gen_value_print_five`.

## JIT / ORC / JITLink

- `gen_addModule_creates_main_rt` — every `addModule` creates a tracker on the main JITDylib;
- `core_define_does_not_relink` — a later strong definition does not re-enter the linker;
- `jitlink_real_applyFixup_pointer64`, `jitlink_real_phase3_one_shot`,
  `gen_c98_kernel` — the real JITLink fixup/one-shot ownership path;
- `gen_c24_undo_reuses_code`, `gen_c23_thread_reuses_code` — generated executor reuse;
- `gen_jit_lookup_clobbers_state` — generated per-PTU `addModule` clears `dlerror` / sets
  `errno`.

## Cases

`tests/cases.py` has 118 entries, every one mapped to a `Diff.*` theorem.  The
`tests/audit_theorems.py` check enforces that each referenced theorem is in both theorem lists
and that no case uses a hand `ClangRepl.*` theorem.  The real-binary harness is
`tests/run.py`; `tests/results.json` records the latest run.
