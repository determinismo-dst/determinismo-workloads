# A Lean replica of clang-repl

clang-repl (llvm-project's C++ interpreter: `clang/tools/clang-repl` over `clang/lib/Interpreter`)
replicated in Lean 4 from its source at `llvmorg-23.1.0` (ea7d852a70e8), the Clang jank pins. It
covers the REPL's line loop, the interpreter's incremental parsing, partial translation units,
execution and `%undo`, the `Value` class's reference-counted storage, and value printing. Clang's
parser and Sema are not replicated: what they make of an input is an oracle (`Interp.Item`).
Searched with determinismo's Lean library (`sdk/lean`, pinned in `lakefile.toml`).

How rounds are run and findings confirmed: [METHODOLOGY.md](../../../METHODOLOGY.md).

## Round 1

Twelve predictions, each a test that asserts the documented result. Eleven run on the release
clang-repl 23.1.0 (Linux x86-64): ten confirmed as predicted, one (nullptr) failed another way and
the replica was corrected to it. The twelfth (a `Value` copy-assigned to itself) is a library test.
[REPORT.md](REPORT.md) has each case, its property and source, its code path and what was seen;
[REPROS.md](REPROS.md) the findings by kind, with their tracker lines.

| Module | What it replicates | Theorems |
|---|---|---|
| `ClangRepl/Driver.lean` | ClangRepl.cpp 370-422: trimming, `\` continuation, `%` commands | 8 |
| `ClangRepl/Interp.lean` | Interpreter.cpp, IncrementalParser.cpp, IncrementalAction.cpp, OrcIncrementalExecutor.cpp: parse, CleanUpPTU, RegisterPTU, Execute, Undo | 25 |
| `ClangRepl/Value.lean` | Value.cpp: `ValueStorage` (canary, `Retain`, `Release`), `Value`'s copies, moves, `clear`, the storage `Value(In, Ty)` makes | 42 |
| `ClangRepl/Print.lean` | InterpreterValuePrinter.cpp `ValueDataToString`, `formatFloating`, `CharPtrToString`; Value.cpp `print` | 14 |
| `ClangRepl/Session.lean` | the three together, with an oracle for the searched inputs | 7 |
| `ClangRepl/Props.lean` | four properties, each quoting its documentation, and the searches | |

The main ones:

- `Value.refcount_sound`: from no values, after any sequence of creations, constructions, copies,
  moves, assignments, clears and destructions without a self copy-assignment, every live storage's
  count is the number of values that own it, a storage is freed exactly when its last owner lets
  go, and no `Retain` or `Release` touches freed storage. `self_copy_assign_uaf`: a self
  copy-assignment of a sole owner is a use after free.
- `Value.empty_class_not_destroyed`, `canary_object_not_destroyed`, `small_array_wrong_offsets`,
  `small_array_second_reads_canary`, `dtorEvents_small`, `storageOf_array2`: which destructor calls
  a release makes, and where. The translated-value counterparts are the `Diff.gen_*` theorems in
  `Diff/Theorems.lean`, including `gen_two_dimensional_array_not_destroyed` (a null `DtorF` for
  the 2-D array lets the generated `Release` run without calling a destructor).
- `Interp.parse_error_restores`, `undo_after_input`, `undo_after_blank`, `reject_poisons_next`,
  `statement_before_error_runs_later`: what a failed input leaves, what `Undo` takes away.
- `Print.longDouble_mismatched`, `print_bad_charPtr`, `print_nullptr`.
- `Session.undo_after_blank_line`, `stmt_before_error_runs_later`, `reject_fails_next`,
  `define_continuation`, `help_documented`, `lib_noarg_documented`, `bad_percent_documented`,
  `help_keeps_declarations`, beside `undo_documented` and `fail_documented` (the documented
  cases).

`Theorems.lean` lists all 1001 with `#print axioms` (the hand replica, every `Diff.*` theorem
referenced by `tests/cases.py`, and the general law modules): each rests on `propext`,
`Quot.sound` and `Classical.choice` at most; no `sorry`, no `native_decide`.

The full property catalog is [PROPERTIES.md](PROPERTIES.md); `tests/audit_properties.py` runs the
consolidated audit and rejects any non-standard axiom. The general laws are in
`ClangRepl/Laws.lean` (driver `run`/`step`, `Undo(0)`, too-many-undo,
`RegisterPTU`, idempotent `CleanUpPTU`), `Diff/DriverLaws.lean` (the generated loop's `nil`,
`%quit`, `%quit` with tail, one-input-then-quit, blank), and `Diff/RuntimeLaws.lean` (line
editor, libc stdout, libc++abi termination).

## Round 2

[REPORT-2.md](REPORT-2.md): C13, from the Lean-side session search. A failed input registers no
PTU, so `%undo` right after it removes the previous **successful** input; `printf` declared, a
failed `a`, `%undo`, then `printf(...)` is an undeclared identifier. The property is `undo-error`
in [ClangRepl/Props.lean](ClangRepl/Props.lean), the hand theorem is
`Session.undo_after_failed_input`, the generated case theorem is
`Diff.gen_c13_undo_after_failed_input`, and `tests/undo-after-failed-input` is the real-service
test. C14 (`undo-pending`): `%undo` does not clear the statement a failed input already handed to
CodeGen; the next input runs it (hand `Session.undo_does_not_clear_pending`, generated
`Diff.gen_c14_undo_does_not_clear_pending`). [ClangRepl/Ptu.lean](ClangRepl/Ptu.lean)
proves the general mechanism: `parse_error_ptus`/`iparse_error_ptus` (no PTU on failure),
`undo_after_error_ptus` (C13 for every failed input), `undoN_ptus`/`undo_ptus` (Undo(n) removes
exactly the last n PTUs, for every n), and `undo_pending` (C14's pending).

## The C++ itself, translated

[`../cpp2lean`](../cpp2lean/README.md) translates clang-repl's C++ to Lean mechanically: all of
its own code and every standard-library and LLVM header function it reaches (4,946 functions,
`Gen/`), over a runtime with a byte-level heap (`Cpp/Rt.lean`). `Diff/Value.lean` runs the hand
replica's `Value` operations on the translated Value.cpp and compares the states after every
operation: they agree on all 168,420 sequences of up to four operations
(`results-value-diff.txt`). `Diff/Theorems.lean` proves the concrete `Value` theorems again about
the translated code, by the kernel.

`Diff/Print.lean` does the same for the printer: it models the calls `InterpreterValuePrinter.cpp`
makes outside the translated code (libc's `__builtin_strlen`, libstdc++'s `std::string` growth, and
the Clang type queries for one fake `std::nullptr_t`), and proves about the generated code:

- `gen_charPtr_null`: on a null pointer, `CharPtrToString` constructs `"0"`;
- `gen_charPtr_bad_fault`: on the address `1` it stops at the first read (`load: null or integer
  address 1`), the translated form of C6's crash;
- `gen_valueData_char_newline`: `ValueDataToString` on a `Char_S` value emits the raw
  newline between quotes; `gen_value_print_char` is the full translated `Value::print` line,
  `(char) '\n'\n` (C104). The earlier hand `CharPrint` model was removed in favor of these
  generated theorems;
- `gen_setValue_wchar`/`char16`/`char32`/`char8`/`int128`/`fp16`: the generated
  `__clang_Interpreter_SetValueNoAlloc` switch's default `llvm_unreachable` for the C15/C37
  missing kinds; the hand crash theorems were removed;
- `gen_cleanup_function_erases` / `gen_cleanup_prior_keeps`: the generated `CleanUpPTU` all-current
  branch erases the lookup key through `KeysToErase`/`DenseMap::erase`, while a prior-PTU entry
  keeps it (C97); the hand `FunctionRedefLoss` model was removed;
- `core_define_does_not_relink` / `gen_c98_kernel`: the actual release `Core.cpp` `defineImpl`
  body (`GenJITCore`, 214 functions, containers external) completes without a link/materialization
  call (C98); the actual JITLink `linkPhase3` (`GenJITLink`) runs the actual
  `MachOJITLinker_x86_64::fixUpBlocks`/`x86_64::applyFixup` once, writes the Pointer64 call slot
  at 0x1000, and the `unique_ptr` ownership transfer plus phase-4 destruction leave the pre-link
  graph handle, the `Self` handle, and the linker's graph member null, so no graph remains to
  relink; exact-name external dispatch makes the Core body kernel-reducible, and the whole C98
  case is kernel-checked; the reduced `JITLinkOneShot` gate was removed; the hand
  `NewReplacement` model was removed;
- `gen_addModule_creates_main_rt`: the generated `OrcIncrementalExecutor::addModule` creates the
  resource tracker on `getMainJITDylib()` and passes it to `addIRModule` (C98); the ORC lazy-stub
  patch itself is an external JIT boundary;
- `gen_cleanup_mixed_removes_int` / `gen_failed_int_redef_changes_resolution`: the generated
  `CleanUpPTU` mixed lookup branch removes the current-PTU `f(int)` redeclaration and keeps
  `f(double)` on a fake map; the surviving lookup resolves `f(1)` to 2 (C106); the hand
  `OverloadRedefLoss` model was removed;
- `gen_float16_bfloat16_silent`: the generated `ConvertQualTypeToKind` maps `_Float16`/`__bf16`
  to `K_Unspecified` and the generated `Value::print` returns silently for an invalid value (C17);
  the binary's unchecked `SetValueNoAlloc` jump table indexes past its 48 entries for 501/502;
  the hand `print_half_silent` theorem was removed;
- `gen_longDouble_integral_format` / `gen_longDouble_tau_format`: the generated long-double
  `formatFloating` lambda selects `%.1f` (no `L`) for `1.0L`, and `%#.12Lg` (with `L`) for tau;
  the hand `longDouble_mismatched`/`longDouble_ok` theorems were removed. The exact 23.1.0
  x86_64 REPL reproduces `(long double) 0.0L` (C5 CONFIRMED); the arm64 suite remains NOT
  REPRODUCED because `long double` is binary64;
- `gen_value_print_atomic`, `gen_value_print_bitint`, `gen_value_print_complex`,
  `gen_value_print_vector`: the generated object/address fallback (C25/C33/C38/C39); the hand
  `*_prints_address`/`print_atomic`/`print_complex`/`print_vector`/`print_bitInt_one` theorems
  were removed;
- `gen_valueData_nullptr`: `ValueDataToString` on a `std::nullptr_t` returns
  `{ error: unknown builtin type '505 '}`: the builtin switch runs before the `nullptr` branch,
  as C7 predicts;
- `gen_valueData_int_one`, `gen_valueData_int_neg`, `gen_valueData_bool_true` and
  `gen_valueData_bool_false`: the translated printer on `int` and `bool` values (`"1"`, `"-7"`,
  `"true"`, `"false"`), through the translated `raw_string_ostream` and `std::string` code;
- `gen_value_print_int`: the documented example, `(int) 1` and its newline, from the translated
  `Value::print`/`printType`/`printData` and `ValueDataToString` (only Clang's type printer,
  `ValueTypeToString`, is modeled, as `"int"`);
- `gen_effectivePTUSize_empty`: the translated `Interpreter::getEffectivePTUSize` on a zeroed
  interpreter is `0` (the first `Interpreter.cpp` check).

Each is checked by the kernel (`decide +kernel`), like the `Value` theorems.

`Diff/Undo.lean` runs the translated `Interpreter::Undo` on a fake interpreter whose
`std::list<PartialTranslationUnit>` is a real libstdc++ list in the byte heap; only `_M_unhook`,
`CleanUpPTU`, `StringError`'s constructor and allocation are modeled. Kernel-checked:
`gen_undo_empty_error` and `gen_undo_prelude_only_error` (the “No input left to undo” errors),
`gen_undo_one_pops` / `gen_undo_two_pops_last` (it pops exactly the last PTU),
`gen_undo_user_one_of_two` (C13's `[prelude, printf]` list), `gen_undo_too_many_keeps_list`,
`gen_undo_zero_noop`, `gen_undo_twice_empties` / `gen_undo_third_errors` (repeated undo),
`gen_undo_exec_one_pops` / `gen_undo_exec_two_pops_last` (the executor's `removeModule` path, which
real clang-repl takes) and `gen_undo_exec_remove_error_keeps_list` (an error from `removeModule`
returns before `pop_back`), and `gen_undo_keeps_pending` (a failed input's pending-module marker
survives `Undo`).

`Diff/AtExit.lean` extends the generated Undo/executor harness with the actual `LLJIT.cpp`
`registerAtExitHelper`/`runAtExitsHelper`: after `Undo(1)` removes the PTU's module, the
registration survives and the generated teardown helper calls the removed destructor (`0x9000`);
`gen_c20_undo_leaves_dangling_destructor` is C20's scalar proof, and
`gen_c20_array_dangling_destructor` / `gen_c20_virtual_dangling_destructor` /
`gen_c20_static_local_dangling_destructor` cover two array element registrations and the
virtual/static-local forms. `gen_c22_undo_dangles_atexit` does the same for `atexit(f)`: after the
undo, a later value PTU reuses the address with its `__stmts__` wrapper, and the generated
teardown helper reaches the generated `Value::Value` constructor on the destroyed interpreter and
faults in the value printer; without the value-printer reuse, teardown is harmless.
`gen_c27_exit_skips_atexit` proves the contrasting termination paths: `%quit`/EOF reaches the
generated `runAtExitsHelper` and calls the registered handler, while a libc `exit()` from JIT code
is the explicit external boundary that never reaches the destructor, leaving the handler pending.
`gen_c24_undo_reuses_code` runs the generated `OrcIncrementalExecutor::removeModule`/`addModule`:
after `%undo`, a saved `gp` still points at the mapped `f` block and returns 42; when the next PTU's
code is materialized into the reused block, the same `gp` call silently returns the new code's
word. Without `%undo` the block stays live, the next module gets a different one, and `gp` still
returns 42.

The materialization-error family (C21's emulated TLS, the consteval symbol errors, C43/C44, the
`temp-*`/`temporary-*` helper cases, a forward-declared global initializer, file-scope asm, a
global object whose vtable is missing, and the duplicate-definition cases) shares
`Diff.gen_parseAndExecute_addModule_error`: the
generated `Interpreter::Execute` returns the executor's `addModule` error before `runCtors`, and
the generated `Interpreter::ParseAndExecute` returns it before touching the caller's `Value`, so
the value line is lost. The missing-symbol or duplicate-definition list printed by the binary is
the external JIT boundary; each case's control exercises the working form.

`gen_visitBuiltin_void_drops_expr` (C96) runs the generated
`InterfaceKindVisitor::VisitBuiltinType`: a `void` builtin type returns `NoAlloc` without
appending the expression to `Args`, while the `float` control appends it.

`gen_ifSemi_passes_nonExpr` (C99) runs the generated
`InProcessPrintingASTConsumer::HandleTopLevelDecl`: a semi-missing `TopLevelStmtDecl` whose
statement is an `IfStmt` is cast to `Expr` and passed to `convertExprToValue`, the SIGSEGV point;
the semicolon control skips the conversion.

`gen_getSourceRange_null_statement` (C28/C67) runs the extracted `Decl.cpp:5883-5885`
`TopLevelStmtDecl::getSourceRange`: a null `Statement` is loaded and passed to
`Stmt::getEndLoc`, the SIGSEGV point; the valid statement is the control. The parser/Sema fact
that a top-level `return` (or a deprecation diagnostic before the statement is attached) leaves
`Statement` null is the external front-end premise.

`gen_compound_body_repl_end_hangs` and `gen_inner_namespace_repl_end_hangs` (C26) run the
extracted `Parser::ParseCompoundStatementBody` and `Parser::ParseInnerNamespace` loops: at the
incremental end token neither `}` nor `eof` is seen and the callee does not consume, so the
generated loop exhausts its fuel; a closed-brace token returns.

`gen_member_spec_repl_end_hangs` (C26) is the same for the reduced member-specification loop from
`ParseCXXMemberSpecification` (`ParseDeclCXX.cpp:3689-3701` copied into `GenMemberLoop`); the full
function's kernel reduction was too large, so the loop-only slice carries it.

`gen_forRedeclaration_null_context` (C29) runs the extracted `Sema::PopDeclContext` and
`Sema::forRedeclarationInCurContext`: a popped context whose lexical parent is null is
dereferenced by `cast<Decl>(CurContext)`, while a real parent returns
`ForExternalRedeclaration`.

`gen_deferred_print_reads_destroyed` (C42) runs the translated `CharPtrToString` on the same
buffer before and after the temporary's destruction model overwrites `hello` with `Xello`: the
printer reads the stale bytes, so the deferred dump is `"Xello"`, while the live control prints
`"hello"`.

`gen_section_prot_custom_text_rw` (C35) runs the reduced generated permission choice from
`MachOLinkGraphBuilder::addSection`: default text with `S_ATTR_PURE_INSTRUCTIONS` is RX (5), while a
custom `__TEXT` section with `S_REGULAR` flags is RW (3), which is the SIGBUS.

`gen_ctor_priority_per_ptu` (C68) runs the generated `Interpreter::Execute` once per constructor
PTU: the generated `runCtors` call happens after each `addModule`, so separate PTUs run `c3` then
`c2`; one PTU with both constructors runs its (priority-sorted) list once, `c2` then `c3`.

`gen_cleanup_erases_failed_tu_key` (C62) runs the reduced generated `CleanUpPTU` lookup loop: a
key whose only declaration belongs to the failed TU is erased, while a key owned by an earlier TU
survives.

`gen_module_decl_rejected_in_ptu` (C30) runs the reduced generated include-stack/module-decl
check: entering an incremental input with a current lexer pushes the stack and rejects the module
declaration; an empty main-file stack accepts it.

`gen_pragma_pack_werror_rejected` (C56) runs the reduced generated unterminated-pack stack walk: a
leftover `align/pack` entry warns at the PTU boundary, `-Werror` promotes it to rejection, and an
empty stack or warning-only policy does not reject.

`gen_pragma_attribute_unterminated` (C75) runs the reduced generated
`DiagnoseUnterminatedPragmaAttribute`: a leftover `#pragma clang attribute push` region is
rejected at the PTU boundary, while a balanced same-line region is not.

`gen_anon_namespace_fresh_tu` (C57) runs the reduced generated anonymous-namespace identity
branch: a fresh TU creates a new anonymous namespace, while a TU that already has one reuses it.

`gen_genModule_null_release` (C36/C100) runs the generated `IncrementalAction::GenModule` with a
null `CodeGenerator::ReleaseModule` result: it calls `M->getContext()` on the null module and
faults, matching the real `GenModule+172` crash for invalid `ifunc` and weak aliases.

`gen_tentative_definition_emitted_per_ptu` (C64) runs the reduced generated
`EmitTentativeDefinition` branch: a fresh PTU module emits its zero-initialized tentative
definition, an existing definition stops it, and an unreferenced one is deferred.

`gen_static_internal_linkage` (C63) runs the reduced generated linkage branch: an internal
declaration maps to `InternalLinkage` (a fresh copy in each PTU's module), while an external one
maps to `ExternalLinkage`.

`gen_lambda_type_internal_linkage` (C34/C45/C46) runs the reduced generated lambda-linkage
branch: a top-level lambda with no mangling number is internal (fresh per PTU), while a numbered
lambda or a named functor is external/shared. The fresh internal object also explains the zeroed
dynamic init-capture on the direct top-level call.

`gen_mangle_anon_non_tag_crash` (C16) runs the reduced generated anonymous-entity mangling branch:
a real tag declaration reaches the typedef fallback, while the non-tag immediate-lambda declaration
follows the unchecked cast and typedef dereference and faults.

`gen_mangle_source_null_identifier` (C41) runs the reduced generated `mangleSourceName`: a valid
identifier is mangled, while the member-template top-level lambda's null identifier faults.

`gen_mangle_source_bad_identifier` (C51/C103) runs the same generated `mangleSourceName` on an
invalid non-null identifier pointer, the shape seen for the lambda temporary's mangled name.

`gen_jit_lookup_clobbers_state` (C69/C70) runs the generated `Interpreter::Execute` once per PTU:
the next PTU's generated `addModule` step clears `dlerror` and sets `errno` before the read.

`gen_printf_pipe_order` (C18) takes the line from the generated `Value::print` itself
(`gen_value_print_five`) and feeds it through the shared libc stdout model in
`Diff/RuntimeModels.lean`: the immediate value line comes before buffered `init`, and `fflush`
restores execution order.

`gen_c23_thread_reuses_code` (C23) extends the generated executor reuse proof to a detached
thread's PC: after `%undo`, the next PTU's code is materialized at that address, so the thread's
next fetch sees the reused code; without undo the block is still live.

`gen_uncaught_throw_terminates` (C19) runs the generated `Interpreter::Execute`; the `runCtors`
step consults the shared libc++abi model in `Diff/RuntimeModels.lean`, so the uncaught throw
terminates while the try/catch input completes.

`gen_ctrl_c_keeps_line` (C105) composes the shared line-editor model in `Diff/RuntimeModels.lean`
with the generated driver loop: Ctrl-C keeps `123`, so Enter reaches `ParseAndExecute`; Ctrl-U
returns no line.

`gen_braced_return_falls_through` (C28 braced control) runs the reduced generated no-function
return bail: a top-level braced `return` is dropped and the following write runs, while a function
return stops.

`Diff/InterpParse.lean` runs the extracted `Interpreter.cpp:565-571` error branch
(`GenInterpParse`): a failed `IncrementalParser::Parse` returns before `RegisterPTU`
(`parse_error_registers_no_ptu`), with the successful control `parse_ok_registers_ptu`.

`Diff/Seam.lean` connects the actual C13/C14 session states to those generated runs:
`c13_failed_input_added_no_ptu` (the failed input's concrete `iparse_error_ptus`),
`c13_generated_undo` (the generated `Undo(1)` leaves exactly the hand post-`%undo` PTUs),
`c14_hand_pending_kept` / `c14_hand_pending_still_A`, and `c14_generated_pending_kept` /
`c14_generated_undo`. The case theorems are now `gen_c13_undo_after_failed_input` (the generated
parse error branch plus the generated `Undo` result) and `gen_c14_undo_does_not_clear_pending`
(the generated parse error branch plus the generated `Undo` leaving the pending marker). The
blank-line case is `gen_undo_after_blank_line`: `repl_loop_blank` (the actual loop turns the blank
line into `ParseAndExecute("")`), `repl_loop_blank_undo` (the case's full action sequence),
`parse_ok_registers_ptu` (the successful parse registers a PTU), and the generated
`Interpreter::Undo(1)` removing that blank PTU while leaving `int a = 1`'s. C2's pending-module
case is `gen_statement_before_error_runs_later`: `Diff/InterpParse.lean` proves the failed parse
does not call `RegisterPTU`, and `Diff/Pending.lean` proves the generated
`GenModule`/`RegisterPTU`/`Interpreter::Execute` path releases the pending CodeGen module and
hands it to the executor. The rejected-value case is `gen_rejected_value_fails_next_input`:
`Diff/Reject.lean` runs the generated `InProcessPrintingASTConsumer::HandleTopLevelDecl`, which
returns `false` when `convertExprToValue` fails and returns `true` without handling the next
declaration once the diagnostic error is set. `Diff/ParseWrap.lean` runs the extracted
`IncrementalParser::ParseOrWrapTopLevelDecl` slice: the next input's `hasErrorOccurred` branch
calls `CleanUpPTU`, resets the diagnostics, and returns "Parsing failed." (`pw_next_diag_error`),
while the control after the reset returns a TU (`pw_after_reset_ok`). C13, C14, C1, C2 and the
rejected-value case therefore hold about `Gen`/`GenInterpParse`/`GenReplLoop`/`GenParseWrap`, not
only the hand replica.

`Diff/ReplLoop.lean` runs the translation of `cpp2lean/slices/ReplLoopSlice.cpp`, which is
extracted mechanically from the actual `ClangRepl.cpp` lines 373-422 (the `std::string Input;`
declaration and the interactive loop). The line editor, interpreter, and libstdc++
`std::string`/`std::optional` operations are explicit external models; `llvm::StringRef` is
translated from LLVM's headers. It proves by the kernel:

- `driver_blank`: a blank line becomes `ParseAndExecute("")`;
- `driver_undo`: `%undo` becomes `Interpreter::Undo(1)`;
- `driver_define_continuation`: `#define TWO \` and the next line become one input,
  `#define TWO \n2`.

It also proves `driver_help`, `driver_lib_noarg` and `driver_bad_percent`, and
`driver_refines_blank` / `driver_refines_undo` / `driver_refines_define`: the actual loop's log
maps back to exactly `ClangRepl.actions` for the three scripts.

`Diff/Driver.lean` still runs the full translated `Gen.«main(int, const char **)»` on a line
script as `runScriptFull`, an executable cross-check; it is not used by a proof. Kernel reduction
over that `main` does not fit in memory, which is why the function-level slice carries the
theorems. No `native_decide` is used anywhere in the Lean sources.

## Running it

    lake build                          # the replica, the proofs, the search runner
    ./.lake/build/bin/clang-repl-model  # the searches (results-search.txt)
    lake env lean Theorems.lean         # every theorem's axioms
    lake build Gen Diff value-diff      # the translated C++ (several minutes), its theorems
    ./.lake/build/bin/value-diff 4      # hand replica against translated Value.cpp

The tests, on a clang-repl binary (a release's `bin/clang-repl`, with its `lib/clang/23/include`
beside it):

    python3 ../tests/run.py /path/to/bin/clang-repl

`../tests/self_assign.cpp` is the library test; REPORT.md says how it is built and run.
