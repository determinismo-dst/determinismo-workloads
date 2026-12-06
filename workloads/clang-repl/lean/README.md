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
  a release makes, and where.
- `Interp.parse_error_restores`, `undo_after_input`, `undo_after_blank`, `reject_poisons_next`,
  `statement_before_error_runs_later`: what a failed input leaves, what `Undo` takes away.
- `Print.longDouble_mismatched`, `print_bad_charPtr`, `print_nullptr`.
- `Session.undo_after_blank_line`, `stmt_before_error_runs_later`, `reject_fails_next`,
  `define_continuation`, `help_documented`, `lib_noarg_documented`, `bad_percent_documented`,
  `help_keeps_declarations`, beside `undo_documented` and `fail_documented` (the documented
  cases).

`Theorems.lean` lists all 716 with `#print axioms`: each rests on `propext`, `Quot.sound` and
`Classical.choice` at most; no `sorry`, no `native_decide`.

## Round 2

[REPORT-2.md](REPORT-2.md): C13, from the Lean-side session search. A failed input registers no
PTU, so `%undo` right after it removes the previous **successful** input; `printf` declared, a
failed `a`, `%undo`, then `printf(...)` is an undeclared identifier. The property is `undo-error`
in [ClangRepl/Props.lean](ClangRepl/Props.lean), the theorem is
`Session.undo_after_failed_input`, and `tests/undo-after-failed-input` is the real-service test.
C14 (`undo-pending`): `%undo` does not clear the statement a failed input already handed to
CodeGen; the next input runs it (`Session.undo_does_not_clear_pending`). [ClangRepl/Ptu.lean](ClangRepl/Ptu.lean)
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
- `core_define_does_not_relink`: the actual release `Core.cpp` `defineImpl` body (`GenJITCore`,
  214 functions with the DenseMap/vector/Error methods external) completes without a
  link/materialization call; proved with `native_decide` because the external-name string
  dispatch is not kernel-reducible;
- `gen_c98_full_no_rebind`: the full generated `JITDylib::defineImpl` (GenJIT) does not reach a
  link/materialization call for a later strong definition, and the generated JITLink one-shot
  model fixes the call slot at its first target, refuses a second link, and lets a later
  definition update only the symbol table (C98); all three JITLink one-shot steps are
  kernel-checked, the full GenJIT `defineImpl` term uses `native_decide`, and
  `reduced_define_does_not_relink` remains the kernel-checked ORC cross-check;
  `gen_c98_reduced_kernel` is the fully kernel-checked combination of the reduced ORC and
  JITLink one-shot models and is the C98 case theorem; `gen_c98_full_no_rebind` is the
  full-source supplementary theorem (native_decide); the hand `NewReplacement` model was removed;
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

`Diff/Seam.lean` connects the actual C13/C14 session states to those generated runs:
`c13_failed_input_added_no_ptu` (the failed input's concrete `iparse_error_ptus`),
`c13_generated_undo` (the generated `Undo(1)` leaves exactly the hand post-`%undo` PTUs),
`c14_hand_pending_kept` / `c14_hand_pending_still_A`, and `c14_generated_pending_kept` /
`c14_generated_undo`. C13 and C14 therefore hold about `Gen`, not only the hand replica.

`Diff/Reduced.lean` translates `ReducedDriver.cpp`, a reduced copy of the same loop (trim,
backslash continuation, `%` commands, `ParseAndExecute`) on char buffers, and proves by the kernel:

- `driver_blank`: a blank line becomes `ParseAndExecute("")`;
- `driver_undo`: `%undo` becomes `Interpreter::Undo(1)`;
- `driver_define_continuation`: `#define TWO \` and the next line become one input,
  `#define TWO \n2`.

It also proves `reduced_help`, `reduced_lib_noarg` and `reduced_bad_percent`, and
`reduced_refines_blank` / `reduced_refines_undo` / `reduced_refines_define`: the reduced driver's
log maps back to exactly `ClangRepl.actions` for the three scripts.

`Diff/Driver.lean` still runs the full translated `Gen.«main(int, const char **)»` on a line
script as `runScriptFull`, an executable cross-check; it is not used by a proof. Kernel reduction
over that `main` does not fit in memory, which is why the reduced translation carries the three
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
