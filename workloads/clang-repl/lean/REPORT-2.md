# clang-repl, round 2: a failed input and `%undo`

Round 1's twelve findings are in [REPORT.md](REPORT.md). This round is the first from the
Lean-side search of the session model with the property `undo-error`.

## C13: `%undo` after a failed input removes the previous successful input

`ClangRepl.rst`: "The ``%undo`` command undoes the previous input." A failed input runs nothing
and registers no `PartialTranslationUnit`: `ParseOrWrapTopLevelDecl` returns on the error path
(IncrementalParser.cpp 87-93) before `RegisterPTU` (261-281). `Interpreter::Undo` (Interpreter.cpp
667-691) pops the last PTU, so it removes the last **successful** input instead of the failed one.

```
P
a
%undo
printf("still here\n");
```

`P` is `extern "C" int printf(const char *, ...);`.

Seen on 23.1.0 (native source build, macOS arm64; Linux release not re-run for this round):

```
error: use of undeclared identifier 'a'
error: Parsing failed.
error: use of undeclared identifier 'printf'
error: Parsing failed.
```

Expected: `printf` is still declared and the last line prints `still here` (the control, with
`int x = 1;` instead of the failed `a`, does print it).

- **Property (`undo-error`, [ClangRepl/Props.lean](ClangRepl/Props.lean)):** a failed input
  declared nothing, so the next `%undo` must leave the lookup names unchanged; it must not take
  away an earlier successful declaration.
- **Replica:** [ClangRepl/Session.lean](ClangRepl/Session.lean) `undo_after_failed_input`; the
  failed input is `.error`, no PTU is registered, and `Undo` removes `printf`.
- **Search:** `clang-repl-model` prints the shortest counterexample at length 3, after 113
  timelines:
  `["extern \"C\" int printf(const char *, ...);", "a", "%undo"]`.
- **Test:** `tests/cases.py` `undo-after-failed-input`; its control is
  `[PRINTF, "int x = 1;", "%undo", "printf(\"still here\\n\");"]`.
- **Tracker:** not checked yet; this round is blind.

## C14: `%undo` does not clear a failed input's pending statement

`fail.cpp`'s property (`atomic`): an input with an error runs nothing. `%undo` must also remove
what the failed input already handed to CodeGen.

```
P
printf("A\n"); 1aap = 42;
%undo
P
```

Seen on 23.1.0: the failed input prints `error: Parsing failed.`, then `%undo`, then the next `P`
prints `A` — the statement before the error was in CodeGen's module (`pending`) and `Undo` only
pops the previous PTU. Expected: no `A`.

- **Property (`undo-pending`, [ClangRepl/Props.lean](ClangRepl/Props.lean)):** a failed input's
  pre-error effects must not run with a later input after `%undo`.
- **Replica:** [ClangRepl/Session.lean](ClangRepl/Session.lean) `undo_does_not_clear_pending`;
  the failed input leaves `stmtThenError`'s `A\n` in `pending`, and `Undo` does not clear it.
- **Search:** `clang-repl-model` prints the shortest counterexample at length 4, after 1,261
  timelines.
- **Test:** `tests/cases.py` `undo-does-not-clear-failed-statement`; its control is the same
  failed input without the statement (`1aap = 42;`), which prints no `A`.
- **Tracker:** not checked yet; this round is blind.

## General lemmas

[ClangRepl/Ptu.lean](ClangRepl/Ptu.lean) proves the mechanism for **every** failed input, not only
the searched sequence:

- `parseItems_ptus`: the parse loop never registers a PTU; only `RegisterPTU` appends to `PTUs`.
- `parse_error_ptus`, `iparse_error_ptus`: a failed parse registers no PTU.
- `undo_one_ptus`: `Undo(1)` on a state with a user PTU removes the last PTU.
- `undo_after_error_ptus`: hence **C13 for every failed input**: after the failure,
  `(undo s' 1).1.ptus = s.ptus.dropLast`.
- `undoN_ptus`, `undo_ptus`: **`Undo(n)` removes exactly the last `n` PTUs for every `n`** when
  `n` is within the effective size; the remaining list is `s.ptus.take (s.ptus.length - n)`.
- `parseItems_stmt_error_pending`, `parse_error_pending`, `iparse_error_pending`: a statement
  before a parse error is already in `pending`, and a failed parse preserves it.
- `undoN_pending`, `undo_pending`: `Undo` never touches `pending`; C14's concrete
  `Session.undo_does_not_clear_pending` shows the failed input's statement is still there and the
  next input runs it.
- `next_input_runs_failed_stmt`: **C14 for every failed input with a statement and every Undo**:
  the next input's last PTU is `PTU.mk t' (s.pending ++ [Init.mk t eff false none])`, so running
  that input runs the failed statement's initializer.

## The generated `Interpreter::Undo`

[Diff/Undo.lean](Diff/Undo.lean) runs `Gen.«clang::Interpreter::Undo(unsigned int)»` on a fake
`clang::Interpreter` whose `std::list<PartialTranslationUnit>` is a real libstdc++ list in the byte
heap (sentinel at +56, `size` at +16, 32-byte nodes, `TUPart` at node+16). Only the out-of-line
pieces are modeled: `_List_node_base::_M_unhook`, `CleanUpPTU`, `StringError`'s constructor and
allocation; `Undo`'s checks, loop, `getEffectivePTUSize`, `size`, `back`, `pop_back`, `_M_erase`,
`_M_destroy_node`, `~PartialTranslationUnit` are the generated C++. Kernel-checked
(`decide +kernel`):

- `gen_undo_empty_error`: an empty list returns the “No input left to undo” error, size 0.
- `gen_undo_prelude_only_error`: with `InitPTUSize = 1` and one PTU (only the runtime prelude),
  `Undo(1)` errors and pops nothing.
- `gen_undo_one_pops`, `gen_undo_two_pops_last`, `gen_undo_two_pops_both`: `Undo(1)` pops exactly
  the last PTU, leaving the earlier ones; `Undo(2)` empties two.
- `gen_undo_user_one_of_two`: C13's list (`InitPTUSize = 1`, PTUs `[prelude, printf]`), `Undo(1)`
  succeeds and leaves `[prelude]`.
- `gen_undo_too_many_keeps_list`: `N > getEffectivePTUSize()` errors before the loop, list intact.
- `gen_undo_zero_noop`: `Undo(0)` succeeds and pops nothing.
- `gen_undo_exec_one_pops`, `gen_undo_exec_two_pops_last`: with an executor (the real
  configuration), the translated `Undo` calls `removeModule(PTUs.back())` first and then pops.
- `gen_undo_exec_remove_error_keeps_list`: if `removeModule` returns an error, `Undo` returns it
  before `pop_back` and the list is untouched.
- `gen_undo_twice_empties`, `gen_undo_third_errors`: two `Undo(1)` calls empty two PTUs; a third
  returns the “No input left to undo” error and leaves the list empty.
- `gen_undo_keeps_pending`: a pending-module marker in the incremental parser survives `Undo(1)`.

[Diff/Seam.lean](Diff/Seam.lean) connects the **actual C13/C14 session states** to those generated
runs: the hand state's `PTUs` become the generated list's `TUPart` pointers, and the generated
result is proved equal to the hand post-`%undo` state.

- `c13_failed_input_added_no_ptu`: the failed `a` leaves the PTU list as after `P` alone
  (the concrete `iparse_error_ptus`).
- `c13_generated_undo`, `c13_generated_ok`: the generated `Undo(1)` on `c13Pre`'s PTUs returns
  success, size 1, and exactly `c13Post`'s TU list — C13's state transition about `Gen`.
- `c14_hand_pending_kept`, `c14_hand_pending_still_A`: after `%undo` the hand state's `pending`
  still holds the failed input's `A\n`.
- `c14_generated_pending_kept`, `c14_generated_undo`: the generated `Undo(1)` pops the `printf`
  unit and leaves the pending marker and the post-undo PTU list exactly as the hand state says.

`Diff/ReplLoop.lean` runs the translation of a mechanically extracted function-level slice of
the actual loop (`ClangRepl.cpp` 373 and 375-422: `std::string Input;` and the interactive loop;
`cpp2lean/extract-repl-loop.py` copies it, only the function signature is added). The line editor,
interpreter, and libstdc++ `std::string` operations are explicit external models; `llvm::StringRef`
is translated from LLVM's headers. It proves the blank-line, `%undo`, `#define`-continuation,
`%help`, bare-`%lib` and bad-`%` behaviors by the kernel (`driver_blank`, `driver_undo`,
`driver_define_continuation`, `driver_help`, `driver_lib_noarg`, `driver_bad_percent`). The full
`main` harness remains in `Diff/Driver.lean` as `runScriptFull`, an executable cross-check; kernel
reduction over that `main` does not fit in memory. No Lean source uses `native_decide`.
