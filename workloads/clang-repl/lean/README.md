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
  `define_continuation`, beside `undo_documented` and `fail_documented` (the documented cases).

`Theorems.lean` lists all 96 with `#print axioms`: each rests on `propext`, `Quot.sound` and
`Classical.choice` at most; no `sorry`, no `native_decide`.

## The C++ itself, translated

[`../cpp2lean`](../cpp2lean/README.md) translates clang-repl's C++ to Lean mechanically: all of
its own code and every standard-library and LLVM header function it reaches (4,891 functions,
`Gen/`), over a runtime with a byte-level heap (`Cpp/Rt.lean`). `Diff/Value.lean` runs the hand
replica's `Value` operations on the translated Value.cpp and compares the states after every
operation: they agree on all 168,420 sequences of up to four operations
(`results-value-diff.txt`). `Diff/Theorems.lean` proves the concrete `Value` theorems again about
the translated code, by the kernel, and `Diff.Sim.refines` (`Diff/RefineMain.lean`) proves the
agreement for every sequence a C++ program can do (no self copy-assignment, sizes in range,
constructed bytes inside the payload), so `refcount_sound` holds of the translated Value.cpp.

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
