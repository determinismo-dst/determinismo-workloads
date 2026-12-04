# clang-repl, round 1

llvm-project `llvmorg-23.1.0` (ea7d852a70e8), the Clang jank pins: `clang/tools/clang-repl` and
`clang/lib/Interpreter`. Written from the source, `clang/docs/ClangRepl.rst` and
`clang/test/Interpreter`. The predictions were then run on the release build
(`LLVM-23.1.0-Linux-X64`, its `bin/clang-repl` and its static libraries; Linux x86-64).

## Counterexamples

Twelve. Each has a test in `../tests/` that asserts the documented result and a control beside
it; every control passed. C1-C6 and C8-C11 failed as predicted; C7 failed another way, and the
replica was corrected to what clang-repl does; C12 is a library test, run under valgrind.

| | Finding | Kind | Test | Seen on 23.1.0 |
|---|---|---|---|---|
| C1 | `%undo` after a blank line undoes the blank line | wrong value | `undo-after-blank-line` | `a` still prints `(int) 1` |
| C2 | A statement before an error runs with the next input | wrong value | `statement-before-error-runs-later` | `i = 5` (documented: `i = 42`) |
| C3 | A failed value conversion makes the next input fail | error | `rejected-value-fails-next-input` | `int a = 1;` fails with no diagnostic |
| C4 | A `#define` continued with `\` ends at its first line | error | `define-continued-on-next-line` | `(int) 2`, then `expected expression` |
| C5 | A `long double` that is integral, tiny, huge, NaN or infinite prints garbage | wrong value | `long-double-integral` | `(long double) 0.0L` for 1 |
| C6 | A `char *` that is not a C string kills the REPL | crash | `char-pointer-not-a-string` | SIGSEGV in `CharPtrToString` |
| C7 | `nullptr` prints an error in place of its value | wrong value | `nullptr-prints-error` | `(std::nullptr_t) { error: unknown builtin type '505 '}` |
| C8 | An object that writes no byte is never destroyed | leak | `empty-class-not-destroyed` | no `~S4()` (a TODO in pretty-print.cpp) |
| C9 | An object whose first 8 bytes equal the canary is never destroyed | leak | `canary-valued-object-not-destroyed` | no `~K` |
| C10 | Small arrays of objects are destroyed at the wrong addresses | memory | `small-array-destroyed-at-wrong-addresses` | `~C 1`, `~C 45` |
| C11 | Two-dimensional arrays of objects are never destroyed | leak | `two-dimensional-array-not-destroyed` | no `~D 7` until exit |
| C12 | `Value` copy-assigned to itself: use after free, double free | memory | `self_assign.cpp` | `~T` twice; valgrind: 9 invalid reads, 1 invalid free |

### C1: `%undo` after a blank line undoes the blank line

    clang-repl> int a = 1; a
    (int) 1
    clang-repl>
    clang-repl> %undo
    clang-repl> a
    (int) 1

- **Property** (`undo`): ClangRepl.rst, "The ``%undo`` command undoes the previous input.", with
  its example: after `int a = 1; a` and `%undo`, `a` is `use of undeclared identifier 'a'`.
- **Code path:** ClangRepl.cpp 387 appends the trimmed, empty line; nothing before 416 tests for an
  empty input (`Input[0] == '%'` at 409 reads the terminator), so `ParseAndExecute("")` runs.
  `Interpreter::Parse` (540-572) has no empty-input case: IncrementalParser.cpp 52-108 adds a new
  `TranslationUnitDecl`, parses nothing, and `RegisterPTU` (261-281) registers it. `Undo(1)`
  (Interpreter.cpp 667-691) removes the last PTU, the empty one.
- **Replica:** `Driver.step_blank`, `Interp.empty_input_registers`, `Interp.undo_after_blank`,
  `Session.undo_after_blank_line`. A line of blanks is the same (`run_blank`).
- **Search:** shortest counterexample at length 3, after 122 sessions: `extern "C" int
  printf(...);`, a blank line, `%undo` (`results-search.txt`). Without the blank line in the
  alphabet the property holds over all 4,680 sessions of up to four lines.

### C2: a statement before an error runs with the next input

    clang-repl> extern "C" int printf(const char *, ...);
    clang-repl> int i = 42;
    clang-repl> i = 5; 1aap = 42;
    error: invalid digit 'a' in decimal constant
    error: Parsing failed.
    clang-repl> printf("i = %d\n", i);
    i = 5

- **Property** (`atomic`): clang/test/Interpreter/fail.cpp: after `1aap = 42; i = 5;`,
  `printf("i = %d\n", i)` is checked to print `i = 42`. The failed input runs nothing; what an
  input prints comes from that input.
- **Code path:** `ParseOrWrapTopLevelDecl`'s loop (IncrementalParser.cpp 78-84) hands each
  top-level declaration to `InProcessPrintingASTConsumer::HandleTopLevelDecl` as it is parsed;
  until an error has occurred (IncrementalAction.cpp 140-141) it passes it on to CodeGen (155),
  which emits `i = 5;` into the module it is building. The error path (IncrementalParser.cpp 87-93)
  runs `CleanUpPTU` and resets the diagnostics; nothing touches CodeGen's module. The next
  successful input's `RegisterPTU` takes that module (`GenModule`, IncrementalAction.cpp 98-121),
  with the failed input's statement in its initializers, before its own.
- **Replica:** `Interp.statement_before_error_runs_later` (for any statement and any later input
  without an error), `Session.stmt_before_error_runs_later`; `Session.fail_documented` is fail.cpp's
  own order (statement after the error), which holds.
- **Search:** length 3, after 136 sessions. Without the input that has a statement before an error,
  `atomic` holds over 4,680 sessions.
- **Tracker:** llvm/llvm-project #226252 (open, 2026-09-24), "A definition before an error in a
  failed input still reaches the module", and the open PR #226285, "Drop the IR of a failed
  input". The same mechanism with a definition; the release has it.

### C3: a failed value conversion makes the next input fail

    clang-repl> struct NC { NC() = default; NC(NC &&) = delete; }; NC nc;
    clang-repl> static_cast<NC &&>(nc)
    error: call to deleted constructor of 'NC'
    Value printing failed: Cannot build a call to placement new
    error: Parsing failed. The consumer rejected a decl
    clang-repl> int a = 1;
    error: Parsing failed.
    clang-repl> a
    error: use of undeclared identifier 'a'

- **Property** (`recover`): fail.cpp, "In interactive (REPL) mode, we can have errors but we
  should exit with success because errors in the input code are part of the interactive use."
  An input Clang accepts runs, whatever failed before it.
- **Code path:** the xvalue is not an lvalue (InterpreterValuePrinter.cpp 539-543 leaves its type a
  class), so value printing builds `new (...) NC(static_cast<NC &&>(nc))` (600-610); the move
  constructor is deleted, Sema reports it, `convertExprToValue` returns an error, and the consumer
  returns `false` (IncrementalAction.cpp 145-151). `ParseOrWrapTopLevelDecl` returns at once
  (IncrementalParser.cpp 80-83): no `CleanUpPTU`, no `Diags.Reset`. In the next input every
  declaration meets `Diags.hasErrorOccurred()` still set (IncrementalAction.cpp 140-141), and the
  input fails at 87, with no diagnostic of its own.
- **Replica:** `Interp.reject_poisons_next`, `Session.reject_fails_next` (control:
  `reject_control`).
- **Search:** length 3, after 730 sessions. Without the rejected input, `recover` holds over
  4,680 sessions.

### C4: a `#define` continued with `\` ends at its first line

    clang-repl> #define TWO \
    clang-repl...   2
    (int) 2
    clang-repl> int y = TWO;
    error: expected expression

- **Property:** ClangRepl.rst: "This '\' can be used for continuation of the statements in the
  next line"; in C and C++ a backslash-newline joins a directive's lines.
- **Code path:** ClangRepl.cpp 378-382 drops the `\` and, for a line that starts with `#`, appends
  a newline ("If it is a preprocessor directive, new lines matter."). The newline ends the
  directive: `TWO` is empty, and `2` is an expression of its own, printed. This is what makes
  multiline.cpp's `#if 0 \ ... #endif` work; it breaks the backslash-newline of a `#define`.
- **Replica:** `Driver.step_directive_cont`, `run_define_two_lines`, `Session.define_continuation`.

### C5: some `long double` values print garbage

    clang-repl> long double one = 1; one
    (long double) 0.0L

- **Property:** pretty-print.c, `long double tau = 6.2831853; tau` prints `(long double)
  6.28318530000L`; integral values print with `.0` (`darr`'s `1.0`, `2.0`).
- **Code path:** `formatFloating` (InterpreterValuePrinter.cpp 236-256) is a generic lambda, so for
  `long double` its `Val` is a `long double`; the `%g` (NaN, infinities, 240-243), `%.1f`
  (integral, 244-245) and `%#.6g` (below 1e-4 or above 1e6, 246-247) conversions read a `double`.
  Only `%#.12Lg` (248-249) has the `L`. C11 7.21.6.1p9: undefined; on x86-64 the `long double` is
  passed in memory and the conversion reads a vector register.
- **Replica:** `Print.longDouble_mismatched` (every value in those branches), `longDouble_ok` (the
  `%#.12Lg` one), `double_ok`, `float_ok`, `print_longDouble_one`, `print_longDouble_inf`.

### C6: a `char *` that is not a C string kills the REPL

    clang-repl> const char *p = (const char *)1; p
    Stack dump: ... (SIGSEGV)

- **Property:** pretty-print.c prints `(int *) 0x123` for `int * ptr = (int*)0x123;` and
  `(const char *) 0` for a null `const char *`: a pointer value prints, and the session goes on.
- **Code path:** 328-330: a pointer to `char` is printed with `CharPtrToString` (163-170), which
  appends the pointee as a C string. Evaluating the expression is fine; printing it reads address 1.
- **Replica:** `Print.print_bad_charPtr`; control `print_null_charPtr`. The test's control,
  `(int *)1`, prints `(int *) 0x1`.

### C7: `nullptr` prints an error in place of its value (failed another way)

    clang-repl> nullptr
    (std::nullptr_t) { error: unknown builtin type '505 '}

- **Property:** pretty-print.c's null pointers print as values (`(int *) 0x0`,
  `(const char *) 0`); 324-325 shows the value meant: `nullptr`.
- **What was predicted:** the replica's first `dataToString` took the `isNullPtrType` branch
  (324-325), whose string ends in a newline, and predicted `(std::nullptr_t) nullptr` and a blank
  line. clang-repl printed the line above.
- **Why:** `std::nullptr_t` is a builtin type. The builtin dispatch (234) comes first, and its
  switch (260-263) has no case for `BuiltinType::NullPtr`, so it returns the error string; the
  `nullptr` branch is never reached. The replica now does this (`Print.print_nullptr`), and the
  test asserts the intended `(std::nullptr_t) nullptr`.

### C8: an object that writes no byte is never destroyed

    clang-repl> struct S4 { ~S4() { printf("~S4()\n"); } };
    clang-repl> S4{}
    (S4) @0x...
    clang-repl> printf("--\n");
    --

- **Property:** ClangRepl.rst: "In case of objects, the ``Value`` class provides reference-counted
  memory management." pretty-print.cpp has this case with `// TODO-CHECK-NEXT: ~S4()`.
- **Code path:** `CreatePayload` (Value.cpp 32-41) writes the canary
  `{4c 37 ad 8f 2d 23 95 91}` (93-94) at the start of the storage; the last `Release` (59-71) runs
  the destructors only if `IsAlive()` (76-78), that is if those eight bytes changed. Constructing
  an empty class writes nothing.
- **Replica:** `Value.empty_class_not_destroyed`, against `object_destroyed`.
- **Seen again:** upstream's test marks it TODO; the replica gives the cause.

### C9: an object whose first eight bytes equal the canary is never destroyed

    clang-repl> struct K { unsigned long long v; ~K() { printf("~K\n"); } };
    clang-repl> K{0x9195232d8fad374cULL}
    (K) @0x...
    clang-repl> printf("--\n");
    --

`K{1}` prints `~K`. Same path as C8: the object's bytes, little-endian, are the canary.
`Value.canary_object_not_destroyed`.

### C10: small arrays of objects are destroyed at the wrong addresses

    clang-repl> struct C { char c; ~C() { printf("~C %d\n", c); } };
    clang-repl> C arr[2] = {{1}, {2}};
    clang-repl> arr
    (C[2]) { @0x...b0, @0x...b1 }
    ~C 1
    ~C 45

- **Code path:** `Value(In, Ty)` gives an array of `C` a storage of `sizeof(C[2])` = 2 bytes and 2
  elements (Value.cpp 139-161); `CreatePayload` raises the size to the canary's 8 (34-35);
  `__clang_Interpreter_SetValueCopyArr` copies the elements to offsets 0 and 1 (Interpreter.cpp
  415-419). `Release` steps by `AllocSize / Elements` = 4 (65-67): the second destructor runs on
  offset 4, which holds the canary's fifth byte, `0x2d` = 45. The element at offset 1 is never
  destroyed. Any array of `n` objects of total size below 8 bytes is destroyed at `i * (8 / n)`.
- **Replica:** `Value.small_array_wrong_offsets`, `small_array_second_reads_canary` (the 45),
  `dtorEvents_small` (every such array). The control, two 8-byte objects, prints `~E 1`, `~E 2`.

### C11: two-dimensional arrays of objects are never destroyed

    clang-repl> struct D { int x; ~D() { printf("~D %d\n", x); } };
    clang-repl> D a2[1][1] = {{{7}}};
    clang-repl> a2
    (D[1][1]) { { @0x... } }
    clang-repl> printf("--\n");
    --

- **Code path:** Value.cpp 139-141 takes the destructor type one level down (`DtorTy =
  ArrTy->getElementType()`), here `D[1]`, an array; `getAsCXXRecordDecl()` (150) is null, so
  `DtorF` stays null and `Release` destroys nothing. The element count loop (142-147) does go down
  every level. The copy's elements are constructed (Interpreter.cpp 420-423) and never destroyed.
- **Replica:** `Value.storageOf_array2`. Control: `D a1[1]` prints `~D 7` before `--`.

### C12: a `Value` copy-assigned to itself (library)

    clang::Value V;
    Interp->ParseAndExecute("T{1}", &V);   // T has a destructor that prints
    V = V;

- **Property:** ClangRepl.rst: "In case of objects, the ``Value`` class provides
  reference-counted memory management"; its library example captures a result with
  `ParseAndExecute(..., &V)`. A copy assignment must survive self-assignment.
- **Code path:** `operator=(const Value &)` (Value.cpp 186-200) releases its own storage first: the
  count goes to 0 (59-71), `~T` runs and the storage is deleted; then it retains the same
  storage (57), freed. There is no `this != &RHS` test; the move assignment has one (203).
- **Replica:** `Value.self_copy_assign_uaf`. `Value.refcount_sound` proves that this is the only
  way: over every sequence of the other operations from no values, counts equal owners and no
  `Retain` or `Release` touches freed storage. The search finds it at length 2
  (`create`, `copyAssign 0 0`) and nothing else over 6,174 sequences without it.
- **Seen:** `~T 1` before `-- end`, and again when `V` goes (`tests/results/self_assign.txt`).
  valgrind: invalid reads of the freed block in `Value::operator=` and `Value::~Value`, and an
  invalid `delete[]`. The control (`V` assigned from a copy) has no error and one `~T`.

## Seen, and not counted

- The release's prompts come out on stdout after the program's output when stdin is not a terminal
  (llvm/llvm-project #228358, open): the tests strip them.
- Under valgrind, Sema and CodeGen report about 1,200 uses of uninitialised values while
  compiling `T{1}`, in the control as often as in the self-assignment. Not predicted; not
  investigated (possibly the release's build). A lead for the next round, not a finding.

## What is replicated, what is not exact

- **Driver** (`Driver.lean`): ClangRepl.cpp 370-422 exactly, on byte strings (`StringRef::trim`'s
  set, `ends_with`, `starts_with`, `drop_back`, `Input[0]` of an empty string).
- **Interpreter** (`Interp.lean`): the PTU list, `InitPTUSize`, `InputCount`, the
  `TranslationUnitDecl` chain, the lookup table flattened to named declarations with their unit,
  the error flag, CodeGen's pending module, resource trackers, `LastValue`. `CleanUpPTU`'s C++
  path only (the C path, `IdResolver` and `extern "C"` contexts, is not modeled).
- **Oracle:** Clang's parser and Sema are not replicated. What an input becomes is a script of
  items (`decl`, `stmt`, `value`, `reject`, `error`) in source order; `Session.oracle` gives it for
  the searched inputs from the declared names, as Sema would (an undeclared name and a
  redefinition are errors).
- **ORC:** a module's initializers run in order or fail; no symbol resolution, no linking.
- **Value** (`Value.lean`): byte-exact payloads (the canary, `AllocSize`, the stride), counts,
  freed blocks and the events of `Retain`, `Release` and destructor calls. Values sit in numbered
  slots; a C++ program's addresses are not modeled.
- **Printing** (`Print.lean`): the cases above, with the type's text given (Clang's type printer is
  not replicated) and a floating value's text given (the `printf` conversion is not).

## Properties, searches, theorems

- Four properties (`Props.lean`): `recover`, `atomic`, `undo` on sessions over a nine-input
  alphabet (one decision `repl.line` per line), `refcount` on sequences of `Value` operations over
  two values (20 operations, decision `value.op`). Exhaustive, by length (up to 4 lines, 3
  operations). Every run is in `results-search.txt`, with its tape.
- 96 theorems (`Theorems.lean`, the `@[simp]` field lemmas included), no `sorry`, no `native_decide`; axioms `propext`,
  `Classical.choice`, `Quot.sound` at most.

## Model errors corrected

- C7, above: the `nullptr` branch is unreachable.
- Line citations: the first draft cited `Value.cpp`, `IncrementalParser.cpp`,
  `IncrementalAction.cpp`, `OrcIncrementalExecutor.cpp` and `InterpreterValuePrinter.cpp` with
  lines off by up to twelve; all were checked against the pinned files and corrected.

## Next round

- Clang's own state across a failed input: implicit instantiations, the `TranslationUnitDecl`
  chain after a rejected input (C3 leaves an unregistered unit current), macros and include
  guards across `%undo` (the preprocessor is not undone).
- `CleanUpPTU`'s C path and `extern "C"` declarations (extern-c-error-recovery.cpp).
- Value printing's remaining cases: enums, member pointers, functions, references (the
  `TODO-CHECK`s in pretty-print.cpp), `ValueRef` (InterpreterValuePrinter.cpp 175-180), built for every
  element of an array of objects (203): `Value(In, Ty)` allocates a storage and compiles a
  destructor call for it, and `ValueRef` then marks it as not owned, so nothing releases it.
- The out-of-process executor.
