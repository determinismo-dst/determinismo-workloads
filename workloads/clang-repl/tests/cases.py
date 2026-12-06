"""The replica's predictions as tests for the real clang-repl.

Each case pipes its lines to `clang-repl` (as clang/test/Interpreter's own tests do:
`cat %s | clang-repl`) and asserts the documented result. A prediction holds when its case
fails; its control, beside it, must pass.
"""

import subprocess as _sp

_SDK = _sp.run(["xcrun", "--show-sdk-path"], capture_output=True, text=True).stdout.strip()
_CXXINC = _SDK + "/usr/include/c++/v1" if _SDK else ""
STDCXX_ARGS = (["-Xcc", "-std=c++20", "-Xcc", "-isysroot", "-Xcc", _SDK,
                "-Xcc", "-I" + _CXXINC] if _SDK else ["-Xcc", "-std=c++20"])

PRINTF = 'extern "C" int printf(const char *, ...);'

STDCXX23_ARGS = ["-Xcc", "-std=c++23"] + STDCXX_ARGS[2:]

CASES = [
    {
        "name": "undo-after-blank-line",
        "theorem": "Diff.gen_undo_after_blank_line",
        "doc": 'ClangRepl.rst: "The ``%undo`` command undoes the previous input." Its example: '
               "`int a = 1; a`, `%undo`, then `a` is an undeclared identifier.",
        "lines": ["int a = 1; a", "", "%undo", "a"],
        "control": ["int a = 1; a", "%undo", "a"],
        # `a` must not print again after %undo.
        "expect": lambda out, err, rc: out.count("(int) 1") == 1,
        "expected": "`(int) 1` printed once: `a` undeclared after %undo",
    },
    {
        "name": "undo-does-not-clear-failed-statement",
        "theorem": "Diff.gen_c14_undo_does_not_clear_pending",
        "doc": "clang/test/Interpreter/fail.cpp: an input with an error runs nothing. The failed "
               "input's statement is in CodeGen's module; `%undo` must not leave it to run with "
               "the next input.",
        "lines": [PRINTF, 'printf("A\\n"); 1aap = 42;', "%undo", PRINTF],
        "control": [PRINTF, "1aap = 42;", "%undo", PRINTF],
        "expect": lambda out, err, rc: "A" not in out,
        "expected": "the failed input's `A` is not printed",
    },
    {
        "name": "undo-after-failed-input",
        "theorem": "Diff.gen_c13_undo_after_failed_input",
        "doc": 'ClangRepl.rst: "The ``%undo`` command undoes the previous input." A failed input '
               "runs nothing and declares nothing, so `%undo` after it must not remove an earlier "
               "successful declaration.",
        "lines": [PRINTF, "a", "%undo", 'printf("still here\\n");'],
        "control": [PRINTF, "int x = 1;", "%undo", 'printf("still here\\n");'],
        # `printf` must still be declared after the failed input + undo.
        "expect": lambda out, err, rc: "still here" in out,
        "expected": "`printf` still declared: `still here`",
    },
    {
        "name": "statement-before-error-runs-later",
        "theorem": "Diff.gen_statement_before_error_runs_later",
        "doc": "clang/test/Interpreter/fail.cpp: after `1aap = 42; i = 5;` (an error), "
               '`printf("i = %d\\n", i)` prints `i = 42`: an input with an error runs nothing.',
        "lines": [PRINTF, "int i = 42;", "i = 5; 1aap = 42;", 'printf("i = %d\\n", i);'],
        "control": [PRINTF, "int i = 42;", "1aap = 42; i = 5;", 'printf("i = %d\\n", i);'],
        "expect": lambda out, err, rc: "i = 42" in out and "i = 5" not in out,
        "expected": "`i = 42`",
    },
    {
        "name": "rejected-value-fails-next-input",
        "theorem": "Diff.gen_rejected_value_fails_next_input",
        "doc": "fail.cpp: \"In interactive (REPL) mode, we can have errors but we should exit with "
               "success because errors in the input code are part of the interactive use.\" "
               "ClangRepl.rst: `int a = 1; a` prints `(int) 1`.",
        "lines": ["struct NC { NC() = default; NC(NC &&) = delete; }; NC nc;",
                  "static_cast<NC &&>(nc)", "int a = 1;", "a"],
        "control": ["struct NC { NC() = default; NC(NC &&) = delete; }; NC nc;", "int a = 1;", "a"],
        "expect": lambda out, err, rc: "(int) 1" in out,
        "expected": "`(int) 1`: the input after the failed one works",
    },
    {
        "name": "rejected-value-leaves-declaration",
        "theorem": "Diff.gen_reject_decl_leak",
        "doc": "A consumer-rejected value returns from `ParseOrWrapTopLevelDecl` before "
               "`CleanUpPTU` (IncrementalParser.cpp 80-83), so a declaration made earlier in the "
               "same input survives the failed input and remains visible. Expected: a failed "
               "input declares nothing, so `y` is undeclared after the rejection. The control has "
               "the same declaration in a successful input, where `y` prints `(int) 2`.",
        "lines": [PRINTF,
                  "struct NC { NC() = default; NC(NC &&) = delete; }; NC nc;",
                  "int y = printf(\"A\\n\"); static_cast<NC &&>(nc)", "", "y"],
        "control": [PRINTF,
                    "struct NC { NC() = default; NC(NC &&) = delete; }; NC nc;",
                    "int y = printf(\"A\\n\");", "", "y"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 2" not in out and
                    "use of undeclared identifier 'y'" in err,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 2" in out,
        "expected": "`y` undeclared after the rejected input; the successful control prints `(int) 2`",
    },
    {
        "name": "define-continued-on-next-line",
        "theorem": "Diff.driver_define_case",
        "doc": "ClangRepl.rst: \"This '\\' can be used for continuation of the statements in the "
               "next line\"; in C and C++ a backslash-newline joins a directive's lines.",
        "lines": ["#define TWO \\", "2", "int y = TWO;", "y + 40"],
        "control": ["#define TWO 2", "int y = TWO;", "y + 40"],
        "expect": lambda out, err, rc: "(int) 42" in out,
        "expected": "`(int) 42`",
    },
    {
        "name": "long-double-integral",
        "theorem": "Diff.gen_longDouble_integral_format",
        "doc": "pretty-print.c: `long double tau = 6.2831853; tau` prints `(long double) "
               "6.28318530000L`; integral floating values print with `.0` (`1.0`, `2.0` in `darr`).",
        "lines": ["long double one = 1; one"],
        "control": ["long double tau = 6.2831853; tau"],
        "expect": lambda out, err, rc: "(long double) 1.0L" in out,
        "control_expect": lambda out, err, rc: "(long double) 6.28318530000L" in out,
        "expected": "`(long double) 1.0L`; the generated lambda selects `%.1f` without `L` "
                    "(`Diff.gen_longDouble_integral_format`), the x86_64 C5 bug. The exact "
                    "23.1.0 x86_64 REPL reproduces `(long double) 0.0L` (CONFIRMED; "
                    "`results/clang-repl-23.1.0-macos-x86_64-long-double.json`); the arm64 "
                    "case remains NOT REPRODUCED because `long double` is binary64.",
    },
    {
        "name": "char-pointer-not-a-string",
        "theorem": "Diff.gen_charPtr_bad_fault",
        "doc": "pretty-print.c: `int * ptr = (int*)0x123; ptr` prints `(int *) 0x123`; "
               "`const char* c_null_str = 0;` prints `(const char *) 0`. A value prints; the "
               "session goes on.",
        "lines": ["const char *p = (const char *)1; p", "2"],
        "control": ["int *q = (int *)1; q", "2"],
        "expect": lambda out, err, rc: "(int) 2" in out and rc == 0,
        "expected": "the session goes on: `(int) 2`, exit 0",
    },
    {
        "name": "wide-char-print-crashes",
        "theorem": "Diff.gen_setValue_wchar",
        "doc": "InterpreterValuePrinter.cpp 649-730: __clang_Interpreter_SetValueNoAlloc dispatches "
               "on BuiltinType but has no WChar/Char16/Char32 cases, so the default "
               "llvm_unreachable(\"unknown type kind!\") aborts. A scalar `wchar_t` value printed "
               "by value therefore crashes; `(int)w` and a wide-char array go through other paths.",
        "lines": ["wchar_t w = 65; w", "1"],
        "control": ["wchar_t w = 65; (int)w", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 65" in out and "(int) 1" in out,
        "expected": "a `wchar_t` value prints, then `(int) 1`",
    },
    {
        "name": "char16-print-crashes",
        "theorem": "Diff.gen_setValue_char16",
        "doc": "Same SetValueNoAlloc switch: `char16_t` (and `char32_t`) has no case and hits "
               "llvm_unreachable(\"unknown type kind!\").",
        "lines": ["char16_t c = 65; c", "1"],
        "control": ["char16_t c = 65; (int)c", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 65" in out and "(int) 1" in out,
        "expected": "a `char16_t` value prints, then `(int) 1`",
    },
    {
        "name": "undo-global-destructor-crash",
        "theorem": "Diff.gen_c20_undo_leaves_dangling_destructor",
        "doc": "Undo pops the PTU and removes its module, but the global object's destructor "
               "registration survives; at interpreter destruction the removed JIT code is called "
               "(SIGSEGV in Interpreter::~Interpreter). A trivial destructor (struct S { int x; }) "
               "does not crash.",
        "lines": ["struct S { ~S() {} }; S s;", "%undo", "1"],
        "control": ["struct S { ~S() {} }; S s;", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the REPL survives and prints `(int) 1`",
    },
    {
        "name": "undo-global-array-destructor-crash",
        "theorem": "Diff.gen_c20_array_dangling_destructor",
        "doc": "Same dangling-destructor class as C20, array and virtual forms: undo removes the "
               "array's PTU but leaves its element/destructor registrations; at exit the removed "
               "JIT code runs (SIGILL for an array, SIGSEGV for a virtual destructor).",
        "lines": ["struct S { ~S() {} }; S a[2];", "%undo", "1"],
        "control": ["struct S { ~S() {} }; S a[2];", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the REPL survives and prints `(int) 1`",
    },
    {
        "name": "undo-virtual-destructor-crash",
        "theorem": "Diff.gen_c20_virtual_dangling_destructor",
        "doc": "C20 with a virtual destructor; the undone module's vtable/destructor is still "
               "registered and called at interpreter destruction.",
        "lines": ["struct S { virtual ~S() {} }; S s;", "%undo", "1"],
        "control": ["struct S { virtual ~S() {} }; S s;", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the REPL survives and prints `(int) 1`",
    },
    {
        "name": "undo-static-local-destructor-crash",
        "theorem": "Diff.gen_c20_static_local_dangling_destructor",
        "doc": "C20 through a function-local static: after `f()` constructs the static, undoing "
               "the function declaration and the call leaves the static destructor registration "
               "pointing at removed code (SIGILL at exit).",
        "lines": ["struct S { ~S() {} }; int f(){ static S s; return 1; }", "f()", "%undo",
                  "%undo", "1"],
        "control": ["struct S { ~S() {} }; int f(){ static S s; return 1; }", "f()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.count("(int) 1") >= 2,
        "control_expect": lambda out, err, rc: rc == 0 and out.count("(int) 1") >= 2,
        "expected": "the REPL survives, `f()` and `1` both print `(int) 1`",
    },
    {
        "name": "undo-atexit-handler-crash",
        "theorem": "Diff.gen_c22_undo_dangles_atexit",
        "doc": "`atexit(f)` leaves an entry in the JIT module's deinit list. Undoing the PTU that "
               "both defined `f` and ran the registration does not remove the entry, and the next "
               "PTU reuses the freed code address. With a value-producing input there, the address "
               "holds its `__stmts__` wrapper; at teardown the stale entry calls it, and "
               "`SetValueNoAlloc` crashes in `Value::Value` under `~Interpreter` (SIGSEGV 139). A "
               "trivial `f` still crashes, and the buffered value line is lost. Without a later "
               "value PTU (or with `g` at that address) teardown exits 0.",
        "lines": ['extern "C" int atexit(void (*)()); void f(){ } atexit(f);', "%undo", "1"],
        "control": ['extern "C" int atexit(void (*)()); void f(){ } atexit(f);', "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the REPL survives undo and prints `(int) 1`",
    },
    {
        "name": "undo-function-pointer-runs-reused-code",
        "theorem": "Diff.gen_c24_undo_reuses_code",
        "doc": "A global `void *gp` captures `f`'s address via a setter function, then `f` is "
               "defined and the setter called in the same last PTU. `%undo` removes that PTU but "
               "leaves `gp`; the old code stays mapped, so an immediate call still returns 42. "
               "After a later PTU (`1`) reuses the address, `gp()` silently runs the new code and "
               "returns garbage (e.g. 788867344), with no diagnostic; defining `g` there instead "
               "SIGILLs. Control without `%undo` returns 42 and prints `F called`.",
        "lines": ['extern "C" int printf(const char *, ...); int f(); void *gp; void setgp();',
                  'void setgp(){ gp = (void*)f; }',
                  'int f(){ printf("F called\\n"); return 42; } setgp();',
                  '%undo', '1', '((int(*)())gp)()'],
        "control": ['extern "C" int printf(const char *, ...); int f(); void *gp; void setgp();',
                    'void setgp(){ gp = (void*)f; }',
                    'int f(){ printf("F called\\n"); return 42; } setgp();',
                    '((int(*)())gp)()', '1'],
        "expect": lambda out, err, rc: rc == 0 and "(int) 42" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 42" in out,
        "expected": "`gp()` returns 42 after undo (or a diagnostic instead of wrong code)",
    },
    {
        "name": "unclosed-brace-hangs-repl",
        "theorem": "Diff.gen_compound_body_repl_end_hangs",
        "doc": "An input that opens a compound statement without closing it (`int f() {`) ends at "
               "`tok::annot_repl_input_end`. `ParseCompoundStatementBody` loops while the token "
               "is not `}` and not `eof`, and `ParseStatementOrDeclaration` diagnoses `expected "
               "expression` without consuming it, so the parser spins forever: 19 `expected "
               "expression` lines, the fatal error-limit line, then 100% CPU and silence. `%quit` is never read "
               "because the driver is still inside `ParseAndExecute`.",
        "lines": ["int f() {", "1"],
        "control": ["int f() { return 1; }", "1"],
        "timeout": 3,
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the parse error is reported and the next input prints `(int) 1`",
    },
    {
        "name": "unclosed-struct-brace-hangs-repl",
        "theorem": "Diff.gen_member_spec_repl_end_hangs",
        "doc": "`struct S {` opens the class member-specification loop in "
               "`ParseCXXMemberSpecification`. It has the same condition as the compound-statement "
               "loop (`!tryParseMisplacedModuleImport() && Tok.isNot(r_brace) && "
               "Tok.isNot(eof)`), so `annot_repl_input_end` spins it forever; the diagnostic is "
               "`expected member name or ';' after declaration specifiers`. The control closes "
               "the struct on one line and continues.",
        "lines": ["struct S {", "1"],
        "control": ["struct S { int x; };", "1"],
        "timeout": 3,
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the parse error is reported and the next input prints `(int) 1`",
    },
    {
        "name": "unclosed-namespace-brace-hangs-repl",
        "theorem": "Diff.gen_inner_namespace_repl_end_hangs",
        "doc": "`namespace N {` opens the namespace body loop in `ParseInnerNamespace`, which "
               "calls `ParseExternalDeclaration` until `}` or `eof`. The incremental end token is "
               "neither, so the loop spins emitting `expected expression` until the fatal error "
               "limit, then burns CPU without output. The control closes the namespace on one "
               "line.",
        "lines": ["namespace N {", "1"],
        "control": ["namespace N { int x = 1; }", "1"],
        "timeout": 3,
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the parse error is reported and the next input prints `(int) 1`",
    },
    {
        "name": "exit-from-ptu-skips-atexit",
        "theorem": "Diff.gen_c27_exit_skips_atexit",
        "doc": "LLJIT interposes `atexit`/`__cxa_atexit` (LLJIT.cpp 190-200) into a per-JITDylib "
               "list run by `__lljit_run_atexits` when the JITDylib is destroyed. A normal "
               "`%quit`/EOF destroys the `Interpreter` and runs the list; a libc `exit(0)` called "
               "from JIT code bypasses the destructor, so the handler never runs. The control "
               "omits `exit(0)` and lets `%quit` tear down the JIT. Native C prints `F` in both.",
        "lines": ['extern "C" long write(int, const void *, unsigned long);',
                  'extern "C" int atexit(void (*)()); extern "C" void exit(int);',
                  'void f(){ write(2, "F\\n", 2); }',
                  'atexit(f);',
                  'write(2, "before\\n", 7); exit(0);'],
        "control": ['extern "C" long write(int, const void *, unsigned long);',
                    'extern "C" int atexit(void (*)());',
                    'void f(){ write(2, "F\\n", 2); }',
                    'atexit(f);',
                    'write(2, "before\\n", 7);'],
        "expect": lambda out, err, rc: rc == 0 and "before" in err and "F" in err,
        "control_expect": lambda out, err, rc: rc == 0 and "before" in err and "F" in err,
        "expected": "`before` then `F`: native `exit()` runs the atexit handler",
    },
    {
        "name": "top-level-return-crashes",
        "theorem": "Diff.gen_getSourceRange_null_statement",
        "doc": "A top-level `return` is rejected by Sema, so `ParseTopLevelStmtDecl` calls "
               "`ActOnFinishTopLevelStmtDecl(TLSD, R.get())` with a null statement; the "
               "`ActOnNullStmt` fallback after it is assigned to the local `R` and never attached "
               "to `TLSD`. CodeGen's `EmitTopLevelStmt` calls `D->getBeginLoc()`, and "
               "`TopLevelStmtDecl::getSourceRange` does `Statement->getEndLoc()` without a null "
               "check: SIGSEGV. A braced `{ return 0; }` is a usable CompoundStmt and survives.",
        "lines": ["return 0;", "1"],
        "control": ["int f(){ return 0; }", "f()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 0" in out and "(int) 1" in out,
        "expected": "the invalid top-level return is diagnosed and the next input prints `(int) 1`",
    },
    {
        "name": "top-level-unreachable-return-crashes",
        "theorem": "Diff.gen_getSourceRange_null_statement",
        "doc": "`if (0) return 0;` is a top-level statement whose Sema result is invalid because "
               "the body `return` is rejected, so the same null `Statement` reaches CodeGen and "
               "SIGSEGVs even though the return is unreachable. Control: the same shape inside a "
               "real function.",
        "lines": ["if (0) return 0;", "1"],
        "control": ["int f(){ if (0) return 0; return 1; }", "f()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the invalid top-level return is diagnosed and the next input prints `(int) 1`",
    },
    {
        "name": "braced-return-falls-through",
        "theorem": "Diff.gen_braced_return_falls_through",
        "doc": "A braced top-level `{ ... }` is a usable CompoundStmt, so CodeGen does not crash, "
               "but its `return` is silently ignored: `{ printf(AAA); return 0; printf(BBB); }` "
               "prints both, and a statement after the compound also runs. The control puts the "
               "same code in a real function, where the return stops at AAA.",
        "lines": ['extern "C" int printf(const char *, ...);',
                  '{ printf("AAA\\n"); return 0; printf("BBB\\n"); }', "1"],
        "control": ['extern "C" int printf(const char *, ...);',
                    'void f(){ printf("AAA\\n"); return; printf("BBB\\n"); }', 'f();', "1"],
        "expect": lambda out, err, rc: rc == 0 and ("AAA" not in out or ("AAA" in out and "BBB" not in out)),
        "control_expect": lambda out, err, rc: rc == 0 and "AAA" in out and "BBB" not in out
                    and "(int) 1" in out,
        "expected": "either the return is rejected, or it stops before `BBB`; a silent fall-through is not acceptable",
    },
    {
        "name": "namespace-expression-statement-crashes",
        "theorem": "Diff.gen_forRedeclaration_null_context",
        "doc": "`namespace N { 42; }` is invalid C++ (a namespace body takes declarations), but "
               "the parser tries the top-level-statement path for `42;`. Its finish hook "
               "`ActOnFinishTopLevelStmtDecl` pops the namespace's DeclContext; the parser then "
               "retries the same token as a declaration and `HandleDeclarator` calls "
               "`forRedeclarationInCurContext()` with `CurContext == nullptr`: SIGSEGV, with no "
               "diagnostic. Without the semicolon the parser diagnoses and recovers; a real "
               "declaration works.",
        "lines": ["namespace N { 42; }", "1"],
        "control": ["namespace N { 42 }", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the invalid namespace statement is diagnosed and the next input prints `(int) 1`",
    },
    {
        "name": "module-declaration-rejected-as-include",
        "theorem": "Diff.gen_module_decl_rejected_in_ptu",
        "doc": "With `-std=c++20`, `export module M;` is rejected as a module declaration from an "
               "`#include`. Every incremental input is entered while the previous lexer is still "
               "current, so `Preprocessor::EnterSourceFileWithLexer` pushes it onto "
               "`IncludeMacroStack`; `PPDirectives.cpp:4452` rejects the module declaration "
               "whenever that stack is non-empty. A real main file (empty stack) accepts the "
               "same line. A later module-purview PTU also emits `__ZGIW1M` again, so the JIT "
               "reports a duplicate.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ["export module M;", "1"],
        "control": ["int x = 1;", "x", "1"],
        "expect": lambda out, err, rc: rc == 0 and "must not come from an #include" not in err
                    and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "`export module M;` is accepted (no include-directive error) and the next input prints `(int) 1`",
    },
    {
        "name": "module-init-duplicate-across-ptus",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "After a module-declaration PTU, the module purview persists in the shared Sema; "
               "every later PTU is code-generated as part of module M and emits the module "
               "initializer `__ZGIW1M` again. The JIT accepts the first definition and rejects "
               "the next: `In incr_module_2, duplicate definition of symbol '__ZGIW1M'`. This is "
               "independent of the C30 include-stack rejection: even a plain `int f` PTU triggers "
               "it. A single module PTU, and any number of non-module PTUs, are fine.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ["export module M;", "int f(){ return 1; }", "1"],
        "control": ["int f(){ return 1; }", "1"],
        "expect": lambda out, err, rc: rc == 0
                    and "duplicate definition of symbol '__ZGIW1M'" not in err,
        "control_expect": lambda out, err, rc: rc == 0
                    and "duplicate definition of symbol '__ZGIW1M'" not in err,
        "expected": "no duplicate module initializer across PTUs",
    },
    {
        "name": "consteval-discarded-call-symbol-error",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A `consteval` function is an immediate function with no runtime definition. "
               "clang-repl's top-level `__stmts__` path does not constant-evaluate a "
               "discarded-value call: `f();` is emitted as a runtime call to `__Z1fv`, which "
               "does not exist, so the JIT fails with `Symbols not found: [ __Z1fv ]`. The same "
               "call in an initializer (`int x = f();`), in a `static_assert`, or inside a real "
               "function is folded. Native clang++ -S emits no `__Z1fv` call.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ["consteval int f(){ return 1; }", "f();", "1"],
        "control": ["consteval int f(){ return 1; }", "int x = f();", "x", "1"],
        "expect": lambda out, err, rc: rc == 0 and "Symbols not found" not in err
                    and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the consteval call is folded; no runtime symbol, and the next input prints `(int) 1`",
    },
    {
        "name": "atomic-print-address",
        "theorem": "Diff.gen_value_print_atomic",
        "doc": "`_Atomic int`/`_Atomic long` are scalar atomic types, but ValueDataToString has no "
               "AtomicType case: `_Atomic int a = 1; a` prints `(_Atomic(int)) @0x...` (a stack "
               "address), and an atomic array prints element addresses. Casting to `int` prints "
               "the value and `a+1` is 2, so the value is correct; only the printer is wrong. "
               "This is the C counterpart of the `_BitInt` case (C25).",
        "args": ["-Xcc", "-xc", "-Xcc", "-std=c23"],
        "lines": ["_Atomic int a = 1;", "a", "1"],
        "control": ["_Atomic int a = 1;", "(int)a", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(_Atomic(int)) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "`(_Atomic(int)) 1`",
    },
    {
        "name": "lambda-init-capture-zero",
        "theorem": "Diff.gen_lambda_type_internal_linkage",
        "doc": "A namespace-scope lambda with a dynamic by-value init capture is initialized "
               "correctly: the same `l()` called through a function returns 2. But the direct "
               "top-level `l()` goes through the `__stmts__` call path and reads a zeroed closure "
               "whenever a by-value initializer is non-constant, so `[x = a + 1]` returns 0; with "
               "`[x = 2, y = a + 1]` both by-value captures read 0. Constant captures "
               "(`[x = 2]`), reference captures (`[&r = a]`), and a plain function object are "
               "correct. This is a silent wrong value, not a crash.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ["int a = 1; auto l = [x = a + 1](){ return x; };", "l()", "1"],
        "control": ["int a = 1; auto l = [x = a + 1](){ return x; }; int g(){ return l(); }",
                    "g()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 2" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 2" in out,
        "expected": "`(int) 2` (the init capture is 2)",
    },
    {
        "name": "custom-text-section-call-sigbus",
        "theorem": "Diff.gen_section_prot_custom_text_rw",
        "doc": "A function placed in a custom Mach-O text section "
               "(`__attribute__((section(\"__TEXT,__mytext\")))`) is valid: the native control "
               "runs, and `otool -l` shows `__mytext` in `__TEXT`. clang-repl's JIT maps the "
               "custom section without execute permission; defining the function and taking its "
               "address work, but calling it SIGBUSes (exit -10). `__TEXT,__text` and a custom "
               "`__DATA,__mysec` global work; the custom-text `void` call and two functions in "
               "the section crash the same way.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ['__attribute__((section("__TEXT,__mytext"))) int f(){ return 1; }', "f()", "1"],
        "control": ["int f(){ return 1; }", "f()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "`(int) 1` (the custom-text function is executable)",
    },
    {
        "name": "ifunc-invalid-resolver-crashes-genmodule",
        "theorem": "Diff.gen_genModule_null_release",
        "doc": "In C++ an `ifunc` resolver must be named by its mangled name. Sema emits the "
               "correct diagnostic and note (`ifunc must point to a defined function`, mangled "
               "as `_Z8resolverv`), and native clang++ stops with a normal error. clang-repl "
               "continues into `IncrementalAction::GenModule` and SIGSEGVs on the invalid ifunc. "
               "The same feature works with the mangled name or with `extern \"C\"` linkage.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ['int impl(){ return 7; } void *resolver(){ return (void*)impl; } '
                  'int f() __attribute__((ifunc("resolver")));', "1"],
        "control": ['extern "C" int impl(){ return 7; } extern "C" void *resolver(){ return (void*)impl; } '
                    'extern "C" int f() __attribute__((ifunc("resolver")));', "f()", "1"],
        "expect": lambda out, err, rc: rc == 0
                    and "ifunc must point to a defined function" in err and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 1" in out,
        "expected": "the invalid ifunc is diagnosed and the next input prints `(int) 1`",
    },
    {
        "name": "consteval-loop-condition-symbol-error",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A `consteval` call in a top-level `while` condition is not constant-evaluated by "
               "the `__stmts__` path: `while (f())` emits a runtime call to `__Z1fv`, which does "
               "not exist, so materialization fails before the loop or the next input runs. An "
               "`if`/`switch` condition, a `for` initializer, a function body, and an initializer "
               "are folded.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ["consteval int f(){ return 0; }", "while (f()) { }", "1"],
        "control": ["int f(){ return 0; }", "while (f()) { }", "1"],
        "expect": lambda out, err, rc: rc == 0 and "Symbols not found" not in err
                    and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "`while (f())` is folded; no runtime symbol, and the next input prints `(int) 1`",
    },
    {
        "name": "consteval-template-symbol-error",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A discarded-value `id(7)` call to a consteval function template is not folded; "
               "CodeGen references the mangled instantiation `__Z2idIiET_S0_`, which has no "
               "runtime definition, so materialization fails. The same template without "
               "`consteval` runs and prints 7.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ["template<typename T> consteval T id(T x){ return x; }", "id(7)", "1"],
        "control": ["template<typename T> T id(T x){ return x; }", "id(7)", "1"],
        "expect": lambda out, err, rc: rc == 0 and "Symbols not found" not in err
                    and "(int) 7" in out and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 1" in out,
        "expected": "`id(7)` is folded; no runtime symbol, and it prints `(int) 7`",
    },
    {
        "name": "char8-print-crashes",
        "theorem": "Diff.gen_setValue_char8",
        "doc": "With `-std=c++20`, `char8_t` is builtin kind 457 and has no case in "
               "`__clang_Interpreter_SetValueNoAlloc`: a scalar `char8_t` value line aborts the "
               "REPL (SIGTRAP), while a `char8_t` array prints `{ error: unknown builtin type "
               "'457 '}` for each element. `(int)c` is 65 and `c + 1` is 66, so the value is "
               "correct; this is a separate kind from C15's wchar_t/char16_t/char32_t.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ["char8_t c = 65;", "c", "1"],
        "control": ["char8_t c = 65;", "(int)c", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(char8_t)" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 65" in out and "(int) 1" in out,
        "expected": "a `(char8_t)` value line (no abort)",
    },
    {
        "name": "complex-print-address",
        "theorem": "Diff.gen_value_print_complex",
        "doc": "In C mode, `_Complex double`/`float`/`long double` are `ComplexType`, not "
               "`BuiltinType`; `ValueDataToString` has no case and falls through to the "
               "object/address branch. `z` prints `(_Complex double) @0x...`; `__real__ z` and "
               "`__imag__ z` are 1.0 and 2.0, and an array prints element addresses. This is the "
               "complex counterpart of C25 (`_BitInt`) and C33 (`_Atomic`).",
        "args": ["-Xcc", "-xc", "-Xcc", "-std=c23"],
        "lines": ["_Complex double z = 1.0 + 2.0i;", "z", "1"],
        "control": ["_Complex double z = 1.0 + 2.0i;", "__real__ z", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(_Complex double)" in out
                    and "@0x" not in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(double) 1.0" in out
                    and "(int) 1" in out,
        "expected": "`(_Complex double) ...` (a numeric value, not an address)",
    },
    {
        "name": "vector-print-address",
        "theorem": "Diff.gen_value_print_vector",
        "doc": "A vector is `VectorType`, not `BuiltinType` or `ConstantArrayType`; "
               "`ValueDataToString` falls through to the object/address branch. "
               "`v4si a = {1,2,3,4}; a` prints the long `__attribute__((__vector_size__(4 * "
               "sizeof(int)))) int` label followed by `@0x...`. `ext_vector_type`, 32-byte "
               "vectors, vector comparisons, and vector arrays print addresses/element "
               "addresses; `a[0]` and `a[3]` are 1 and 4, so the elements are correct.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ["typedef int v4si __attribute__((vector_size(16)));",
                  "v4si a = {1,2,3,4};", "a", "1"],
        "control": ["typedef int v4si __attribute__((vector_size(16)));",
                    "v4si a = {1,2,3,4};", "a[0]", "a[3]", "1"],
        "expect": lambda out, err, rc: rc == 0 and "@0x" not in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out and "(int) 4" in out,
        "expected": "a vector value line, not an address",
    },
    {
        "name": "target-clones-duplicate",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "`target_clones` generates default/feature clones and an ifunc resolver. Native "
               "clang/ld accepts the source (with a warning that the feature string is "
               "unsupported) and the native control runs. The definition-only REPL PTU works, "
               "but the PTU that calls `f()` re-emits the feature clone, so the JIT reports "
               "`duplicate definition of symbol '__Z1fv._Mcrc'` and `f()` never returns 7. A "
               "plain function works.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ['__attribute__((target_clones("+crc"))) int f(){ return 7; }', "f()", "1"],
        "control": ["int f(){ return 7; }", "f()", "1"],
        "expect": lambda out, err, rc: rc == 0
                    and "duplicate definition of symbol" not in err and "(int) 7" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 1" in out,
        "expected": "`(int) 7` (the target_clones function is callable)",
    },
    {
        "name": "member-template-lambda-mangler-crash",
        "theorem": "Diff.gen_mangle_source_null_identifier",
        "doc": "Passing a lambda as a template argument to a member function template at top "
               "level (`S{}.call([]{ return 7; });`) SIGSEGVs in the Itanium mangler: "
               "CXXNameMangler::mangleUnqualifiedName <- mangleTemplateArg <- getMangledName. "
               "The top-level lambda has no enclosing function context. A free function "
               "template with the same lambda works, a function argument works, and the same "
               "member call inside a real function returns 7. Native clang++ runs the global "
               "initializer control.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ["struct S { template<typename F> int call(F f){ return f(); } };",
                  "S{}.call([]{ return 7; })", "1"],
        "control": ["struct S { template<typename F> int call(F f){ return f(); } };",
                    "int g(){ return S{}.call([]{ return 7; }); }", "g()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 7" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 1" in out,
        "expected": "`(int) 7`",
    },
    {
        "name": "value-print-drops-temp-dtor",
        "theorem": "Diff.gen_value_cleanup_needs_flag",
        "doc": "Printing an expression (no trailing semicolon) that creates a temporary with an "
               "inline, non-trivial destructor fails to link its destructor: "
               "`convertExprToValue` strips the `ExprWithCleanups` wrapper "
               "(InterpreterValuePrinter.cpp 532-534), the cleanup flag was already consumed by "
               "the original statement, and the `WithAlloc` `ActOnFinishFullExpr` (612-613) sees "
               "no pending cleanup, so the inline destructor definition is never emitted. Every "
               "later input then fails too. The control declares the destructor out of line, "
               "which materializes it.",
        "lines": ["struct Tmp { ~Tmp() {} };",
                  "int f(const Tmp & = Tmp()) { return 7; }",
                  "f()", "40 + 2"],
        "control": ["struct Tmp { ~Tmp(); };",
                    "int f(const Tmp & = Tmp()) { return 7; }",
                    "Tmp::~Tmp() {}", "f()", "40 + 2"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 42" in out,
        "expected": "`(int) 7`, then `(int) 42`",
    },
    {
        "name": "deferred-print-destroyed-temporary",
        "theorem": "Diff.gen_deferred_print_reads_destroyed",
        "doc": "The REPL captures the last value and prints it after the input's full-expression. "
               "A `const char*` returned from a temporary points into the temporary's stack "
               "buffer; the temporary is destroyed before the deferred dump, so `get(S{})` prints "
               "garbage. The named-lvalue control `S s; get(s)` prints hello, native "
               "`printf(\"%s\", get(S{}))` prints hello, and a char array `S{}.b` survives because "
               "the REPL copies the array bytes.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ["struct S { char b[6]; S(); ~S(); };",
                  "S::S(){ b[0]='h'; b[1]='e'; b[2]='l'; b[3]='l'; b[4]='o'; b[5]=0; }",
                  "S::~S(){ b[0]='X'; }",
                  "const char* get(const S& s){ return s.b; }",
                  "get(S{})", "1"],
        "control": ["struct S { char b[6]; S(); ~S(); };",
                    "S::S(){ b[0]='h'; b[1]='e'; b[2]='l'; b[3]='l'; b[4]='o'; b[5]=0; }",
                    "S::~S(){ b[0]='X'; }",
                    "const char* get(const S& s){ return s.b; }",
                    "S s; get(s)", "1"],
        "expect": lambda out, err, rc: rc == 0 and '"hello"' in out,
        "control_expect": lambda out, err, rc: rc == 0 and '"hello"' in out and "(int) 1" in out,
        "expected": '`(const char *) "hello"`',
    },
    {
        "name": "top-level-temp-inline-dtor-missing",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level member access on a temporary of a class with a user-provided inline "
               "destructor (`S{}.x` with `~S(){}`) emits a call to the complete-object "
               "destructor `__ZN1SD1Ev`, but the inline destructor is not emitted, so the JIT "
               "fails with Symbols not found. `S{}` alone, an lvalue `S s; s.x`, an out-of-line "
               "or defaulted destructor in the member-access form, a temporary inside a "
               "function body, and passing a temporary to a function all work. Native clang++ "
               "compiles and runs the same expression. The `S{}.get()` variant also misses "
               "`__ZN1S3getEv`. A standalone out-of-line temporary is C58.",
        "args": ["-Xcc", "-std=c++20"],
        "lines": ["struct S { int x = 1; ~S(){} };", "S{}.x", "1"],
        "control": ["struct S { int x = 1; ~S(){} };", "S s; s.x", "1"],
        "expect": lambda out, err, rc: rc == 0 and "Symbols not found" not in err
                    and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "`(int) 1`",
    },
    {
        "name": "temp-vector-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::vector` emits construction/destruction calls but not "
               "the inline libc++ template helpers they use (`__unwrap_range_impl`, "
               "`__to_address`, `__unwrap_iter_impl`, `__advance`, ...), so materialization "
               "fails with Symbols not found. A named vector and the same temporary inside a "
               "function body work; `std::vector<S>` with a user destructor fails the same way. "
               "Native clang++/libc++ runs the control. This is the libc++-template counterpart "
               "of C43.",
        "args": STDCXX_ARGS,
        "lines": ["#include <vector>", "std::vector<int>{1,2,3}.size()", "1"],
        "control": ["#include <vector>", "std::vector<int> v{1,2,3};", "v.size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "Symbols not found" not in err
                    and "(unsigned long) 3" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(unsigned long) 3" in out
                    and "(int) 1" in out,
        "expected": "`(unsigned long) 3`",
    },
    {
        "name": "lambda-comparator-priority-queue-loses-pushes",
        "theorem": "Diff.gen_lambda_type_internal_linkage",
        "doc": "A global `std::priority_queue<int, std::vector<int>, decltype(cmp)>` whose "
               "comparator is a lambda gets a different symbol/object per PTU: the pushes in one "
               "PTU are lost, so a later `q.size()` returns 0 (and `q.top()` crashes on the "
               "empty duplicate). A named functor comparator and a function-pointer comparator "
               "keep one object and return 3; the same lambda with q/pushes/size in one PTU also "
               "works. Native clang++/libc++ returns 3.",
        "args": STDCXX_ARGS,
        "lines": ["#include <queue>", "#include <vector>",
                  "auto cmp = [](int a, int b){ return a > b; };",
                  "std::priority_queue<int, std::vector<int>, decltype(cmp)> q(cmp);",
                  "q.push(1); q.push(3); q.push(2);", "q.size()", "1"],
        "control": ["#include <queue>", "#include <vector>",
                    "struct C { bool operator()(int a, int b){ return a > b; } };",
                    "std::priority_queue<int, std::vector<int>, C> q;",
                    "q.push(1); q.push(3); q.push(2);", "q.size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(unsigned long) 3" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(unsigned long) 3" in out
                    and "(int) 1" in out,
        "expected": "`(unsigned long) 3`",
    },
    {
        "name": "barrier-lambda-completion-crashes",
        "theorem": "Diff.gen_lambda_type_internal_linkage",
        "doc": "A global `std::barrier` with a lambda completion gets a different object/symbol "
               "per PTU; `arrive_and_wait()` in a later PTU calls an invalid completion pointer "
               "and SIGSEGVs. A named functor completion, a function pointer, no completion, the "
               "same lambda with the arrival in one PTU, and a lambda barrier in a function body "
               "all work. Native clang++/libc++ prints C and exits 0. This is the C45 lambda "
               "identity issue for std::barrier.",
        "args": STDCXX_ARGS,
        "lines": ["#include <barrier>", "#include <cstdio>", "std::barrier b(1, []{ puts(\"C\"); });",
                  "b.arrive_and_wait();", "1"],
        "control": ["#include <barrier>", "#include <cstdio>",
                    "struct C { void operator()(){ puts(\"C\"); } };",
                    "std::barrier<C> b(1, C{});", "b.arrive_and_wait();", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out and "C" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out and "C" in out,
        "expected": "`(int) 1` and `C`",
    },
    {
        "name": "lambda-comparator-set-crashes",
        "theorem": "Diff.gen_lambda_type_internal_linkage",
        "doc": "A global `std::set<int, decltype(cmp)>` with a lambda comparator gets a different "
               "object/symbol per PTU; reading `s.size()` after inserts in a later PTU SIGSEGVs. "
               "The same lambda within one PTU, a function-body read, a named functor comparator, "
               "and the default comparator all return 2; native clang++/libc++ returns 2. This is "
               "the C45/C46 lambda-identity issue for std::set; std::map with a lambda also "
               "SIGSEGVs and std::unordered_map with lambda hash/equality aborts.",
        "args": STDCXX_ARGS,
        "lines": ["#include <set>", "auto cmp = [](int a, int b){ return a < b; };",
                  "std::set<int, decltype(cmp)> s(cmp);",
                  "s.insert(1); s.insert(2);", "s.size()", "1"],
        "control": ["#include <set>", "struct C { bool operator()(int a, int b){ return a < b; } };",
                    "std::set<int, C> s;",
                    "s.insert(1); s.insert(2);", "s.size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(unsigned long) 2" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(unsigned long) 2" in out
                    and "(int) 1" in out,
        "expected": "`(unsigned long) 2`",
    },
    {
        "name": "map-lambda-comparator-crashes",
        "theorem": "Diff.gen_lambda_type_internal_linkage",
        "doc": "A global `std::map<int,int,decltype(cmp)>` with a lambda comparator gets a "
               "different object/symbol per PTU; reading `m.size()` after inserts in a later PTU "
               "SIGSEGVs. A const-callable named functor, the same lambda within one PTU, and a "
               "function-body read work; native clang++/libc++ returns 2. The earlier non-const "
               "functor map failure was a libc++ diagnose_if warning, not a REPL bug.",
        "args": STDCXX_ARGS,
        "lines": ["#include <map>", "auto cmp = [](int a, int b){ return a < b; };",
                  "std::map<int,int,decltype(cmp)> m(cmp);",
                  "m[1]=2; m[2]=3;", "m.size()", "1"],
        "control": ["#include <map>",
                    "struct C { bool operator()(int a, int b) const { return a < b; } };",
                    "std::map<int,int,C> m;", "m[1]=2; m[2]=3;", "m.size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(unsigned long) 2" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(unsigned long) 2" in out
                    and "(int) 1" in out,
        "expected": "`(unsigned long) 2`",
    },
    {
        "name": "unordered-lambda-hash-aborts",
        "theorem": "Diff.gen_lambda_type_internal_linkage",
        "doc": "A global `std::unordered_map<int,int,decltype(h)>` with a lambda hash gets a "
               "different object/symbol per PTU; the later insert/size uses a corrupt duplicate "
               "and aborts with `libc++abi: terminating due to uncaught exception of type "
               "std::overflow_error: __next_prime overflow`. A const hash functor, the same "
               "lambda within one PTU, and a function-body access work; native returns 1.",
        "args": STDCXX_ARGS,
        "lines": ["#include <unordered_map>", "auto h = [](int x){ return (unsigned long)x; };",
                  "std::unordered_map<int,int,decltype(h)> m(0,h);", "m[1]=2;", "m.size()", "1"],
        "control": ["#include <unordered_map>",
                    "struct H { unsigned long operator()(int x) const { return (unsigned long)x; } };",
                    "std::unordered_map<int,int,H> m;", "m[1]=2;", "m.size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(unsigned long) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(unsigned long) 1" in out
                    and "(int) 1" in out,
        "expected": "`(unsigned long) 1`",
    },
    {
        "name": "fs-temp-path-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::filesystem::path` (`temp_directory_path()`, or the "
               "implicit path in `file_size(\"/tmp/...\")`) misses libc++ path/string helpers "
               "(`path::~path`, `__compressed_pair...first`, `__get_short_size`, ...), so "
               "materialization fails with missing symbols. A named path works; native returns "
               "false for `temp_directory_path().empty()` and 5 for `file_size`. This is the "
               "C43/C44 temporary-helper family for std::filesystem.",
        "args": STDCXX_ARGS,
        "lines": ["#include <filesystem>", "std::filesystem::temp_directory_path().empty()", "1"],
        "control": ["#include <filesystem>",
                    "std::filesystem::path p = std::filesystem::temp_directory_path();",
                    "p.empty()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(bool) false" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(bool) false" in out
                    and "(int) 1" in out,
        "expected": "`(bool) false`",
    },
    {
        "name": "temporary-std-function-crashes",
        "theorem": "Diff.gen_mangle_source_bad_identifier",
        "doc": "A temporary `std::function<int(int)>([](int x){...})(1)` at top level SIGSEGVs in "
               "the Itanium mangler (the C41 lambda-template issue). With a free function or a "
               "const functor the temporary instead misses libc++ `__function` helpers; a named "
               "std::function and the same temporary inside a function body return 2. Native "
               "clang++/libc++ returns 2.",
        "args": STDCXX_ARGS,
        "lines": ["#include <functional>",
                  "std::function<int(int)>([](int x){ return x + 1; })(1)", "1"],
        "control": ["#include <functional>",
                    "std::function<int(int)> f = [](int x){ return x + 1; };", "f(1)", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 2" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 2" in out and "(int) 1" in out,
        "expected": "`(int) 2`",
    },
    {
        "name": "temporary-unique-ptr-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::unique_ptr<int>(new int(7)).get() != 0` misses libc++ "
               "unique_ptr/compressed_pair/default_delete helper symbols (`D1`, `__value_init_tag`, "
               "`__clang_call_terminate`, ...), so materialization fails. A named unique_ptr, a "
               "function-body temporary, and native clang++/libc++ work; `make_unique` and "
               "`unique_ptr<int[]>` temporaries fail the same way. This is the C44/C50/C51 "
               "temporary-helper family for std::unique_ptr.",
        "args": STDCXX_ARGS,
        "lines": ["#include <memory>", "std::unique_ptr<int>(new int(7)).get() != 0", "1"],
        "control": ["#include <memory>", "std::unique_ptr<int> p(new int(7));", "p.get() != 0", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(bool) true" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(bool) true" in out
                    and "(int) 1" in out,
        "expected": "`(bool) true`",
    },
    {
        "name": "temporary-list-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::list<int>{1,2,3}.size()` misses libc++ list/node "
               "helpers (`__list_node`, `__compressed_pair`, `__is_overaligned_for_new`, ...), so "
               "materialization fails. Named list/deque/stack work; temporary deque, multiset, "
               "multimap, unordered_multiset, priority_queue, stack, and queue fail the same way. "
               "Native clang++/libc++ returns 3. This is the C44 temporary-helper family for the "
               "node/adaptor containers.",
        "args": STDCXX_ARGS,
        "lines": ["#include <list>", "std::list<int>{1,2,3}.size()", "1"],
        "control": ["#include <list>", "std::list<int> l{1,2,3};", "l.size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(unsigned long) 3" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(unsigned long) 3" in out
                    and "(int) 1" in out,
        "expected": "`(unsigned long) 3`",
    },
    {
        "name": "temporary-any-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::any_cast<int>(std::any(7))` misses libc++ any/storage "
               "helpers (`__any_imp::_SmallHandler`, `_Storage`, `bad_any_cast`, ...), so "
               "materialization fails. A named std::any returns 7; temporary weak_ptr and "
               "pmr::vector fail the same temporary-helper way while named versions work. "
               "Native clang++/libc++ returns 7.",
        "args": STDCXX_ARGS,
        "lines": ["#include <any>", "std::any_cast<int>(std::any(7))", "1"],
        "control": ["#include <any>", "std::any a(7);", "std::any_cast<int>(a)", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 7" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 1" in out,
        "expected": "`(int) 7`",
    },
    {
        "name": "global-init-forward-definition-fails",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A global dynamic initializer that calls a function only forward-declared at the "
               "initializer's PTU is materialized before the function is defined: the JIT "
               "reports `Symbols not found: [ __Z1fv ]`, fails the initializer and `_a`, and "
               "defining the function later does not retry. The later `a` line reports "
               "`Failed to materialize symbols: { (main, { _a }) }`. Defining the callee first, "
               "declaring and defining it in the same PTU, a pointer initializer, and a "
               "function-local static initializer all work; native clang++ prints 7.",
        "lines": ["int f();", "int a = f();", "int f(){ return 7; }", "a", "1"],
        "control": ["int f(){ return 7; }", "int a = f();", "a", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 7" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 1" in out,
        "expected": "`(int) 7`, then `(int) 1`",
    },
    {
        "name": "pragma-pack-werror-rejects",
        "theorem": "Diff.gen_pragma_pack_werror_rejected",
        "doc": "A standalone `#pragma pack(push,1)` input ends its PTU while the pack stack is "
               "still pushed, so the preprocessor diagnoses `unterminated '#pragma pack (push, "
               "...)' at end of file` and `the current #pragma pack alignment value is modified "
               "in the included file`. With `-Werror` the directive fails, `struct S` is not "
               "declared, and `sizeof(S)` prints nothing; native clang++ accepts it and gives 5. "
               "With plain warnings the layout is correct (5) but the diagnostics are spurious. "
               "A same-line `_Pragma(...)`/struct sequence works under `-Werror`.",
        "args": STDCXX_ARGS + ["-Xcc", "-Werror"],
        "lines": ["#pragma pack(push,1)", "struct S { char c; int i; };", "sizeof(S)", "1"],
        "control": ['_Pragma("pack(push,1)") struct S { char c; int i; }; '
                    '_Pragma("pack(pop)") sizeof(S)', "1"],
        "expect": lambda out, err, rc: rc == 0 and "(unsigned long) 5" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(unsigned long) 5" in out
                    and "(int) 1" in out,
        "expected": "`(unsigned long) 5`, then `(int) 1`",
    },
    {
        "name": "anon-namespace-redefinition-accepted",
        "theorem": "Diff.gen_anon_namespace_fresh_tu",
        "doc": "Within one TU, all `namespace { ... }` definitions denote the same unnamed "
               "namespace, so a second `int x` is a redefinition that native clang++ rejects. "
               "clang-repl treats each PTU's unnamed namespace as a fresh scope, accepts the "
               "duplicate, and the later `x` is ambiguous between two candidates and fails to "
               "parse. The same two definitions on one line are correctly rejected, and "
               "reopening the unnamed namespace with a different name works.",
        "lines": ["namespace { int x = 1; }", "namespace { int x = 2; }", "x", "1"],
        "control": ["namespace { int x = 1; }", "namespace { int y = 2; }", "x", "y", "1"],
        "expect": lambda out, err, rc: rc == 0 and "redefinition of 'x'" in err
                    and out.count("(int) 1") >= 2,
        "control_expect": lambda out, err, rc: rc == 0 and out.count("(int) 1") >= 2
                    and "(int) 2" in out,
        "expected": "a redefinition diagnostic, then `(int) 1` for `x` and `(int) 1`",
    },
    {
        "name": "out-of-line-dtor-temp-duplicate",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "The value printer captures a standalone `S{7}` temporary, so CodeGen needs its "
               "complete-object destructor in the current PTU. The out-of-line destructor "
               "defined in the earlier PTU is emitted again and the JIT reports a duplicate "
               "definition of the `S` destructor symbol (`__ZN1SD1Ev`/`__ZN1SD2Ev`); the "
               "`(S) @...` value line is lost. The "
               "same-PTU form, a named object, and a function-body temporary work; `S{7}.x` "
               "(member access, no value capture) also works. An out-of-line destructor defined "
               "after the standalone temporary leaves the value line but misses its cleanup "
               "destructor symbol. Native clang++ runs the same sequence.",
        "args": STDCXX_ARGS,
        "lines": ["#include <cstdio>", "struct S { int x; ~S(); };",
                  'S::~S(){ printf("dtor\\n"); }', "S{7}", "1"],
        "control": ["#include <cstdio>",
                    'struct S { int x; ~S(); }; S::~S(){ printf("dtor\\n"); } S{7}', "1"],
        "expect": lambda out, err, rc: rc == 0 and "(S)" in out and "(int) 1" in out
                    and "duplicate definition" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and "(S)" in out and "(int) 1" in out,
        "expected": "a `(S) @...` value line and `(int) 1`, no duplicate-symbol error",
    },
    {
        "name": "derived-object-duplicate-base-rtti",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "`B`'s virtual destructor is its key function, so defining `B::~B` in an earlier "
               "PTU emits B's RTTI there. A global `D obj;` in a later PTU re-emits the base "
               "RTTI and the JIT reports `duplicate definition of symbol '__ZTI1B'` (or "
               "`__ZTS1B`); the `_obj` initializer fails to materialize, `obj.d` and the next "
               "input print nothing. An inline key function, defining everything in one PTU, a "
               "class definition alone, or a `D*` pointer works. Native clang++ prints 2 and 1.",
        "args": STDCXX_ARGS,
        "lines": ["struct B { virtual ~B(); int b = 1; };", "B::~B(){}",
                  "struct D : B { int d = 2; };", "D obj;", "obj.d", "1"],
        "control": ["struct B { virtual ~B(){} int b = 1; };",
                    "struct D : B { int d = 2; };", "D obj;", "obj.d", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 2" in out and "(int) 1" in out
                    and "duplicate definition" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 2" in out and "(int) 1" in out,
        "expected": "`(int) 2` for `obj.d`, then `(int) 1`",
    },
    {
        "name": "global-object-before-key-function",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "With an inline virtual destructor, `f` is the key function, so B's vtable is "
               "emitted where `int B::f` is defined. A global `B obj;` in an earlier PTU needs "
               "the vtable and fails with `Symbols not found: [ __ZTV1B ]`; the object never "
               "materializes and defining `f` later does not recover it (`obj.f()` still "
               "reports `Failed to materialize symbols: { (main, { _obj }) }`). A heap `new B()` "
               "fails the same way; defining `f` first or using an implicit destructor works. "
               "Native clang++ prints 7.",
        "args": STDCXX_ARGS,
        "lines": ["struct B { virtual int f(); virtual ~B(){} };", "B obj;",
                  "int B::f(){ return 7; }", "obj.f()", "1"],
        "control": ["struct B { virtual int f(); virtual ~B(){} };",
                    "int B::f(){ return 7; }", "B obj;", "obj.f()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 1" in out,
        "expected": "`(int) 7` for `obj.f()`, then `(int) 1`",
    },
    {
        "name": "typeid-duplicate-base-rtti",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A polymorphic `B` with an out-of-line virtual destructor has its key function "
               "defined in an earlier PTU, so B's RTTI is emitted there. A direct "
               "`typeid(B) == typeid(B)` use in a later PTU re-emits `__ZTI1B` and the JIT reports "
               "a duplicate definition; the `(bool) true` value line is lost. An inline virtual "
               "destructor (no out-of-line key function) or defining the key function and using "
               "typeid in one PTU works. Native clang++ prints true, then 1.",
        "args": STDCXX_ARGS,
        "lines": ["#include <typeinfo>", "struct B { virtual ~B(); };", "B::~B(){}",
                  "typeid(B) == typeid(B)", "1"],
        "control": ["#include <typeinfo>", "struct B { virtual ~B(){} };",
                    "typeid(B) == typeid(B)", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(bool) true" in out and "(int) 1" in out
                    and "duplicate definition" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and "(bool) true" in out
                    and "(int) 1" in out,
        "expected": "`(bool) true`, then `(int) 1`",
    },
    {
        "name": "failed-namespace-extension-loses-namespace",
        "theorem": "Diff.gen_cleanup_erases_failed_tu_key",
        "doc": "A failed extension of an already-defined namespace rolls the PTU back and removes "
               "the `NamespaceDecl` for `N` from its parent scope, so the earlier `N::x` becomes "
               "invisible: `N::x` reports `use of undeclared identifier 'N'` and prints nothing. "
               "A later successful `namespace N { int z = 3; }` creates a fresh N with only z. "
               "A successful extension, a failed unrelated input, a failed expression mentioning "
               "N, and a failed class redefinition all keep the earlier entity. Native C++ keeps "
               "N::x after the failed extension.",
        "lines": ["namespace N { int x = 1; }", "namespace N { int y = ; }", "N::x", "1"],
        "control": ["namespace N { int x = 1; }", "namespace N { int y = 2; }",
                    "N::x", "N::y", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.count("(int) 1") >= 2
                    and "undeclared identifier 'N'" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.count("(int) 1") >= 2
                    and "(int) 2" in out,
        "expected": "the extension error, then `(int) 1` for `N::x` and `(int) 1`",
    },
    {
        "name": "static-function-state-resets",
        "theorem": "Diff.gen_static_internal_linkage",
        "doc": "`f` has internal linkage, so each later PTU emits its own copy instead of "
               "referring to the one entity. The static local resets: three calls print 1, 1, 1 "
               "instead of 1, 2, 3. `auto p = &f;` then `p == &f` is false, and a write to "
               "`static int x` in one PTU is lost when a later PTU reads its own copy. "
               "Anonymous-namespace functions behave the same; external, inline, template, and "
               "static-member functions count 1, 2, 3. Native C++ counts 1, 2, 3.",
        "args": STDCXX_ARGS,
        "lines": ["static int f(){ static int n = 0; return ++n; }", "f()", "f()", "f()", "1"],
        "control": ["inline int f(){ static int n = 0; return ++n; }", "f()", "f()", "f()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:4] ==
                    ["(int) 1", "(int) 2", "(int) 3", "(int) 1"],
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:4] ==
                    ["(int) 1", "(int) 2", "(int) 3", "(int) 1"],
        "expected": "`(int) 1`, `(int) 2`, `(int) 3`, then `(int) 1`",
    },
    {
        "name": "c-tentative-definition-double",
        "theorem": "Diff.gen_tentative_definition_emitted_per_ptu",
        "doc": "In C, `int x;` is a tentative definition; a later `int x = 5;` in the same TU "
               "defines the same object, so x is 5. clang-repl emits the tentative definition as "
               "a real definition in its PTU, so the later initialized definition is rejected as "
               "a duplicate (`duplicate definition of symbol '_x'`) and the read sees the "
               "zero-initialized tentative object: x prints 0. Arrays and struct objects fail "
               "the same way. The same two definitions in one input, `int x = 5;`, or assigning "
               "after the tentative definition works. Native clang 23 C prints 5.",
        "args": ["-Xcc", "-xc", "-Xcc", "-std=c23"],
        "lines": ["int x;", "int x = 5;", "x", "1"],
        "control": ["int x; int x = 5;", "x", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] == ["(int) 5", "(int) 1"]
                    and "duplicate definition" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(int) 5", "(int) 1"],
        "expected": "`(int) 5`, then `(int) 1`",
    },
    {
        "name": "file-scope-asm-symbols-missing",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A file-scope asm input is accepted without a diagnostic, but clang-repl never "
               "emits it into the JIT, so the `_mydata` symbol it defines is missing: `mydata` "
               "reports `Symbols not found: [ _mydata ]`. A file-scope asm function (`_myfn`) "
               "fails the same way. A normal definition works, and asm inside a function or a "
               "top-level statement block works. Native clang 23 emits the same file-scope asm "
               "(data=7 fn=7).",
        "args": ["-Xcc", "-xc", "-Xcc", "-std=c23"],
        "lines": ['__asm__(".globl _mydata\\n.data\\n_mydata: .quad 7");',
                  "extern long mydata;", "mydata", "1"],
        "control": ["long mydata = 7;", "mydata", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] == ["(long) 7", "(int) 1"],
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(long) 7", "(int) 1"],
        "expected": "`(long) 7`, then `(int) 1`",
    },
    {
        "name": "tuple-cat-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level `std::tuple_cat` returns a tuple temporary that the value printer "
               "captures, so CodeGen needs the inline libc++ tuple constructors/destructors and "
               "`__tuple_cat` helpers in the current PTU. They are not emitted: the JIT reports "
               "Symbols not found for `tuple<...>::~tuple`, `__tuple_cat`, `forward_as_tuple`, "
               "`__tuple_leaf`, string helpers, and the value line is lost. The same call in a "
               "real function body works, and a named tuple with `std::get` works. Native "
               "clang++/libc++ prints 2. This is the C44/C50/C53 temporary-helper family.",
        "args": STDCXX_ARGS,
        "lines": ["#include <tuple>", "#include <string>",
                  'std::tuple<std::string> a{"hi"}; std::tuple<int> b{2};',
                  "std::get<0>(std::tuple_cat(a,b)).size()", "1"],
        "control": ["#include <tuple>", "#include <string>",
                    'std::tuple<std::string> a{"hi"}; std::tuple<int> b{2};',
                    "int f(){ return (int)std::get<0>(std::tuple_cat(a,b)).size(); }",
                    "f()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(int) 2", "(int) 1"],
        "expected": "`(unsigned long) 2`, then `(int) 1`",
    },
    {
        "name": "deprecated-function-use-crashes",
        "theorem": "Diff.gen_getSourceRange_null_statement",
        "doc": "Sema's deprecation path calls ShouldDiagnoseAvailabilityInContext, which asks "
               "the enclosing TopLevelStmtDecl for its source range; "
               "TopLevelStmtDecl::getSourceRange() recurses and the process SIGSEGVs before the "
               "warning or the value line. A deprecated variable, member function, and function "
               "template crash the same way, and -Wno-deprecated-declarations does not help. A "
               "deprecated type only warns and works, as does a non-deprecated function. Native "
               "clang++ warns and returns 7.",
        "args": STDCXX_ARGS,
        "lines": ["[[deprecated]] int f(){ return 7; }", "f()", "1"],
        "control": ["int f(){ return 7; }", "f()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 1" in out,
        "expected": "a deprecation warning, `(int) 7`, then `(int) 1`",
    },
    {
        "name": "constructor-priority-cross-ptu",
        "theorem": "Diff.gen_ctor_priority_per_ptu",
        "doc": "Each PTU's constructors run when that PTU is materialized, so a later definition "
               "runs after an earlier one regardless of priority: the REPL prints c3, c2, body "
               "while native clang++ runs priority 200 before 300 (c2, c3, body). Destructors "
               "are the reverse (body, d2, d3 vs native body, d3, d2), and "
               "`__attribute__((init_priority(...)))` objects show the same order. Putting both "
               "functions in one PTU sorts them correctly.",
        "args": STDCXX_ARGS,
        "lines": ["#include <cstdio>",
                  '__attribute__((constructor(300))) void c3(){ printf("c3\\n"); }',
                  '__attribute__((constructor(200))) void c2(){ printf("c2\\n"); }',
                  'printf("body\\n");'],
        "control": ["#include <cstdio>",
                    '__attribute__((constructor(300))) void c3(){ printf("c3\\n"); } '
                    '__attribute__((constructor(200))) void c2(){ printf("c2\\n"); }',
                    'printf("body\\n");'],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:3] == ["c2", "c3", "body"],
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:3] ==
                    ["c2", "c3", "body"],
        "expected": "`c2`, `c3`, then `body`",
    },
    {
        "name": "dlerror-cleared-by-jit-lookup",
        "theorem": "Diff.gen_jit_lookup_clobbers_state",
        "doc": "A failed `dlopen` sets the thread-local `dlerror` state, but the JIT performs its "
               "own `dlsym` lookups between PTUs; those calls clear the state, so a later "
               "`dlerror() != nullptr` is false. Calling `dlopen` and `dlerror` in one input (or "
               "storing the result in the same input) reports the error. Native code reports the "
               "error across statements. Relatedly, a REPL-defined symbol is invisible to "
               "`dlsym(RTLD_DEFAULT, \"jitfn\")`/`dladdr`, while libc and `%lib`-loaded symbols "
               "are visible.",
        "args": STDCXX_ARGS,
        "lines": ["#include <dlfcn.h>",
                  'dlopen("/tmp/determinismo_no_such_lib.dylib", RTLD_NOW);',
                  "dlerror() != nullptr", "1"],
        "control": ["#include <dlfcn.h>",
                    '(dlopen("/tmp/determinismo_no_such_lib.dylib", RTLD_NOW), '
                    '(const char*)dlerror()) != nullptr', "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] == ["(bool) true", "(int) 1"],
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"],
        "expected": "`(bool) true`, then `(int) 1`",
    },
    {
        "name": "errno-clobbered-between-ptu",
        "theorem": "Diff.gen_jit_lookup_clobbers_state",
        "doc": "`errno` is set to 42 in one PTU but the next PTU reads 2 (ENOENT): the JIT "
               "performs its own symbol lookups before running the input, and those lookups set "
               "`errno`. Setting `errno` to 0 or 123 has the same result, and `errno == 42` is "
               "false. Setting and reading in one input, storing the value in the same input, "
               "and reading within a function body all keep 42. Native code reads 42. This is "
               "the errno counterpart of the C69 dlerror state pollution.",
        "args": STDCXX_ARGS,
        "lines": ["#include <cerrno>", "errno = 42;", "errno", "1"],
        "control": ["#include <cerrno>", "errno = 42; errno", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] == ["(int) 42", "(int) 1"],
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(int) 42", "(int) 1"],
        "expected": "`(int) 42`, then `(int) 1`",
    },
    {
        "name": "file-status-temp-missing-dtor",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "With a named path (so C50's path temporary is not involved), `status(p)` returns "
               "a file_status temporary. The expression emits its complete-object destructor "
               "call but not the destructor definition, so the JIT reports Symbols not found "
               "for `__ZNSt3__14__fs10filesystem11file_statusD1B8ne180100Ev` and the `(bool) "
               "true` line is lost. A named `file_status st = status(p); st.type()` and the same "
               "expression inside a function body work. A temporary "
               "`directory_entry(p).exists()` misses `directory_entry::~directory_entry`; a named "
               "entry works. Native clang++/libc++ returns true.",
        "args": STDCXX_ARGS,
        "lines": ["#include <filesystem>", 'std::filesystem::path p("/tmp");',
                  "std::filesystem::status(p).type() == std::filesystem::file_type::directory",
                  "1"],
        "control": ["#include <filesystem>", 'std::filesystem::path p("/tmp");',
                    "std::filesystem::file_status st = std::filesystem::status(p);",
                    "st.type() == std::filesystem::file_type::directory", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] == ["(bool) true", "(int) 1"]
                    and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"],
        "expected": "`(bool) true`, then `(int) 1`",
    },
    {
        "name": "u8string-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary std::basic_string<char8_t> emits its constructors/destructor "
               "calls but not the inline libc++ char8_t string helpers; the JIT reports Symbols "
               "not found for basic_string<char8_t>::~basic_string and allocator<char8_t>, "
               "__libcpp_operator_new, __get_short_size, __wrap_iter, and related helpers, so "
               "the size line is lost. A named `std::u8string s = u8\"/tmp/abc\"; s.size()` and "
               "the same temporary inside a function body work. `path::u8string()` at top level "
               "fails the same way; storing it in a named u8string works. C37 is the char8_t value "
               "printer; this is the string-helper counterpart.",
        "args": STDCXX_ARGS,
        "lines": ["#include <string>", 'std::u8string(u8"/tmp/abc").size()', "1"],
        "control": ["#include <string>", 'std::u8string s = u8"/tmp/abc";', "s.size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 8", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 8", "(int) 1"],
        "expected": "`(unsigned long) 8`, then `(int) 1`",
    },
    {
        "name": "u16string-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary std::basic_string<char16_t> constructed from a literal "
               "emits its constructor/destructor calls but not the inline char16_t string "
               "helpers; the JIT reports Symbols not found for basic_string<char16_t>::~"
               "basic_string and char_traits<char16_t> helpers, and the size line is lost. A "
               "named `std::u16string s = u\"/tmp/abc\"; s.size()` and the same temporary inside "
               "a function body work. `std::u32string` from `U\"...\"` fails the same way. "
               "`std::wstring` temporaries work, and `path::u16string()`/`u32string()` "
               "temporaries work. C15 is the char16_t/char32_t value printer; C72 is the char8_t "
               "string case.",
        "args": STDCXX_ARGS,
        "lines": ["#include <string>", 'std::u16string(u"/tmp/abc").size()', "1"],
        "control": ["#include <string>", 'std::u16string s = u"/tmp/abc";', "s.size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 8", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 8", "(int) 1"],
        "expected": "`(unsigned long) 8`, then `(int) 1`",
    },
    {
        "name": "temporary-async-future-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::future` produced by `std::async` emits its "
               "construction/destruction and async-state calls but not the inline future/async "
               "helpers; the JIT reports Symbols not found for the thread-struct/default-delete/"
               "tuple machinery, and the `(int) 7` line is lost. A named `auto fut = "
               "std::async(std::launch::async, f); fut.get()` and the same one-liner inside a "
               "function body work. Named top-level `std::promise`/`std::packaged_task` forms "
               "also miss their helpers while function-body forms work. Native clang++/libc++ "
               "returns 7.",
        "args": STDCXX_ARGS,
        "lines": ["#include <future>", "int f(){ return 7; }",
                  "std::async(std::launch::async, f).get()", "1"],
        "control": ["#include <future>", "int f(){ return 7; }",
                    "auto fut = std::async(std::launch::async, f);", "fut.get()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] == ["(int) 7", "(int) 1"]
                    and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(int) 7", "(int) 1"],
        "expected": "`(int) 7`, then `(int) 1`",
    },
    {
        "name": "pragma-attribute-region-per-ptu",
        "theorem": "Diff.gen_pragma_attribute_unterminated",
        "doc": "Native clang++ accepts a `#pragma clang attribute push(noinline)` / function / "
               "`pop` sequence and returns 7. Each clang-repl input is a separate file for "
               "pragma-region accounting, so the push is reported as `unterminated '#pragma "
               "clang attribute push' at end of file`, the function inside the region is lost "
               "(`f` undeclared), and the pop cannot match. A same-line `_Pragma` push/function/"
               "pop sequence works. `#pragma clang assume_nonnull begin`/`end` has the same "
               "problem (begin `was not ended within this file`, end `not currently inside`), "
               "while same-line `_Pragma`s work.",
        "args": STDCXX_ARGS,
        "lines": ["#pragma clang attribute push(__attribute__((noinline)), apply_to=function)",
                  "int f(){ return 7; }", "#pragma clang attribute pop", "f()", "1"],
        "control": ['_Pragma("clang attribute push(__attribute__((noinline)), '
                    'apply_to=function)") int f(){ return 7; } '
                    '_Pragma("clang attribute pop")', "f()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 7" in out and "(int) 1" in out
                    and "unterminated" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(int) 7", "(int) 1"],
        "expected": "`(int) 7`, then `(int) 1`",
    },
    {
        "name": "temporary-future-from-named-producer",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "The producer is named, but `p.get_future()` returns a temporary std::future and "
               "the member call `.valid()` needs its inline future/async helpers. They are not "
               "emitted: the JIT reports Symbols not found for future/lock_guard/mutex/shared-"
               "count machinery, and the `(bool) true` line is lost. Storing the future in a "
               "named variable (`auto f = p.get_future(); f.valid()`) and the same expression "
               "inside a function body work. A named std::packaged_task with "
               "`t.get_future().valid()` fails the same way; a named future from it works. "
               "Optional/variant/tuple/array temporaries with string payloads fail the same "
               "temporary-helper way.",
        "args": STDCXX_ARGS,
        "lines": ["#include <future>", "std::promise<int> p;", "p.get_future().valid()", "1"],
        "control": ["#include <future>", "std::promise<int> p;",
                    "auto f = p.get_future();", "f.valid()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"],
        "expected": "`(bool) true`, then `(int) 1`",
    },
    {
        "name": "directory-iterator-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "With a named path (so C50's path temporary is not involved), a top-level "
               "temporary `directory_iterator(p)` is dereferenced. The expression emits the "
               "iterator and entry path/string calls but not the inline libc++ definitions: the "
               "JIT reports Symbols not found for `directory_iterator::~directory_iterator`, "
               "`path::string`, and related helpers, and the `(bool) true` line is lost. A named "
               "`directory_iterator it(p); (*it).path()...` and the same expression inside a "
               "function body work, as does a range-for over the iterator. `space`/`last_"
               "write_time` with a literal path fail via C50's path temporary; seed_seq, "
               "temporary shared_mutex, and wstring_convert have their own temporary-helper "
               "misses. Native clang++/libc++ returns true.",
        "args": STDCXX_ARGS,
        "lines": ["#include <filesystem>", 'std::filesystem::path p("/tmp");',
                  "(*std::filesystem::directory_iterator(p)).path().string().size() != 0",
                  "1"],
        "control": ["#include <filesystem>", 'std::filesystem::path p("/tmp");',
                    "std::filesystem::directory_iterator it(p);",
                    "(*it).path().string().size() != 0", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"],
        "expected": "`(bool) true`, then `(int) 1`",
    },
    {
        "name": "seed-seq-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::seed_seq` used for its value-returning `.size()` "
               "emits the construction/size call but not the inline libc++ helpers "
               "(`allocator<unsigned>`, `min`, and related code); the JIT reports Symbols not "
               "found and the `(unsigned long) 3` line is lost. A named `std::seed_seq "
               "s{1,2,3}; s.size()` and the same temporary inside a function body work. A "
               "temporary `.generate(a, a+3)` side-effect call works. Native clang++/libc++ "
               "returns 3. Temporary `shared_mutex` and `wstring_convert` are further "
               "unrecorded helper misses; named/function-body forms work.",
        "args": STDCXX_ARGS,
        "lines": ["#include <random>", "std::seed_seq{1,2,3}.size()", "1"],
        "control": ["#include <random>", "std::seed_seq s{1,2,3};", "s.size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 3", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 3", "(int) 1"],
        "expected": "`(unsigned long) 3`, then `(int) 1`",
    },
    {
        "name": "wstring-convert-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::wstring_convert` used for its value-returning "
               "`.to_bytes(L\"hi\").size()` emits the conversion call but not the inline libc++ "
               "string/codecvt helpers; the JIT reports Symbols not found and the `(unsigned "
               "long) 2` line is lost. A named converter and the same temporary inside a "
               "function body work. Native clang++/libc++ returns 2. The facility is deprecated "
               "but present; this is the C44/C72/C73 temporary-string-helper family for the "
               "codecvt converter.",
        "args": STDCXX_ARGS,
        "lines": ["#include <codecvt>", "#include <locale>", "#include <string>",
                  "std::wstring_convert<std::codecvt_utf8<wchar_t>>{}.to_bytes(L\"hi\").size()",
                  "1"],
        "control": ["#include <codecvt>", "#include <locale>", "#include <string>",
                    "std::wstring_convert<std::codecvt_utf8<wchar_t>> c;",
                    "c.to_bytes(L\"hi\").size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"],
        "expected": "`(unsigned long) 2`, then `(int) 1`",
    },
    {
        "name": "regex-iterator-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::sregex_iterator` is dereferenced to get the first "
               "match. The expression emits the iterator/match calls but not the inline libc++ "
               "regex/vector helpers; the JIT reports Symbols not found for the match/vector "
               "machinery and the `(unsigned long) 2` line is lost. A named "
               "`std::sregex_iterator it(...); (*it).str().size()` and the same dereference "
               "inside a function body work. `std::sregex_token_iterator` fails the same way. "
               "Temporary `std::pmr::string` and `std::expected<std::string,int>` also miss "
               "helper definitions while named/function-body forms work. Native clang++/libc++ "
               "returns 2.",
        "args": STDCXX_ARGS,
        "lines": ["#include <regex>", "#include <string>",
                  'std::string s = "a1 b2"; std::regex re("[a-z][0-9]");',
                  "(*std::sregex_iterator(s.begin(), s.end(), re)).str().size()", "1"],
        "control": ["#include <regex>", "#include <string>",
                    'std::string s = "a1 b2"; std::regex re("[a-z][0-9]");',
                    "std::sregex_iterator it(s.begin(), s.end(), re);",
                    "(*it).str().size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"],
        "expected": "`(unsigned long) 2`, then `(int) 1`",
    },
    {
        "name": "expected-string-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::expected<std::string,int>` used for its "
               "value-returning `.value().size()` emits the construction/value calls but not "
               "the inline libc++ expected/string helpers (`expected::value`, "
               "`bad_expected_access`, string storage, and related code); the JIT reports "
               "Symbols not found and the `(unsigned long) 2` line is lost. A named expected and "
               "the same temporary inside a function body work. A temporary `std::pmr::string` "
               "fails the same way while named/function-body forms work. Native clang++/libc++ "
               "returns 2. This is the C44/C72/C76 temporary-helper family for expected/pmr "
               "strings.",
        "args": STDCXX23_ARGS,
        "lines": ["#include <expected>", "#include <string>",
                  "std::expected<std::string,int>(std::string(\"hi\")).value().size()", "1"],
        "control": ["#include <expected>", "#include <string>",
                    "std::expected<std::string,int> e(std::string(\"hi\"));",
                    "e.value().size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"],
        "expected": "`(unsigned long) 2`, then `(int) 1`",
    },
    {
        "name": "pmr-string-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::pmr::string` used for its value-returning `.size()` "
               "emits its construction/size calls but not the inline libc++ pmr/string helpers; "
               "the JIT reports Symbols not found and the `(unsigned long) 2` line is lost. A "
               "named `std::pmr::string s(\"hi\"); s.size()` and the same temporary inside a "
               "function body work. Native clang++/libc++ returns 2. This is the "
               "C44/C72/C81 temporary-helper family for allocator-aware strings.",
        "args": STDCXX_ARGS,
        "lines": ["#include <memory_resource>", "#include <string>",
                  "std::pmr::string(std::pmr::string(\"hi\")).size()", "1"],
        "control": ["#include <memory_resource>", "#include <string>",
                    "std::pmr::string s(\"hi\");", "s.size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"],
        "expected": "`(unsigned long) 2`, then `(int) 1`",
    },
    {
        "name": "stringbuf-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::stringbuf` used for its value-returning "
               "`.str().size()` emits its construction/str calls but not the inline libc++ "
               "stream-buffer/string helpers (`basic_stringbuf::__init_buf_ptrs`, string "
               "storage, and related code); the JIT reports Symbols not found and the "
               "`(unsigned long) 2` line is lost. A named `std::stringbuf b(\"hi\"); "
               "b.str().size()` and the same temporary inside a function body work. "
               "`std::match_results` and `recursive_directory_iterator` temporaries show the "
               "same helper miss. Native clang++/libc++ returns 2. This is the "
               "C44/C71/C77/C80 temporary-helper family.",
        "args": STDCXX_ARGS,
        "lines": ["#include <sstream>", "std::stringbuf(\"hi\").str().size()", "1"],
        "control": ["#include <sstream>", "std::stringbuf b(\"hi\");", "b.str().size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"],
        "expected": "`(unsigned long) 2`, then `(int) 1`",
    },
    {
        "name": "match-results-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::match_results` used for its value-returning "
               "`.empty()` emits its construction/empty call but not the inline libc++ "
               "regex/vector helpers (`sub_match` storage, allocator deallocate, and related "
               "code); the JIT reports Symbols not found and the `(bool) true` line is lost. A "
               "named match_results and the same temporary inside a function body work. A "
               "temporary `recursive_directory_iterator` shows the same helper miss. Native "
               "clang++/libc++ returns true. This is the C44/C77/C80/C83 temporary-helper family "
               "for regex/filesystem objects.",
        "args": STDCXX_ARGS,
        "lines": ["#include <regex>", "#include <string>",
                  "std::match_results<std::string::const_iterator>{}.empty()", "1"],
        "control": ["#include <regex>", "#include <string>",
                    "std::match_results<std::string::const_iterator> m;", "m.empty()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"],
        "expected": "`(bool) true`, then `(int) 1`",
    },
    {
        "name": "recursive-iterator-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "With a named path, a top-level temporary "
               "`recursive_directory_iterator(p)` is dereferenced. The expression emits the "
               "iterator/entry path calls but not the inline libc++ iterator/string definitions; "
               "the JIT reports Symbols not found for "
               "`recursive_directory_iterator::~recursive_directory_iterator`, "
               "`directory_entry::path`, and related helpers, and the `(bool) true` line is "
               "lost. A named iterator and the same expression inside a function body work, as "
               "does a range-for. Native clang++/libc++ returns true. This is the "
               "C77/C83/C84 temporary-helper family for the recursive iterator.",
        "args": STDCXX_ARGS,
        "lines": ["#include <filesystem>", 'std::filesystem::path p("/tmp");',
                  "(*std::filesystem::recursive_directory_iterator(p)).path().string().size() != 0",
                  "1"],
        "control": ["#include <filesystem>", 'std::filesystem::path p("/tmp");',
                    "std::filesystem::recursive_directory_iterator it(p);",
                    "(*it).path().string().size() != 0", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"],
        "expected": "`(bool) true`, then `(int) 1`",
    },
    {
        "name": "istringstream-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::istringstream` used for its value-returning "
               "`.get()` emits its construction/get calls but not the inline libc++ "
               "stream/string helpers (`basic_streambuf::setg`, string storage, and related "
               "code); the JIT reports Symbols not found and the `(int) 52` line is lost. A "
               "named `std::istringstream is(\"42\"); is.get()` and the same temporary inside a "
               "function body work. `std::ostringstream` and `std::stringstream` temporaries "
               "fail the same way. Native clang++/libc++ returns 52. This is the "
               "C44/C83 temporary-helper family for stream objects.",
        "args": STDCXX_ARGS,
        "lines": ["#include <sstream>", "std::istringstream(\"42\").get()", "1"],
        "control": ["#include <sstream>", "std::istringstream is(\"42\");", "is.get()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(int) 52", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(int) 52", "(int) 1"],
        "expected": "`(int) 52`, then `(int) 1`",
    },
    {
        "name": "ostringstream-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::ostringstream` used for its value-returning "
               "`.str().size()` emits its construction/str calls but not the inline libc++ "
               "stream/string helpers; the JIT reports Symbols not found and the `(unsigned "
               "long) 0` line is lost. A named `std::ostringstream os; os.str().size()` and the "
               "same temporary inside a function body work. `std::istringstream` and "
               "`std::stringstream` temporaries fail the same way. Native clang++/libc++ returns "
               "0. This is the C44/C83/C86 temporary-helper family for stream objects.",
        "args": STDCXX_ARGS,
        "lines": ["#include <sstream>", "std::ostringstream().str().size()", "1"],
        "control": ["#include <sstream>", "std::ostringstream os;", "os.str().size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 0", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 0", "(int) 1"],
        "expected": "`(unsigned long) 0`, then `(int) 1`",
    },
    {
        "name": "stringstream-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::stringstream` used for its value-returning "
               "`.str().size()` emits its construction/str calls but not the inline libc++ "
               "stream/string helpers; the JIT reports Symbols not found and the `(unsigned "
               "long) 0` line is lost. A named `std::stringstream ss; ss.str().size()` and the "
               "same temporary inside a function body work. `std::istringstream` and "
               "`std::ostringstream` temporaries fail the same way. Native clang++/libc++ "
               "returns 0. This is the C44/C83/C86/C87 temporary-helper family for stream "
               "objects.",
        "args": STDCXX_ARGS,
        "lines": ["#include <sstream>", "std::stringstream().str().size()", "1"],
        "control": ["#include <sstream>", "std::stringstream ss;", "ss.str().size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 0", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 0", "(int) 1"],
        "expected": "`(unsigned long) 0`, then `(int) 1`",
    },
    {
        "name": "variant-string-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::variant<std::string,int>` used for its "
               "value-returning `std::get<...>().size()` emits its construction/get calls but "
               "not the inline libc++ variant/string helpers; the JIT reports Symbols not found "
               "and the `(unsigned long) 2` line is lost. A named variant and the same temporary "
               "inside a function body work. Temporary `std::optional<std::string>`, "
               "`std::tuple<std::string>`, and `std::array<std::string,1>` fail the same way "
               "while named/function-body forms work. Native clang++/libc++ returns 2. This is "
               "the C44/C76/C81 temporary-helper family for vocabulary types with string "
               "payloads.",
        "args": STDCXX_ARGS,
        "lines": ["#include <variant>", "#include <string>",
                  "std::get<std::string>(std::variant<std::string,int>(std::string(\"hi\"))).size()",
                  "1"],
        "control": ["#include <variant>", "#include <string>",
                    "std::variant<std::string,int> v(std::string(\"hi\"));",
                    "std::get<std::string>(v).size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"],
        "expected": "`(unsigned long) 2`, then `(int) 1`",
    },
    {
        "name": "optional-string-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::optional<std::string>` used for its value-returning "
               "`.value().size()` emits its construction/value calls but not the inline libc++ "
               "optional/string helpers; the JIT reports Symbols not found and the `(unsigned "
               "long) 2` line is lost. A named optional and the same temporary inside a "
               "function body work. Temporary `std::tuple<std::string>` and "
               "`std::array<std::string,1>` fail the same way while named/function-body forms "
               "work. Native clang++/libc++ returns 2. This is the C44/C76/C81/C89 "
               "temporary-helper family for vocabulary types with string payloads.",
        "args": STDCXX_ARGS,
        "lines": ["#include <optional>", "#include <string>",
                  "std::optional<std::string>(std::string(\"hi\")).value().size()", "1"],
        "control": ["#include <optional>", "#include <string>",
                    "std::optional<std::string> o(std::string(\"hi\"));",
                    "o.value().size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"],
        "expected": "`(unsigned long) 2`, then `(int) 1`",
    },
    {
        "name": "tuple-string-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::tuple<std::string>` used for its value-returning "
               "`std::get<0>(...).size()` emits its construction/get calls but not the inline "
               "libc++ tuple/string helpers; the JIT reports Symbols not found and the `(unsigned "
               "long) 2` line is lost. A named tuple and the same temporary inside a function "
               "body work. A temporary `std::array<std::string,1>` fails the same way while "
               "named/function-body forms work. Native clang++/libc++ returns 2. This is the "
               "C44/C66/C76/C81/C89 temporary-helper family for tuple/array vocabulary types "
               "with string payloads.",
        "args": STDCXX_ARGS,
        "lines": ["#include <tuple>", "#include <string>",
                  "std::get<0>(std::tuple<std::string>(std::string(\"hi\"))).size()", "1"],
        "control": ["#include <tuple>", "#include <string>",
                    "std::tuple<std::string> t(std::string(\"hi\"));",
                    "std::get<0>(t).size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"],
        "expected": "`(unsigned long) 2`, then `(int) 1`",
    },
    {
        "name": "array-string-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::array<std::string,1>` used for its value-returning "
               "`[0].size()` emits its construction/index calls but not the inline libc++ "
               "array/string helpers; the JIT reports Symbols not found and the `(unsigned long) "
               "2` line is lost. A named array and the same temporary inside a function body "
               "work. Native clang++/libc++ returns 2. This is the "
               "C44/C66/C76/C81/C89/C91 temporary-helper family for tuple/array vocabulary "
               "types with string payloads.",
        "args": STDCXX_ARGS,
        "lines": ["#include <array>", "#include <string>",
                  "std::array<std::string,1>{std::string(\"hi\")}[0].size()", "1"],
        "control": ["#include <array>", "#include <string>",
                    "std::array<std::string,1> a{std::string(\"hi\")};",
                    "a[0].size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"],
        "expected": "`(unsigned long) 2`, then `(int) 1`",
    },
    {
        "name": "shared-future-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::shared_future` produced by `future::share()` used "
               "for its value-returning `.valid()` emits the share/valid calls but not the inline "
               "libc++ shared-future helpers; the JIT reports Symbols not found and the `(bool) "
               "true` line is lost. A named `auto sf = fut.share(); sf.valid()` and the same "
               "temporary inside a function body work. Native clang++/libc++ returns true. "
               "`.share().get()` on a temporary additionally returns a reference whose shared "
               "state is destroyed before deferred printing (the C42 dangling-result pattern). "
               "This is the C44/C74/C76 temporary-helper family for future objects.",
        "args": STDCXX_ARGS,
        "lines": ["#include <future>", "int f(){ return 7; }",
                  "auto fut = std::async(std::launch::async, f);", "fut.share().valid()", "1"],
        "control": ["#include <future>", "int f(){ return 7; }",
                    "auto fut = std::async(std::launch::async, f);",
                    "auto sf = fut.share();", "sf.valid()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(bool) true", "(int) 1"],
        "expected": "`(bool) true`, then `(int) 1`",
    },
    {
        "name": "pair-string-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::pair<std::string,int>` used for its value-returning "
               "`.first.size()` emits its construction/first calls but not the inline libc++ "
               "pair/string helpers; the JIT reports Symbols not found and the `(unsigned long) "
               "2` line is lost. A named pair and the same temporary inside a function body "
               "work. Native clang++/libc++ returns 2. This is the C44/C76/C89/C91/C92 "
               "temporary-helper family for vocabulary types with string payloads.",
        "args": STDCXX_ARGS,
        "lines": ["#include <utility>", "#include <string>",
                  "std::pair<std::string,int>(std::string(\"hi\"),1).first.size()", "1"],
        "control": ["#include <utility>", "#include <string>",
                    "std::pair<std::string,int> p(std::string(\"hi\"),1);",
                    "p.first.size()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(unsigned long) 2", "(int) 1"],
        "expected": "`(unsigned long) 2`, then `(int) 1`",
    },
    {
        "name": "valarray-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::valarray<int>` used for its value-returning "
               "`.sum()` emits its construction/sum calls but not the inline libc++ valarray "
               "helpers; the JIT reports Symbols not found and the `(int) 6` line is lost. A "
               "named valarray and the same temporary inside a function body work. Native "
               "clang++/libc++ returns 6. This is the C44/C76/C89/C91/C92/C94 temporary-helper "
               "family for value-returning container temporaries.",
        "args": STDCXX_ARGS,
        "lines": ["#include <valarray>", "std::valarray<int>{1,2,3}.sum()", "1"],
        "control": ["#include <valarray>", "std::valarray<int> v{1,2,3};",
                    "v.sum()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(int) 6", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(int) 6", "(int) 1"],
        "expected": "`(int) 6`, then `(int) 1`",
    },
    {
        "name": "void-expr-no-semicolon-dropped",
        "theorem": "Diff.gen_visitBuiltin_void_drops_expr",
        "doc": "A top-level void-returning expression without a trailing semicolon is "
               "silently not evaluated: `f()` neither runs `f` nor prints anything, while "
               "`f();` runs it. The value-printing wrapper from `convertExprToValue` "
               "(`InterpreterValuePrinter.cpp:427-429`) has a `void` branch that returns "
               "NoAlloc without appending the expression to the synthesized "
               "`__clang_Interpreter_SetValueNoAlloc` call, so the parsed expression is never "
               "a subexpression of the code that runs. The semicolon path skips "
               "`convertExprToValue` and emits an ordinary statement. `(void)printf`, "
               "`static_cast<void>`, comma/conditional void expressions, and void lambdas are "
               "dropped the same way; `exit(0)` and `abort()` are silently ignored without the "
               "semicolon, while `exit(0);` exits and `abort();` raises SIGABRT. Non-void calls "
               "and `{ f(); }` run normally. Native C++ runs the call in every form.",
        "lines": ["int n = 0;", "void f(){ ++n; }", "f()", "f();", "n", "1"],
        "control": ["int n = 0;", "void f(){ ++n; }", "f();", "f();", "n", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(int) 2", "(int) 1"] and "error" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(int) 2", "(int) 1"],
        "expected": "`(int) 2`, then `(int) 1`: both `f()` calls run; the control with both "
                    "semicolons prints the same",
    },
    {
        "name": "function-redef-error-loses-function",
        "theorem": "Diff.gen_function_redef_loses",
        "doc": "A failed function redefinition removes the earlier function from lookup: after "
               "`int f(){ return 1; }`, `f()`, and a rejected `int f(){ return 2; }`, the next "
               "`f()` reports `use of undeclared identifier 'f'`. `CleanUpPTU` "
               "(`IncrementalParser.cpp:194-217`) erases a lookup key when every entry belongs "
               "to the failed PTU; a function redefinition is a redeclaration, so the lookup "
               "representative is the new `FunctionDecl` from the current PTU and the earlier "
               "definition is not a separate entry. A failed record or variable redefinition "
               "leaves the earlier entity as the lookup representative, so the name survives; "
               "native C++ keeps the prior function after the diagnostic. "
               "`Diff.gen_function_redef_loses` runs the translated `CleanUpPTU` on a fake map: "
               "a current-PTU-only entry reaches `RemoveAll`, is pushed to `KeysToErase`, and "
               "`erase` clears the key; a prior-PTU entry keeps it.",
        "lines": ["int f(){ return 1; }", "f()", "int f(){ return 2; }", "f()", "1"],
        "control": ["struct S { static int f(){ return 1; } };", "S::f()",
                    "struct S { static int f(){ return 2; } };", "S::f()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:3] ==
                    ["(int) 1", "(int) 1", "(int) 1"] and
                    "use of undeclared identifier 'f'" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:3] ==
                    ["(int) 1", "(int) 1", "(int) 1"],
        "expected": "`(int) 1` for the call after the rejected function redefinition; the "
                    "class-static control prints three `(int) 1` lines",
    },
    {
        "name": "operator-new-late-replacement-not-used",
        "theorem": "Diff.gen_c98_kernel",
        "doc": "A call site that allocates before a later global `operator new` replacement is "
               "resolved to libc++'s `operator new` and is not rebound when the replacement is "
               "defined. `alloc()` before and after the replacement prints no `NEW`; the same "
               "`alloc()` first called after the replacement prints `NEW`. Native clang++ "
               "applies the replacement to both calls. `OrcIncrementalExecutor::addModule` "
               "(`OrcIncrementalExecutor.cpp:60-66`) adds each PTU to the main JITDylib; ORC's "
               "lazy call stubs are patched on first use, and a later strong definition does "
               "not update an already-patched stub. This is the symbol-interposition "
               "counterpart of C55's eager global initializer. The generated `addModule` body "
               "is checked by `Diff.gen_addModule_creates_main_rt` (it creates the resource "
               "tracker on `getMainJITDylib()`). `Diff.gen_c98_kernel` is fully kernel-checked: "
               "the actual release `Core.cpp` `defineImpl` body (`GenJITCore`, containers "
               "external) completes without a link/materialization call; the actual JITLink "
               "`JITLinkerBase::linkPhase3` (`GenJITLink`) runs the actual "
               "`MachOJITLinker_x86_64::fixUpBlocks`/`x86_64::applyFixup` exactly once, writing "
               "the Pointer64 call slot at 0x1000, and the `unique_ptr` ownership transfer plus "
               "phase-4 destruction leave both the caller's handle and the linker's graph member "
               "null, so there is no graph left to relink, and the call site keeps its first "
               "binding.",
        "args": STDCXX_ARGS,
        "lines": ["#include <cstdio>", "#include <cstdlib>", "#include <new>",
                  "void* alloc(){ return new int(5); }", "alloc()",
                  "void* operator new(unsigned long n){ std::puts(\"NEW\"); void* p=std::malloc(n?n:1); if(!p) throw std::bad_alloc(); return p; }",
                  "alloc()", "1"],
        "control": ["#include <cstdio>", "#include <cstdlib>", "#include <new>",
                    "void* alloc(){ return new int(5); }",
                    "void* operator new(unsigned long n){ std::puts(\"NEW\"); void* p=std::malloc(n?n:1); if(!p) throw std::bad_alloc(); return p; }",
                    "alloc()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.count("NEW") == 1
                    and "(int) 1" in out and "error" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.count("NEW") == 1
                    and "(int) 1" in out,
        "expected": "the call after the replacement prints `NEW`; native applies the "
                    "replacement to both calls",
    },
    {
        "name": "if-expression-body-missing-semicolon-crashes",
        "theorem": "Diff.gen_ifSemi_passes_nonExpr",
        "doc": "A top-level `if` whose body is an expression and whose final semicolon is "
               "missing (`if (1) 2`) is accepted as an `IfStmt` and marked semi-missing at the "
               "end of the input. `InProcessPrintingASTConsumer::HandleTopLevelDecl` "
               "(`IncrementalAction.cpp:143-153`) then does `cast<Expr>(TLSD->getStmt())` "
               "without checking the statement kind and passes the `IfStmt` to "
               "`convertExprToValue`, which SIGSEGVs. `if (1) 2;` and `if (1) { }` are fine; "
               "`if (1) f()` and `if (1) x=1` crash the same way. This is a distinct non-Expr "
               "cast from C28's null `return` statement and C96's valid void expression.",
        "lines": ["if (1) 2", "1"],
        "control": ["if (1) 2;", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the malformed `if` is diagnosed and the next input prints `(int) 1`",
    },
    {
        "name": "pragma-weak-alias-crashes",
        "theorem": "Diff.gen_genModule_null_release",
        "doc": "A valid `#pragma weak alias = target` SIGSEGVs in `GenModule` once the target is "
               "declared. Native clang++ and clang compile and run the same pragma. Sema's "
               "`ActOnPragmaWeakAlias` (`SemaDecl.cpp:21271-21287`) clones the target into a "
               "new `NamedDecl` with `AliasAttr` and `WeakAttr` and pushes it onto "
               "`WeakTopLevelDecl` (`SemaDeclAttr.cpp:8799-8814`); `IncrementalParser` hands the "
               "weak decl to the AST consumer (`IncrementalParser.cpp:96-100`) and the "
               "subsequent `IncrementalAction::GenModule()` crashes. The pragma does not need to "
               "be followed by a call. `#pragma weak target` works; the alias form with an "
               "undeclared target only warns.",
        "lines": ["extern \"C\" int target();", "#pragma weak alias = target", "1"],
        "control": ["extern \"C\" int target();", "#pragma weak target", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "expected": "the alias pragma is accepted and the next input prints `(int) 1`",
    },
    {
        "name": "shared-ptr-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::shared_ptr<int>` constructed directly from a raw "
               "pointer misses the inline libc++ `__shared_ptr_pointer`, `__compressed_pair`, "
               "deleter, and `__libcpp_deallocate` helpers; the JIT reports Symbols not found "
               "and the `(long) 1` line is lost. A named shared_ptr, the same temporary inside "
               "a function body, and `std::make_shared<int>(4).use_count()` all work. The bare "
               "temporary prints an address but reports the missing `D2` destructor. Native "
               "clang++/libc++ prints 1. This is the C44/C52/C93 temporary-helper family for "
               "`std::shared_ptr`.",
        "args": STDCXX_ARGS,
        "lines": ["#include <memory>",
                  "std::shared_ptr<int>(new int(3)).use_count()", "1"],
        "control": ["#include <memory>", "std::shared_ptr<int> sp(new int(3));",
                    "sp.use_count()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(long) 1", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(long) 1", "(int) 1"],
        "expected": "`(long) 1`, then `(int) 1`",
    },
    {
        "name": "weak-ptr-temp-missing-helpers",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A top-level temporary `std::weak_ptr<int>` constructed from a shared_ptr misses "
               "the inline libc++ `weak_ptr`/`__shared_weak_count`/`__libcpp_relaxed_load` "
               "helpers; the JIT reports Symbols not found and the `(long) 1` line is lost. "
               "`.expired()`, `.lock().use_count()`, and a default `std::weak_ptr<int>{}` "
               "temporary fail the same way. A named weak_ptr and the same temporary inside a "
               "function body work; the bare temporary prints an address but reports the "
               "missing `D2` destructor. Native clang++/libc++ works. This is the "
               "C44/C52/C93/C101 temporary-helper family for `std::weak_ptr`.",
        "args": STDCXX_ARGS,
        "lines": ["#include <memory>", "std::shared_ptr<int> sp(new int(3));",
                  "std::weak_ptr<int>(sp).use_count()", "1"],
        "control": ["#include <memory>", "std::shared_ptr<int> sp(new int(3));",
                    "std::weak_ptr<int> wp(sp);", "wp.use_count()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(long) 1", "(int) 1"] and "Symbols not found" not in err,
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(long) 1", "(int) 1"],
        "expected": "`(long) 1`, then `(int) 1`",
    },
    {
        "name": "custom-deleter-temp-mangler-crash",
        "theorem": "Diff.gen_mangle_source_bad_identifier",
        "doc": "A top-level temporary `std::shared_ptr<int>` constructed with a lambda deleter "
               "SIGSEGVs in `CXXNameMangler::mangleUnqualifiedName` (the stack shows repeated "
               "mangleUnqualifiedName / manglePrefix / mangleNestedName frames) while naming "
               "the constructor specialization's lambda closure type; the lambda has no "
               "enclosing function context at top level. A named shared_ptr with the same "
               "deleter and the same temporary inside a function body work; native clang++ "
               "prints 1. `std::unique_ptr<int, void(*)(int*)>(new int(3), lambda)` crashes the "
               "same way. This is the C16/C41 top-level-lambda mangler root for smart-pointer "
               "constructor templates; a free-function deleter instead hits the C101 "
               "missing-helper path.",
        "args": STDCXX_ARGS,
        "lines": ["#include <memory>",
                  "std::shared_ptr<int>(new int(3), [](int* p){ delete p; }).use_count()", "1"],
        "control": ["#include <memory>",
                    "std::shared_ptr<int> sp(new int(3), [](int* p){ delete p; });",
                    "sp.use_count()", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(long) 1", "(int) 1"],
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(long) 1", "(int) 1"],
        "expected": "`(long) 1`, then `(int) 1`",
    },
    {
        "name": "char-value-unescaped",
        "theorem": "Diff.gen_value_print_char",
        "doc": "The value printer writes a scalar char's raw byte between single quotes "
               "(`InterpreterValuePrinter.cpp:267-278`), so a newline becomes a literal newline "
               "inside the quotes and the value line is split: `(char) '` then `'`. A quote "
               "prints `(char) '''`, a backslash prints `(char) '\\'`, NUL and non-ASCII bytes "
               "are emitted raw, and only printable characters like `'A'` look right. C++ "
               "character literals require escapes (`'\\n'`, `'\\''`, `'\\\\'`, `'\\0'`, "
               "`'\\xNN'`); the printable control prints `(char) 'A'`. The property is "
               "now proved about the generated `ValueDataToString` "
               "(`Diff.gen_value_print_char`, full line), not a hand model.",
        "lines": ["char c = 10;", "c", "1"],
        "control": ["char c = 65;", "c", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(char) '\\n'", "(int) 1"],
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:2] ==
                    ["(char) 'A'", "(int) 1"],
        "expected": "`(char) '\\n'` (backslash and n, not a literal newline), then "
                    "`(int) 1`; the printable control prints `(char) 'A'`",
    },
    {
        "name": "ctrl-c-does-not-clear-line",
        "theorem": "Diff.gen_ctrl_c_keeps_line",
        "doc": "On a real PTY, Ctrl-C does not clear the pending line: typing 123, Ctrl-C, "
               "Enter prints `(int) 123`; the next `2` prints `(int) 2`. Ctrl-U (kill line) "
               "clears it and only `(int) 2` is printed. `LineEditor.cpp` binds Tab, Ctrl-R, "
               "Ctrl-W, and delete, but not Ctrl-C; libedit leaves the line in raw mode, so "
               "`^C` is ignored. The pipe-based harness cannot see this; the case uses a PTY "
               "byte script, and run.py supports `pty`/`control_pty` for it.",
        "args": STDCXX_ARGS,
        "lines": ["123 <Ctrl-C>", "<Enter>", "2", "<Enter>", "%quit"],
        "control": ["123 <Ctrl-U>", "<Enter>", "2", "<Enter>", "%quit"],
        "pty": ["123", "\x03", "\n", "2\n", "%quit\n"],
        "control_pty": ["123", "\x15", "\n", "2\n", "%quit\n"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 2" in out
                    and "(int) 123" not in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 2" in out
                    and "(int) 123" not in out,
        "expected": "Ctrl-C aborts the pending line, so only `(int) 2` is printed; the Ctrl-U "
                    "control does this",
    },
    {
        "name": "failed-overload-redef-changes-resolution",
        "theorem": "Diff.gen_failed_int_redef_changes_resolution",
        "doc": "A failed redefinition of one overload removes that overload's earlier "
               "definition and changes overload resolution. With f(int)=1 and f(double)=2, a "
               "rejected `f(int){ return unknown; }` makes f(1) resolve to f(double) and print "
               "2; f(1.0) still prints 2. `CleanUpPTU`'s mixed lookup branch "
               "(`IncrementalParser.cpp:203-214`) removes the current-PTU f(int) redeclaration "
               "(the earlier f(int) is hidden behind it) while the earlier f(double) entry "
               "remains, so the call falls back. This is the overload-set counterpart of C97. "
               "`Diff.gen_failed_int_redef_changes_resolution` runs the translated "
               "`CleanUpPTU` on a fake map with `[f(int) current, f(double) previous]`: the "
               "generated mixed branch keeps the key, removes the current f(int), and the "
               "surviving lookup resolves the int call to 2. The control without the failed "
               "redefinition prints 1, 2, 1, 2, 1.",
        "lines": ["int f(int x){ return 1; }", "int f(double x){ return 2; }", "f(1)",
                  "f(1.0)", "int f(int x){ return unknown; }", "f(1)", "f(1.0)", "1"],
        "control": ["int f(int x){ return 1; }", "int f(double x){ return 2; }", "f(1)",
                    "f(1.0)", "f(1)", "f(1.0)", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.splitlines()[:5] ==
                    ["(int) 1", "(int) 2", "(int) 1", "(int) 2", "(int) 1"],
        "control_expect": lambda out, err, rc: rc == 0 and out.splitlines()[:5] ==
                    ["(int) 1", "(int) 2", "(int) 1", "(int) 2", "(int) 1"],
        "expected": "`(int) 1`, `(int) 2`, `(int) 1`, `(int) 2`, `(int) 1`; the rejected "
                    "f(int) redefinition must not remove the earlier int overload",
    },
    {
        "name": "bitint-print-address",
        "theorem": "Diff.gen_value_print_bitint",
        "doc": "`_BitInt(N)` is a builtin integer type, but `ValueDataToString` falls through to the "
               "object/address branch: `_BitInt(17) x = 1; x` prints `(_BitInt(17)) @0x...` (a stack "
               "address), even for zero; a `_BitInt` array prints element addresses. Casting to "
               "`long long` prints the value, so the value itself is 1.",
        "lines": ["_BitInt(17) x = 1;", "x", "1"],
        "control": ["_BitInt(17) x = 1;", "(long long)x", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(_BitInt(17)) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(long long) 1" in out
                    and "(int) 1" in out,
        "expected": "`(_BitInt(17)) 1`",
    },
    {
        "name": "undo-reuses-code-under-live-thread",
        "theorem": "Diff.gen_c23_thread_reuses_code",
        "doc": "A JIT-started pthread spins in `spin`. `%undo` removes spin's PTU but the detached "
               "thread keeps running; the next PTU reuses the same code address for `g` "
               "(observed spin=0x1092bc000 and g=0x1092bc000), so the thread executes `g` and then "
               "SIGSEGV (139) when it returns into overwritten code. The control (no undo) places "
               "the two functions at different addresses and exits 0.",
        "lines": ['extern "C" int dprintf(int, const char *, ...); extern "C" int usleep(unsigned int); extern "C" int pthread_create(unsigned long *, const void *, void *(*)(void *), void *); void *spin(void *){ dprintf(2, "spin=%p\\n", (void*)spin); for(;;){ dprintf(2, "A\\n"); usleep(30000); } } unsigned long tid; pthread_create(&tid, 0, spin, 0); usleep(100000);',
                  "%undo",
                  'extern "C" int dprintf(int, const char *, ...); extern "C" int usleep(unsigned int); void g(){ dprintf(2, "g=%p\\n", (void*)g); usleep(30000); } g();',
                  "usleep(100000);", "1"],
        "control": ['extern "C" int dprintf(int, const char *, ...); extern "C" int usleep(unsigned int); extern "C" int pthread_create(unsigned long *, const void *, void *(*)(void *), void *); void *spin(void *){ dprintf(2, "spin=%p\\n", (void*)spin); for(;;){ dprintf(2, "A\\n"); usleep(30000); } } unsigned long tid; pthread_create(&tid, 0, spin, 0); usleep(100000);',
                    'extern "C" int dprintf(int, const char *, ...); extern "C" int usleep(unsigned int); void g(){ dprintf(2, "g=%p\\n", (void*)g); usleep(30000); } g();',
                    "usleep(100000);", "1"],
        "expect": lambda out, err, rc: rc == 0 and err.count("g=") <= 1,
        "control_expect": lambda out, err, rc: rc == 0 and err.count("g=") <= 1,
        "expected": "the thread does not run the new PTU's code (exit 0, one `g=`)",
    },
    {
        "name": "thread-local-jit-failure",
        "theorem": "Diff.gen_parseAndExecute_addModule_error",
        "doc": "A valid `thread_local` input is accepted by Sema but the JIT fails to materialize "
               "it (`Symbols not found: [ ___emutls_get_address ]`); the value line prints nothing. "
               "A non-thread-local control works.",
        "lines": ["thread_local int t = 1; t", "1"],
        "control": ["int t = 1; t", "1"],
        "expect": lambda out, err, rc: rc == 0 and out.count("(int) 1") >= 2,
        "control_expect": lambda out, err, rc: rc == 0 and out.count("(int) 1") >= 2,
        "expected": "`t` prints `(int) 1`, then `(int) 1`",
    },
    {
        "name": "uncaught-throw-aborts-repl",
        "theorem": "Diff.gen_uncaught_throw_terminates",
        "doc": "A top-level `throw` with no handler terminates the process through libc++abi "
               "(`terminating due to uncaught exception of type int`, exit 134). A REPL should "
               "report the runtime error and keep going; the try/catch control does.",
        "lines": ["throw 1;", "1"],
        "control": ["int x = 0; try { throw 1; } catch (...) { x = 2; } x", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(int) 2" in out and "(int) 1" in out,
        "expected": "the REPL survives and prints `(int) 1`",
    },
    {
        "name": "printf-output-order-pipe",
        "theorem": "Diff.gen_printf_pipe_order",
        "doc": "Values are printed through llvm::outs() while user printf writes to libc stdout. "
               "On a pipe libc stdout is block-buffered, so program output printed before a value "
               "appears after that value; fflush(stdout) restores execution order. Interactive "
               "line-buffered stdout hides this.",
        "lines": [PRINTF, 'int x = printf("init\\n");', "x", "1"],
        "control": [PRINTF, 'int x = printf("init\\n");',
                    'extern "C" int fflush(void *); fflush(0);', "x", "1"],
        "expect": lambda out, err, rc: rc == 0 and "init" in out and "(int) 5" in out
                    and out.index("init") < out.index("(int) 5"),
        "control_expect": lambda out, err, rc: rc == 0 and "init" in out and "(int) 5" in out
                    and out.index("init") < out.index("(int) 5"),
        "expected": "`init` before the `(int) 5` value line",
    },
    {
        "name": "float16-print-silent",
        "theorem": "Diff.gen_float16_bfloat16_silent",
        "doc": "A value line for `_Float16` (and `__bf16`) produces no output at all, while "
               "casting to float prints. `__fp16` is different: it aborts (C15).",
        "lines": ["_Float16 h = 1;", "h", "1"],
        "control": ["_Float16 h = 1;", "(float)h", "1"],
        "expect": lambda out, err, rc: rc == 0 and len([l for l in out.splitlines() if l.strip()]) >= 2,
        "control_expect": lambda out, err, rc: rc == 0 and "(float) 1.0f" in out and "(int) 1" in out,
        "expected": "a value line for `h`, then `(int) 1`",
    },
    {
        "name": "fp16-print-crashes",
        "theorem": "Diff.gen_setValue_fp16",
        "doc": "Same SetValueNoAlloc switch: `__fp16` has no case and hits "
               "llvm_unreachable(\"unknown type kind!\"); `(float)h` goes through a supported type.",
        "lines": ["__fp16 h = 1; h", "1"],
        "control": ["__fp16 h = 1; (float)h", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(float) 1.0f" in out and "(int) 1" in out,
        "expected": "an `__fp16` value prints, then `(int) 1`",
    },
    {
        "name": "int128-print-crashes",
        "theorem": "Diff.gen_setValue_int128",
        "doc": "Same SetValueNoAlloc switch: `__int128`/`unsigned __int128` have no case and hit "
               "llvm_unreachable(\"unknown type kind!\"). Casting to long long goes through a "
               "supported type and prints.",
        "lines": ["__int128 x = 1; x", "1"],
        "control": ["__int128 x = 1; (long long)x", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and "(long long) 1" in out and "(int) 1" in out,
        "expected": "an `__int128` value prints, then `(int) 1`",
    },
    {
        "name": "immediate-lambda-call-crashes",
        "theorem": "Diff.gen_mangle_anon_non_tag_crash",
        "doc": "A global-scope lambda invoked immediately (`[]{ return 1; }()`) crashes in Clang's "
               "Itanium mangler (CXXNameMangler::manglePrefix recursion) while naming the closure's "
               "operator(); assigning it to `auto` first and then calling it works.",
        "lines": ["[]{ return 1; }()", "1"],
        "control": ["auto f = [](){ return 1; }; f()", "1"],
        "expect": lambda out, err, rc: rc == 0 and "(int) 1" in out,
        "control_expect": lambda out, err, rc: rc == 0 and out.count("(int) 1") >= 2,
        "expected": "`(int) 1`, then `(int) 1`",
    },
    {
        "name": "nullptr-prints-error",
        "theorem": "Diff.gen_valueData_nullptr",
        "doc": "pretty-print.c: `const char* c_null_str = 0; c_null_str` prints `(const char *) 0`; "
               "`int * null_ptr = (int*)0; null_ptr` prints `(int *) 0x0`: a null value prints as one. "
               "InterpreterValuePrinter.cpp 324-325 means `nullptr` to print `nullptr`.",
        "lines": ["nullptr", "1"],
        "control": ["(int *)0", "1"],
        "expect": lambda out, err, rc: out.splitlines()[:2] == ["(std::nullptr_t) nullptr", "(int) 1"],
        "control_expect": lambda out, err, rc: out.splitlines()[:2] == ["(int *) 0x0", "(int) 1"],
        "expected": "`(std::nullptr_t) nullptr`, then `(int) 1` on the next line",
    },
    {
        "name": "empty-class-not-destroyed",
        "theorem": "Diff.gen_empty_class_not_destroyed",
        "doc": "pretty-print.cpp: `S4{}` with a printing destructor, then `// TODO-CHECK-NEXT: "
               "~S4()`. ClangRepl.rst: \"In case of objects, the ``Value`` class provides "
               "reference-counted memory management.\"",
        "lines": [PRINTF, 'struct S4 { ~S4() { printf("~S4()\\n"); } };', "S4{}", 'printf("--\\n");'],
        "control": [PRINTF, 'struct S5 { int x = 1; ~S5() { printf("~S5()\\n"); } };', "S5{}",
                    'printf("--\\n");'],
        "expect": lambda out, err, rc: "~S4()" in out.split("--")[0],
        "control_expect": lambda out, err, rc: "~S5()" in out.split("--")[0],
        "expected": "`~S4()` after the value",
    },
    {
        "name": "canary-valued-object-not-destroyed",
        "theorem": "Diff.gen_canary_object_not_destroyed",
        "doc": "ClangRepl.rst: \"In case of objects, the ``Value`` class provides reference-counted "
               "memory management.\" The object's destructor runs when its value goes.",
        "lines": [PRINTF, 'struct K { unsigned long long v; ~K() { printf("~K\\n"); } };',
                  "K{0x9195232d8fad374cULL}", 'printf("--\\n");'],
        "control": [PRINTF, 'struct K { unsigned long long v; ~K() { printf("~K\\n"); } };',
                    "K{1}", 'printf("--\\n");'],
        "expect": lambda out, err, rc: "~K" in out.split("--")[0],
        "expected": "`~K` after the value",
    },
    {
        "name": "small-array-destroyed-at-wrong-addresses",
        "theorem": "Diff.gen_small_array_wrong_offsets",
        "doc": "ClangRepl.rst: \"In case of objects, the ``Value`` class provides reference-counted "
               "memory management.\" The copy's elements are destroyed: `~C 1`, `~C 2`.",
        "lines": [PRINTF, 'struct C { char c; ~C() { printf("~C %d\\n", c); } };',
                  "C arr[2] = {{1}, {2}};", "arr", 'printf("--\\n");'],
        "control": [PRINTF, 'struct E { long long c; ~E() { printf("~E %lld\\n", c); } };',
                    "E earr[2] = {{1}, {2}};", "earr", 'printf("--\\n");'],
        "expect": lambda out, err, rc: sorted(l for l in out.split("--")[0].splitlines() if l.startswith("~C"))
            == ["~C 1", "~C 2"],
        "control_expect": lambda out, err, rc: sorted(l for l in out.split("--")[0].splitlines() if l.startswith("~E"))
            == ["~E 1", "~E 2"],
        "expected": "`~C 1` and `~C 2` after the value",
    },
    {
        "name": "two-dimensional-array-not-destroyed",
        "theorem": "Diff.gen_two_dimensional_array_not_destroyed",
        "doc": "ClangRepl.rst: \"In case of objects, the ``Value`` class provides reference-counted "
               "memory management.\"",
        "lines": [PRINTF, 'struct D { int x; ~D() { printf("~D %d\\n", x); } };',
                  "D a2[1][1] = {{{7}}};", "a2", 'printf("--\\n");'],
        "control": [PRINTF, 'struct D { int x; ~D() { printf("~D %d\\n", x); } };',
                    "D a1[1] = {{7}};", "a1", 'printf("--\\n");'],
        "expect": lambda out, err, rc: "~D 7" in out.split("--")[0],
        "expected": "`~D 7` after the value",
    },
]
