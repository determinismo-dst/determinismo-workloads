# clang-repl repros

From the Lean replica of clang-repl (llvm-project `llvmorg-23.1.0`, ea7d852a70e8; rounds 1-2).
Each was run on the release build, LLVM-23.1.0-Linux-X64, on Linux x86-64; the runs are in
`../tests/results/`. llvm/llvm-project's issues and pull requests were searched on 2026-12-03 by
mechanism and by error text; the related ones are named. A box is ticked once an upstream issue
describes that finding itself.

Each block is piped to `clang-repl` (`printf '...' | clang-repl`), as clang/test/Interpreter's
tests are. `P` stands for `extern "C" int printf(const char *, ...);`.

The materialization-error findings (`temp-*`, `temporary-*`, C21's emulated TLS, the consteval
symbol errors, a forward-declared global initializer, file-scope asm, a global object whose vtable
is missing, and the duplicate-definition cases) all reach the same generated path:
`IncrementalExecutor::addModule` returns a materialization error, generated `Interpreter::Execute`
skips `runCtors`, and generated `ParseAndExecute` returns the error before touching the value.
That path is `Diff.gen_parseAndExecute_addModule_error`; the case's `Symbols not found` or
duplicate-definition list is the external JIT boundary and the control is the working form.

## State

- [ ] **C13: a failed input is not a PTU, so `%undo` after it removes the previous successful
  input** (ClangRepl.rst: "The ``%undo`` command undoes the previous input"; `Interpreter::Undo`
  pops the last registered PTU). Found by the Lean search in `Props.check`, property `undo-error`
  (shortest counterexample: length 3, after 113 timelines); confirmed on 23.1.0's native source
  build. `printf` is declared, `a` fails, `%undo` removes the `printf` declaration, and the next
  `printf` is undeclared.

```
P
a
%undo
printf("still here\n");
```

Seen: `use of undeclared identifier 'printf'`. Expected: `printf` still declared, `still here`.
The control, `int x = 1;` instead of the failed `a`, prints `still here`. Proved for every failed
input in `ClangRepl/Ptu.lean` (`iparse_error_ptus`, `undo_after_error_ptus`); for the actual
session on the translated code in `Diff/Seam.lean` and `Diff/InterpParse.lean`:
`c13_parse_error_registers_no_ptu` runs the extracted `Interpreter.cpp:565-571` error branch
(the failed parse returns before `RegisterPTU`), and `c13_generated_undo` runs
`Gen.«clang::Interpreter::Undo(unsigned int)»` on a real libstdc++ PTU list and gets exactly the
hand post-`%undo` PTUs. The case theorem is `Diff.gen_c13_undo_after_failed_input`.

- [ ] **C14: `%undo` does not clear a failed input's pending statement** (fail.cpp: an input with
  an error runs nothing; `Undo` pops the previous PTU but not CodeGen's `pending`). Found by the
  Lean search in `Props.check`, property `undo-pending` (length 4, after 1,261 timelines);
  confirmed on 23.1.0's native source build.

```
P
printf("A\n"); 1aap = 42;
%undo
P
```

Seen: `A`. Expected: no `A`; the control with `1aap = 42;` (no statement) prints no `A`. Proved
for every failed statement in `ClangRepl/Ptu.lean` (`iparse_error_pending`, `undo_pending`,
`next_input_runs_failed_stmt`); the generated parse error branch (`c13_parse_error_registers_no_ptu`)
and the generated `Undo` popping the previous PTU while leaving the failed input's pending module
(`c14_generated_pending_kept`) are combined in the case theorem
`Diff.gen_c14_undo_does_not_clear_pending`.

## Crashes

- [ ] **C20: `%undo` after a global object with a non-trivial destructor crashes at exit**
  `Undo` removes the PTU's module (Interpreter.cpp 667-691) but the global object's destructor
  registration survives; at `Interpreter::~Interpreter` the removed JIT code is called (SIGSEGV).
  An empty user-provided destructor is enough; a trivial `struct S { int x; }` does not crash.
  The same dangling registration appears for global arrays (`S a[2]`, SIGILL), virtual
  destructors (SIGSEGV), and function-local statics after undoing both the function and the call
  (SIGILL).

```
struct S { ~S() {} }; S s;
%undo
1
```

Seen: SIGSEGV, no `(int) 1`. Expected: the REPL survives and prints `(int) 1` (whether the
destructor runs at undo or is discarded). Control: the same declaration without `%undo` exits 0
and prints `(int) 1`. Model: `Diff.gen_c20_undo_leaves_dangling_destructor` runs the generated
`LLJIT.cpp` `registerAtExitHelper`/`runAtExitsHelper`, the generated `Interpreter::Undo(1)` with
an executor, and shows the atexit registry still holds the removed destructor (`0x9000`) and the
generated teardown helper calls it; the array (two registrations), virtual, and static-local
variants are the same generated path with their own registration counts/handlers.

- [ ] **C21: a valid `thread_local` input is accepted, then the JIT cannot materialize it**
  `thread_local int t = 1; t` parses and Sema accepts it, but materialization fails with
  `Symbols not found: [ ___emutls_get_address ]`; the value line prints nothing. A plain `int t`
  control works.

```
thread_local int t = 1; t
1
```

Seen: JIT error on stdout/stderr and only `(int) 1` from the next input. Expected: `(int) 1`
for `t`, then `(int) 1`, or a compile-time unsupported-feature diagnostic instead of a link
failure.

- [ ] **C22: `%undo` of a PTU that called `atexit(f)` leaves a stale deinit entry; a later value
  PTU crashes at teardown**
  `atexit(f)` adds `f` to the JIT module's deinit list (`OrcIncrementalExecutor::cleanUp` calls
  `Jit->deinitialize`). `%undo` removes the PTU (`removeModule`) but not the entry. The freed code
  address is reused by the next PTU; with a value-producing input there, the address holds its
  `__stmts__` wrapper. At `Interpreter::~Interpreter` the stale entry calls that wrapper, which
  calls `__clang_Interpreter_SetValueNoAlloc` on the half-destroyed interpreter: SIGSEGV in
  `clang::Value::Value` under `~Interpreter` (139), and the buffered value line is lost. A trivial
  handler still crashes; undo alone (no later PTU) exits 0, and if the next PTU puts a user
  function `g` at the address, teardown runs `g` and exits 0.

```
extern "C" int atexit(void (*)()); void f(){ } atexit(f);
%undo
1
```

Seen: SIGSEGV (139), empty stdout, stack `Value::Value` ← `SetValueNoAlloc` ← JIT `__stmts__`
← `Interpreter::~Interpreter`. Expected: the REPL survives undo and prints `(int) 1`.

Address reuse, measured with `dprintf` (stderr): `f=0x10ac4c000` before `%undo`, then `g` in the
next PTU is at `g=0x10ac4c000` (exit 0, because `g` is harmless). Control without `%undo` exits 0
and prints `(int) 1`. Model: `Diff.gen_c22_undo_dangles_atexit` registers `0x9000` through the
generated `LLJIT` atexit helper, runs generated `Undo(1)`, lets the next value PTU reuse the
address with its value-printer wrapper, and shows the generated teardown helper reaches the
generated `Value::Value` constructor on the destroyed interpreter and faults. Without the
value-printer reuse it returns harmlessly.


- [ ] **C23: `%undo` reuses a PTU's code address under a live JIT-started thread**
  A detached pthread spins in `spin` (JIT code). `%undo` removes `spin`'s PTU, but the thread keeps
  running; the next PTU places `g` at the same code address. The thread then executes `g` and
  SIGSEGVs returning into overwritten code (139); the control, with no `%undo`, has the two
  functions at different addresses and exits 0. Observed in one run: `spin=0x1092bc000`,
  `g=0x1092bc000`, then crash.

```
extern "C" int dprintf(int, const char *, ...); extern "C" int usleep(unsigned int); extern "C" int pthread_create(unsigned long *, const void *, void *(*)(void *), void *); void *spin(void *){ dprintf(2, "spin=%p\n", (void*)spin); for(;;){ dprintf(2, "A\n"); usleep(30000); } } unsigned long tid; pthread_create(&tid, 0, spin, 0); usleep(100000);
%undo
extern "C" int dprintf(int, const char *, ...); extern "C" int usleep(unsigned int); void g(){ dprintf(2, "g=%p\n", (void*)g); usleep(30000); } g();
usleep(100000);
1
```

Seen: `g=` printed at `spin`'s address, then SIGSEGV (exit -11/139). Expected: the running thread
is stopped or its PTU kept alive, so the new PTU cannot replace its code.
Model: `Diff.gen_c23_thread_reuses_code` runs the generated `OrcIncrementalExecutor` remove/add
bodies with an explicit block allocator and a detached thread PC; after `%undo`, the next PTU's
code is materialized at the PC, so the thread's next fetch sees the reused code. The binary
reproduces on x86_64; the arm64 run exits 0.


- [ ] **C24: a function pointer in a surviving global runs reused code after `%undo`**
  `gp` is a global `void *` in a surviving PTU; a setter stores `f`'s address, then `f` is defined
  and the setter called in the same last PTU. `%undo` removes that PTU but leaves `gp`, and the old
  code stays mapped, so an immediate call still returns 42. If a later PTU reuses the address, the
  stale pointer silently runs the new code: `1` makes it return garbage (e.g. 1124230416), and
  defining `g` there SIGILLs. No diagnostic is produced.

```
extern "C" int printf(const char *, ...); int f(); void *gp; void setgp();
void setgp(){ gp = (void*)f; }
int f(){ printf("F called\n"); return 42; } setgp();
%undo
1
((int(*)())gp)()
```

Seen: `(int) 1`, then `(int) 1124230416` (address-reused code), exit 0. Expected: `(int) 42`, or
a diagnostic instead of silently executing the wrong code. Control (no `%undo`): `(int) 42` and
`F called`. Model: `Diff.gen_c24_undo_reuses_code` runs the generated
`OrcIncrementalExecutor::removeModule`/`addModule` bodies with the JITLink block allocator as an
explicit model: after removal the block stays mapped (immediate `gp()` = 42), the next module
reuses the freed block and overwrites its code word, so the same `gp()` returns 788867344; without
removal the block is still live and the next module gets a different block (control = 42).

- [ ] **C25: `_BitInt(N)` values print as addresses, not numbers**
  `_BitInt(N)` is a builtin integer, but `ValueDataToString` falls through to the object/address
  branch: `_BitInt(17) x = 1; x` prints `(_BitInt(17)) @0x...` (a stack address), even when the
  value is zero. A `_BitInt(17) a[2]` prints `{ @0x..., @0x... }` (element addresses). The cast
  `(long long)x` prints `(long long) 1`, so the value is correct; only the printer is wrong.

```
_BitInt(17) x = 1;
x
1
```

Seen: `(_BitInt(17)) @0x16d9e6170`, then `(int) 1`. Expected: `(_BitInt(17)) 1`, then
`(int) 1`. Control: `(long long)x` → `(long long) 1`, then `(int) 1`.
The generated fallback is proved by `Diff.gen_value_print_bitint`; the hand
`bitInt_prints_address`/`print_bitInt_one` theorems were removed.

- [ ] **C26: an unclosed `{` at the end of an input hangs the REPL forever**
  In incremental mode an input ends with `tok::annot_repl_input_end`, not `tok::eof`
  (`PPLexerChange.cpp`). `ParseCompoundStatementBody` loops while the token is not `}` and not
  `eof`, and `ParseStatementOrDeclaration` diagnoses `expected expression` without consuming the
  end token, so the parser turns forever. When the error limit is reached the fatal line is printed
  and output stops, but the loop keeps spinning at 100% CPU; `}` and `%quit` are never read
  because the driver is still inside `ParseAndExecute`.

```
int f() {
1
```

Seen: 19 lines `<<< inputs >>>:1:1: error: expected expression`, then
`fatal error: too many errors emitted, stopping now [-ferror-limit=]`, then no output and no
exit (must be killed; sampled stack in `Parser::ParseCompoundStatementBody`). Expected: the
parse error is reported and the next input prints `(int) 1`, exit 0. Control:
`int f() { return 1; }` then `1` → `(int) 1`, exit 0. The sibling loops for `struct S {` and
`namespace N {` hang the same way. Models: `Diff.gen_compound_body_repl_end_hangs` and
`Diff.gen_inner_namespace_repl_end_hangs` run the extracted `ParseCompoundStatementBody` and
`ParseInnerNamespace` loops; `Diff.gen_member_spec_repl_end_hangs` does the same for the reduced
member-specification loop (`ParseDeclCXX.cpp:3689-3701`). The incremental end token is neither `}`
nor `eof`, the callee does not consume it, and the generated loop exhausts its fuel; the
closed-brace control returns.

- [ ] **C27: `exit()` from a PTU skips JIT-registered `atexit` handlers and static destructors**
  LLJIT interposes `atexit`/`__cxa_atexit` (`LLJIT.cpp` 190-200) with hidden JIT definitions;
  they register into a per-JITDylib list, which `__lljit_run_atexits` runs when the JITDylib is
  destroyed by `%quit`/EOF. A libc `exit()` called from JIT code never reaches the `Interpreter`
  destructor, so the list is never run. The addresses confirm the split: `(void*)atexit` is JIT
  memory, `dlsym(RTLD_DEFAULT, "atexit")` is libc, while `exit` is the same libc address in both.

```
extern "C" long write(int, const void *, unsigned long);
extern "C" int atexit(void (*)());
extern "C" void exit(int);
void f(){ write(2, "F\n", 2); }
atexit(f);
write(2, "before\n", 7);
exit(0);
```

Seen: `before`, exit 0, no `F`. Expected: `before` then `F` (native `exit()` runs atexit
handlers). Control: the same without `exit(0)`, then `%quit` → `before` then `F`. A static
local destructor is skipped the same way. Model: `Diff.gen_c27_exit_skips_atexit` runs the
generated `LLJIT.cpp` atexit registration and `runAtExitsHelper`: normal teardown calls the
handler, while the explicit libc `exit()` boundary never reaches the destructor, leaving the
handler pending and uncalled.

- [ ] **C28: a top-level `return` crashes the REPL in CodeGen**
  `return` is invalid outside a function, but incremental parsing accepts it as a top-level
  statement. Sema returns an invalid (null) `StmtResult`; `ParseTopLevelStmtDecl` calls
  `ActOnFinishTopLevelStmtDecl(TLSD, R.get())` while `R` is still null, and the fallback
  `ActOnNullStmt` is assigned to the local `R` afterwards, never to `TLSD`. CodeGen's
  `EmitTopLevelStmt` calls `D->getBeginLoc()` → `TopLevelStmtDecl::getSourceRange()` →
  `Statement->getEndLoc()` with `Statement == nullptr` → SIGSEGV. `if (0) return 0;` crashes
  too, even though the return is unreachable. A braced `{ return 0; }` is a usable
  `CompoundStmt`, so it does not crash, but its `return` is silently ignored:
  `{ printf("AAA\n"); return 0; printf("BBB\n"); }` prints both AAA and BBB, and a statement
  after the compound also runs. Control: `int f(){ ... return; ... } f()` stops at the return.

```
return 0;
1
```

Seen: SIGSEGV (exit -11; stack in `TopLevelStmtDecl::getSourceRange` from
`CodeGenModule::EmitTopLevelStmt`), no stdout. Expected: a diagnostic and `(int) 1`.
Control: `(int) 0`, `(int) 1`.
Model: `Diff.gen_getSourceRange_null_statement` runs the extracted
`TopLevelStmtDecl::getSourceRange` from `Decl.cpp:5883-5885`; with a null `Statement` the
generated function calls `Stmt::getEndLoc` on null and faults, while the valid statement is the
control. C67's deprecated-use crash reaches the same function before the statement is attached.
Model (braced control): `Diff.gen_braced_return_falls_through` runs the reduced generated
`BuildReturnStmt` no-function bail: a top-level braced `return` is rejected/dropped and the rest of
the compound runs, while a function return is retained and stops.

- [ ] **C29: an expression statement inside a namespace body crashes the REPL**
  `namespace N { 42; }` is invalid C++ (a namespace body takes declarations), but the parser
  takes the top-level-statement path for `42;`. Its finish hook
  `ActOnFinishTopLevelStmtDecl` pops the DeclContext the namespace installed; the parser then
  retries the same token as a declaration, and `HandleDeclarator` calls
  `forRedeclarationInCurContext()` with `CurContext == nullptr`: SIGSEGV, with no diagnostic.
  The semicolon is essential: `namespace N { 42 }` is diagnosed and recovers, and
  `namespace N { int x = 1; }` works. The same crash occurs for `1 + 1;`, `"x";`, an anonymous
  namespace, a nested namespace, and `extern "C" { 42; }`.

```
namespace N { 42; }
1
```

Seen: SIGSEGV (exit -11; stack in `Sema::forRedeclarationInCurContext` from
`Sema::HandleDeclarator`), no diagnostic, no stdout. Expected: a diagnostic and `(int) 1`.
Control: `namespace N { 42 }` → diagnostic, then `(int) 1`, exit 0.
Model: `Diff.gen_forRedeclaration_null_context` runs the extracted `Sema::PopDeclContext` and
`Sema::forRedeclarationInCurContext`; with a null lexical parent the generated context is null and
`cast<Decl>(CurContext)->getOwningModuleForLinkage()` faults, while a real parent returns
`ForExternalRedeclaration`.


- [ ] **C30: every incremental PTU is an included file, so `export module M;` is rejected**
  `Preprocessor::EnterSourceFileWithLexer` pushes the current lexer onto `IncludeMacroStack`
  whenever a new file is entered while one is current. `IncrementalParser::Parse` enters each
  PTU while the previous one is still at `annot_repl_input_end`, so the stack is never empty;
  even the first PTU is entered on top of `<<< inputs >>>`. `PPDirectives.cpp:4452` then rejects
  a module declaration whenever the stack is non-empty. A real main file (empty stack) accepts
  the same line. A second module-purview PTU also emits `__ZGIW1M`, producing a duplicate
  symbol.

```
export module M;
1
```

With `-Xcc -std=c++20`: seen `input_line_1:1:8: error: module declaration must not come from
an #include directive`, then `(int) 1`, exit 0. Expected: the declaration is accepted, then
`(int) 1`. Native control: `clang++ -std=c++20 -fsyntax-only` on a file containing
`export module M;` succeeds.
Model: `Diff.gen_module_decl_rejected_in_ptu` runs the reduced generated include-stack model from
`PPLexerChange.cpp:109-113` and the `!IncludeMacroStack.empty()` rejection from
`PPDirectives.cpp:4452-4455`: an incremental entry with a current lexer pushes the stack and is
rejected, while a real main file is accepted.


- [ ] **C31: a module interface spanning PTUs re-emits `__ZGIW1M`**
  After the module declaration, the module purview persists in the shared `Sema`; every later
  PTU is code-generated as part of module M and emits the same module initializer. The JIT
  accepts the first definition and rejects each subsequent one.

```
export module M;
int f(){ return 1; }
1
```

With `-Xcc -std=c++20`: seen the C30 include error, then
`error: In incr_module_2, duplicate definition of symbol '__ZGIW1M'`, exit 0. The third input
is what makes the JIT materialize the second PTU's module initializer; two inputs alone do not
report the duplicate. A fourth PTU adds the same error for `incr_module_3`. Expected: one module initializer (or one PTU per module
interface). Control: two non-module PTUs (`int f(){...}`, `1`) produce no duplicate.

- [ ] **C32: a top-level discarded-value `consteval` call fails to materialize**
  A `consteval` function is an immediate function with no runtime definition. In a constant
  context it is folded, but clang-repl's top-level `__stmts__` path emits a discarded-value call
  as a runtime call to the mangled name, so the JIT cannot find it. The same call in an
  initializer, a `static_assert`, or a real function body is folded.

```
consteval int f(){ return 1; }
f();
1
```

With `-Xcc -std=c++20`: seen `JIT session error: Symbols not found: [ __Z1fv ]`, then the
`Failed to materialize` errors, no `(int) 1`, exit 0. Expected: the call is constant-evaluated
and the next input prints `(int) 1`. Native control: clang++ compilation of
`consteval int f(){return 1;} int main(){ f(); }` emits no `__Z1fv` symbol. Variants that fail
the same way: `(void)f();`, `f(), 1;`, `x = f();` at top level.

C32 also covers other top-level positions. A loop condition is not folded:

```
consteval int f(){ return 0; }
while (f()) { }
1
```

Seen: `Symbols not found: [ __Z1fv ]`, no `(int) 1`; control `int f(){return 0;}` works and
prints `(int) 1`. A consteval function template is not folded either:

```
template<typename T> consteval T id(T x){ return x; }
id(7)
1
```

Seen: `Symbols not found: [ __Z2idIiET_S0_ ]`, no `(int) 7`; control without `consteval` prints
`(int) 7`, `(int) 1`. `if`/`switch` conditions, `for` initializers, lambda/function bodies,
initializers, and `static_assert` fold.
- [ ] **C33: `_Atomic` scalar values print as addresses, not numbers**
  `_Atomic(T)` is an `AtomicType`, not a `BuiltinType`; `ValueDataToString` has no case for it
  and falls through to the object/address branch. `_Atomic int a = 1; a` prints
  `(_Atomic(int)) @0x...` (a stack address), and an atomic array prints element addresses.
  Casting to `int` prints `(int) 1` and `a + 1` is 2, so the value is correct; only the printer
  is wrong. C23/C11; run with `-xc -std=c23`. This is the C counterpart of C25 (`_BitInt`).

```
_Atomic int a = 1;
a
1
```

Seen: `(_Atomic(int)) @0x16dc02130`, then `(int) 1`. Expected: `(_Atomic(int)) 1`, then
`(int) 1`. Control: `(int)a` → `(int) 1`, then `(int) 1`.
The generated fallback is proved by `Diff.gen_value_print_atomic`; the hand
`atomic_prints_address`/`print_atomic` theorems were removed.
- [ ] **C34: a direct top-level call to a lambda with a dynamic by-value init-capture reads zero**
  The closure is initialized correctly: calling the same `l()` through a function returns 2,
  and the same-PTU form (`...; l()` on one line) returns 2. The direct top-level call goes
  through the `__stmts__` path and reads a zeroed closure whenever a by-value init-capture is
  non-constant. `[x = 2, y = a + 1]` returns 0 (both by-value captures zero), while constant
  captures, reference captures, and a plain function object are correct.

```
int a = 1; auto l = [x = a + 1](){ return x; };
l()
1
```

Seen: `(int) 0`, then `(int) 1`. Expected: `(int) 2`, then `(int) 1`. Control: the same lambda
called through `int g(){ return l(); }` → `(int) 2`, then `(int) 1`. Other observations:
`[x = 2]` → 2, `[x = 2, y = 3]` → 5, `[x = 2, y = a + 1]` → 0,
`[x = a + 1, &r = a]` → 1, mutable `[x = a + 1]` → 1 on each top-level call (function path
gives 3 then 4), and `struct F { int x; int operator()(){ return x; } } f{a + 1}; f()` → 2.
Model: `Diff.gen_lambda_type_internal_linkage` runs the reduced generated lambda-linkage branch: a
top-level lambda with no mangling number has internal linkage, so the later PTU references a
fresh zeroed `l` instead of the initialized one; a numbered lambda or named functor is shared.


- [ ] **C35: a function in a custom `__TEXT` section SIGBUSes when called**
  A function placed in a custom Mach-O text section is valid; the native control runs and
  `otool -l` shows `sectname __mytext`, `segname __TEXT`. clang-repl's JIT maps the custom
  section without execute permission: defining the function and taking its address work, but
  any call SIGBUSes. `__TEXT,__text` and a custom `__DATA,__mysec` global work.

```
__attribute__((section("__TEXT,__mytext"))) int f(){ return 1; }
f()
1
```

Seen: SIGBUS (exit -10; stack in the JIT call), no stdout. Expected: `(int) 1`, then
`(int) 1`. Control: the same function without the section attribute → `(int) 1`, `(int) 1`.
Native control: `/usr/bin/clang -isysroot $(xcrun --show-sdk-path) -arch arm64` on
`__attribute__((section("__TEXT,__mytext"))) int f(void){return 1;} int main(){...}` exits 0.
A custom-text `void` function and two functions in the section crash identically.
Model: `Diff.gen_section_prot_custom_text_rw` runs the reduced generated permission choice from
`MachOLinkGraphBuilder::addSection`: default text with `S_ATTR_PURE_INSTRUCTIONS` is RX, while a
custom `__TEXT` section without that flag is RW, so its code is not executable.


- [ ] **C36: an invalid `ifunc` resolver SIGSEGVs in `GenModule` after the diagnostic**
  In C++ an `ifunc` resolver must be named by its mangled name. Sema emits the correct
  diagnostic and note, and native clang++ stops with a normal error; clang-repl still runs
  `IncrementalAction::GenModule` on the invalid ifunc and SIGSEGVs. The same feature works with
  `ifunc("_Z8resolverv")` or with `extern "C"` linkage.

```
int impl(){ return 7; }
void *resolver(){ return (void*)impl; }
int f() __attribute__((ifunc("resolver")));
1
```

Seen: `error: ifunc must point to a defined function` with the note that the name is mangled as
`_Z8resolverv`, then SIGSEGV (exit -11) in
`IncrementalAction::GenModule` ← `IncrementalParser::RegisterPTU` ← `Interpreter::Parse`; no
`(int) 1`. Expected: the diagnostic, then `(int) 1`, exit 0. Native C++ emits the same
diagnostic and exits with a compiler error (no crash). Control: `extern "C"` on all three
functions → `f()` prints `(int) 7`, then `(int) 1`. The mangled-name C++ form also works.
Model: `Diff.gen_genModule_null_release` runs the generated `IncrementalAction::GenModule` with a
null `CodeGenerator::ReleaseModule()` result; the generated `M->getContext()` dereferences null and
faults at the same `GenModule+172` load seen in the real binary.


- [ ] **C37: `char8_t` scalar values abort the REPL; arrays print unknown-builtin errors**
  With C++20, `char8_t` is builtin kind 457 and has no case in
  `__clang_Interpreter_SetValueNoAlloc`. A scalar value line aborts with SIGTRAP; an array
  takes the array path and prints `{ error: unknown builtin type '457 '}` per element.
  `(int)c` is 65 and `c + 1` is 66, so the value itself is correct. C15 covers
  `wchar_t`/`char16_t`/`char32_t`; `char8_t` is a separate kind.

```
char8_t c = 65;
c
1
```

Seen: SIGTRAP (exit -5, no output). Expected: a `(char8_t)` value line, then `(int) 1`.
Control: `(int)c` → `(int) 65`, then `(int) 1`. The generated switch is proved for kind 457:
`Diff.gen_setValue_char8` returns the default `llvm_unreachable`; the hand `print_char8_crash`
theorem was removed. A `char8_t a[3] = {65,66,0}; a` prints
`(char8_t[3]) { { error: unknown builtin type '457 '}, { error: unknown builtin type '457 '},
{ error: unknown builtin type '457 '} }`; `u8"hi"` prints the same with a `const char8_t[3]`
label.

- [ ] **C38: `_Complex` values print as addresses, not numbers**
  In C mode `_Complex double`/`float`/`long double` are `ComplexType`, not `BuiltinType`;
  `ValueDataToString` has no case and falls through to the object/address branch. `z` prints
  `(_Complex double) @0x...`; `__real__ z` and `__imag__ z` show 1.0 and 2.0, so the value is
  correct. A `_Complex` array prints element addresses. This is the complex counterpart of C25
  (`_BitInt`) and C33 (`_Atomic`).

```
_Complex double z = 1.0 + 2.0i;
z
1
```

Seen: `(_Complex double) @0x16cfd2130`, then `(int) 1`. Expected: a numeric `_Complex` value,
then `(int) 1`. Control: `__real__ z` → `(double) 1.0`, then `(int) 1`. `_Complex float` and
`_Complex long double` print addresses too; `_Complex double a[2]` prints
`{ @0x..., @0x... }`. The generated fallback is proved by `Diff.gen_value_print_complex`; the
hand `complex_prints_address`/`print_complex` theorems were removed.

- [ ] **C39: vector values print as addresses, not elements**
  A vector is `VectorType`, not `BuiltinType` or `ConstantArrayType`; `ValueDataToString` has
  no case and falls through to the object/address branch. `v4si a = {1,2,3,4}; a` prints the
  long `__attribute__((__vector_size__(4 * sizeof(int)))) int` label followed by `@0x...`.
  `ext_vector_type`, 32-byte vectors, vector comparisons, and vector arrays print
  addresses/element addresses. `a[0]` and `a[3]` are 1 and 4, so the elements are correct.
  This is the vector counterpart of C25/C33/C38.

```
typedef int v4si __attribute__((vector_size(16)));
v4si a = {1,2,3,4};
a
1
```

Seen: `(__attribute__((__vector_size__(4 * sizeof(int)))) int) @0x16fd16150`, then `(int) 1`.
Expected: a vector value line, then `(int) 1`. Control: `a[0]` → `(int) 1`, `a[3]` → `(int) 4`,
then `(int) 1`. The generated fallback is proved by `Diff.gen_value_print_vector` (the exact
type text is the external `ValueTypeToString` model, so the proof uses the `v4si` label); the
hand `vector_prints_address`/`print_vector` theorems were removed.

- [ ] **C40: a `target_clones` feature clone is re-emitted, duplicate symbol**
  `target_clones` generates a default clone, a feature clone, an ifunc resolver, and dispatch
  machinery. Native clang/ld accepts the source (with the same "feature string unsupported"
  warning) and runs; `nm` shows `_f._Mcrc`, `_f.default`, `_f.ifunc`, `_f.resolver`. The
  definition-only REPL PTU works, but the PTU that calls `f()` re-emits the feature clone, so
  the JIT reports a duplicate and `f()` never returns 7. A single `default` clone and a plain
  function work.

```
__attribute__((target_clones("+crc"))) int f(){ return 7; }
f()
1
```

Seen: the warning, then `error: In incr_module_2, duplicate definition of symbol
'__Z1fv._Mcrc'`, then `(int) 1` (no `(int) 7`). Expected: `(int) 7`, then `(int) 1`.
Control: `int f(){ return 7; }` → `(int) 7`, `(int) 1`. Native control:
`/usr/bin/clang -isysroot $(xcrun --show-sdk-path) -arch arm64` on the same source runs, exit 0.

- [ ] **C41: a top-level member-template lambda argument crashes the Itanium mangler**
  Passing a lambda to a member function template in a top-level statement SIGSEGVs in the
  mangler, not at runtime. The lambda has no enclosing function context at namespace/top
  level, so mangling the member-template specialization dereferences a missing context. A free
  function template, a function argument, and the same call inside a real function body work.

```
struct S { template<typename F> int call(F f){ return f(); } };
S{}.call([]{ return 7; })
1
```

Seen: SIGSEGV (exit -11), no output; stack in
`CXXNameMangler::mangleUnqualifiedName` ← `mangleTemplateArg` ← `mangleFunctionEncoding` ←
`getMangledName` ← `CodeGenModule::getMangledName`. Expected: `(int) 7`, then `(int) 1`.
Control: the same call inside `int g(){ return S{}.call([]{ return 7; }); }` → `(int) 7`,
`(int) 1`. Native control: a global initializer `int x = S{}.call([]{ return 7; });` compiles
and runs, exit 0.
Model: `Diff.gen_mangle_source_null_identifier` runs the reduced generated `mangleSourceName`: a
valid `IdentifierInfo` is mangled, while the null identifier from the member-template top-level
lambda faults at the same `mangleSourceName+16` load as the real binary.


- [ ] **C42: deferred value printing reads a destroyed temporary**
  The REPL captures the last value and prints it after the input's full-expression. A
  `const char*` returned from a temporary points into the temporary's stack buffer, which is
  destroyed before the deferred dump, so the print reads stale/garbage bytes. A named lvalue,
  native `printf` inside the full expression, and a copied char array work.

```
struct S { char b[6]; S(); ~S(); };
S::S(){ b[0]='h'; b[1]='e'; b[2]='l'; b[3]='l'; b[4]='o'; b[5]=0; }
S::~S(){ b[0]='X'; }
const char* get(const S& s){ return s.b; }
get(S{})
1
```

Seen: `(const char *) "<garbage>"` (varies; e.g. `"��p��D"`), then `(int) 1`. Expected:
`(const char *) "hello"`, then `(int) 1`. Control: `S s; get(s)` → `(const char *) "hello"`,
`(int) 1`. Native `printf("%s\n", get(S{}))` prints `hello`. `S{}.b` prints `"hello"` because
the REPL copies array bytes into the `Value`; `std::string("hi").c_str()` and
`std::format("hi").c_str()` show the same garbage with standard headers.
Model: `Diff.gen_deferred_print_reads_destroyed` runs the translated `CharPtrToString` on a buffer
holding `hello`; after the destruction model writes `Xello` into the same buffer, the generated
printer reads `Xello`, while the live control prints `hello`.


- [ ] **C43: a top-level temporary with an inline destructor misses the destructor symbol**
  A top-level member access on a temporary of a class with a user-provided inline destructor
  emits the complete-object destructor call but does not emit the inline destructor definition.
  `S{}` alone (copied, no cleanup), an lvalue, an out-of-line or defaulted destructor in the
  member-access form, a temporary in a real function body, and passing a temporary to a function
  all work; a standalone out-of-line temporary is C58.

```
struct S { int x = 1; ~S(){} };
S{}.x
1
```

Seen: `JIT session error: Symbols not found: [ __ZN1SD1Ev ]`, no `(int) 1`, exit 0. Expected:
`(int) 1`, then `(int) 1`. Control: `S s; s.x` → `(int) 1`, `(int) 1`. Native clang++ runs the
same expression, exit 0. `S{}.get()` with an inline `get` additionally misses
`__ZN1S3getEv`.

- [ ] **C44: a temporary `std::vector` misses libc++ inline helpers at top level**
  A top-level temporary vector emits its construction/destruction calls but not the inline
  libc++ template helpers they use, so the JIT reports `Symbols not found` for
  `__unwrap_range_impl`, `__to_address`, `__unwrap_iter_impl`, `__advance`, and friends. A
  named vector and the same temporary inside a real function body work; `std::vector<S>` with a
  user destructor fails the same way. This is the libc++-template counterpart of C43.

```
#include <vector>
std::vector<int>{1,2,3}.size()
1
```

Seen: `JIT session error: Symbols not found: [ __unwrap_range_impl... ]`, no
`(unsigned long) 3`, exit 0. Expected: `(unsigned long) 3`, then `(int) 1`. Control:
`std::vector<int> v{1,2,3}; v.size()` → `(unsigned long) 3`, `(int) 1`; a function-body
temporary also works. Native clang++/libc++ runs the same expression.

- [ ] **C45: a global lambda-comparator priority_queue loses pushes across PTUs**
  A global `std::priority_queue<int, std::vector<int>, decltype(cmp)>` with a lambda comparator
  gets a different symbol/object in each PTU: pushes in one PTU are lost, a later `q.size()`
  returns 0, and `q.top()` crashes on the empty duplicate. A named functor and a function
  pointer keep one object and return 3; the same lambda with q/pushes/size in one PTU works.
  Native clang++/libc++ returns 3.

```
#include <queue>
#include <vector>
auto cmp = [](int a, int b){ return a > b; };
std::priority_queue<int, std::vector<int>, decltype(cmp)> q(cmp);
q.push(1); q.push(3); q.push(2);
q.size()
1
```

Seen: `(unsigned long) 0`, then `(int) 1`. Expected: `(unsigned long) 3`, then `(int) 1`.
Control: `struct C { bool operator()(int,int){...} }; priority_queue<...,C> q;` with the same
pushes → `(unsigned long) 3`, `(int) 1`. A later `q.top()` on the lambda queue SIGSEGVs.
Model: `Diff.gen_lambda_type_internal_linkage` runs the reduced generated lambda-linkage branch: a
top-level lambda with no mangling number has internal linkage and is emitted per PTU, while a
numbered lambda or named functor is shared.


- [ ] **C46: a global `std::barrier` with a lambda completion crashes in a later PTU**
  The lambda completion type does not have a stable identity across PTUs, so the barrier object
  used by `arrive_and_wait()` in a later PTU has an invalid completion pointer and SIGSEGVs.
  Named functor, function-pointer, and no-completion barriers work; the same lambda with the
  arrival in one PTU, and a lambda barrier in a function body, also work. Native clang++/libc++
  prints C and exits 0. This is the C45 lambda-identity issue for `std::barrier`.

```
#include <barrier>
#include <cstdio>
std::barrier b(1, []{ puts("C"); });
b.arrive_and_wait();
1
```

Seen: SIGSEGV (exit -11), no output. Expected: `C`, then `(int) 1`. Control:
`struct C { void operator()(){ puts("C"); } }; std::barrier<C> b(1, C{});` → `(int) 1`, `C`.
Model: `Diff.gen_lambda_type_internal_linkage` runs the reduced generated lambda-linkage branch: a
top-level lambda with no mangling number has internal linkage and is emitted per PTU, while a
numbered lambda or named functor is shared.


- [ ] **C47: a global `std::set` with a lambda comparator crashes after inserts**
  The lambda comparator type does not have a stable identity across PTUs, so the inserts and
  the later `s.size()` see different set objects; the size read SIGSEGVs. The same lambda
  within one PTU, a function-body read, a named functor comparator, and the default comparator
  return 2. Native clang++/libc++ returns 2. `std::map` with a lambda also SIGSEGVs on a later
  `size()`/`m[1]`, and `std::unordered_map` with lambda hash/equality aborts. This is the
  C45/C46 lambda-identity issue for the ordered containers.

```
#include <set>
auto cmp = [](int a, int b){ return a < b; };
std::set<int, decltype(cmp)> s(cmp);
s.insert(1); s.insert(2);
s.size()
1
```

Seen: SIGSEGV (exit -11), no output. Expected: `(unsigned long) 2`, then `(int) 1`. Control:
`struct C { bool operator()(int,int){ return a < b; } }; std::set<int, C> s;` with the same
inserts → `(unsigned long) 2`, `(int) 1`.
Model: `Diff.gen_lambda_type_internal_linkage` runs the reduced generated lambda-linkage branch: a
top-level lambda with no mangling number has internal linkage and is emitted per PTU, while a
numbered lambda or named functor is shared.


- [ ] **C48: a global `std::map` with a lambda comparator crashes after inserts**
  The lambda comparator type has no stable identity across PTUs; inserts and a later `m.size()`
  see different maps and the size read SIGSEGVs. A const-callable named functor, the same lambda
  in one PTU, and a function-body read work. (A *non-const* functor is rejected by libc++'s
  `diagnose_if` warning; that earlier materialization failure is not a REPL bug.)

```
#include <map>
auto cmp = [](int a, int b){ return a < b; };
std::map<int,int,decltype(cmp)> m(cmp);
m[1]=2; m[2]=3;
m.size()
1
```

Seen: SIGSEGV (exit -11), no output. Expected: `(unsigned long) 2`, then `(int) 1`. Control:
a `const` functor comparator → `(unsigned long) 2`, `(int) 1`.
Model: `Diff.gen_lambda_type_internal_linkage` runs the reduced generated lambda-linkage branch: a
top-level lambda with no mangling number has internal linkage and is emitted per PTU, while a
numbered lambda or named functor is shared.


- [ ] **C49: a global `std::unordered_map` with a lambda hash aborts**
  The lambda hash type has no stable identity across PTUs; the later insert/size uses a corrupt
  duplicate and libc++abi terminates with `std::overflow_error: __next_prime overflow`. A const
  hash functor, the same lambda in one PTU, and a function-body access work.

```
#include <unordered_map>
auto h = [](int x){ return (unsigned long)x; };
std::unordered_map<int,int,decltype(h)> m(0,h);
m[1]=2;
m.size()
1
```

Seen: SIGABRT (exit -6), `libc++abi: terminating due to uncaught exception of type
std::overflow_error: __next_prime overflow`, no output. Expected: `(unsigned long) 1`, then
`(int) 1`. Control: a `const` hash functor → `(unsigned long) 1`, `(int) 1`.

- [ ] **C50: a temporary `std::filesystem::path` misses path/string helpers at top level**
  A top-level temporary path (`temp_directory_path()`, or the implicit path in
  `file_size("/tmp/...")`) misses libc++ `path`/`string` helper symbols (`path::~path`,
  `__compressed_pair...first`, `__get_short_size`, ...), so materialization fails. A named path
  works; native clang++/libc++ returns false / 5.

```
#include <filesystem>
std::filesystem::temp_directory_path().empty()
1
```

Seen: `Failed to materialize` / `Symbols not found` for the path/string helpers, no
`(bool) false`, exit 0. Expected: `(bool) false`, then `(int) 1`. Control:
`std::filesystem::path p = std::filesystem::temp_directory_path(); p.empty()` → `(bool) false`,
`(int) 1`; `file_size` with a named path → `(unsigned long) 5`.

- [ ] **C51: a temporary `std::function` fails at top level**
  A temporary `std::function` constructed from a lambda SIGSEGVs in the Itanium mangler (the
  C41 lambda-template issue). With a free function or a const functor it instead misses libc++
  `__function` helper symbols. A named `std::function` and the same temporary inside a real
  function body return 2; native clang++/libc++ returns 2.

```
#include <functional>
std::function<int(int)>([](int x){ return x + 1; })(1)
1
```

Seen: SIGSEGV (exit -11), no output. Expected: `(int) 2`, then `(int) 1`. Control:
`std::function<int(int)> f = [](int x){ return x + 1; }; f(1)` → `(int) 2`, `(int) 1`. A
function-body temporary also returns 2.
Model: `Diff.gen_mangle_source_bad_identifier` runs the reduced generated `mangleSourceName` on the invalid non-null identifier pointer from the lambda temporary's mangled name; it faults at the same `mangleSourceName` load as the real binary.

- [ ] **C52: a temporary `std::unique_ptr` misses libc++ helpers at top level**
  A top-level temporary `std::unique_ptr<int>(new int(7)).get() != 0` misses libc++ unique_ptr
  helpers (`D1`, `__compressed_pair`, `default_delete`, `__value_init_tag`,
  `__clang_call_terminate`, ...), so materialization fails. A named unique_ptr, a
  function-body temporary, and native clang++/libc++ work; `make_unique` and
  `unique_ptr<int[]>` temporaries fail the same way. The bare temporary prints an address but
  reports the missing `D2` destructor. This is the C44/C50/C51 temporary-helper family.

```
#include <memory>
std::unique_ptr<int>(new int(7)).get() != 0
1
```

Seen: `Symbols not found` for the unique_ptr helpers, no `(bool) true`, exit 0. Expected:
`(bool) true`, then `(int) 1`. Control: `std::unique_ptr<int> p(new int(7)); p.get() != 0` →
`(bool) true`, `(int) 1`.

- [ ] **C53: temporary node/adaptor containers miss libc++ helpers at top level**
  A top-level temporary `std::list<int>{1,2,3}.size()` misses libc++ list/node helpers
  (`__list_node`, `__compressed_pair`, `__is_overaligned_for_new`, ...), so materialization
  fails. Named list/deque/stack work. Temporary `deque`, `multiset`, `multimap`,
  `unordered_multiset`, `priority_queue`, `stack`, and `queue` fail the same way. This is the
  C44 temporary-helper family for the node/adaptor containers.

```
#include <list>
std::list<int>{1,2,3}.size()
1
```

Seen: `Symbols not found` for the list/node helpers, no `(unsigned long) 3`, exit 0. Expected:
`(unsigned long) 3`, then `(int) 1`. Control: `std::list<int> l{1,2,3}; l.size()` →
`(unsigned long) 3`, `(int) 1`. Native clang++/libc++ returns 3.

- [ ] **C54: a temporary `std::any` misses libc++ any/storage helpers**
  A top-level temporary `std::any_cast<int>(std::any(7))` misses libc++ any/storage helpers
  (`__any_imp::_SmallHandler`, `_Storage`, `_call`, `bad_any_cast`, ...), so materialization
  fails. A named `std::any` returns 7. Temporary `weak_ptr<int>(std::make_shared<int>(7))` and
  `pmr::vector<int>{1,2,3}` fail the same temporary-helper way; named forms work. Native
  clang++/libc++ returns 7.

```
#include <any>
std::any_cast<int>(std::any(7))
1
```

Seen: `Symbols not found` for the any helpers, no `(int) 7`, exit 0. Expected: `(int) 7`, then
`(int) 1`. Control: `std::any a(7); std::any_cast<int>(a)` → `(int) 7`, `(int) 1`.

- [ ] **C55: a global initializer cannot call a function defined in a later PTU**
  A valid single-TU program forward-declares a function, initializes a global from it, and only
  defines the function later. The initializer is materialized when its own PTU is added, before
  the definition exists; the JIT reports `Symbols not found: [ __Z1fv ]`, fails to materialize
  the initializer and `_a`, and the later definition does not retry. The next `a` line reports
  `Failed to materialize symbols: { (main, { _a }) }`. Native clang++ (one TU) prints 7.

```
int f();
int a = f();
int f(){ return 7; }
a
1
```

Seen: `JIT session error: Symbols not found: [ __Z1fv ]`, then `Failed to materialize symbols`
for `$.incr_module_2.__inits.0` and `_a`, no `(int) 7`, exit 0. Expected: `(int) 7`, then
`(int) 1`. Control: `int f(){ return 7; } int a = f(); a` → `(int) 7`, `(int) 1`.
`int f(); int a = f(); int f(){ return 7; }` in **one** PTU also prints 7, as does a function
pointer `int (*p)() = &f;` defined before a later `f` (no call at init time), and a
function-local `static` whose initializer calls a later definition (runs on first call).

- [ ] **C56: `#pragma pack(push, ...)` across input lines is rejected under `-Werror`**
  Each input line is its own PTU, so a standalone `#pragma pack(push,1)` ends with the pack stack
  still pushed. The preprocessor warns `unterminated '#pragma pack (push, ...)' at end of file`
  and `the current #pragma pack alignment value is modified in the included file`. With warnings
  the packing still applies (`(unsigned long) 5`) but the diagnostics repeat; with `-Werror` the
  directive fails, `struct S` is not declared, and `sizeof(S)` prints nothing. Native clang++
  with `-Werror` accepts the same sequence and prints 5.

```
#pragma pack(push,1)
struct S { char c; int i; };
sizeof(S)
1
```

Seen with `-Werror`: no output, `error: unterminated '#pragma pack (push, ...)' at end of file
[-Werror,-Wpragma-pack]`, `error: Parsing failed.`, then `use of undeclared identifier 'S'`,
exit 0. Expected: `(unsigned long) 5`, then `(int) 1`. Control: the same pragma and struct on
one line, `_Pragma("pack(push,1)") struct S { char c; int i; }; _Pragma("pack(pop)")
sizeof(S)` → `(unsigned long) 5`, `(int) 1`; `__attribute__((packed))` also gives 5.
Model: `Diff.gen_pragma_pack_werror_rejected` runs the reduced generated
`DiagnoseUnterminatedPragmaAlignPack` stack walk: a leftover pack entry warns, `-Werror`
promotes it to rejection, and an empty stack or warnings-only policy does not reject.


- [ ] **C57: each PTU opens a fresh anonymous namespace**
  Within one TU, all `namespace { ... }` definitions denote the same unnamed namespace, so a
  second `int x` is a redefinition: native clang++ rejects it and the first `x` remains usable.
  clang-repl treats the second PTU's unnamed namespace as a fresh scope, accepts the duplicate,
  and the later `x` is ambiguous between two candidates and fails to parse. The same two
  definitions on one line are correctly rejected, and reopening the unnamed namespace with a
  different name works in both.

```
namespace { int x = 1; }
namespace { int x = 2; }
x
1
```

Seen: no redefinition diagnostic on the second line; `x` reports `error: reference to 'x' is
ambiguous` with two `(anonymous namespace)::x` candidates and no value line; only the final
`(int) 1` prints. Expected: a redefinition diagnostic, then `(int) 1` for `x`, then `(int) 1`.
Control: `namespace { int x = 1; } namespace { int y = 2; } x y` → `(int) 1`, `(int) 2`,
`(int) 1`.
Model: `Diff.gen_anon_namespace_fresh_tu` runs the reduced generated identity branch: a fresh TU
has no anonymous namespace and creates a new one, while a TU that already has one reuses it.


- [ ] **C58: a standalone top-level temporary re-emits an out-of-line destructor**
  The value printer captures a standalone `S{7}` temporary, so CodeGen needs its complete-object
  destructor in the current PTU. An out-of-line destructor defined in an earlier PTU is emitted
  again and the JIT reports a duplicate definition of the `S` destructor symbol
  (`__ZN1SD1Ev`/`__ZN1SD2Ev`); the `(S) @...` value line is lost. The same-PTU form, a named object, a function-body temporary, and the
  member-access form `S{7}.x` work. An out-of-line destructor defined *after* the standalone
  temporary leaves the value line but misses its cleanup destructor symbol.

```
#include <cstdio>
struct S { int x; ~S(); };
S::~S(){ printf("dtor\n"); }
S{7}
1
```

Seen: `error: In incr_module_4, duplicate definition of symbol '__ZN1SD2Ev'` (or `D1`), only
the final `(int) 1`, exit 0. Expected: a `(S) @...` value line, then `(int) 1`. Control: the struct,
destructor, and temporary in one input (`struct S { int x; ~S(); }; S::~S(){...} S{7}`) →
`(S) @...`, `(int) 1`.

- [ ] **C59: a global derived object re-emits the polymorphic base's RTTI**
  `B`'s virtual destructor is its key function, so defining `B::~B` in an earlier PTU emits
  B's RTTI there. A global `D obj;` in a later PTU re-emits the base RTTI and the JIT reports
  `duplicate definition of symbol '__ZTI1B'` (or `__ZTS1B`); the `_obj` initializer then fails
  to materialize, `obj.d` and the following input print nothing. Direct `typeid` (C61),
  `dynamic_cast`, exceptions caught by a polymorphic base, and virtual-inheritance construction
  hit the same duplicate RTTI. An inline key function,
  defining everything in one PTU, a class definition alone, and a `D*` pointer work. Native
  clang++ prints `d=2 b=1`.

```
struct B { virtual ~B(); int b = 1; };
B::~B(){}
struct D : B { int d = 2; };
D obj;
obj.d
1
```

Seen: `duplicate definition of symbol '__ZTI1B'`, then `Failed to materialize symbols` for
`_obj`, no output, exit 0. Expected: `(int) 2`, then `(int) 1`. Control:
`struct B { virtual ~B(){} int b = 1; };` with the same `D obj; obj.d` → `(int) 2`,
`(int) 1`; the one-PTU form also works.

- [ ] **C60: a global polymorphic object before its key function misses the vtable**
  With an inline virtual destructor, `f` is the key function, so B's vtable is emitted where
  `int B::f` is defined. A global `B obj;` in an earlier PTU needs the vtable and fails with
  `Symbols not found: [ __ZTV1B ]`; the object never materializes, and defining `f` later does
  not recover it (`obj.f()` still reports `Failed to materialize symbols: { (main, { _obj }) }`).
  A heap `new B()` before the definition fails the same way. Native clang++ prints 7.

```
struct B { virtual int f(); virtual ~B(){} };
B obj;
int B::f(){ return 7; }
obj.f()
1
```

Seen: `Symbols not found: [ __ZTV1B ]`, `_obj` fails, no output, exit 0. Expected:
`(int) 7`, then `(int) 1`. Control: define `int B::f(){ return 7; }` before `B obj;` →
`(int) 7`, `(int) 1`; an implicit destructor avoids the key-function ordering.

- [ ] **C61: a direct `typeid` use re-emits the polymorphic base's RTTI**
  `B`'s out-of-line virtual destructor is its key function, so defining `B::~B` in an earlier
  PTU emits B's RTTI there. A direct `typeid(B) == typeid(B)` in a later PTU re-emits `__ZTI1B`
  and the JIT reports a duplicate definition; the `(bool) true` value line is lost. An inline
  virtual destructor (no out-of-line key function) or defining the key function and using typeid
  in one PTU works. This is the direct-RTTI form of C59; `dynamic_cast`, exceptions caught by a
  polymorphic base, and virtual-inheritance construction hit the same duplicate RTTI.

```
#include <typeinfo>
struct B { virtual ~B(); };
B::~B(){}
typeid(B) == typeid(B)
1
```

Seen: `error: In incr_module_4, duplicate definition of symbol '__ZTI1B'`, only the final
`(int) 1`, exit 0. Expected: `(bool) true`, then `(int) 1`. Control:
`struct B { virtual ~B(){} };` then the same typeid comparison → `(bool) true`, `(int) 1`.

- [ ] **C62: a failed namespace definition removes the earlier namespace**
  The first input defines `N::x`. A later failed extension of `N` (a parse error, a
  redefinition, or a semantic error inside the braces) rolls the PTU back and removes the
  `NamespaceDecl` for `N` from its parent scope, so `N` is no longer declared: `N::x` reports
  `use of undeclared identifier 'N'` and prints nothing. A later successful
  `namespace N { int z = 3; }` creates a fresh `N` with only `z`; `N::x` stays gone. A
  successful extension, a failed unrelated input, a failed expression that mentions `N`, and a
  failed class redefinition all keep the earlier entity. Nested named namespaces lose the outer
  namespace too; an inline namespace loses its qualified name while its unqualified members stay
  visible; a failed anonymous-namespace extension, linkage block, enum, typedef, or namespace
  alias keeps the earlier entity. Native C++ keeps `N::x` after the failed extension.

```
namespace N { int x = 1; }
namespace N { int y = ; }
N::x
1
```

Seen: `error: expected expression` for the failed extension, then
`error: use of undeclared identifier 'N'` for `N::x`, only the final `(int) 1`, exit 0.
Expected: the extension error, then `(int) 1` for `N::x`, then `(int) 1`. Control:
`namespace N { int x = 1; } namespace N { int y = 2; } N::x N::y` → `(int) 1`, `(int) 2`,
`(int) 1`.
Model: `Diff.gen_cleanup_erases_failed_tu_key` runs the reduced generated `CleanUpPTU` lookup
loop with a one-entry map: when the entry's only declaration belongs to the failed TU, `RemoveAll`
holds and the key is erased; when it belongs to an earlier TU, the key survives.


- [ ] **C63: internal-linkage functions and variables get a fresh copy per PTU**
  `f` has internal linkage, so the later PTUs emit their own copy instead of referring to the
  one entity. Its static local resets: three calls print `1`, `1`, `1` instead of `1`, `2`, `3`.
  `auto p = &f;` then `p == &f` is false, and a write to `static int x` in one PTU is lost when
  a later PTU reads its own copy (`x = 1;` then `x` prints 0). Anonymous-namespace and
  named-namespace functions/variables behave the same, and a static object with a dynamic
  initializer is re-initialized per PTU (`static int x = f();` reads 0 and `f` runs twice; a
  `static S s;` with a printing constructor/destructor prints `ctor ctor` and `dtor dtor`).
  External, inline, template, and static-member functions share one entity and count 1, 2, 3;
  inline/global/constexpr variables have stable addresses. Native C++ counts 1, 2, 3.

```
static int f(){ static int n = 0; return ++n; }
f()
f()
f()
1
```

Seen: `(int) 1`, `(int) 1`, `(int) 1`, `(int) 1`, exit 0. Expected: `(int) 1`, `(int) 2`,
`(int) 3`, then `(int) 1`. Control: `inline int f(){ static int n = 0; return ++n; }` →
`(int) 1`, `(int) 2`, `(int) 3`, `(int) 1`.
Model: `Diff.gen_static_internal_linkage` runs the reduced generated linkage branch: an internal
declaration maps to `InternalLinkage`, so each PTU's module emits its own copy; external linkage
maps to `ExternalLinkage`.


- [ ] **C64: a C tentative definition and a later initialized definition are two objects**
  In C, `int x;` is a tentative definition; a later `int x = 5;` in the same translation unit is
  the definition of the same object, so `x` is 5. clang-repl emits the tentative definition as a
  real definition in its PTU, so the later initialized definition is rejected as a duplicate
  (`error: In incr_module_2, duplicate definition of symbol '_x'`) and the read sees the
  zero-initialized tentative object: `x` prints 0. Arrays and struct objects fail the same way.
  Putting both definitions in one input, defining `x = 5` directly, or assigning after the
  tentative definition works. Native clang 23 C prints 5 (array/struct elements 1 and 7).

```
int x;
int x = 5;
x
1
```

Seen with `-xc -std=c23`: `duplicate definition of symbol '_x'`, then `(int) 0`, `(int) 1`,
exit 0. Expected: `(int) 5`, then `(int) 1`. Control: `int x; int x = 5;` on one input →
`(int) 5`, `(int) 1`. `int a[3]; int a[3] = {1,2,3}; a[0]` prints 0 instead of 1, and
`struct S s; struct S s = {7}; s.v` prints 0 instead of 7.
Model: `Diff.gen_tentative_definition_emitted_per_ptu` runs the reduced generated
`EmitTentativeDefinition` branch: a fresh PTU module emits the zero-initialized tentative
definition, an existing definition stops it, and an unreferenced one is deferred.


- [ ] **C65: file-scope asm is accepted but its symbols are never emitted**
  The file-scope asm input is accepted without a diagnostic, but clang-repl never emits it into
  the JIT, so the symbol it defines is missing. A data definition (`_mydata`) or a function
  (`_myfn`) fails the same way; asm inside a function or a top-level statement block works.
  Native clang 23 emits the same file-scope asm (`data=7 fn=7`).

```
__asm__(".globl _mydata\n.data\n_mydata: .quad 7");
extern long mydata;
mydata
1
```

Seen: `JIT session error: Symbols not found: [ _mydata ]`, no value, exit 0. Expected:
`(long) 7`, then `(int) 1`. Control: `long mydata = 7;` then `mydata` → `(long) 7`,
`(int) 1`. A file-scope asm `_myfn` is likewise missing while a normal function works.

- [ ] **C66: a top-level `std::tuple_cat` misses libc++ tuple helpers**
  The `std::tuple_cat` call returns a tuple temporary that the value printer captures, so CodeGen
  needs the inline libc++ tuple constructors/destructors and `__tuple_cat` helpers in the current
  PTU. They are not emitted: the JIT reports `Symbols not found` for `tuple<...>::~tuple`,
  `__tuple_cat`, `forward_as_tuple`, `__tuple_leaf`, string helpers, and so on, and the value
  line is lost. The same call inside a real function body works, and a named tuple with
  `std::get` works. This is the C44/C50/C53 temporary-helper family for `std::tuple_cat`.

```
#include <tuple>
#include <string>
std::tuple<std::string> a{"hi"}; std::tuple<int> b{2};
std::get<0>(std::tuple_cat(a,b)).size()
1
```

Seen: `JIT session error: Symbols not found: [ __ZNSt3__15tupleIJ...EED1Ev ]` and other tuple
helpers, no value, exit 0. Expected: `(unsigned long) 2`, then `(int) 1`. Control: the same
`tuple_cat` inside `int f(){...}` → `(int) 2`, `(int) 1`. Native clang++/libc++ prints 2.

- [ ] **C67: using a deprecated function/variable/method at top level crashes**
  Sema's deprecation path calls `ShouldDiagnoseAvailabilityInContext`, which asks the enclosing
  `TopLevelStmtDecl` for its source range; `TopLevelStmtDecl::getSourceRange()` recurses and the
  process SIGSEGVs before the warning or the value line. A deprecated variable, member function,
  and function template crash the same way, and `-Wno-deprecated-declarations` does not help. A
  deprecated *type* (`struct [[deprecated]] S; S s;`) only warns and works, as does a
  non-deprecated function. Native clang++ warns and returns 7.

```
[[deprecated]] int f(){ return 7; }
f()
1
```

Seen: SIGSEGV (exit -11; stack in `ShouldDiagnoseAvailabilityInContext` /
`TopLevelStmtDecl::getSourceRange`), no output. Expected: a deprecation warning, `(int) 7`, then
`(int) 1`. Control: `int f(){ return 7; } f()` → `(int) 7`, `(int) 1`.

- [ ] **C68: constructor/destructor priorities are ignored across PTUs**
  Each PTU's constructors run when that PTU is materialized, so a later definition runs after an
  earlier one regardless of priority: with `c3` at priority 300 defined first and `c2` at
  priority 200 defined second, the REPL prints `c3`, `c2`, `body` while native clang++ prints
  `c2`, `c3`, `body`. Destructors are the reverse: the REPL prints `body`, `d2`, `d3` instead of
  native's `body`, `d3`, `d2`. `__attribute__((init_priority(...)))` objects show the same
  order. Putting both constructors/destructors in one PTU sorts them correctly, so priorities
  work only within a module.

```
__attribute__((constructor(300))) void c3(){ printf("c3\n"); }
__attribute__((constructor(200))) void c2(){ printf("c2\n"); }
printf("body\n");
```

Seen: `c3`, `c2`, `body`. Expected: `c2`, `c3`, `body`. Control: the same two constructors on
one input → `c2`, `c3`, `body`. Destructor control on one input: `body`, `d3`, `d2`; split
across inputs: `body`, `d2`, `d3`. `init_priority(300)`/`init_priority(200)` objects split
across inputs construct `+s3`, `+s2` and destroy `-s2`, `-s3`; native is `+s2`, `+s3`,
`-s3`, `-s2`.
Model: `Diff.gen_ctor_priority_per_ptu` runs the generated `Interpreter::Execute` once per
constructor PTU; `runCtors` is the external CodeGen/LLVM boundary and records that PTU's list. The
per-PTU call order is generated, so separate PTUs give `c3`, `c2`, body, while one PTU gives the
priority-sorted `c2`, `c3`, body.


- [ ] **C69: JIT symbol lookups consume the thread-local `dlerror` state**
  A failed `dlopen` sets the thread-local `dlerror` state, but the JIT performs its own `dlsym`
  lookups between PTUs; those calls clear the state, so a later `dlerror() != nullptr` is false.
  Calling `dlopen` and `dlerror` in one input (or storing the result in the same input) reports
  the error. Native code reports the error across statements. Relatedly, a symbol defined in the
  REPL is not visible to `dlsym(RTLD_DEFAULT, "jitfn")` or `dladdr`, while libc and
  `%lib`-loaded symbols are visible; clang-repl does not register JIT definitions with the
  dynamic loader.

```
#include <dlfcn.h>
dlopen("/tmp/determinismo_no_such_lib.dylib", RTLD_NOW);
dlerror() != nullptr
1
```

Seen: `(bool) false`, then `(int) 1`. Expected: `(bool) true`, then `(int) 1`. Control:
`(dlopen("/tmp/determinismo_no_such_lib.dylib", RTLD_NOW), (const char*)dlerror()) != nullptr`
→ `(bool) true`, `(int) 1`. Native reports the error.
Model: `Diff.gen_jit_lookup_clobbers_state` runs the generated `Interpreter::Execute` for each PTU; the next PTU's `addModule` step is the external JIT lookup that clears `dlerror`, so a later read is false while a same-PTU read still reports the error.

- [ ] **C70: JIT symbol resolution clobbers `errno` between inputs**
  `errno` is set to 42 in one PTU but the next PTU reads 2 (ENOENT): the JIT performs its own
  symbol lookups before running the input, and those lookups set `errno`. Setting `errno` to 0 or
  123 has the same result, and `errno == 42` is false. Setting and reading in one input, storing
  the value in the same input, and reading within a function body all keep 42. Native code reads
  42. This is the `errno` counterpart of C69 (`dlerror`).

```
#include <cerrno>
errno = 42;
errno
1
```

Seen: `(int) 2`, then `(int) 1`. Expected: `(int) 42`, then `(int) 1`. Control:
`errno = 42; errno` on one input → `(int) 42`, `(int) 1`; a function that sets `errno` and
returns it in the same call also returns 42. Native reads 42.
Model: `Diff.gen_jit_lookup_clobbers_state` runs the generated `Interpreter::Execute` for each PTU; the next PTU's `addModule` step is the external JIT lookup that sets `errno`, so a later read sees 2 while a same-PTU read sees 42.

- [ ] **C71: a top-level `file_status` temporary misses its destructor symbol**
  With a named path (so C50's path temporary is not involved), `status(p)` returns a
  `file_status` temporary. The expression emits its complete-object destructor call but not the
  destructor definition, so the JIT reports `Symbols not found: [
  __ZNSt3__14__fs10filesystem11file_statusD1B8ne180100Ev ]` and the `(bool) true` line is lost.
  A named `file_status st = status(p); st.type()` and the same expression inside a function body
  work. A temporary `directory_entry(p).exists()` misses
  `directory_entry::~directory_entry`; a named entry works. `status(p)` alone prints an address
  but reports the `D2` destructor missing. This is the C43/C50 temporary-helper family for the
  filesystem status and entry classes.

```
#include <filesystem>
std::filesystem::path p("/tmp");
std::filesystem::status(p).type() == std::filesystem::file_type::directory
1
```

Seen: `JIT session error: Symbols not found: [
__ZNSt3__14__fs10filesystem11file_statusD1B8ne180100Ev ]`, no `(bool) true`, exit 0. Expected:
`(bool) true`, then `(int) 1`. Control: `std::filesystem::file_status st =
std::filesystem::status(p); st.type() == ...` → `(bool) true`, `(int) 1`; a function-body
`status(p).type()` also works. Native clang++/libc++ returns true.

- [ ] **C72: a top-level temporary `std::u8string` misses char8_t string helpers**
  A temporary `std::basic_string<char8_t>` at top level emits its constructors/destructor calls
  but not the inline libc++ char8_t string helpers; the JIT reports `Symbols not found` for
  `basic_string<char8_t>::~basic_string` (`D1`), `allocator<char8_t>`, `__libcpp_operator_new`,
  `__get_short_size`, `__wrap_iter`, and related helpers, and the size line is lost. A named
  `std::u8string s = u8"/tmp/abc"; s.size()` and the same temporary inside a function body work.
  `path::u8string()` at top level fails the same way; storing it in a named u8string works. C37
  is the char8_t value printer; this is the string-helper counterpart.

```
#include <string>
std::u8string(u8"/tmp/abc").size()
1
```

Seen: `Symbols not found: [
__ZNSt3__112basic_stringIDuNS_11char_traitsIDuEENS_9allocatorIDuEEED1Ev ]` and other char8_t
string helpers, no value, exit 0. Expected: `(unsigned long) 8`, then `(int) 1`. Control:
`std::u8string s = u8"/tmp/abc"; s.size()` → `(unsigned long) 8`, `(int) 1`; a function-body
`std::u8string(u8"/tmp/abc").size()` → `(int) 8`. Native clang++/libc++ prints 8.

- [ ] **C73: temporary UTF-16/UTF-32 strings miss char16_t/char32_t helpers**
  A top-level temporary `std::basic_string<char16_t>` constructed from a literal emits its
  constructor/destructor calls but not the inline char16_t string helpers; the JIT reports
  `Symbols not found` for `basic_string<char16_t>::~basic_string` and
  `char_traits<char16_t>` helpers, and the size line is lost. A named
  `std::u16string s = u"/tmp/abc"; s.size()` and the same temporary inside a function body work.
  `std::u32string` from `U"..."` fails the same way. `std::wstring` temporaries work, and
  `path::u16string()`/`u32string()` temporaries work (a different construction path). C15 is
  the char16_t/char32_t value printer; C72 is the char8_t string case.

```
#include <string>
std::u16string(u"/tmp/abc").size()
1
```

Seen: missing char16_t string helpers/destructor, no value, exit 0. Expected:
`(unsigned long) 8`, then `(int) 1`. Control: `std::u16string s = u"/tmp/abc"; s.size()` →
`(unsigned long) 8`, `(int) 1`; a function-body temporary → `(int) 8`. `std::u32string` from
`U"/tmp/abc"` fails the same way. Native clang++/libc++ prints 8.

- [ ] **C74: a top-level `std::async(...).get()` future misses async helpers**
  A top-level temporary `std::future` produced by `std::async` emits its construction/destruction
  and async-state calls but not the inline future/async helpers; the JIT reports `Symbols not
  found` for the thread-struct/default-delete/tuple machinery and the value line is lost. A
  named `auto fut = std::async(std::launch::async, f); fut.get()` and the same one-liner inside
  a function body work. Named top-level `std::promise`/`std::packaged_task` forms also miss
  their helpers while function-body forms work. Native clang++/libc++ returns 7.

```
#include <future>
int f(){ return 7; }
std::async(std::launch::async, f).get()
1
```

Seen: `Symbols not found` for async/future helpers, no value, exit 0. Expected: `(int) 7`, then
`(int) 1`. Control: `auto fut = std::async(std::launch::async, f); fut.get()` → `(int) 7`,
`(int) 1`. A function-body `std::async(...).get()` also returns 7. `std::promise<int>{}
.get_future().valid()` and a named `std::promise`/`std::packaged_task` at top level also fail
with missing helpers; function-body forms return true.

- [ ] **C75: `#pragma clang attribute`/`assume_nonnull` regions cannot span PTUs**
  Native clang++ accepts a `#pragma clang attribute push(noinline)` / function /
  `#pragma clang attribute pop` sequence and returns 7. In clang-repl each input line is a
  separate file for pragma-region accounting, so the push is reported as `unterminated '#pragma
  clang attribute push' at end of file`, the function inside the region is lost (`f` is
  undeclared), and the pop cannot match. A same-line `_Pragma` push/function/pop sequence works.
  `#pragma clang assume_nonnull begin`/`end` has the same problem: begin reports `was not ended
  within this file`, end reports `not currently inside`, while same-line `_Pragma`s work.
  Native accepts both.

```
#pragma clang attribute push(__attribute__((noinline)), apply_to=function)
int f(){ return 7; }
#pragma clang attribute pop
f()
1
```

Seen: `error: unterminated '#pragma clang attribute push' at end of file`, `f` undeclared, only
the final `(int) 1`, exit 0. Expected: `(int) 7`, then `(int) 1`. Control: same-line
`_Pragma("clang attribute push(...)") int f(){ return 7; } _Pragma("clang attribute pop")` →
`(int) 7`, `(int) 1`. `assume_nonnull` begin/end across inputs gives `was not ended within this
file` / `not currently inside`; same-line `_Pragma`s work.
Model: `Diff.gen_pragma_attribute_unterminated` runs the reduced generated
`DiagnoseUnterminatedPragmaAttribute`: a leftover push region is rejected at the end of the PTU,
while a balanced same-line `_Pragma` region produces no diagnostic.


- [ ] **C76: a temporary future from a named promise/packaged_task misses helpers**
  The producer is named, but `p.get_future()` returns a temporary `std::future` and the member
  call `.valid()` needs its inline future/async helpers. They are not emitted: the JIT reports
  `Symbols not found` for `future`/`lock_guard`/`mutex`/shared-count machinery, and the
  `(bool) true` line is lost. Storing the future in a named variable (`auto f = p.get_future();
  f.valid()`) and the same expression inside a function body work. A named
  `std::packaged_task` with `t.get_future().valid()` fails the same way; a named future from it
  works. Native clang++/libc++ returns true. Optional/variant/tuple/array temporaries with
  string payloads fail the same temporary-helper way.

```
#include <future>
std::promise<int> p;
p.get_future().valid()
1
```

Seen: `Symbols not found` for the future/mutex/shared-count helpers, no value, exit 0.
Expected: `(bool) true`, then `(int) 1`. Control: `auto f = p.get_future(); f.valid()` →
`(bool) true`, `(int) 1`; a function-body `p.get_future().valid()` also returns true. A named
`std::packaged_task` with `t.get_future().valid()` fails the same way.

- [ ] **C77: a temporary `directory_iterator` misses libc++ iterator helpers**
  With a named path (so C50's path temporary is not involved), a top-level temporary
  `directory_iterator(p)` is dereferenced. The expression emits the iterator and entry
  path/string calls but not the inline libc++ definitions: the JIT reports `Symbols not found`
  for `directory_iterator::~directory_iterator`, `path::string`, and related helpers, and the
  `(bool) true` line is lost. A named `directory_iterator it(p); (*it).path()...` and the same
  expression inside a function body work, as does a range-for over the iterator. Native
  clang++/libc++ returns true. `space`/`last_write_time` with a literal path fail via C50's path
  temporary; `seed_seq`, temporary `shared_mutex`, and `wstring_convert` have their own
  temporary-helper misses.

```
#include <filesystem>
std::filesystem::path p("/tmp");
(*std::filesystem::directory_iterator(p)).path().string().size() != 0
1
```

Seen: `Symbols not found` for the iterator/path string helpers, no value, exit 0. Expected:
`(bool) true`, then `(int) 1`. Control: `directory_iterator it(p); (*it).path()...` →
`(bool) true`, `(int) 1`; a function-body dereference also works.

- [ ] **C78: a temporary `std::seed_seq` misses libc++ helper symbols**
  A top-level temporary `std::seed_seq` used for its value-returning `.size()` emits the
  construction/size call but not the inline libc++ helpers (`allocator<unsigned>`, `min`, and
  related code); the JIT reports `Symbols not found` and the value line is lost. A named
  `std::seed_seq s{1,2,3}; s.size()` and the same temporary inside a function body work. A
  temporary `.generate(a, a+3)` side-effect call works (it does not return the temporary's
  value). Temporary `shared_mutex` and `wstring_convert` are further unrecorded helper misses;
  named/function-body forms work. Native clang++/libc++ returns 3.

```
#include <random>
std::seed_seq{1,2,3}.size()
1
```

Seen: `Symbols not found` for `allocator<unsigned>`/`min` helpers, no value, exit 0. Expected:
`(unsigned long) 3`, then `(int) 1`. Control: `std::seed_seq s{1,2,3}; s.size()` →
`(unsigned long) 3`, `(int) 1`; a function-body temporary → `(int) 3`.

- [ ] **C79: a temporary `std::wstring_convert` misses string/codecvt helpers**
  A top-level temporary `std::wstring_convert` used for its value-returning
  `.to_bytes(L"hi").size()` emits the conversion call but not the inline libc++ string/codecvt
  helpers; the JIT reports `Symbols not found` and the size line is lost. A named converter and
  the same temporary inside a function body work. Native clang++/libc++ returns 2. The facility
  is deprecated but still present in this libc++; this is the C44/C72/C73 temporary-string-helper
  family for the codecvt converter.

```
#include <codecvt>
#include <locale>
#include <string>
std::wstring_convert<std::codecvt_utf8<wchar_t>>{}.to_bytes(L"hi").size()
1
```

Seen: `Symbols not found` for the string/codecvt helpers, no value, exit 0. Expected:
`(unsigned long) 2`, then `(int) 1`. Control:
`std::wstring_convert<std::codecvt_utf8<wchar_t>> c; c.to_bytes(L"hi").size()` →
`(unsigned long) 2`, `(int) 1`; a function-body temporary → `(int) 2`.

- [ ] **C80: a temporary `sregex_iterator` misses libc++ match helpers**
  A top-level temporary `std::sregex_iterator` is dereferenced to get the first match. The
  expression emits the iterator/match calls but not the inline libc++ regex/vector helpers; the
  JIT reports `Symbols not found` for the match/vector machinery and the size line is lost. A
  named `std::sregex_iterator it(...); (*it).str().size()` and the same dereference inside a
  function body work. `std::sregex_token_iterator` fails the same way. Temporary
  `std::pmr::string` and `std::expected<std::string,int>` also miss helper definitions while
  named/function-body forms work. Native clang++/libc++ returns 2.

```
#include <regex>
#include <string>
std::string s = "a1 b2"; std::regex re("[a-z][0-9]");
(*std::sregex_iterator(s.begin(), s.end(), re)).str().size()
1
```

Seen: `Symbols not found` for regex/match/vector helpers, no value, exit 0. Expected:
`(unsigned long) 2`, then `(int) 1`. Control: `std::sregex_iterator it(...);
(*it).str().size()` → `(unsigned long) 2`, `(int) 1`; a function-body dereference → `(int) 2`.
A temporary `pmr::string`/`expected<string>` fails the same temporary-helper way.

- [ ] **C81: a temporary `expected<std::string,int>` misses libc++ helpers**
  A top-level temporary `std::expected<std::string,int>` used for its value-returning
  `.value().size()` emits the construction/value calls but not the inline libc++ expected/string
  helpers (`expected::value`, `bad_expected_access`, string storage, and related code); the JIT
  reports `Symbols not found` and the size line is lost. A named expected and the same temporary
  inside a function body work. A temporary `std::pmr::string` fails the same way while
  named/function-body forms work. Native clang++/libc++ returns 2. This is the C44/C72/C76
  temporary-helper family for expected/pmr strings.

```
#include <expected>
#include <string>
std::expected<std::string,int>(std::string("hi")).value().size()
1
```

Seen: `Symbols not found` for expected/string/`bad_expected_access` helpers, no value, exit 0.
Expected: `(unsigned long) 2`, then `(int) 1`. Control:
`std::expected<std::string,int> e(std::string("hi")); e.value().size()` →
`(unsigned long) 2`, `(int) 1`; a function-body temporary → `(int) 2`. A temporary
`std::pmr::string(std::pmr::string("hi")).size()` fails the same way.

- [ ] **C82: a temporary `std::pmr::string` misses pmr/string helpers**
  A top-level temporary `std::pmr::string` used for its value-returning `.size()` emits its
  construction/size calls but not the inline libc++ pmr/string helpers; the JIT reports
  `Symbols not found` and the size line is lost. A named `std::pmr::string s("hi"); s.size()`
  and the same temporary inside a function body work. Native clang++/libc++ returns 2. This is
  the C44/C72/C81 temporary-helper family for allocator-aware strings.

```
#include <memory_resource>
#include <string>
std::pmr::string(std::pmr::string("hi")).size()
1
```

Seen: `Symbols not found` for the pmr/string helpers, no value, exit 0. Expected:
`(unsigned long) 2`, then `(int) 1`. Control: `std::pmr::string s("hi"); s.size()` →
`(unsigned long) 2`, `(int) 1`; a function-body temporary → `(int) 2`.

- [ ] **C83: a temporary `std::stringbuf` misses libc++ stream-buffer helpers**
  A top-level temporary `std::stringbuf` used for its value-returning `.str().size()` emits its
  construction/str calls but not the inline libc++ stream-buffer/string helpers
  (`basic_stringbuf::__init_buf_ptrs`, string storage, and related code); the JIT reports
  `Symbols not found` and the size line is lost. A named `std::stringbuf b("hi"); b.str().size()`
  and the same temporary inside a function body work. `std::match_results` and
  `recursive_directory_iterator` temporaries show the same helper miss. Native clang++/libc++
  returns 2. This is the C44/C71/C77/C80 temporary-helper family for stream buffers and
  regex/filesystem objects.

```
#include <sstream>
std::stringbuf("hi").str().size()
1
```

Seen: `Symbols not found` for stringbuf/string helpers, no value, exit 0. Expected:
`(unsigned long) 2`, then `(int) 1`. Control: `std::stringbuf b("hi"); b.str().size()` →
`(unsigned long) 2`, `(int) 1`; a function-body temporary → `(int) 2`.

- [ ] **C84: a temporary `std::match_results` misses libc++ regex helpers**
  A top-level temporary `std::match_results` used for its value-returning `.empty()` emits its
  construction/empty call but not the inline libc++ regex/vector helpers (`sub_match` storage,
  allocator deallocate, and related code); the JIT reports `Symbols not found` and the
  `(bool) true` line is lost. A named match_results and the same temporary inside a function
  body work. A temporary `recursive_directory_iterator` shows the same helper miss. Native
  clang++/libc++ returns true. This is the C44/C77/C80/C83 temporary-helper family for
  regex/filesystem objects.

```
#include <regex>
#include <string>
std::match_results<std::string::const_iterator>{}.empty()
1
```

Seen: `Symbols not found` for the `sub_match`/vector helpers, no value, exit 0. Expected:
`(bool) true`, then `(int) 1`. Control: `std::match_results<...> m; m.empty()` →
`(bool) true`, `(int) 1`; a function-body temporary → `(bool) true`.

- [ ] **C85: a temporary `recursive_directory_iterator` misses libc++ helpers**
  With a named path, a top-level temporary `recursive_directory_iterator(p)` is dereferenced.
  The expression emits the iterator/entry path calls but not the inline libc++ iterator/string
  definitions; the JIT reports `Symbols not found` for
  `recursive_directory_iterator::~recursive_directory_iterator`, `directory_entry::path`, and
  related helpers, and the `(bool) true` line is lost. A named iterator and the same expression
  inside a function body work, as does a range-for. Native clang++/libc++ returns true. This is
  the C77/C83/C84 temporary-helper family for the recursive iterator.

```
#include <filesystem>
std::filesystem::path p("/tmp");
(*std::filesystem::recursive_directory_iterator(p)).path().string().size() != 0
1
```

Seen: `Symbols not found` for the recursive iterator/path helpers, no value, exit 0. Expected:
`(bool) true`, then `(int) 1`. Control: `recursive_directory_iterator it(p); (*it).path()...`
→ `(bool) true`, `(int) 1`; a function-body dereference also works.

- [ ] **C86: a temporary `istringstream` misses libc++ stream/string helpers**
  A top-level temporary `std::istringstream` used for its value-returning `.get()` emits its
  construction/get calls but not the inline libc++ stream/string helpers
  (`basic_streambuf::setg`, string storage, and related code); the JIT reports `Symbols not
  found` and the `(int) 52` line is lost. A named `std::istringstream is("42"); is.get()` and
  the same temporary inside a function body work. `std::ostringstream` and `std::stringstream`
  temporaries fail the same way. Native clang++/libc++ returns 52. This is the C44/C83
  temporary-helper family for stream objects.

```
#include <sstream>
std::istringstream("42").get()
1
```

Seen: `Symbols not found` for the stream/string helpers, no value, exit 0. Expected:
`(int) 52`, then `(int) 1`. Control: `std::istringstream is("42"); is.get()` → `(int) 52`,
`(int) 1`; a function-body temporary → `(int) 52`.

- [ ] **C87: a temporary `std::ostringstream` misses libc++ stream/string helpers**
  A top-level temporary `std::ostringstream` used for its value-returning `.str().size()` emits
  its construction/str calls but not the inline libc++ stream/string helpers; the JIT reports
  `Symbols not found` and the size line is lost. A named `std::ostringstream os; os.str().size()`
  and the same temporary inside a function body work. `std::istringstream` and
  `std::stringstream` temporaries fail the same way. Native clang++/libc++ returns 0. This is
  the C44/C83/C86 temporary-helper family for stream objects.

```
#include <sstream>
std::ostringstream().str().size()
1
```

Seen: `Symbols not found` for the stream/string helpers, no value, exit 0. Expected:
`(unsigned long) 0`, then `(int) 1`. Control: `std::ostringstream os; os.str().size()` →
`(unsigned long) 0`, `(int) 1`; a function-body temporary → `(int) 0`.

- [ ] **C88: a temporary `std::stringstream` misses libc++ stream/string helpers**
  A top-level temporary `std::stringstream` used for its value-returning `.str().size()` emits
  its construction/str calls but not the inline libc++ stream/string helpers; the JIT reports
  `Symbols not found` and the size line is lost. A named `std::stringstream ss; ss.str().size()`
  and the same temporary inside a function body work. `std::istringstream` and
  `std::ostringstream` temporaries fail the same way. Native clang++/libc++ returns 0. This is
  the C44/C83/C86/C87 temporary-helper family for stream objects.

```
#include <sstream>
std::stringstream().str().size()
1
```

Seen: `Symbols not found` for the stream/string helpers, no value, exit 0. Expected:
`(unsigned long) 0`, then `(int) 1`. Control: `std::stringstream ss; ss.str().size()` →
`(unsigned long) 0`, `(int) 1`; a function-body temporary → `(int) 0`.

- [ ] **C89: a temporary `variant<std::string,int>` misses libc++ helpers**
  A top-level temporary `std::variant<std::string,int>` used for its value-returning
  `std::get<...>().size()` emits its construction/get calls but not the inline libc++
  variant/string helpers; the JIT reports `Symbols not found` and the size line is lost. A named
  variant and the same temporary inside a function body work. Temporary
  `std::optional<std::string>`, `std::tuple<std::string>`, and `std::array<std::string,1>` fail
  the same way while named/function-body forms work. Native clang++/libc++ returns 2. This is
  the C44/C76/C81 temporary-helper family for vocabulary types with string payloads.

```
#include <variant>
#include <string>
std::get<std::string>(std::variant<std::string,int>(std::string("hi"))).size()
1
```

Seen: `Symbols not found` for variant/string helpers, no value, exit 0. Expected:
`(unsigned long) 2`, then `(int) 1`. Control: `std::variant<std::string,int>
v(std::string("hi")); std::get<std::string>(v).size()` → `(unsigned long) 2`, `(int) 1`; a
function-body temporary → `(int) 2`.

- [ ] **C90: a temporary `optional<std::string>` misses libc++ helpers**
  A top-level temporary `std::optional<std::string>` used for its value-returning
  `.value().size()` emits its construction/value calls but not the inline libc++ optional/string
  helpers; the JIT reports `Symbols not found` and the size line is lost. A named optional and
  the same temporary inside a function body work. Temporary `std::tuple<std::string>` and
  `std::array<std::string,1>` fail the same way while named/function-body forms work. Native
  clang++/libc++ returns 2. This is the C44/C76/C81/C89 temporary-helper family for vocabulary
  types with string payloads.

```
#include <optional>
#include <string>
std::optional<std::string>(std::string("hi")).value().size()
1
```

Seen: `Symbols not found` for optional/string helpers, no value, exit 0. Expected:
`(unsigned long) 2`, then `(int) 1`. Control: `std::optional<std::string>
o(std::string("hi")); o.value().size()` → `(unsigned long) 2`, `(int) 1`; a function-body
temporary → `(int) 2`.

- [ ] **C91: a temporary `tuple<std::string>` misses libc++ tuple helpers**
  A top-level temporary `std::tuple<std::string>` used for its value-returning
  `std::get<0>(...).size()` emits its construction/get calls but not the inline libc++ tuple/string
  helpers; the JIT reports `Symbols not found` and the size line is lost. A named tuple and the
  same temporary inside a function body work. A temporary `std::array<std::string,1>` fails the
  same way while named/function-body forms work. Native clang++/libc++ returns 2. This is the
  C44/C66/C76/C81/C89 temporary-helper family for tuple/array vocabulary types with string
  payloads.

```
#include <tuple>
#include <string>
std::get<0>(std::tuple<std::string>(std::string("hi"))).size()
1
```

Seen: `Symbols not found` for tuple/string helpers, no value, exit 0. Expected:
`(unsigned long) 2`, then `(int) 1`. Control: `std::tuple<std::string>
t(std::string("hi")); std::get<0>(t).size()` → `(unsigned long) 2`, `(int) 1`; a function-body
temporary → `(int) 2`.

- [ ] **C92: a temporary `array<std::string,1>` misses libc++ helpers**
  A top-level temporary `std::array<std::string,1>` used for its value-returning `[0].size()`
  emits its construction/index calls but not the inline libc++ array/string helpers; the JIT
  reports `Symbols not found` and the size line is lost. A named array and the same temporary
  inside a function body work. Native clang++/libc++ returns 2. This is the
  C44/C66/C76/C81/C89/C91 temporary-helper family for tuple/array vocabulary types with string
  payloads.

```
#include <array>
#include <string>
std::array<std::string,1>{std::string("hi")}[0].size()
1
```

Seen: `Symbols not found` for array/string helpers, no value, exit 0. Expected:
`(unsigned long) 2`, then `(int) 1`. Control: `std::array<std::string,1>
a{std::string("hi")}; a[0].size()` → `(unsigned long) 2`, `(int) 1`; a function-body
temporary → `(int) 2`.

- [ ] **C93: a temporary `shared_future` misses libc++ helpers**
  A top-level temporary `std::shared_future` produced by `future::share()` used for its
  value-returning `.valid()` emits the share/valid calls but not the inline libc++ shared-future
  helpers; the JIT reports `Symbols not found` and the `(bool) true` line is lost. A named
  `auto sf = fut.share(); sf.valid()` and the same temporary inside a function body work. Native
  clang++/libc++ returns true. `.share().get()` on a temporary additionally returns a reference
  whose shared state is destroyed before deferred printing (the C42 dangling-result pattern).
  This is the C44/C74/C76 temporary-helper family for future objects.

```
#include <future>
int f(){ return 7; }
auto fut = std::async(std::launch::async, f);
fut.share().valid()
1
```

Seen: `Symbols not found` for the shared-future helpers, no value, exit 0. Expected:
`(bool) true`, then `(int) 1`. Control: `auto sf = fut.share(); sf.valid()` → `(bool) true`,
`(int) 1`; a function-body temporary → `(bool) true`.

- [ ] **C94: a temporary `pair<std::string,int>` misses libc++ pair helpers**
  A top-level temporary `std::pair<std::string,int>` used for its value-returning
  `.first.size()` emits its construction/first calls but not the inline libc++ pair/string
  helpers; the JIT reports `Symbols not found` and the size line is lost. A named pair and the
  same temporary inside a function body work. Native clang++/libc++ returns 2. This is the
  C44/C76/C89/C91/C92 temporary-helper family for vocabulary types with string payloads.

```
#include <utility>
#include <string>
std::pair<std::string,int>(std::string("hi"),1).first.size()
1
```

Seen: `Symbols not found` for pair/string helpers, no value, exit 0. Expected:
`(unsigned long) 2`, then `(int) 1`. Control: `std::pair<std::string,int>
p(std::string("hi"),1); p.first.size()` → `(unsigned long) 2`, `(int) 1`; a function-body
temporary → `(int) 2`.

- [ ] **C95: a temporary `valarray<int>` misses libc++ valarray helpers**
  A top-level temporary `std::valarray<int>` used for its value-returning `.sum()` emits its
  construction/sum calls but not the inline libc++ valarray helpers; the JIT reports
  `Symbols not found` and the sum line is lost. A named valarray and the same temporary inside a
  function body work. Native clang++/libc++ returns 6. This is the
  C44/C76/C89/C91/C92/C94 temporary-helper family for value-returning container temporaries.

```
#include <valarray>
std::valarray<int>{1,2,3}.sum()
1
```

Seen: `Symbols not found` for valarray helpers, no value, exit 0. Expected: `(int) 6`, then
`(int) 1`. Control: `std::valarray<int> v{1,2,3}; v.sum()` → `(int) 6`, `(int) 1`; a
function-body temporary → `(int) 6`.

- [ ] **C96: a top-level void expression without a semicolon is silently dropped**
  A top-level void-returning expression without a trailing semicolon is not evaluated at all.
  `f()` does not run `f`; `f();` does. The value-printing wrapper built by
  `convertExprToValue` (`InterpreterValuePrinter.cpp:427-429`) handles a `void` type by
  returning `NoAlloc` without appending `E` to the synthesized
  `__clang_Interpreter_SetValueNoAlloc` call, so `E` is never a subexpression of the executed
  call. The semicolon form bypasses `convertExprToValue` and is emitted as an ordinary
  statement. `(void)printf("X")`, `static_cast<void>(...)`, `f(), f()`,
  `true ? f() : f()`, and void lambda calls are dropped the same way. Most seriously,
  `exit(0)` and `abort()` are silently ignored without the semicolon, while `exit(0);`
  exits and `abort();` raises SIGABRT. Non-void calls, `{ f(); }`, and `if (1) f();` run
  normally. Native C++ runs the call in every form.

```
int n = 0;
void f(){ ++n; }
f()
f();
n
1
```

Seen: `(int) 1`, `(int) 1` (n was incremented once; the first `f()` did not run). Control
`f(); f(); n` → `(int) 2`, `(int) 1`. Also: `#include <cstdlib>` + `exit(0)` + `1` prints
`(int) 1` and the process stays alive; `exit(0);` exits with no output; `abort()` is ignored;
`abort();` raises SIGABRT; `std::terminate()` is ignored; `std::terminate();` aborts.
Model: `Diff.gen_visitBuiltin_void_drops_expr` runs the generated
`InterfaceKindVisitor::VisitBuiltinType` on a fake void builtin; it returns `NoAlloc` with no
`Args.push_back(E)`, while `gen_visitBuiltin_float_keeps_expr` shows the floating control
appending `E`.

- [ ] **C97: a failed function redefinition removes the earlier function from lookup**
  After a rejected function redefinition, the earlier function is no longer visible: a later
  call reports `use of undeclared identifier 'f'`. `CleanUpPTU` (`IncrementalParser.cpp:194-217`)
  erases a lookup key when every entry in the name's `DeclContextLookupResult` comes from the
  failed PTU. A function redefinition is a redeclaration, so the lookup representative is the
  new `FunctionDecl` from the current PTU and the prior definition is not a separate entry;
  `RemoveAll` stays true and the key is erased. A record or variable redefinition leaves the
  previous entity as the lookup representative, so `RemoveAll` is false and the name survives.
  A failed class redefinition with a static `f`, or a failed variable redefinition, keeps the
  earlier entity; a successful overload set keeps working.
  `Diff.gen_function_redef_loses` / `Diff.gen_record_redef_keeps` run the translated
  `CleanUpPTU` on fake one-entry maps: the current-PTU-only entry goes through
  `KeysToErase`/`DenseMap::erase` to zero entries, while the prior-PTU entry survives; the hand
  `FunctionRedefLoss` model was removed.

```
int f(){ return 1; }
f()
int f(){ return 2; }
f()
1
```

Seen: first `f()` → `(int) 1`; the redefinition error; second `f()` →
`error: use of undeclared identifier 'f'`; the final `1` → `(int) 1`; exit 0. Expected:
`(int) 1`, `(int) 1`, `(int) 1`. Control: `struct S { static int f(){ return 1; } }; S::f();`
then a rejected `struct S { static int f(){ return 2; } };` and `S::f()` → `(int) 1`,
`(int) 1`, `(int) 1`; the variable analogue also keeps its value.

- [ ] **C98: a later `operator new` replacement does not affect an already-resolved call site**
  A call site in `alloc()` that allocates before a later global `operator new` replacement is
  resolved to libc++'s `operator new` and is not rebound when the replacement is defined.
  `alloc()` before and after the replacement prints no `NEW`; the same `alloc()` first called
  after the replacement prints `NEW`. Native clang++ applies the replacement to both calls.
  `OrcIncrementalExecutor::addModule` (`OrcIncrementalExecutor.cpp:60-66`) adds every PTU to
  the main JITDylib; ORC's lazy call stubs are patched on first use, and a later strong
  definition does not update an already-patched stub. This is the symbol-interposition
  counterpart of C55's eager global initializer. The generated `addModule` body is checked by
  `Diff.gen_addModule_creates_main_rt`: on a fake `LLJIT` it records
  `getMainJITDylib,createResourceTracker,addIRModule`, i.e. the resource tracker is created on
  the main dylib. The full ORC/LLJIT slice is integrated under `GenJIT` (5,339 functions,
  release `-DNDEBUG`, `LLJIT.cpp`/`Core.cpp`/`ObjectLinkingLayer.cpp`/`IRCompileLayer.cpp`);
  the kernel proof uses the actual release `Core.cpp` `defineImpl` body translated with no
  header-follow (`GenJITCore`, 214 functions, DenseMap/vector/Error methods external). The
  external-container calls are dispatched by **exact** mangled names (kernel-reducible `String`
  equality), so `Diff.core_define_does_not_relink` proves the actual body completes with
  `(completed=true, linked=false)` by the kernel.
  The JITLink one-shot fixup is on the real source path. `GenJITLink` is the actual
  `JITLink.cpp`/`JITLinkGeneric.cpp`/`MachO_x86_64.cpp`/`x86_64.cpp` release slice (2,318
  functions). `Diff/JitLinkPhase3.lean` builds a fake `LinkGraph` with the real DenseMap/DenseSet
  and vector layout, calls the actual `JITLinkerBase::linkPhase3`, dispatches the virtual
  `fixUpBlocks` through the generated vtable to the actual
  `MachOJITLinker_x86_64::fixUpBlocks`, and runs the actual `x86_64::applyFixup` once. The
  `unique_ptr` moves are external stubs: the caller's `unique_ptr<LinkGraph>` is moved into the
  linker's `G`, and the generated `JITLinkerBase::~JITLinkerBase` destroys `G`; after phase 3
  the pre-link graph handle, the caller's `Self` handle, and the linker's `G` are all null.
  `Diff.jitlink_real_phase3_one_shot` proves
  `phase3Result = some (0x1000, 1, true, true, true)`: the fixup is applied exactly once, and
  all graph ownership is consumed, so there is no graph to relink. `Diff.gen_c98_kernel` combines
  this with the actual Core body (`core_define_does_not_relink`) and the direct
  `x86_64::applyFixup` theorem; it is fully kernel-checked with standard axioms only. The
  reduced `JITLinkOneShot` model was removed. `ClangRepl.NewReplacement` was
  removed.
```
#include <cstdio>
#include <cstdlib>
#include <new>
void* alloc(){ return new int(5); }
alloc()
void* operator new(unsigned long n){ std::puts("NEW"); void* p=std::malloc(n?n:1); if(!p) throw std::bad_alloc(); return p; }
alloc()
1
```

Seen: two `(void *)` pointer lines and `(int) 1`, no `NEW`. Expected: the second `alloc()`
prints `NEW` (the first call necessarily used libc++ because the replacement did not exist
yet). Control: define the replacement before the only `alloc()` → one `NEW`, plus
`(int) 1`. Native: both calls use the replacement.

- [ ] **C99: a top-level `if` expression body with no final semicolon SIGSEGVs**
  `if (1) 2` is malformed (the body expression lacks its semicolon), but incremental parsing
  accepts it as an `IfStmt` and marks the `TopLevelStmtDecl` as semi-missing at the end of the
  input. `InProcessPrintingASTConsumer::HandleTopLevelDecl`
  (`IncrementalAction.cpp:143-153`) then does `cast<Expr>(TLSD->getStmt())` without checking
  the statement kind and passes the `IfStmt` to `convertExprToValue`, which treats it as an
  `Expr` and SIGSEGVs. `if (1) 2;` and `if (1) { }` are fine; `if (1) f()`, `if (1) x=1`, and
  `if (0) 1; else 2` crash the same way. This is a distinct non-`Expr` cast from C28's null
  `return` statement and C96's valid void expression.

```
if (1) 2
1
```

Seen: SIGSEGV (exit -11), no stdout; the stack is in `convertExprToValue` from
`InProcessPrintingASTConsumer::HandleTopLevelDecl`. Expected: a diagnostic and `(int) 1`.
Control: `if (1) 2;` → `(int) 1`, exit 0.
Model: `Diff.gen_ifSemi_passes_nonExpr` runs the generated
`InProcessPrintingASTConsumer::HandleTopLevelDecl` on a semi-missing `TopLevelStmtDecl`
whose statement is an `IfStmt`; the generated `cast<Expr>` and call reach `convertExprToValue`
with a non-`Expr`, while `gen_ifSemi_semicolon_skips` shows the semicolon control skipping it.

- [ ] **C100: a valid `#pragma weak alias = target` SIGSEGVs in `GenModule`**
  Native clang++ and clang compile and run `#pragma weak alias = target`, with `alias()`
  returning the target's value. In clang-repl the pragma input SIGSEGVs (exit -11, no stdout)
  once the target is declared, even without calling `alias`. `Sema::ActOnPragmaWeakAlias`
  (`SemaDecl.cpp:21271-21287`) looks up the target and calls `DeclApplyPragmaWeak`; for an
  alias, that clones the target into a new `NamedDecl` with `AliasAttr` and `WeakAttr` and
  pushes it onto `WeakTopLevelDecl` (`SemaDeclAttr.cpp:8799-8814`).
  `IncrementalParser::ParseOrWrapTopLevelDecl` (`IncrementalParser.cpp:96-100`) hands every
  weak top-level decl to the AST consumer, and the subsequent
  `IncrementalAction::GenModule()` SIGSEGVs on the cloned alias decl. `#pragma weak target`
  (no alias) works; the alias form with an undeclared target only warns
  `weak identifier 'target' never declared`.

```
extern "C" int target();
#pragma weak alias = target
1
```

Seen: SIGSEGV (exit -11), no stdout; stack in `IncrementalAction::GenModule`. Expected:
`(int) 1`. Control: `extern "C" int target();` + `#pragma weak target` + `1` → `(int) 1`,
exit 0. Native:
`extern "C" int target(){ return 3; } #pragma weak alias = target` and a call to `alias()`
prints `3` in C++ and `4` in C.
Model: `Diff.gen_genModule_null_release` runs the generated `IncrementalAction::GenModule` with a
null `CodeGenerator::ReleaseModule()` result; the generated `M->getContext()` dereferences null and
faults at the same `GenModule+172` load seen in the real binary.


- [ ] **C101: a temporary `std::shared_ptr` misses libc++ helpers at top level**
  A temporary `std::shared_ptr<int>` constructed directly from a raw pointer fails to
  materialize the inline libc++ `__shared_ptr_pointer`, `__compressed_pair`, deleter, and
  `__libcpp_deallocate` helpers, so the JIT reports `Symbols not found` and the
  `(long) 1` line is lost. A named `std::shared_ptr<int> sp(new int(3)); sp.use_count()`,
  the same temporary inside a function body, and `std::make_shared<int>(4).use_count()` all
  work. The bare temporary prints an address but reports the missing `D2` destructor. Native
  clang++/libc++ prints 1. This is the C44/C52/C93 temporary-helper family for
  `std::shared_ptr`.

```
#include <memory>
std::shared_ptr<int>(new int(3)).use_count()
1
```

Seen: `Symbols not found` for the shared_ptr/deleter/compressed_pair helpers, no value,
exit 0. Expected: `(long) 1`, then `(int) 1`. Control:
`std::shared_ptr<int> sp(new int(3)); sp.use_count()` → `(long) 1`, `(int) 1`; a
function-body temporary → `(int) 1`; `std::make_shared<int>(4).use_count()` → `(long) 1`.

- [ ] **C102: a temporary `std::weak_ptr` misses libc++ helpers at top level**
  A top-level temporary `std::weak_ptr<int>` constructed from a shared_ptr fails to
  materialize the inline libc++ `weak_ptr`/`__shared_weak_count`/`__libcpp_relaxed_load`
  helpers, so the JIT reports `Symbols not found` and the `(long) 1` line is lost.
  `.expired()`, `.lock().use_count()`, and a default `std::weak_ptr<int>{}` temporary fail the
  same way. A named `std::weak_ptr<int> wp(sp); wp.use_count()` and the same temporary inside a
  function body work; the bare temporary prints an address but reports the missing `D2`
  destructor. Native clang++/libc++ works (`1 0 2` for use_count/expired/lock().use_count()).
  This is the C44/C52/C93/C101 temporary-helper family for `std::weak_ptr`.

```
#include <memory>
std::shared_ptr<int> sp(new int(3));
std::weak_ptr<int>(sp).use_count()
1
```

Seen: `Symbols not found` for the weak_ptr/shared_weak_count/relaxed_load helpers, no value,
exit 0. Expected: `(long) 1`, then `(int) 1`. Control:
`std::weak_ptr<int> wp(sp); wp.use_count()` → `(long) 1`, `(int) 1`; a function-body
temporary → `(int) 1`.

- [ ] **C103: a lambda-deleter temporary smart pointer crashes the Itanium mangler**
  A top-level temporary `std::shared_ptr<int>` constructed with a lambda deleter SIGSEGVs in
  `CXXNameMangler::mangleUnqualifiedName` while naming the constructor specialization's lambda
  closure type; the stack shows repeated mangleUnqualifiedName / manglePrefix / mangleNestedName
  frames. The lambda has no enclosing function context at top level. A named shared_ptr with
  the same deleter and the same temporary inside a function body work. Native clang++ prints
  `1`. `std::unique_ptr<int, void(*)(int*)>(new int(3), lambda)` crashes the same way. This
  is the C16/C41 top-level-lambda mangler root for smart-pointer constructor templates; a
  free-function deleter instead hits the C101 missing-helper path, and
  `std::default_delete<int>()` also misses helpers rather than crashing.

```
#include <memory>
std::shared_ptr<int>(new int(3), [](int* p){ delete p; }).use_count()
1
```

Seen: SIGSEGV (exit -11), no stdout; stack in `CXXNameMangler::mangleUnqualifiedName`
recursion from `getMangledName`. Expected: `(long) 1`, then `(int) 1`. Control:
`std::shared_ptr<int> sp(new int(3), [](int* p){ delete p; }); sp.use_count()` →
`(long) 1`, `(int) 1`; a function-body temporary → `(int) 1`.
Model: `Diff.gen_mangle_source_bad_identifier` runs the reduced generated `mangleSourceName` on the invalid non-null identifier pointer from the lambda-deleter temporary; it faults at the same `mangleSourceName` load as the real binary.

- [ ] **C104: a scalar `char` value is printed unescaped**
  The value printer writes the raw byte between single quotes
  (`InterpreterValuePrinter.cpp:267-278`), so a newline becomes a literal newline inside the
  quotes and the value line is split: `(char) '` then `'`. A quote prints `(char) '''`, a
  backslash prints `(char) '\'`, NUL and non-ASCII bytes are emitted raw, and only printable
  characters like `'A'` look right. C++ character literals require escapes (`'\n'`, `'\''`,
  `'\\'`, `'\0'`, `'\xNN'`).

```
char c = 10;
c
1
```

Seen: the value line is a literal newline inside the quotes (`(char) '`, newline, `'`), then
`(int) 1`. Expected: `(char) '\n'` (backslash and n), then `(int) 1`. Control:
`char c = 65; c` → `(char) 'A'`, `(int) 1`. Also seen: `char c = 39` → `(char) '''`;
`char c = 92` → `(char) '\'`; `char c = 0` and `unsigned char c = 200` emit raw bytes.
The same property is proved about the generated code: `Diff.gen_value_print_char` runs the
translated `Gen` `Value::print` on a `Char_S` value and returns `(char) '\n'\n`, with
`Diff.gen_valueData_char_newline` as the data-only form; the earlier hand `CharPrint` model was
removed.

- [ ] **C105: Ctrl-C does not clear the pending line at the interactive prompt**
  On a real PTY, type `123`, press Ctrl-C, then Enter: the REPL executes the still-pending
  line and prints `(int) 123`; the next `2` prints `(int) 2`. Ctrl-U (kill line) clears it and
  only `(int) 2` is printed. `LineEditor.cpp` binds Tab, Ctrl-R, Ctrl-W, and delete, but not
  Ctrl-C; libedit leaves the line in raw mode, so `^C` is ignored. The pipe-based harness
  cannot see this; the case uses a PTY byte script.

  PTY bytes: `123`, `0x03`, `\n`, `2\n`, `%quit\n`.
  Seen: `(int) 123`, `(int) 2`, exit 0. Expected: only `(int) 2`. Control: `123`, `0x15`
  (Ctrl-U), `\n`, `2\n`, `%quit\n` → `(int) 2`, exit 0.
Model: `Diff.gen_ctrl_c_keeps_line` composes the shared line-editor model in
`Diff/RuntimeModels.lean` with the generated driver loop: Ctrl-C keeps `123`, so Enter reaches
`ParseAndExecute`; Ctrl-U clears it.


- [ ] **C106: a failed overload redefinition removes the earlier overload and changes resolution**
  With `f(int)=1` and `f(double)=2`, a rejected `f(int){ return unknown; }` makes `f(1)`
  resolve to the `f(double)` overload and print 2; `f(1.0)` still prints 2. `CleanUpPTU`'s
  mixed lookup branch (`IncrementalParser.cpp:203-214`) removes the current-PTU `f(int)`
  redeclaration; the earlier `f(int)` definition is hidden behind it and is not a separate
  lookup entry, while the earlier `f(double)` entry remains, so the call falls back. This is
  the overload-set counterpart of C97. `Diff.gen_failed_int_redef_changes_resolution` runs the
  translated `CleanUpPTU` on a fake `StoredDeclsMap` whose `f` entry is `[f(int) current,
  f(double) previous]`: the generated mixed branch sets `RemoveAll = false`, calls
  `StoredDeclsList::remove` on the current `f(int)`, and leaves `[f(double)]` (the key survives).
  The surviving lookup resolves the int call to 2; the control (both overloads) resolves to 1.
  The real binary confirms it. A failed redefinition of `f(double)` symmetrically makes
  `f(1.0)` resolve to `f(int)`;
  operator overloads behave the same way. Other overloads survive a failed overload addition
  with a different signature.

```
int f(int x){ return 1; }
int f(double x){ return 2; }
f(1)
f(1.0)
int f(int x){ return unknown; }
f(1)
f(1.0)
1
```

Seen: `(int) 1`, `(int) 2`, then after the rejected redefinition `(int) 2`, `(int) 2`,
`(int) 1`. Expected: `(int) 1`, `(int) 2`, `(int) 1`, `(int) 2`, `(int) 1`. Control: the
same overload set with four successful calls → `1, 2, 1, 2, 1`.

- [ ] **C15: printing a scalar `wchar_t`/`char16_t`/`char32_t` or `__int128` aborts the REPL**
  (`InterpreterValuePrinter.cpp` 649-730: `__clang_Interpreter_SetValueNoAlloc` dispatches on
  `BuiltinType` but has no `WChar`/`Char16`/`Char32` case, so it reaches
  `llvm_unreachable("unknown type kind!")`). Found by a real-binary printing battery; the control
  `(int)w` prints, and a wide-char array goes through `ValueDataToString` instead.

```
wchar_t w = 65; w
1
```

Seen: crash (SIGTRAP, no output). Expected: the `wchar_t` value, then `(int) 1`. `char16_t`,
`char32_t`, `__int128`, `unsigned __int128` and `__fp16` are the same (the switch also has no
`Int128` or `Half` case). Control: `wchar_t w = 65; (int)w` → `(int) 65`, then `(int) 1`; for `__int128`,
`(__int128)x = 1; (long long)x` → `(long long) 1`.
The generated switch is proved for the missing kinds: `Diff.gen_setValue_wchar` (467),
`gen_setValue_char16` (458), `gen_setValue_char32` (459), `gen_setValue_int128` (472), and
`gen_setValue_fp16` (497, Half) all return the default `llvm_unreachable`; the hand crash theorems
were removed.

- [ ] **C18: with stdout on a pipe, user `printf` output appears after the value lines**
  Values are dumped through `llvm::outs()` (Interpreter.cpp 627-633) while user `printf` writes to
  libc stdout; on a pipe libc stdout is block-buffered, so output printed before a value appears
  after it. `fflush(stdout)` restores execution order; an interactive line-buffered terminal hides
  this.

```
P
int x = printf("init\n");
x
1
```

Seen: `(int) 5`, `(int) 1`, then `init`. Expected: `init` before `(int) 5`. Control: add
`extern "C" int fflush(void *); fflush(0);` before `x` → `init`, then `(int) 5`, `(int) 1`.
Model: `Diff.gen_printf_pipe_order` takes the line from the generated `Value::print` itself
(`gen_value_print_five`) and feeds it through the shared libc stdout model in
`Diff/RuntimeModels.lean`: the immediate value line comes before buffered `init`, while `fflush`
restores execution order.


- [ ] **C17: `_Float16`/`__bf16` value lines print nothing at all**
  A scalar value line for `_Float16` (and `__bf16`) produces no output, not even an error; casting
  to `float` prints. `__fp16` is different and aborts (C15). Found by the real-binary builtin-type
  battery.

```
_Float16 h = 1;
h
1
```

Seen: only `(int) 1`. Expected: a value line for `h`, then `(int) 1`. Control:
`(float)h` → `(float) 1.0f`, then `(int) 1`.
The generated `ConvertQualTypeToKind` maps `Float16` (501) and `BFloat16` (502) to
`K_Unspecified` (18) on its `assert(false)` default path; the generated `Value::print` returns
before `printType`/`printData` for an invalid value. `Diff.gen_float16_bfloat16_silent` proves
`genConvertKind 501 = some 18`, `genConvertKind 502 = some 18`, and
`genValuePrintInvalid = some ""`; the hand `print_half_silent` theorem was removed.
The binary reaches the printer because the optimized `SetValueNoAlloc` switch is an unchecked
jump table over `Bool=453 .. LongDouble=500`: 501/502 index one/two bytes past the 48-entry table
into adjacent zero bytes, which alias the shared 8-byte store case; missing kinds inside the
range (`WChar=467`, `Char8/16/32=457/458/459`, `Int128=472`, `Half=497`) hit the table's default
entry, `brk #1` at `clang-repl+0x1010a8934` (SIGTRAP). This is why C15 aborts but C17 is silent.

- [ ] **C19: an uncaught top-level `throw` terminates the whole REPL**
  `throw 1;` reaches libc++abi's uncaught-exception handler (`terminating due to uncaught
  exception of type int`, SIGABRT −6) instead of being reported as a REPL runtime error. A
  `try`/`catch` in the input works.

```
throw 1;
1
```

Seen: SIGABRT, no `(int) 1`. Expected: the REPL reports the error and the next line prints
`(int) 1`. Control: `int x = 0; try { throw 1; } catch (...) { x = 2; } x` → `(int) 2`, then
`(int) 1`.
Model: `Diff.gen_uncaught_throw_terminates` runs the generated `Interpreter::Execute`; its
`runCtors` step consults the shared libc++abi model in `Diff/RuntimeModels.lean`, so the uncaught
throw terminates while a try/catch input completes.


- [ ] **C16: an immediately invoked global-scope lambda crashes CodeGen's mangler**
  (stack: `CodeGenModule::getMangledName` → `ItaniumMangleContextImpl::mangleCXXName` →
  `CXXNameMangler::manglePrefix` recursion, then SIGSEGV). Assigning the lambda first works.

```
[]{ return 1; }()
1
```

Seen: crash (SIGSEGV, no output). Expected: `(int) 1`, then `(int) 1`. Control:
`auto f = [](){ return 1; }; f()` → `(int) 1`, then `(int) 1`.
Model: `Diff.gen_mangle_anon_non_tag_crash` runs the reduced generated anonymous-entity branch
from `ItaniumMangle.cpp:1617-1624`: a real tag declaration reaches the typedef fallback, while the
non-tag immediate-lambda declaration follows the unchecked `cast<TagDecl>` and typedef dereference
and faults at `mangleUnqualifiedName+2016`.


- [ ] **C6: printing a `char *` that is not a C string kills the REPL** (InterpreterValuePrinter.cpp
  328-330, `CharPtrToString` 163-170). `(int *)1` prints `(int *) 0x1`.

```
const char *p = (const char *)1; p
2
```
Seen: SIGSEGV, stack dump; `(int) 2` never printed. Expected: a value, then `(int) 2`.
The same fault is proved about the generated `CharPtrToString`: `Diff.gen_charPtr_bad_fault`
stops at the first read of address 1; the hand `print_bad_charPtr` theorem was removed.

## Memory errors

- [ ] **C12: copy-assigning a `clang::Value` to itself frees its storage and keeps using it**
  (Value.cpp 186-200: `Release` before `Retain`, no self check; the move assignment has one, 203).
  `tests/self_assign.cpp`, built against the release's static libraries, run under valgrind.

```cpp
clang::Value V;
Interp->ParseAndExecute("struct T { int x; ~T() { printf(\"~T %d\\n\", x); } };");
Interp->ParseAndExecute("T{1}", &V);
V = V;
```
Seen: `~T 1` at the assignment and again when `V` goes; invalid reads in `Value::operator=` and
`Value::~Value` of the block `operator=` freed, and an invalid `delete[]`.

- [ ] **C10: small arrays of objects are destroyed at the wrong addresses** (Value.cpp 34-35 raise
  `AllocSize` to 8; `Release` steps by `AllocSize / Elements`, 65-67). An array of `n` objects
  smaller than 8 bytes in all is destroyed at offsets `i * (8 / n)`, inside the canary.

```
P
struct C { char c; ~C() { printf("~C %d\n", c); } };
C arr[2] = {{1}, {2}};
arr
```
Seen: `~C 1`, `~C 45` (45 is the canary's byte `0x2d` at offset 4). Expected: `~C 1`, `~C 2`.

## Destructors that never run

- [ ] **C8: an object whose construction writes no byte is never destroyed** (Value.cpp 76-78:
  `IsAlive` is "the canary changed"). pretty-print.cpp has this case as a TODO (`~S4()`).

```
P
struct S4 { ~S4() { printf("~S4()\n"); } };
S4{}
```
Seen: no `~S4()`.

- [ ] **C9: an object whose first eight bytes equal the canary is never destroyed** (same check).

```
P
struct K { unsigned long long v; ~K() { printf("~K\n"); } };
K{0x9195232d8fad374cULL}
```
Seen: no `~K`; `K{1}` prints it.

- [ ] **C11: two-dimensional arrays of objects are never destroyed** (Value.cpp 139-141 take the
  element type one level down, an array, so no destructor is compiled, 150).

```
P
struct D { int x; ~D() { printf("~D %d\n", x); } };
D a2[1][1] = {{{7}}};
a2
printf("--\n");
```
Seen: no `~D 7` before `--` (only the global's, at exit). `D a1[1]` prints it. Model:
`Diff.gen_two_dimensional_array_not_destroyed` runs the generated `ValueStorage` path with the
2-D array's null `DtorF`, size 4 and one element; the generated `Release` calls no destructor.

## Wrong values

- [ ] **C2: a statement before an error in a failed input runs with the next input**
  (IncrementalAction.cpp 140-155 hand declarations to CodeGen until the error; the error path,
  IncrementalParser.cpp 87-93, leaves CodeGen's module alone; the next `GenModule` releases it).
  Related: #226252 (open), "A definition before an error in a failed input still reaches the
  module", and PR #226285 (open), "Drop the IR of a failed input": the same mechanism.

```
P
int i = 42;
i = 5; 1aap = 42;
printf("i = %d\n", i);
```
Seen: `i = 5`. Expected (fail.cpp, the statement after the error): `i = 42`. Model: the case
theorem is `Diff.gen_statement_before_error_runs_later`: `Diff/InterpParse.lean` takes the failed
parse's early return before `RegisterPTU`, and `Diff/Pending.lean` proves the generated
`GenModule` -> `RegisterPTU` -> `Interpreter::Execute` path releases the pending CodeGen module
(`0x9000`) and passes it to the executor's `addModule`.

- [ ] **C1: `%undo` after a blank line undoes the blank line** (ClangRepl.cpp 387-418 sends the
  empty input to `ParseAndExecute`, which registers an empty PTU).

```
int a = 1; a

%undo
a
```
Seen: `(int) 1` twice. Expected (ClangRepl.rst's `%undo` example): `a` undeclared. Model:
the case theorem is `Diff.gen_undo_after_blank_line`, combining the actual `ClangRepl.cpp` loop
(`repl_loop_blank`, `repl_loop_blank_undo`), the generated successful-parse branch
(`parse_ok_registers_ptu`, which registers a PTU), and the generated `Interpreter::Undo(1)`
(`blank_generated_undo`, which removes the blank PTU and keeps the declaration's).

- [ ] **C5: `long double` values that are integral, below 1e-4, above 1e6, NaN or infinite print
  garbage** (InterpreterValuePrinter.cpp 240-247: `%g`, `%.1f`, `%#.6g` without `L`, given a
  `long double`).

```
long double one = 1; one
```
Seen: `(long double) 0.0L`. Expected: `(long double) 1.0L`.

On arm64 macOS `long double` is IEEE binary64 (`__LDBL_MANT_DIG__ = 53`, `sizeof = 8`), the
same as `double`, so the mismatched conversions are harmless and this case is NOT REPRODUCED
on this machine. It requires the x86_64 80-bit `long double`. Model:
`ClangRepl/LongDouble.lean`.

x86_64 verification: the same 23.1.0 source was built for x86_64 (`build-x86_64`, X86 target,
native arm64 tablegen tools via `LLVM_TABLEGEN`/`CLANG_TABLEGEN`, ad-hoc signed for Rosetta).
The full REPL reproduces the case:

```
long double one = 1; one       -> (long double) 0.0L
long double tau = 6.2831853; tau -> (long double) 6.28318530000L
```

`tests/results/clang-repl-23.1.0-macos-x86_64-long-double.json` records the C5 case as
CONFIRMED with exit 0 and a correct control. The exact `formatFloating` branches were also
cross-compiled for x86_64 with Apple clang and run under Rosetta
(`tests/long_double_x86_verify.sh`):

```
sizeof=16 mant=64 one=0.0L tau=6.28318530000L
```

The integral branch (`%.1f` without `L`) prints `0.0L` instead of `1.0L`; the normal branch
(`%#.12Lg`) prints `tau` correctly. This confirms the C5 root on the x86_64 80-bit ABI; on
arm64 the same case remains NOT REPRODUCED because `long double` is binary64.
The generated `formatFloating` lambda now proves the branch choice: `1.0L` selects
`llvm::format("%.1f", Val)` (`Diff.gen_longDouble_integral_format` → `FMT(%.1f)L`), while tau
selects `%#.12Lg` (`Diff.gen_longDouble_tau_format`). The hand `longDouble_mismatched` and
`longDouble_ok` theorems were removed.

- [ ] **C7: `nullptr` prints an error in place of its value** (InterpreterValuePrinter.cpp 234 and
  260-263 take every builtin type, `std::nullptr_t` included, before the `nullptr` branch,
  324-325).

```
nullptr
```
Seen: `(std::nullptr_t) { error: unknown builtin type '505 '}`. Expected: `(std::nullptr_t) nullptr`.
The same output is proved about the generated `ValueDataToString`: `Diff.gen_valueData_nullptr`
returns the error string; the hand `print_nullptr` theorem was removed.

- [ ] **C119: value printing strips `ExprWithCleanups` and drops the temporary's destructor**
  (InterpreterValuePrinter.cpp 532-534 strips the wrapper; the `WithAlloc`
  `ActOnFinishFullExpr` at 612-613 then sees the cleanup flag already consumed).

```
struct Tmp { ~Tmp() {} };
int f(const Tmp & = Tmp()) { return 7; }
f()
40 + 2
```
Seen: `Symbols not found: [ __ZN3TmpD1Ev ]`, no `(int) 7`, and the later `40 + 2` also fails.
Expected: `(int) 7`, then `(int) 42`. Control: declare `~Tmp();` and define `Tmp::~Tmp() {}`
out of line; the destructor materializes and both values print.
Model: `Diff.gen_value_cleanup_needs_flag` runs the actual two statements extracted by
`extract-value-cleanup.py`. The strip passes the subexpression to the external
`ActOnFinishFullExpr`, which emits the destructor only when `Sema::NeedsCleanups` is set: with
the consumed flag (`0`) no destructor is emitted, and restoring the flag (`1`) emits it. This
is a reduced slice: the Sema/CodeGen emission is the explicit external model, while the
`ExprWithCleanups` strip and the `ActOnFinishFullExpr` call are the generated source.

## Errors

- [ ] **C3: after a value whose printing fails, the next input fails too** (IncrementalAction.cpp
  145-151: the consumer rejects; IncrementalParser.cpp 80-83 return without `Diags.Reset`).

```
struct NC { NC() = default; NC(NC &&) = delete; }; NC nc;
static_cast<NC &&>(nc)
int a = 1;
a
```
Seen: `int a = 1;` fails with `error: Parsing failed.` and no diagnostic; `a` is undeclared.
Expected: `(int) 1`. Model: `Diff.gen_rejected_value_fails_next_input` runs the generated
`InProcessPrintingASTConsumer::HandleTopLevelDecl`; the failed `convertExprToValue` returns
`false`, and the next call sees the diagnostic error and returns `true` without handling the
declaration. `Diff/ParseWrap.lean` runs the extracted `ParseOrWrapTopLevelDecl` slice: the next
input's `hasErrorOccurred` branch calls `CleanUpPTU`, resets the diagnostics, and returns
"Parsing failed."; the control after the reset succeeds. `Diff/InterpParse.lean` gives the
failed-parse branch (no `RegisterPTU`).

- [ ] **C118: a consumer-rejected input leaves its earlier declaration visible**
  (IncrementalParser.cpp 80-83: `return false` before `CleanUpPTU`).

```
P
struct NC { NC() = default; NC(NC &&) = delete; }; NC nc;
int y = printf("A\n"); static_cast<NC &&>(nc)

y
```
Seen: `(int) 2` and then `A`, exit 0. Expected: a failed input declares nothing, so `y` is
undeclared after the rejection. The control has the same declaration in a successful input,
where `y` prints `(int) 2`.
Found by the Lean search (`Props.check`, property `reject-cleanup`, length 3 after 197
timelines); the session-model theorem is `ClangRepl.Session.reject_decl_leak`.
Model: `Diff.gen_reject_decl_leak` runs the extracted `ParseOrWrapTopLevelDecl` slice twice with
explicit translation-unit identities: the rejection branch calls no cleanup, and the following
diagnostics-error branch cleans only its own unit, so `y`'s unit is never cleaned. The control
cleanup of the rejected unit removes `y`.

- [ ] **C4: a `#define` continued with `\` ends at its first line** (ClangRepl.cpp 378-382 replace
  a directive line's `\` with a newline).

```
#define TWO \
2
int y = TWO;
y + 40
```
Seen: `(int) 2` after the second line, then `expected expression`. Expected: `(int) 42`.
