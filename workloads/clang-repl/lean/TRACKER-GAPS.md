# clang-repl tracker gap analysis

Snapshot: 2026-12-06.  Query: `llvm/llvm-project` issues matching `clang-repl` in title/body,
plus the `clang-repl` label.  101 matching issues; 24 open with the label, plus a few related
unlabeled ones.  Build under test: llvm-project 23.1.0, macOS arm64 release (`build/bin/clang-repl`).

This is a map from the tracker's bug shapes to what the replica/`Diff` model can currently say,
and the mechanisms we would need to add to model the rest.

## Already covered, or reduced to a covered mechanism

| Issue | Mechanism | Our coverage |
|---|---|---|
| #228358 output order with a pipe | `llvm::outs` is immediate, libc `stdout` is buffered | C18, `Diff.gen_printf_pipe_order` + shared `Runtime.Stdout` |
| #226252 definition before an error reaches the module | failed input's CodeGen module/pending survives | C2/C14 (`Diff.gen_statement_before_error_runs_later`), C118 (`Diff.gen_reject_decl_leak`); the duplicate-mangled-name consequence is not modeled |
| #73632 code inside a namespace is not executed | on 23.1.0 the expression statement crashes through `ActOnFinishTopLevelStmtDecl`/null context | C29, `Diff.gen_forRedeclaration_null_context` (same crash path; the "should execute" semantics is not modeled) |
| #190625 / #187040 `__emutls_v` missing | thread-local/emulated TLS materialization | C21, `thread-local-jit-failure` (`___emutls_get_address`); `<future>` itself did not reproduce on this arm64 build |
| #122397 `__clang_Interpreter_SetValueNoAlloc` missing | JIT cannot find the printer entry point | not directly probed; the missing-helper/printer family covers the same "symbol not found during materialization" shape, but the C-mode path is not specifically modeled |
| #225868 temporary cleanups dropped by value printing | `ExprWithCleanups` stripped before `convertExprToValue`; inline dtor not emitted | **partial**: we model many missing-dtor/helper cases, but not the `ExprWithCleanups` strip + `ActOnFinishFullExpr` path |
| #229339 top-level `return` | `BuildReturnStmt` no-function bail | the braced-return/return cases |
| #219800 `void` call is dropped | value printing ignores the call | `Diff.gen_visitBuiltin_void_drops_expr` / void-expr case |
| #206808 parser loop after malformed brace | missing end-token check in `ParseCompoundStatementBody` | the brace/namespace/member hang cases |
| #143668 misleading `%undo` message | driver `%undo` error text | driver model has the error path; no dedicated theorem |

## Live tracker bugs this build still shows, not modeled

### #226252 — failed input's definition reaches the module

```
int f() { return 1; } int g() { return no_such_name; }   // fails
int f() { return 1; }                                    // duplicate definition of '_Z1fv'
```

Probed here: reproduced.  Our pending/PTU model explains *that* the failed input's CodeGen
survives, but it has no IR symbol table, no mangled names, no linkage/COMDAT/ODR check.  The
duplicate-definition diagnostic is an external stub, not a consequence of the model.

### #225868 — value printing drops temporary cleanups

```
struct Tmp { ~Tmp() {} };
int f(const Tmp & = Tmp()) { return 7; }
f()          // _ZN3TmpD1Ev not found; later inputs also fail
```

Probed here: reproduced.  Missing model: the `InterpreterValuePrinter.cpp` `convertExprToValue`
path that strips `ExprWithCleanups` and then finishes the call without `ActOnFinishFullExpr`, so
the temporary's inline destructor is never emitted.  This is distinct from the missing-helper
cases: the destructor is referenced, but its definition is missing from the module.

### #146770 — an error poisons a later valid statement

```
(std::cout << ((10-1)*std::pow(2,2)))   // after an earlier parse error
```

Probed here: reproduced (`Symbols not found` for `std::pow`).  This is the same family as
#226252 but on the symbol lookup/materialization side; the model needs a real symbol table and
failed-input module discard, not just an effect list.

### #206670 — invalid declaration inside a namespace

```
namespace v1 { int x = }
```

Probed here: release build emits repeated `expected expression` diagnostics until
`-ferror-limit`, and our harness times out; the assertion build trips
`DeclContext::addHiddenDecl`.  Missing model: parser error recovery and the decl-context stack
(`ActOnStartTopLevelStmtDecl`, hidden-decl insertion), not just the Sema item list.

### #205511 — stale cached token annotations

A failed `void foo(` followed by `foo()` asserts in `Preprocessor::AnnotatePreviousCachedTokens`
on assertion builds.  Probed here: the release build does not assert (it prints `foo` twice), so
this is an assertion/debug-only failure on this build.  Missing model: preprocessor cached-token
and annotation-end-location state across failed inputs.

## Missing model components, in priority order

### P0 — CodeGen symbol table and module ownership

Missing:
- mangled symbol names, linkage (`weak`, `linkonce_odr`, `available_externally`), COMDAT;
- process-vs-JIT symbol resolution; weak globals and inline statics (#211786);
- extern templates (#97137);
- failed-input IR retention and duplicate-definition detection (#226252, #146770);
- nested-scope `VarDecl` emission (#83028).

This connects directly to `Diff/Pending.lean`, `Diff/Orc.lean`, and the existing
duplicate-definition cases, but those cases only model the executor call/error, not the symbol
identity that makes two definitions collide.

### P0 — `ExprWithCleanups` and temporary-destructor emission

A reduced generated slice of `InterpreterValuePrinter.cpp`'s `convertExprToValue`:
strip `ExprWithCleanups`, build the `__clang_Interpreter_SetValue*` call, finish the full
expression.  Property: a temporary in a printed expression must have its destructor emitted and
linked.  Covers #225868.

### P1 — Parser recovery, declarations, and `CleanUpPTU`

Missing:
- cached-token/annotation state (#205511);
- parser error recovery and decl-context stack (#206670, #206808);
- hidden/implicit decls and the `TranslationUnitDecl` redeclaration chain (#201844, #213230,
  #171440, #180228);
- template-instantiation cleanup (#106833, #214968);
- redeclaration of a wrongly-typed decl (#55972).

Our `cleanUpPTU` model filters `lookup` by TU; it does not model `MostRecentTU->decls()`,
implicit declarations, or lexical-context ownership.  That is the gap behind several
cleanup/undo issues.

### P1 — Top-level lowering

Our `.stmt effect` abstraction does not model:
- `for`-loop scope and initializer lowering (#89506);
- namespace-body statement execution (#73632's intended behavior);
- `const` initialization (#67649);
- `[[nodiscard]]` use at the REPL (#178595).

On this 23.1.0 arm64 build #89506, #67649 and #178595 did not reproduce, and #73632 crashes
through C29's null-context path; so these are lower priority for this snapshot, but the model
gap is real.

### P2 / out of scope for the current in-process C++ model

- out-of-process executor: #165990, #166120, #151876;
- Windows/COFF: #213568, #143547;
- Objective-C runtime: #213425;
- CUDA: #158021;
- libclang C API: #72980;
- history-file/config: #238493, #218266;
- `%` command documentation: #143666;
- ASan/ABI test flakiness: #102858, #135401, #112500, #109658.

These need separate external models (OOP runtime, COFF, ObjC, CUDA, libclang, filesystem), not
more generated C++ slices.

## What "modeling" would buy

The interesting next targets are not more one-off mutations; they are the shared mechanisms:

1. **Symbol identity and linkage** — would let the model derive #226252/#146770-style collisions
   and weak-global unification instead of stubbing the JIT error.
2. **Cleanup ownership** — would let the model derive which declarations/temporaries survive a
   failed input, covering #226252, #225868, #201844, #213230, #171440.
3. **Parser recovery state** — would let the model derive the error-storm/assertion cases from
   the lexer/parser state instead of treating parsing as an oracle.

That is the gap between “we model known bugs” and “the model proposes bugs.”
