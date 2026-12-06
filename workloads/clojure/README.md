# Clojure: mechanically translated, then consumer-driven

Clojure's source, translated to Lean 4 mechanically rather than re-written by hand: the
[`cpp2lean`](../clang-repl/cpp2lean/README.md) approach applied to Clojure master. The compiler's
own analyzer is the front end; its resolved tree is lowered to Lean over a hand-modeled runtime.

The purpose is the one from the repo's [METHODOLOGY](../../METHODOLOGY.md): find departures from
what Clojure and its libraries document, as tests the real system fails, and keep the translation
faithful enough that a Lean proof is about the code the JVM runs.

## Status

[`clj2lean`](clj2lean/README.md) has two vertical slices. It translates fixed-arity `defn`/`fn`,
closures with captured locals, `if`, `do`, `let`, the checked `long` arithmetic the compiler
resolves to `clojure.lang.Numbers`, and the kernel functions used by a consumer, then runs the
translated code and the same cases on real Clojure and compares them.

- [`clj2lean`](clj2lean/README.md) also has the first kernel theorems: checked long arithmetic,
  32-bit wrapping, string/Murmur3 hashes; all kernel-checked with `#print axioms`, no `sorry`.
- [`java2lean`](java2lean/README.md) is the first Java slice toward translating the compiler
  itself: javac's attributed AST for `clojure.lang.MapEntry` and `clojure.lang.Util`, lowered to
  Lean objects, with a JVM differential. It agrees on both MapEntry cases, all 17 Util cases
  (equality, identity, hash, `hashCombine`, `isInteger`) and all 12 Symbol cases (interning,
  names/namespaces, equality, both hashes, string cache), all 5 Keyword cases (names,
  hash/hasheq, printing), all 12 list cases (`Obj`/`ASeq`/`Cons`/`PersistentList`, super
  dispatch, static `EMPTY`), 11 `PersistentArrayMap` cases, 5 small-`PersistentVector` cases
  over Java arrays, 10 read-only `Var`/`Namespace` cases (roots, dynamic flags, names,
  printing), 6 mutable-world cases (root mutation, repeated interning, thread bindings), and
  the first 15 `Compiler.java` analyzer expression evals (`LiteralExpr`/`NilExpr`/`BooleanExpr`/
  `StringExpr`/`KeywordExpr`/`NumberExpr`/`EmptyExpr`/`IfExpr`/`ListExpr`/`VectorExpr`/
  `MapExpr`/`SetExpr`/`BodyExpr`), now exercising mutable locals, `for`, `for-each` and while
  loops in the Java back end; the translated `Compiler.analyze` handles literals, empty
  collections, vectors, maps and sets through the real `VectorExpr`/`MapExpr`/`SetExpr` parsers,
  `Compiler.analyzeSeq` dispatches `quote` through `ConstantExpr.Parser` and `do` through
  `BodyExpr.Parser`, `InvokeExpr` handles keyword/vector/map/set invocation, the local-frame model plus
  `LocalBinding`/`BindingInit` are covered, and `FnExpr.parse`/`LetExpr.Parser` now analyze
  simple function/let forms and `((fn* [] 42))`/`(let* [x 1] x)` and parameterized/nested
  function/let forms analyze through the `ARun`/`CState` local-frame path and evaluate from the
  analyzed AST through `ExprEval`'s explicit `LocalBinding` frames; `macroexpand1`/`macroexpand`
  (special forms), monitor/throw parsers, `ObjExpr.compile`/`ctorTypes`, `FnMethod.doEmit`/`emit`,
  `LetFnExpr` and `TryExpr` catches, and the first `emit` methods (recorded ASM calls) bring the
  analyzer differential to 104/104 against the JVM (including evaluated `loop*`/`recur` forms, a macroexpanded `defmacro` bootstrap form, a VarExpr call and class resolution) (including generated `DefExpr.Parser`,
  `TheVarExpr.Parser`, `Compiler.lookupVar`/`namespaceFor`/`registerVar`, `set-macro!`); a real
  class-file encoder assembles and runs nil/long/string methods on the JVM (3/3).
- The 735 ordinary macroexpanded `clojure.core` forms now run through analysis and evaluation in
  sequence with threaded Var/Namespace state: 735/735 analyze and 709/735 analyze+evaluate
  end-to-end in the gate (`tests/core_expand_diff.py`). The remaining 26 are explicit evaluator
  feature gaps (MultiFn `addMethod`, `QualifiedMethodExpr`/`extend`, `alterRoot` in pure
  paths, `PersistentList/creator`, class/resource lookups, and a few apply/arity cases;
  `TryExpr`/`throw` and the host `load`/`require` resource boundary are now modeled). Building this probe exposed
  structural Var equality recursively comparing Var roots; Vars now compare by namespace/symbol
  identity, matching Clojure.
- The runtime model was corrected to real JVM behavior, not documented divergences: strings are
  UTF-16 code-unit sequences (`(count "😀")` = 2), string seqs yield `Character` objects, vector
  `assoc`, list `get`, `MapEntry`/`PersistentArrayMap` lookup and update, `keys`/`vals` on empty
  maps, dynamic-binding push/pop, and `hash`/`hasheq` (Murmur3 long/string/keyword/symbol/
  vector/list/map/set/double) now match Clojure. `tests/runtime_diff.py` compares 54 core
  operations directly with the JVM (54/54); 117 real-world laws in `Clj/RealWorldProofs.lean`
  and 48 operation laws in `Clj/RuntimeProofs.lean` pin the corrected behavior. The class-file
  encoder also handles 64-bit long constants and JVM modified UTF-8 (NUL and emoji strings);
  `tests/bytecode_diff.py` loads and runs all 22 Lean-produced classes on the JVM, including five
  classes produced end-to-end by reading a form, running the translated `Compiler.analyze`, and
  lowering the analyzed literal, an identity-function class whose real method body is
  `ALOAD_1; ARETURN`, a class assembled from the translated `FnMethod.doEmit` recorder output,
  and a class with the recorded `__meta` field plus constructor/`meta`/`withMeta`/`<clinit>`
  methods assembled from the per-method call streams recorded by `ObjExpr.compile`, cached by
  the modeled `DynamicClassLoader`. The analyzer differential also compares the compiled class's
  class/field/method visit sequence with the JVM's ClassReader (104/104).
- Environment laws are checked separately: dynamic Var bindings are thread-local (push/pop on one
  thread leaves other threads and shared roots untouched; killed threads drop only their own
  bindings), and a failed reader I/O returns the stream unchanged so no partially consumed form
  is observed. These are the multi-thread and I/O-fault analogues of the single-thread laws, in
  `Clj/ConcurrentProofs.lean`.
- The reader layer (`Clj/Reader.lean`) reads a 34-form corpus (strings, longs, symbols,
  keywords, lists, vectors, maps, sets, quote, deref, comments/discard, characters including
  delimiter characters, regex, var-quote and namespaced maps) and agrees with
  `clojure.lang.LispReader` on all 34; syntax quote and mechanical I/O are not modelled yet.
  The same reader accepts all 736 forms of the macroexpanded core corpus (`core-reader`).
- The kernel example (`examples/total.clj`: `reduce` with `+` as a value, an anonymous `map`
  lambda, `filter`, `if`, `let`, vectors) agrees on all 9 cases.
- The first real consumer, `examples/set_slice.clj` over `clojure.set`, translated from
  [Clojure's own `set.clj`](clj2lean/examples/clojure_set.clj) at the pinned commit (EPL 1.0,
  verbatim): `union` (0/1/2 arities), `intersection` (1/2, with `recur`), `difference` (1/2),
  `select`, `rename-keys`, `index`, `map-invert`, `join` (2/3 arities), `subset?`, `superset?`.
  It exercises sets and maps, captured closures, method `recur`, map-as-function, `apply` and
  transients. It agrees on all 28 cases, with no external calls in the selected defs.

What is left of `clojure.set`: rest parameters for the 3+ arities, and metadata
(`with-meta`/`meta`) for `project` and `rename`. Then `clojure.data/diff`, and the first consumer
contracts.

Pinned: Clojure master `fa861c4ea728b99cdd8daee82de3ae7bb8dfea77` (2026-12-04,
`1.13.0-master-SNAPSHOT`).

## The plan

- **Model Clojure's kernel, not its JVM.** Values, persistent collections, seqs and chunking,
  numbers, vars/namespaces, fn/apply, exceptions, protocols/multimethods. Reader, macroexpander,
  analyzer and bytecode emitter stay external, as Clang's parser/Sema do for `clang-repl`. Java
  interop, I/O, time, randomness and concurrency are externals with specs or stop the run.
- **Translate consumer slices, not whole libraries.** A closed consumer program plus its
  reachable namespaces is the unit; that is what bounds the runtime and the proof. A library in
  isolation is a specification project, not a consumer-driven one.
- **Pair every contract with a witness.** For each behavior a consumer relies on: the client call
  site, the library doc sentence, a Lean theorem/check over the translated code, and a test on
  real Clojure. Client code without a theorem is a test; a theorem without a consumer witness is
  a spec.
- **Libraries are a corpus, not a count.** Start with the pure, shipped namespaces
  (`clojure.set`, `clojure.data`, `clojure.walk`, `clojure.zip`), then `data.json`, `malli`,
  `reitit`, `compojure`, `honeysql`. Wrappers around Java (`cheshire`, `clj-http`,
  `next.jdbc`) add interop surface, not language semantics, and are later.
- **Measure the boundary.** `coverage.json` lists every def and every external call; a contract
  whose slice is mostly unspecified externals is not a proof.

## Running

See [clj2lean/README.md](clj2lean/README.md). `CLOJURE_CP` must point at the pinned Clojure build
(classes plus the two spec jars); `tests/run.sh` does the whole slice end to end.
