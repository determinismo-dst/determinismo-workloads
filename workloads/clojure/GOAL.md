# Goal: the whole Clojure, translated, with theorems

This is the target the `clojure/` workload is working toward:

> Translate Clojure — its runtime, reader, macroexpander, analyzer/compiler, code generation
> and core library — into Lean, mechanically where possible, and prove the properties consumers
> and the language itself rely on.

The existing `clj2lean` slice is the first rung: Clojure-source functions (including
`clojure.set`) are analyzed by the real compiler, lowered to Lean, and checked against real
Clojure by a differential harness. The compiler is still the oracle there. This goal removes
that oracle restriction: the compiler itself becomes part of the model.

**Started:** the Java pipeline (`java2lean`) is live. `clojure.lang.MapEntry` is translated from
its Java source by javac's attributed AST, lowered to Lean objects, and agrees with the JVM on
its constructor, fields, virtual calls and static factory. `clojure.lang.Util`'s kernel slice
(`equals`, `identical`, `hash`, `hashCombine`, `isInteger`) is translated and agrees on 17
cases, including 32-bit arithmetic, `instanceof` and virtual JDK calls. `Symbol` is translated
over `Util` and agrees on 12 cases (interning, names/namespaces, equality, both hashes, string cache); `Keyword` agrees on 5 (names, hash/hasheq, printing) over Murmur3; the first multi-class chain
(`Obj`/`ASeq`/`Cons`/`PersistentList`/nested `EmptyList`) agrees on 12 list operations with
super dispatch and static `EMPTY`; `PersistentArrayMap` agrees on 11 map operations and the small
`PersistentVector` tail on 5, over Java arrays (new/length/get/set/clone/arraycopy). `Var`/
`Namespace`'s read-only slice agrees on 10 cases (roots, dynamic flag, names, printing). The
mutable world (`Clj/World.lean`: namespace/var tables, roots, thread bindings, rev) now backs
root mutation, repeated interning and push/pop bindings, 6 cases against the JVM.
That is M1; Keyword/Var/RT/collections and the reader/analyzer/compiler are next.

## The layers

| Layer | What it is | Where it is now |
|---|---|---|
| **L0 runtime** | `clojure.lang` values and Java classes: `Util`, `Numbers`, `Symbol`, `Keyword`, `Var`, `Namespace`, the persistent collections, `RT`, the reader | Clojure side hand-modeled in `Clj/Rt.lean`; Java side: `MapEntry`, `Util`, `Symbol`, `Keyword`, the list chain, `PersistentArrayMap`, the small-vector tail, and read-only Var/Namespace; the mutable static world is `Clj/World.lean` |
| **L1 reader** | `clojure.lang.LispReader` and `LineNumberingPushbackReader`: text to forms | form-layer model (`Clj/Reader.lean`, 34/34 against LispReader); `WrappingReader`, `VectorReader`, `ListReader`, `MapReader`, `SetReader`, `VarReader`, `UnreadableReader` and `UnmatchedDelimiterReader` translated mechanically (8/8), a LineNumberingPushbackReader model (7/7), and stateful StringReader/CommentReader/MetaReader models (10/10); the remaining inner macros and mechanical I/O are next |
| **L2 macroexpansion** | `clojure.core` macros and `macroexpand1`; user macros | external (real Clojure) |
| **L3 analyzer** | `Compiler.java`'s special-form parsers, `HostExpr`, `FnExpr`, `LetExpr`, `TryExpr`, etc. | started mechanically: `LiteralExpr`, `NilExpr`, `BooleanExpr`, `StringExpr`, `KeywordExpr`, `NumberExpr`, `EmptyExpr`, `IfExpr`, `ListExpr`, `VectorExpr`, `MapExpr`, `SetExpr` and `BodyExpr` translated from `Compiler.java` (15/15 vs the JVM), with mutable locals and `for`/`for-each`/`while` lowering; `Compiler.analyze` plus `VectorExpr.parse`/`MapExpr.parse`/`SetExpr.parse` cover the literal, empty-collection, vector, map and set paths (16/16 vs the JVM), and `Compiler.analyzeSeq` dispatches through the mechanically translated `ConstantExpr.Parser` (quote) and `BodyExpr.Parser` (do); `InvokeExpr.parse`/`eval` handles keyword/vector/map/set invocation, and the loop/recur executor in `Clj/ExprEval.lean` (loop bindings re-bound on `Err.recur`) and the local-frame model (`Clj/CompilerState.lean`: local bindings, next-slot counter, method/loop depth, lookup/register laws, and an `ARun` state monad with register/lookup) plus mechanically translated `LocalBinding`/`BindingInit` cover 30/30 in the same differential; `FnExpr.parse` and `LetExpr.Parser` are now translated too; the differential reaches 104/104 (including `DefExpr.Parser`/`TheVarExpr.Parser`/`VarExpr`, generated `Compiler.lookupVar`/`namespaceFor`/`registerVar` and generated `Namespace.getMapping`/`findInternedVar`/`intern`/`getMappings`/`isInternedMapping`/`checkReplacement`, `ObjExpr.compile`/`ctorTypes` class generation, `FnMethod.doEmit`/`emit` dispatch, `LetFnExpr.emit` and `TryExpr` catches): `((fn* [] 42))` → 42, `(let* [x 1] x)` → 1, plus parameter binding (`((fn* [x] x) 7)`, `((fn* [x y] x) 1 2)`), two-binding let and let/if through `Clj/ExprEval.lean`, which executes the analyzed AST with explicit `LocalBinding` frames (`BodyExpr`/`IfExpr`/`LetExpr`/`InvokeExpr`/`FnExpr`/`FnMethod`/`LocalBindingExpr`). The generated analyzer and `javaCall` now run in `ARun`; `METHOD`/`LOCAL_ENV`/`NEXT_LOCAL_NUM`, `registerLocal`, `getAndIncLocalNum` and `referenceLocal` are backed by `CState`, and `analyzeSymbol` is translated, so let/parameter analysis resolves locals through the state path. `FnMethod.parse` is now mechanically translated too (switch/PSTATE lowering, parameter registration, body analysis). `macroexpand1`/`macroexpand` are translated for the special-form path, `MonitorEnter`/`MonitorExit`/`ThrowExpr`/`TryExpr`/`LetFnExpr` parsers are translated, and user macroexpansion now works through the real `Compiler.resolve`/`resolveIn` and a `World`-backed Var/Namespace state (`(my-macro 1)` → 42, resolving `my-macro` to a `Var`), and `NilExpr.emit`, `StringExpr.emit`, `BooleanExpr.emit`, `NumberExpr.emit`, `KeywordExpr.emit`, `ConstantExpr.emit`, `EmptyExpr.emit`, `ListExpr.emit`, `VectorExpr.emit`, `MapExpr.emit`, `SetExpr.emit`, `IfExpr.emit`/`doEmit`, `InvokeExpr.emit`/`emitArgsAndCall`, `BodyExpr.emit`, `LetExpr.emit`/`doEmit`, `DefExpr.emit`, `TryExpr.emit` and `MethodExpr.emitArgsAsArray` now run through a recorded ASM adapter (`visitInsn`/`pop`/`push`/`getStatic`/`emitConstant`/`emitKeyword`) compared with a JVM GeneratorAdapter subclass. Evaluation uses the analyzed-AST local-frame executor; the rest of bytecode/ASM emission is next. The generated analyzer is now total and fuel-indexed: every generated method takes a decreasing `Nat` fuel, the mutual block terminates structurally, and `CompilerAnalyzeGen` contains no `partial def`. `Clj/Loop.lean` replaces the opaque `repeatM`-backed `Loop` instance with a total fuel-indexed `ForIn`, so translated parser loops reduce in the kernel. `Clj/AnalyzerProofs.lean` proves the zero-fuel dispatcher equations and conditional semantic preservation for nil/boolean/string/keyword literals, boolean `if` forms, empty collection literals, non-empty boolean vector/set/map constants, and two- and three-expression boolean `do` bodies; arbitrary-length/non-constant collection parsers still need loop-invariant proofs. Full `let*`/`fn*` analysis at `EVAL` is not yet kernel-reducible: reducing `(fn* [] true)` or `(let* [] true)` at fuel 20 drives the kernel to a 38 GB out-of-memory kill even though the compiled analyzer returns the correct AST in under a millisecond. The remaining special-form parsers stay external; their output is `clj2lean`'s IR |
| **L4 code generation/eval** | `Compiler`'s `emit` methods, ASM bytecode, `DynamicClassLoader`, JVM execution | `emit` methods run against a recorded GeneratorAdapter; a real class-file encoder assembles `clj/lean/Lit.class` for nil/long/string and now runs end-to-end from the translated `Compiler.analyze` + `litOfExpr`, including 64-bit longs, modified UTF-8 emoji/NUL strings, and real method bodies, including an identity function, a class assembled from the translated `FnMethod.doEmit` recorder, and a class with the actual `__meta` field plus constructor/`meta`/`withMeta`/`<clinit>` methods assembled from the per-method call streams recorded by translated `ObjExpr.compile`, cached by a modeled `DynamicClassLoader`; the JVM loads and invokes all 29 classes (29/29), including real `clojure.core` definitions analyzed from source and emitted through the translated `FnMethod.emit`: `identity` invoked with 42, a sequenced `do` body returning 2, `not` assembled directly from the translated `IfExpr.emit` stream with label IDs, marks, and resolved branch offsets, `not` through the native `FnMethod.doEmitStatic` dispatch, emitting `ACC_PUBLIC+ACC_STATIC invokeStatic` plus an `invoke` wrapper and returning false for 42, a `let*` body using assembled `ASTORE`/`ALOAD` locals returning 2, a `loop*` body with a resolved backward `goTo` returning 0, a dynamic `loop*` that takes `recur`, rebinds loop-local booleans, and returns false, a broader `let*` + `if` slice returning false, a numeric `Numbers.inc` slice invoked with 42 returning 43, generalized `Numbers.add`/`minus`/`lt` slices returning 44, 40, and false, two-argument `Numbers.add`/`minus`/`lt` slices returning 50, 34, and false, an AST-derived nested `Numbers.add` slice returning 45, non-Numbers host methods `Integer.parseInt` and `String.length` returning 42 and 5, a non-constant host receiver `(. x (toString))` returning "42", a metadata-table host method `String.toUpperCase` returning "HELLO", and `String.concat` with an argument returning "hi!"; plus reify- and deftype-shaped classes assembled entirely from the translated emitStatics/emitMethods call stream, with visitMethod headers carrying descriptors computed from the modeled ASM Method return/argument types, and a parameterized reify whose invoke loads and returns its argument. The rest is external (JVM) |
| **L5 core and libraries** | `clojure.core`, contribs, `clojure.set`, later the library corpus | `clojure.set` subset translated; the macroexpanded `clojure.core` corpus is now analyzed and evaluated in sequence with threaded Var/Namespace state: 736/736 analyze and 736/736 analyze+evaluate end-to-end; the bootstrap `in-ns`/thread-binding form is modeled explicitly as host initialization and recorded in `loadedResources`. Evaluation now covers map literals, imports, top-level `let*`/`invoke` wrappers with nested `def`, variadic/rest parameters, Var `hasRoot`/`deref`/metadata mutation, RT `assoc`/`find`, `System/getProperty`, class `isInstance`, and deftype field locals. All 736 forms now analyze and evaluate, with the bootstrap modeled explicitly as host initialization; protocol extensions are recorded and dispatched at the generated Var-application boundary (`xEvalTopApply`) using Var `:protocol` metadata plus a model `protocol-call` lookup/apply path; namespace lookup uses the single authoritative `nsMappings` table, with the namespace object's mapping reference kept only as inert compatibility data (`compiler-state` checks lookup with empty object mappings); `tests/protocol_diff.py` agrees with real Clojure on an `extend` + protocol-call example (`42`). `TryExpr` and `throw` are modeled with catch/finally; host `load`/`require` are an explicit boundary that records the requested resources (core_proxy, core_print, genclass, core_deftype, core/protocols, gvec, uuid) instead of executing them. The core-eval probe also exposed and fixed structural Var equality, now identity-key equality over namespace/symbol; the analyzer local-frame invariants (`withSavedLocals_run`, `ofValue_toValue`, `localsOfMap_toValue`, `pushBindingsV_local_env`, `push_pop_local_env`) are kernel-checked |
| **L6 proofs** | runtime laws, translation validation, reader/analyzer/compiler correctness, consumer contracts | 376 kernel-checked theorems: 117 real-world runtime/World laws (`Clj/RealWorldProofs.lean`), 50 runtime operation laws including exact JVM `hash` values (`Clj/RuntimeProofs.lean`), 52 semantic (`Clj/SemanticProofs.lean`), 33 local-frame/World/string (`Clj/LanguageProofs.lean`), 8 arithmetic/hash (`Clj/Proofs.lean`), 29 class-file encoder laws (`Clj/BytecodeProofs.lean`), 14 thread-local/failing-read environment laws (`Clj/ConcurrentProofs.lean`), 5 DynamicClassLoader laws (`Clj/DynamicClassLoader.lean`), 6 Var-root/AtomicReference mapping-cell laws (`Clj/AtomicProofs.lean`), 30 translated-Java method laws (`Clj/ClojureProofs.lean`, MapEntry/PersistentList/PersistentArrayMap/PersistentVector/TheVarExpr/DefExpr), and 3 total-loop laws (`Clj/Loop.lean`, including a closed-form counter law for the total `ForIn` model) plus 29 fuel/analyzer laws (`Clj/AnalyzerProofs.lean`, including conditional semantic preservation for the literal, boolean-conditional, empty-collection, non-empty boolean-collection, and two- and three-expression `do` fragments); no `sorry`/`admit`/`axiom`/`native_decide`, every theorem has a `#print axioms` check. Core values are gated directly against the JVM by `tests/runtime_diff.py` (54/54) Lean-produced classes by `tests/bytecode_diff.py` (43/43), and translated `PersistentArrayMap` methods by `tests/map_diff.py` (11/11), PersistentVector small/large/trie cases by `tests/vector_diff.py` (22/22), and generated `RT.seq`/`RT.count` routing by `tests/rt_diff.py` (12/12) |

## Milestones

1. **M1 — Java front end and object model.** A javac-based front end (`java2lean/tool/JavaIr.java`)
   resolves Clojure's Java sources into JSON. A Lean Java subset models objects, fields,
   interfaces, virtual dispatch, arrays, exceptions and class initialization. **Done:** the front
   end and `clojure.lang.MapEntry` (fields, constructors, virtual/static calls, `new`) with a
   JVM differential. **Done:** `MapEntry` (2 cases) and `Util`'s
   `equals`/`identical`/`hash`/`hashCombine`/`isInteger` (17 cases), `Symbol` (12) and `Keyword` (5).
   **Next:** RT's static state and full binding frames, the full vector trie/map hashing, then the
reader. Gate: the same public operations
   return the same values on the Lean model and on the JVM for a generated corpus.
2. **M2 — Reader.** Translate `LispReader`, `LineNumberingPushbackReader` and the small I/O
   surface with a Lean input stream. Gate: every form in a corpus of Clojure source reads to the
   same form (or the same reader error) on both sides.
3. **M3 — Analyzer.** Translate `Compiler.java`'s analyzer and the classes it builds (`Expr`,
   `ObjExpr`, `FnExpr`, `LetExpr`, `TryExpr`, `CaseExpr`, ...). Macroexpansion is still the real
   compiler (L2), so the analysis input is the same expanded tree; the output is compared with
   the real analyzer's tree. Gate: the same resolved AST for every top-level form in `core.clj`.
4. **M4 — Codegen/eval.** Either translate the ASM emitter and model the generated JVM subset, or
   replace `eval` with a Lean interpreter over the analyzer's `Expr` tree and prove the
   replacement equivalent on a corpus. This is the JVM-in-Lean decision; it is the largest step.
   Gate: a bootstrapped `clojure.core` runs the core test suite on the Lean side.
5. **M5 — Whole core and libraries.** `core.clj` fully translated, then the library corpus, with
   `coverage` listing every translated var and every external. Gate: no external on a consumer's
   slice unless its contract names it.
6. **M6 — Proofs.** In parallel with M1–M5:
   - runtime laws (`=`, hash, collections, seqs, numbers, vars);
   - translation validation (hand model vs translated code, as `cpp2lean` does for `Value`);
   - reader/analyzer/compiler correctness on the corpus;
   - consumer contracts: client witness + doc sentence + Lean theorem + real-Clojure test.
   Gate: each published theorem has `#print axioms`, no `sorry`, and a differential test.

## The hard truth about the compiler

`clojure.lang.Compiler` is 9,715 lines of Java. Translating it mechanically is not a parser
exercise: it emits JVM bytecode through ASM, loads classes through `DynamicClassLoader`, resolves
methods by reflection, and macroexpansion runs arbitrary compiled Clojure. A literal translation
therefore includes a JVM subset, class loading, reflection and ASM. That is a multi-year program,
not a slice.

Two honest routes:

- **Mechanical first (this plan).** Build the Java translator and the JVM subset, starting with
  `Util`/`MapEntry`/`Numbers`, then the reader, then the analyzer. The emitter is external until
  M4; the analyzer and reader are translated first. This keeps the "mechanical" claim.
- **Compiler-in-Lean (alternative).** Write the reader/analyzer/emitter in Lean and prove it
  refines the Java compiler on a corpus. This is faster to a working compiler but is a
  reimplementation, not a mechanical translation; the proof is the bridge.

The plan above follows the mechanical route because that is what the earlier work promised. If
the JVM/ASM model turns out to be the wrong cost, the fallback is the second route, with the
Java compiler as the oracle for a refinement proof.

## Definition of done

- The Lean side reads, expands, analyzes and evaluates `clojure.core` and a consumer program
  without the JVM.
- `coverage` accounts for every Java/Clojure unit: translated, external with a spec, or refused.
- The translated compiler passes the same corpus as the Java compiler (forms, analyzer trees,
  values, errors).
- The runtime and the compiler have machine-checked laws; consumer contracts have a theorem, a
  client witness and a real-Clojure test.
- No `sorry`, no unproved `partial` in a theorem's dependency, and every axiom listed.

## What this means for the next commit

Start M1: a Java AST front end and the first Java runtime/translation. The existing Clojure-source
slice keeps working while that is built; the two meet at the runtime value model in M2–M4.
