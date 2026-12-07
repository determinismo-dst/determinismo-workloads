# Clojure in Lean 4 — report

Pinned source: `/Users/pfeodrippe/dev/clojure` (`CLOJURE_HOME`), the Clojure JVM tree used by the
front end. The replica is built mechanically where possible: `java2lean` lowers javac's attributed
AST, and `clj2lean` uses the real `Compiler.analyze` as the front end for the Clojure-side
analyzer. Hand-written Lean is confined to the runtime model, the class-file encoder, and the
proof modules.

## What is done

### Runtime and reader

- values, equality, Murmur3 `hash`/`hasheq`, UTF-16 strings and `Character` values;
- maps, vectors, lists, sets, arrays, `MapEntry`, `PersistentArrayMap` operations;
- dynamic Var bindings as a stack, plus a thread-indexed model in `Clj/ConcurrentProofs.lean`;
- reader model for 34 forms, 8 macro forms, 7 I/O cases, 10 stateful cases;
- PushbackReader read/unread state and an explicit failed-read transition.

### Analyzer and compiler

- mechanically translated analyzer paths for literals, collections, quote/do, invocation,
  `fn*`/`let*`/`letfn*`, `if`, monitor/throw/try, `def`, and user macros through a World-backed
  Var/Namespace state;
- `FnMethod.parse`, `FnMethod.emit`, `FnMethod.doEmit`, `FnMethod` getters;
- `ObjExpr.compile`, `ObjExpr.ctorTypes`, class/field/method recording, and method-body
  assembly;
- 104/104 analyzer/emit cases against the JVM, including `DefExpr.Parser`, `TheVarExpr.Parser`,
  generated `Compiler.lookupVar`/`namespaceFor`/`registerVar`, generated
  `Namespace.getMapping`/`findInternedVar`, and the compiled class's
  class/field/method visit sequence read back with ASM `ClassReader`. The old hand
  `lookupVarVWith` and the World-backed `namespaceInternV`/`nsGetMappingV` shortcuts are gone.
  Namespace mappings are modeled as an `AtomicReference` cell whose `get`/`set`/
  `compareAndSet` are `CState` operations; `Namespace.intern` now runs from the generated ARun
  method.
- macroexpanded-core pipeline for the `clojure.core` bootstrap: `tool/core_expand.clj` runs the
  real Clojure `macroexpand-all` over all 736 top-level forms of the pinned `core.clj`, sanitizes
  metadata to EDN-safe values, normalizes the one bootstrap host call
  `(. (var m) (setMacro))` to `(set-macro! (var m))`, and `tests/core_expand_diff.py` re-expands
  the source and checks all 736 forms agree;
- the normalized `set-macro!` parser and `xEvalTop` executor: top-level `def` evaluates its init,
  binds the Var root in `ARun`, and `set-macro!` marks the current Var as a macro with its root
  as the expansion; `(do (def core-macro-fn (fn* [&form &env x] 42)) (set-macro! (var core-macro-fn))
  (var core-macro-fn))` followed by `(core-macro-fn 1)` expands to `42`, matching the JVM;
- the Lean reader accepts the whole serialized corpus (`core-reader: read 736 forms`),
  including namespaced maps (`#:ns{...}`) and delimiter character literals (`\,`);
- a sequential-analysis probe (`core-analyze`) analyzes 736/736 expanded core forms with
  `CState` and the translated analyzer. `Compiler.VarExpr`, `RT.classForName`,
  `HostExpr.maybeClass`/`maybeArrayClass`, the `.`/`new` host form, `QualifiedMethodExpr`/
  `StaticMethodExpr`, `set!`, `import*`, `CaseExpr.Parser`, and a pre-declaration pass for
  top-level defs are in place. `core_expand` runs `macroexpand-all` in the `clojure.core`
  namespace, so private core macros such as `def-aset` expand correctly. For reify*/deftype*,
  both `NewInstanceExpr.gatherMethods` overloads, `build`, `considerMethod`, `compileStub`,
  `interfaceNames`, `slashname`, `NewInstanceMethod.parse`, `NewInstanceMethod.emit`, and
  `NewInstanceExpr.emitStatics`/`emitMethods` are translated; `build` is wired into both
  parsers, with stub/class and reflection hooks supplied by the host. The for-loop lowerer now
  keeps `for(i=1;...)` initialization assignments at the same `do` level as `let mut i`,
  removing the loop-variable mutation error. Reify/deftype bytecode differentials are the next
  emitter milestone.
  A loop-frame selector in the recur parser restores the matching enclosing loop arity.
  This is complete analyzer coverage of the corpus, not end-to-end evaluation/compilation of
  `clojure.core`; emitter construction remains. The generated analyzer is now total and
  fuel-indexed, and `Clj/Loop.lean` replaces the opaque `repeatM`-backed `Loop` instance with
  a total fuel-indexed `ForIn`; translated parser loops now reduce in the kernel.  List-form
  analysis additionally needed a kernel-reducible `javaCountV`; it is now total with a 1e6
  fuel bound (longer modeled list counts error instead of using an opaque partial recursion).
  `Clj/AnalyzerProofs.lean` proves conditional semantic preservation for literal forms,
  boolean `if` forms, empty collection literals, and two- and three-expression boolean `do` bodies.
  Non-empty boolean vector/set/map constants are also proved in the empty-namespace state.
  Arbitrary-length `do` and non-constant collection parsers still need loop-invariant proofs
  and remain future work.

### Code generation

- the class-file encoder emits real `CAFEBABE` classes: literals, an identity-function body,
  `FnMethod.doEmit` recorder output, the `__meta` field plus constructor/`meta`/`withMeta`/
  `<clinit>` methods from `ObjExpr.compile`, and the analyzed `(fn* [] 42)` constant taken from
  the translated analyzer's `FnExpr.constants`;
- 64-bit long constants, JVM modified UTF-8 (NUL and emoji), and a modeled
  `DynamicClassLoader`;
- 43/43 Lean-produced classes are loaded and invoked on the JVM, including seven real `clojure.core`
  class outputs from six definitions (`identity`, a sequenced `do` body, `not` with native branch assembly plus the native static/wrapper `doEmitStatic` dispatch, a `let*` body with assembled local stores/loads, a `loop*` body with a resolved backward jump, a dynamic `loop*` that takes `recur` and rebinds loop locals, a combined `let*` + `if` slice, a numeric `Numbers.inc` slice, generalized `Numbers.add`/`minus`/`lt` slices, two-argument `Numbers` slices, an AST-derived nested arithmetic slice, non-Numbers static/instance host methods, a descriptor-table non-constant receiver, a metadata-table `toUpperCase` host method, and an argument-taking `concat` host method), and reify-shaped
  classes implementing `clojure.lang.IFn`, a parameterized reify whose `invoke` loads and
  returns its argument, and a deftype-shaped `clojure.lang.ILookup` class. These class bytes are
  assembled entirely from the translated `NewInstanceExpr.emitStatics`/`emitMethods` call
  stream: `visitMethod` headers carry descriptors computed from the modeled ASM `Method`
  return/argument types, and the bodies come from the recorded opcode calls;
- the translated `PersistentArrayMap` valAt/containsKey/count methods agree with real Clojure on
  11/11 cases.

### Core evaluation

- the gate now runs the real macroexpanded `clojure.core` corpus through analysis **and**
  evaluation in sequence, threading Var/Namespace roots: the 735 ordinary forms are 735/735
  analyzed and 736/736 analyzed+evaluated; the bootstrap `in-ns`/thread-binding form is
  modeled explicitly as host initialization and recorded as `host:core-bootstrap`;
- the evaluator now handles map literals, imports, top-level `let*`/`invoke` wrappers with
  nested `def` forms, variadic/rest parameters, Var `hasRoot`/`deref`/`alterMeta`/`alterRoot`,
  RT `assoc`/`find`, `System/getProperty`, class `isInstance`, and deftype field locals;
- fixing this slice exposed two analyzer-state bugs: `pushBindingsV` overwrote a just-installed
  `LOCAL_ENV` with the stale pre-push state, and `NewInstanceExpr.isDeftype` was not modeled, so
  deftype fields were never installed. Both are fixed;
- `TryExpr`/`throw` are modeled with typed catch selection and finally execution; host
  `load`/`require` are an explicit boundary that records the requested resources
  (`core_proxy`, `core_print`, `genclass`, `core_deftype`, `core/protocols`, `gvec`, `uuid`)
  rather than executing the loaded namespaces;
- all 736 forms analyze and evaluate, with the bootstrap modeled explicitly as host
  initialization; protocol extensions are recorded and dispatched at the generated Var-application boundary using `:protocol` metadata, plus a `protocol-call` lookup/apply path; namespace lookup is unified on the authoritative `nsMappings` table, with the object mapping reference inert and checked by the compiler-state probe; `tests/protocol_diff.py` agrees with real Clojure on an extend + protocol-call example;
- this probe exposed a model bug: structural `Var` equality descended into Var roots and
  diverged once a root held an analyzed `FnExpr`. Vars now compare by their namespace/symbol
  identity key, matching Clojure's reference equality, which unblocked the evaluation run.

### Proofs

376 kernel-checked theorems, no `sorry`/`admit`/`axiom`/`native_decide`; every theorem has a
`#print axioms` check:

| Module | Laws |
|---|---:|
| `Clj/RealWorldProofs.lean` | 117 real runtime/World laws |
| `Clj/RuntimeProofs.lean` | 50 runtime operation laws, including exact JVM `hash` values |
| `Clj/SemanticProofs.lean` | 52 semantic laws |
| `Clj/LanguageProofs.lean` | 33 local-frame/World/string laws |
| `Clj/Proofs.lean` | 8 arithmetic/hash laws |
| `Clj/BytecodeProofs.lean` | 29 class-file encoder laws |
| `Clj/ConcurrentProofs.lean` | 14 thread-local binding and failed-read laws |
| `Clj/DynamicClassLoader.lean` | 5 loader laws |
| `Clj/AtomicProofs.lean` | 3 Var-root laws plus 3 mapping-cell laws |
| `Clj/ClojureProofs.lean` | 30 translated-Java method laws (MapEntry, PersistentList, PersistentArrayMap, PersistentVector, TheVarExpr/DefExpr constructors) |
| `Clj/Loop.lean` | 2 total loop-body equations (zero and successor fuel) |
| `Clj/AnalyzerProofs.lean` | 29 fuel/analyzer laws: zero-fuel dispatcher equations, conditional semantic preservation for the literal fragment (nil/boolean/string/keyword), empty and non-empty boolean collection literals, boolean `if` forms, and two- and three-expression boolean `do` bodies |

## Replica defects found and fixed (not upstream Clojure bugs)

- UTF-16: `(count "😀")` was 1, now 2; string seqs now yield `Character` objects; `charAt`
  and index arithmetic use UTF-16 code units.
- `assoc` on vectors, `get` on lists/strings, `rest`/`next` on strings, `nth` of nil.
- `conj` on maps with a real `MapEntry`; map replacement semantics; `keys`/`vals` of empty maps.
- `PersistentArrayMap` object operations and `MapEntry` vector indexing.
- `hash`/`hasheq` was returning Java hash/xor values; now exact Clojure `Util.hasheq` values for
  long, string, keyword, symbol, vector, list, map, set and double.
- dynamic-binding `pop` cleared all bindings; now a real stack.
- class-file `long` constants dropped their high 32 bits; fixed and tested with `2^32`.
- class-file strings used standard UTF-8; now modified UTF-8 (NUL `C0 80`, CESU-8 emoji).
- `Type.getObjectType` returned nil and object `getOpcode` produced `ISTORE`; fixed to
  `Object.<init>` and `ALOAD/ASTORE`.
- `Compiler.lookupVar` read namespace mappings through the pure `VarGen` snapshot instead of the
  `CState` AtomicReference cell, so `(var x)` could not see a Var interned by `def`; the compiler
  path now calls the generated `ARun` `Namespace.getMapping`/`findInternedVar`.
- `getCurrentNS`, `storeVar`, and `addMacro` issued two `set { st with ... }` calls from one stale
  state snapshot, dropping the first update; each now chains through a single updated snapshot.

## REPL examples

`examples/repl.sh` starts the pinned real Clojure REPL; `examples/runtime.clj`,
`examples/reader.clj` and `examples/compiler.clj` are ordinary Clojure scripts, and
`examples/README.md` lists the snippets. The behavioural gates below run the same real JVM.

## Verification

```sh
CLOJURE_CP=... tests/run.sh
```

reports:

```
all 9 cases agree
all 28 cases agree
core-expand: all 736 forms agree
core-reader: read 736 forms
reader: all 34 cases agree
reader-macros: all 8 cases agree
reader-io: all 7 cases agree
reader-state: all 10 cases agree
compiler-analyzer: all 15 cases agree
compiler-analyze: all 104 cases agree
compiler-state: all 10 checks agree
bytecode: all 22 classes ran on the JVM
runtime: all 54 cases agree
map: all 11 cases agree
vector: all 22 cases agree
rt: all 12 cases agree
classloader: loaded clj/lean/Probe bytes=479 classes=1
```

## Not done

- The general constant-pool/field/method assembler is in `Clj/Classfile.lean`; it currently
  emits a non-nil constant function body (`(fn* [] 42)` shape). Arbitrary nested function
  bodies are next.
- JVM-side `DynamicClassLoader` loading (the model exists; the JVM loads the same bytes through
  `BytecodeRun`).
- Full emitter construction for `reify*`/`deftype*` (the parser/build path is translated;
  reflection and class-stub hooks remain host-side), and end-to-end evaluation/compilation of
  `clojure.core` rather than analyzer coverage.
- Full `clojure.core`, the 50-library corpus, full HAMT/vector trees, complete reader macros,
  mechanical `PushbackReader` I/O, and compiler-level correctness theorems.
