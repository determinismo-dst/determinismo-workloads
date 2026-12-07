# java2lean: Clojure's Java, translated to Lean

The Java half of the whole-Clojure goal. Clojure's runtime, reader and compiler are Java
(`src/jvm`, 178 files, 64,960 lines at the pinned commit), so the mechanical path to "the whole
language, including the compiler" needs a Java front end and a Java runtime in Lean — not only
`clj2lean`'s Clojure-source translator.

This is the first slice: `clojure.lang.MapEntry` and a kernel slice of `clojure.lang.Util`
translated from their Java sources and compared with the JVM.

## Pipeline

```
clojure/src/jvm/clojure/lang/MapEntry.java
  │  javac parse + attribute (the real compiler's symbols, types, overloads, casts)
  ▼
tool/JavaIr.java          attributed AST -> JSON, with resolved elements and line numbers
  ▼
gen.py                    one Lean def per method/constructor; Java objects in Clj.Value.jobj
  ▼
../clj2lean/lean/JavaGen.lean
../clj2lean/lean/MainJava.lean
  ▼
tests/java_diff.py        the same MapEntry operations on the Lean model and on the JVM
```

`JavaIr` uses `JavacTask`/`Trees`; it does not parse Java itself. It emits resolved call owners,
method names, constructor kinds, field accesses, types and source lines. Unsupported constructs
are emitted as `unsupported` and refused by the back end.

The model of a Java object is `Clj.Value.jobj cls fields`; `Clj.jfield`/`Clj.jset` read and write
fields. Methods receive the dispatcher (`call : Value → String → List Value → Run Value`) and a
fuel-bounded `javaCall` dispatches virtual calls, as `cpp2lean` and `clj2lean` do. Every generated
Java method is non-recursive except through that dispatcher.

## What the first slice covers

- classes, instance fields, static fields, constructors, instance and static methods;
- `new`, field reads and writes, `this`, parameters, `return`, `block`, `if`;
- mutable locals, `for`, `for-each` and `while` (lowered to Lean `let mut`/`while` with a
  done flag for monadic conditions), array get/set and `System.arraycopy`;
- virtual/static/constructor calls; methods of other Java classes are explicit externals;
- boolean/string/long/double/char/null literals; casts are transparent in this slice.

`MapEntry`: `create`, `<init>`, `key`, `val`, `getKey`, `getValue` — `getKey` exercises virtual
dispatch (`this.key()`), and `create` exercises `new` and constructor field writes.

```
java2lean: translated 6 methods of clojure.lang.MapEntry
java2lean: translated 5 methods of clojure.lang.Util
java2lean: translated 10 methods of clojure.lang.Symbol
java2lean: translated 6 methods of clojure.lang.Keyword
java2lean: translated 5 classes, 37 methods of the list chain
java2lean: translated 1 classes, 9 methods of PersistentArrayMap
java2lean: translated 1 classes, 6 methods of PersistentVector
java: all 2 cases agree
util: all 17 cases agree
symbol: all 12 cases agree
keyword: all 5 cases agree
list: all 12 cases agree
map: all 11 cases agree
vector: all 5 cases agree
var: all 10 cases agree
world: all 9 cases agree
```

The Util slice translates `equals`, `identical`, `hash`, `hashCombine` and `isInteger`. That
exercises 32-bit Java arithmetic and shifts (`hashCombine`), `instanceof`, virtual JDK calls
(`String.equals`, `String.hashCode`, `Long.hashCode`), compound assignment and the `if`/return
control flow. The differential includes strings, longs, doubles, null, hash values and
`hashCombine` edge values.

The Symbol slice translates the constructor, both `intern` arities, `getName`, `getNamespace`,
`equals`, `hashCode`, `hasheq`, `toString` and `meta`. It exercises cross-module static calls
into `Util` (`Util.equals`, `Util.hash`, `Util.hashCombine`), Murmur3 (`hasheq`), string
operations (`indexOf`, `substring`, `equals`, `hashCode`), `instanceof`/casts, and a cached
mutable field (`_str`). The differential includes both intern forms, namespaces, equality, and
both hash forms.

The Keyword slice translates the constructor, `hashCode`, `hasheq`, `toString`, `getName` and
`getNamespace`, with cross-module virtual dispatch into Symbol and the Murmur3 hash core. The
static intern table (a `ConcurrentHashMap` of weak references) is not modelled yet; the
differential builds a Keyword from an interned Symbol, which is the same value `Keyword.intern`
returns.

The list slice is the first **multi-class** translation (`gen_multi.py`): `Obj`, `ASeq`, `Cons`,
`PersistentList` and the nested `EmptyList` in one module, with a class registry, field layout
across inheritance, super-method dispatch, constructors/super constructors, the static
`PersistentList.EMPTY`, and `RT.count` for cons cells. It agrees on 12 cases: `first`, `count`,
`next`, `more`, `peek`, `pop`, `empty`, `cons`, and a `Cons` over the list.

**Java arrays** are now part of the runtime (`Value.jarray`): new arrays, `length`, indexed
get/set, `clone`, `System.arraycopy`, array defaults and `instanceof` checks. Two array-backed
collections are translated:

- `PersistentArrayMap`: constructors, `count`, `containsKey`, `valAt` (with and without a
  default), `assoc` (replace and grow), `withMeta`, `meta`; 11 cases. `indexOf` is the native
  array scan over `equiv`; the hash-map transition for large maps is an explicit external.
- `PersistentVector`: `adopt`, both constructors, `count`, `withMeta`, `meta`, and `nth` over the
  small-vector tail (`adopt` + `nth` + `nth` with default); 5 cases. The >32 trie path is an
  explicit external, not a wrong value.

**Var and Namespace** have a read-only slice: `Var` constructors, `create`, `get`, `getRawRoot`,
`hasRoot`, `isDynamic`, `setDynamic`, `toString`; `Namespace` constructor, `getName`, `toString`;
10 cases. This checks roots, dynamic flags, names and printing across the two classes and Symbol.

**The mutable world** is `clj2lean/lean/Clj/World.lean`: the namespace table, interned vars, var
roots, the active thread bindings and `Var.rev`, threaded explicitly through
`namespaceFindOrCreate`, `namespaceIntern`, `varBindRoot`, `varGet`, `varGetRoot`,
`varHasRoot`, `varIntern`, `varSetDynamic`, `pushBindings` and `popBindings`. The differential
mutates a root, interns the same var twice, pushes a thread binding, reads the bound value,
pops it, and checks the root again — 6 cases against the JVM:

```
root1 => 1
root2 => 2
bound => 9
after-pop => 2
hasRoot => true
intern-same-root => 2
```

This world layer is the runtime's static-state model (hand-written, like the collection
kernel), not a mechanical translation of `Var`'s `ThreadLocal<Frame>` or `Namespace`'s
`ConcurrentHashMap`; the read-only Var/Namespace methods above are translated from Java. `RT`'s
static state is still partial.

## Compiler analyzer (first slice)

`gen_multi.py --suite compiler-analyzer` translates the first classes of `Compiler.java`'s
analyzer from its attributed AST: `LiteralExpr` (`eval` via virtual `val`), `NilExpr`,
`BooleanExpr`, `StringExpr`, `KeywordExpr`, `NumberExpr`, `EmptyExpr`, `IfExpr`, `ListExpr`,
`VectorExpr`, `MapExpr`, `SetExpr` and `BodyExpr`. The superclass-first ordering in the back end
now handles `KeywordExpr` appearing before `LiteralExpr` in source; the loop lowering and
mutable-local support were added for the collection/body evals. `tests/compiler_analyzer_diff.py`
instantiates the real package-private classes (the runner is in `package clojure.lang`) and
compares `eval`/`val` results: 15/15 agree.

`gen_multi.py --suite compiler-analyze` translates `Compiler.analyze` and `Compiler.analyzeSeq`
together with `NumberExpr.parse`, `VectorExpr.parse`, `MapExpr.parse`, `SetExpr.parse`,
`ConstantExpr.Parser` (quote), `BodyExpr.Parser` (do) and `InvokeExpr` (argument evaluation and
application). The differential runs `Compiler.analyze(C.EVAL, form)` and evals the result on a broad form
suite; it agrees 104/104 including empty collections, nested vectors/maps, a double,
`(quote x)`, `(quote (a b))`, `(quote [1 2])`, `(do 1 2)`, `(do)`, `(:a {:a 1})`, `([1 2] 0)`,
`({:a 1} :a)`, `(#{1 2} 1)`, the local-frame `LocalBinding`/`BindingInit` values, and the
analyzed classes for `(fn* [] 42)` (`FnExpr`) and `(let* [x 1] 42)` (`InvokeExpr`), and the
evaluation of `((fn* [] 42))` → 42, `(let* [x 1] x)` → 1, `((fn* [x] x) 7)` → 7,
`((fn* [x y] x) 1 2)` → 1, `(let* [x 1 y 2] y)` → 2 and `(let* [x 1] (if x 2 3))` → 2 —
plus macroexpand1/macroexpand on special forms, monitor-enter/monitor-exit/throw parsers, and
the recorded ASM calls of literal, collection and control-flow emit methods (Nil/String/Boolean/Number/Keyword/Constant/Empty/List/Vector/Map/Set/If/Invoke/Body/Let/Def/Try) plus the TryExpr/LetFnExpr parsers and user macroexpansion through the real `resolve`/`resolveIn` over a `World`-backed Var/Namespace state — 80/80 in total. Function/let
evaluation uses `Clj/ExprEval.lean`, which executes the analyzed AST with explicit
`LocalBinding` frames (Body/If/Let/Invoke/Fn/FnMethod/LocalBindingExpr). A sequence-if code-generation fix keeps `FnExpr.parse` from exponentially duplicating
its fall-through code. `Clj/CompilerState.lean` models locals/next-slot/method-depth with proven
register/lookup laws. This exercises the `try` wrapper (success path), class identity via a
native `classOfV`, `instanceof`, `RT.meta`/`RT.seq`, the map-entry `key`/`val` paths,
assignment-in-condition hoisting, the special-form parser dispatch table (mapped to the
translated quote/do parsers), and keyword/vector/map/set application. `FnExpr.parse` and `LetExpr.Parser` are translated, and the generated
analyzer/`javaCall` run in `ARun`. The analyzer is now total and fuel-indexed: every generated
method and constructor carries a `Nat` fuel, every direct generated call passes its
predecessor, and the mutual block terminates structurally, leaving no `partial def` in
`CompilerAnalyzeGen`; `Clj/AnalyzerProofs.lean` proves the zero-fuel dispatcher equations and
conditional semantic preservation for literal forms, boolean `if` forms, empty and non-empty boolean collection literals, and two- and three-expression boolean `do` bodies. `METHOD`/`LOCAL_ENV`/`NEXT_LOCAL_NUM`, `registerLocal`,
`getAndIncLocalNum` and `referenceLocal` are backed by `CState`; `analyzeSymbol` is translated;
`FnMethod.parse` is mechanically translated as well: the back end lowers `switch` over the
`PSTATE` enum, registers parameters through `CState`, and analyzes the body. Local-variable
let/parameter analysis goes through the state path, and evaluation now runs from the analyzed
AST with local frames. A first real-bytecode path is `Clj/Bytecode.lean`: it emits a valid
`clj/lean/Lit.class` whose static `value()` returns nil, a long or a string, and
`tests/bytecode_diff.py` loads and runs those classes on the JVM (43/43). The runtime model now
matches real JVM behavior for UTF-16 strings, vector `assoc`, list `get`, `MapEntry`/
`PersistentArrayMap`, dynamic-binding push/pop, and exact Clojure `hash`/`hasheq` values;
`tests/runtime_diff.py` checks 54 core operations against the JVM (54/54), and
`Clj/RealWorldProofs.lean`/`Clj/RuntimeProofs.lean` prove 165 corresponding laws, and
`Clj/ConcurrentProofs.lean` adds 14 thread-local binding and failed-read laws for the real
multi-threaded/faulty environment; `Clj/ClojureProofs.lean` now also proves the translated
`PersistentArrayMap` valAt/containsKey/count methods (9 laws). The class-file
encoder now emits 64-bit long constants and JVM modified UTF-8, exercised by 23 JVM-loaded
classes (43/43), including real `clojure.core` outputs analyzed from source, emitted through `FnMethod.emit`, assembled, and invoked (`identity` → 42, sequenced `do` → 2, `not` → false with native branch/label assembly, plus the native `doEmitStatic` static `invokeStatic`/`invoke` wrapper for `not`, a `let*` body compiled with assembled `ASTORE`/`ALOAD` locals → 2, a `loop*` body with a resolved backward `goTo` → 0, a dynamic `loop*` that takes `recur`, rebinds loop locals, and returns false, a combined `let*` + `if` slice returning false, a numeric `Numbers.inc` slice → 43, generalized `Numbers.add`/`minus`/`lt` slices → 44/40/false, two-argument `Numbers.add`/`minus`/`lt` slices → 50/34/false, an AST-derived nested `Numbers.add` slice → 45, non-Numbers `Integer.parseInt`/`String.length` host methods → 42/5, a non-constant `toString` host receiver → "42", a metadata-table `toUpperCase` host method → "HELLO", and an argument-taking `concat` host method → "hi!"); plus an identity-function
method body invoked with an argument, one assembled from the translated `FnMethod.doEmit`
recorder, and one with the actual `__meta` field and
constructor/`meta`/`withMeta`/`<clinit>` methods assembled from `ObjExpr.compile`'s per-method
call streams, cached by the modeled `DynamicClassLoader`.
The rest of codegen/ASM remains next.

## Not yet

Interfaces beyond the translated list classes, `Vector`/`Map` (arrays, hash structures), static
class initialization and mutable static state, arbitrary `equals`/`hashCode` for Clojure types,
arrays, `try`/`catch`/`throw`, reflection, ASM, the reader and the compiler. Each is a rule, not a
guess; an unmodeled call is an explicit external that stops the run.

## Running

```sh
export CLOJURE_HOME=/path/to/clojure        # the pinned checkout
export CLOJURE_CP="$CLOJURE_HOME/target/classes"
tool/build.sh
tests/run.sh
```

`tests/run.sh` analyzes `MapEntry.java`, regenerates `../clj2lean/lean/JavaGen.lean` and
`MainJava.lean`, builds `java-model`, and compares it with the compiled JVM class.

## Order from here

1. **`RT`'s static state and the full Var thread-binding frame** on this world, then the full
   vector trie/map hashing and the reader.
2. `Numbers`' primitive methods (`add`/`minus`/`multiply`/`inc`/`dec`/comparisons) and the rest
   of the kernel.
3. `LispReader` and `LineNumberingPushbackReader`.
4. `Compiler.java`'s analyzer (special-form parsers, `HostExpr`, `FnExpr`, `LetExpr`, `TryExpr`),
   then the emitter/JVM-subset decision from [../GOAL.md](../GOAL.md).

The Clojure-source translator (`../clj2lean`) keeps working in parallel; the two meet at the
value model.
