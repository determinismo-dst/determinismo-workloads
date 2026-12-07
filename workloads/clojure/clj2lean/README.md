# clj2lean: Clojure's analyzed code, translated to Lean

The [`cpp2lean`](../../clang-repl/cpp2lean/README.md) approach, for Clojure: a tool that
translates Clojure itself, mechanically, so what is later tested or proved in Lean is about the
code the Clojure compiler expands, not about a reading of it.

These are the first two vertical slices, not the whole language. They translate a consumer
namespace's functions — and, for `clojure.set`, the library's own source — and run them against
the kernel. Everything the slices do not model is either a generation error or an explicit
`Clj.external` that stops the run; nothing is guessed.

Pinned to Clojure master `fa861c4ea728b99cdd8daee82de3ae7bb8dfea77` (2026-12-04,
`1.13.0-master-SNAPSHOT`).

## The pipeline

```
examples/total.clj, examples/clojure_set.clj, examples/set_slice.clj
  │  reader + macroexpander + analyzer + inliner   (real Clojure, pinned)
  ▼
tool/Analyze.java        resolved Expr tree -> JSON, with file:line and each call resolved
  ▼
gen.py                   one non-recursive Lean def per Clojure fn, a defunctionalized
  ▼                      dispatcher, closures with captured environments, and coverage
lean/Clj/Rt.lean         hand-modeled values and kernel
lean/GenTotal.lean       generated from the kernel example
lean/GenSet.lean         generated from clojure.set and its consumer
  ▼
lean/MainTotal.lean      the cases, run on the model and on real Clojure
lean/MainSet.lean
tests/diff.py            compares the two sides, line by line
```

### The front end is Clojure's compiler

`tool/Analyze.java` lives in package `clojure.lang` because `Compiler.Expr` and its subclasses are
package-private. It calls `Compiler.analyze(C.EVAL, form)` — the entry `Compiler.eval` uses — and
lowers the result to JSON. Clojure does the parts a translator would otherwise guess:

- macroexpansion and inlining (`->>`, `let`, `case`, `filter`, `+`);
- which function each call resolves to, and its arity;
- where the compiler kept a primitive type (`long`, `boolean`) and where it boxed;
- direct static calls (`clojure.lang.Numbers.add(long,long)`) versus `Var` calls;
- protocol cache lowering, source file and line.

For example:

```clojure
(let [x 1] (+ x 2))
```

is analyzed as a `LetExpr [long]` whose body is
`StaticMethodExpr [long] clojure.lang.Numbers.add(long,long)`, not as a call to `+`. That
resolution is the value of using the real analyzer. `defprotocol` and `defrecord` also work at
top level: their expansions (including a record's generated methods) are in the tree; a protocol
call's cache lookup is visible as `set!` on `.__methodImplCache`.

The tool is version-specific, like `cpp2lean`'s Clang front end: a Clojure change to
`Compiler.java` changes it.

## What the slices translate

| Construct | Lean |
|---|---|
| `defn`/`fn`, fixed arities (one wrapper per arity) | `fn_<id> : (Value → List Value → Run Value) → List Value → List Value → Run Value`; the wrapper matches `args.length`, unsupported arities are external |
| `fn` with captured locals | `Value.closure <id> [captured values]`; the generated fn reads its `env` |
| `if` | `if Clj.truthy t then ... else ...` |
| `do`, `let*` | nested Lean `do` / `let` |
| `Numbers.add/minus/multiply/inc/dec/lt/gt/lte/gte`, `Util.equiv`, `RT.count`, `RT/nth`, `RT/get` | checked kernel functions |
| `+ - * inc dec < > <= >= = count first second rest next conj nth seq cons reduce map filter every? contains? disj set get assoc dissoc keys vals merge select-keys apply reduce-kv` | kernel calls; the higher-order ones receive the dispatcher; maps, sets and keywords are callable as functions |
| vector/list/set/map literals, keywords, strings, longs, doubles, booleans, nil | `Clj.Value` |
| `loop`/`recur` | a `let rec` over fuel, closed over the enclosing env; method-level `recur` (as in `intersection`) gets the same treatment |
| transients (`transient`, `assoc!`, `persistent!`) | the same value: single-threaded, the observable map is what a transient builds |

`applyCore`/`call` are the only recursion: every generated body takes the dispatcher and fuel,
as in `cpp2lean`, so a definition can later be unfolded in a proof.

The kernel example, The kernel example, `examples/total.clj` (`tests/cases.edn`, 9 cases): `reduce` with `+` as a
value, an anonymous `map` lambda, `filter` with a predicate, `if`, `let`, vectors,
`first`/`second`; all 9 agree with real Clojure.

The first real consumer, `examples/set_slice.clj` over `examples/clojure_set.clj` (Clojure's own
`src/clj/clojure/set.clj` at the pinned commit, EPL 1.0, kept verbatim; `tests/cases_set.edn`,
28 cases): `union` at 0, 1 and 2 arities, `intersection` at 1 and 2, `difference` at 1 and 2,
`select`, `rename-keys`, `index`, `map-invert`, `join` at 2 and 3 arities, `subset?`,
`superset?`. It exercises sets and maps, captured closures (`difference`'s predicate captures
`s2`; `subset?`'s captures `set2`; `join`'s inner lambdas capture `idx`, `ks` and `x`), method
`recur` (`intersection` swaps its arguments), map-as-function (`idx` is a map called with a key),
`apply` (`rename-keys`), and transients (`map-invert`). All 28 agree with real Clojure, and the
selected defs have no external calls in `coverage-set.json`.

`gen.py --defs ...` selects the top-level defs to translate; the rest of `clojure.set` is left out
rather than translated with a guessed runtime.

## What is not translated yet

The back end refuses these with a line-numbered error; they are not silently approximated:

- rest parameters: a variadic method is skipped and its arities report `unsupported arity`
  (this is why `clojure.set/union` with 3+ sets and `difference` with 3+ are external);
- recursion between generated fns: a direct call cycle is rejected; `loop`/`recur` is the
  translated form of iteration;
- metadata (`with-meta`/`meta`), so `clojure.set/project` and `rename` are not selected;
- `try`/`catch`/`finally`, `throw`, `case`, `deftype`/`reify`/records as code;
- vars/namespaces as mutable state, dynamic binding, `set!`, `def` redefinition;
- protocols and multimethods as dispatch, atoms/refs/agents;
- interop, `eval`, reflection, I/O, time, randomness, concurrency;
- ratios, BigInt, BigDecimal, chars, UTF-16 string operations, regex.

`map` and `filter` are eager in the runtime. Values agree when the result is fully realized;
realization order, chunking and side effects are not modeled yet. The differential harness
compares values only; error class/text alignment is next.

A call the back end does not model becomes `Clj.external "<call>"`, recorded in
`lean/coverage-total.json` or `lean/coverage-set.json`; it stops that run with the call named.
The generator's own unsupported forms stop generation. That is the `cpp2lean` rule: an external
with no model stops the run.

## The reader

`lean/Clj/Reader.lean` is the first reader layer: `LispReader`'s form syntax over the existing
collections — whitespace and `;` comments, strings and their common escapes, longs, symbols,
keywords, characters, ratios, regex literals, lists, vectors, maps, sets, quote, deref, var
quote, `#_` discard and metadata — read from a string. `tests/reader_diff.py` runs a 32-form corpus through it and through
`clojure.lang.LispReader`, comparing `pr-str`/render output: all 32 agree.

Ten `LispReader` inner macro classes are translated mechanically by `java2lean/gen_multi.py`
(`WrappingReader`, `VectorReader`, `ListReader`, `MapReader`, `SetReader`, `VarReader`,
`UnreadableReader`, `UnmatchedDelimiterReader` and the stateful `StringReader`/`CommentReader`/
`MetaReader` models); `tests/reader_macros_diff.py` checks eight against the JVM and
`tests/reader_state_diff.py` checks the stateful string/comment/meta behavior on 10 cases
(escapes, unicode, octal, invalid escapes and EOF). `lean/Clj/ReaderIO.lean` models
`LineNumberingPushbackReader` read/unread, line/column, `_atLineStart`/`_prev` and capture;
`tests/reader_io_diff.py` agrees on 7 checks.

The remaining inner macros (`DispatchReader`, syntax quote, reader conditionals, namespaced
maps), regex matchers and a mechanical `PushbackReader` are still refused/next; the form layer
above them is modelled.

## The first theorems

`lean/Clj/Proofs.lean` starts the kernel's theorem track:

- `checked_in_range`: a long inside `[longMin, longMax]` returns `.ok`;
- `checked_overflow_low`: below `longMin`, `.error (.overflow ...)`;
- `i32_wrap_max`/`i32_wrap_min`: Java 32-bit wrapping at both ends;
- `murmur_zero`, `murmur_one`, `string_hash_abc`, `murmur_unencoded_a`: the hash primitives,
  kernel-checked.

Each theorem is checked by Lean's kernel (`decide`, not `native_decide`); `#print axioms`
shows only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`.

## Running it

Build Clojure master and the front end:

```sh
git clone https://github.com/clojure/clojure /tmp/clojure
cd /tmp/clojure && git checkout fa861c4ea728b99cdd8daee82de3ae7bb8dfea77
mvn -q -Plocal -Dmaven.test.skip=true package

# The jar does not bundle spec, which Clojure's boot requires.
export CLOJURE_CP="/tmp/clojure/target/classes:$HOME/.m2/repository/org/clojure/spec.alpha/0.6.249/spec.alpha-0.6.249.jar:$HOME/.m2/repository/org/clojure/core.specs.alpha/0.6.148-alpha12/core.specs.alpha-0.6.148-alpha12.jar"

cd workloads/clojure/clj2lean
tool/build.sh
tests/run.sh
```

`tests/run.sh` analyzes both slices, generates `lean/GenTotal.lean`/`GenSet.lean` and their
`Main` files, builds the Lean models, and compares each with real Clojure. The last two lines are
`all 9 cases agree` and `all 13 cases agree`.

To analyze another file:

```sh
tool/run.sh path/to/file.clj /tmp/file.json
python3 gen.py --ir /tmp/file.json --out lean --cases tests/cases.edn --name MySlice
```

`gen.py` writes `lean/coverage-<name>.json`: every top-level def, its file and line, its generated
id, and every call it left external.

## The trust boundary

The reader, macroexpander, analyzer, inliner and bytecode emitter of the JVM Clojure are the
oracle and are not modeled — as Clang's parser and Sema are for `clang-repl`. The translated
program is the expansion the real compiler produced. Two consequences, stated up front:

- a bug in macroexpansion is on both sides, so the differential harness cannot see it;
- the hand-written `Clj/Rt.lean` is the trusted runtime, not a proved one. It is validated by the
  differential cases now, and by a hand-vs-generated comparison later, as `cpp2lean` does for
  `Value`.

Kernel-checked theorems now cover the runtime laws (equality, collections, seqs, numbers),
translated Java methods, the class-file encoder, and the fuel-indexed analyzer's literal
fragment; see `lean/REPORT.md` for the module-by-module counts and the remaining gaps.

## Next

1. **Finish `clojure.set`:** rest parameters for the 3+ arities; metadata (`with-meta`/`meta`) for
   `project` and `rename`.
2. **`clojure.data/diff`** next: it exercises maps, sets, vectors and recursion, and is a pure,
   shipped namespace with crisp laws.
3. **Consumer contracts:** for each client call site, a contract with the doc sentence, the
   client witness, a Lean theorem and a real-Clojure test. Then the first five libs
   (`data.json`, `malli`, `reitit`, `compojure`, `honeysql`), chosen by pure-Clojure share;
   they are a contract corpus, not 50 separate ports.

See [../README.md](../README.md) for why the unit is a consumer slice and not a library.
