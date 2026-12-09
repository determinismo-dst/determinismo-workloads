# clj2lean: a Clojure project's code, translated to Lean

The translator a Clojure project goes through to be searched and proved about in Lean: the real
Clojure compiler reads, macroexpands and analyzes the code, and `gen.py` lowers the analyzed tree
to Lean over the hand-written runtime (`lean/Clj/Rt.lean`). Everything the runtime does not model
is a generation error or an explicit `Clj.external` that stops the run; nothing is guessed. What
the project calls (the runtime, core.async, ...) is modeled by hand from Clojure's source
([../PLAN.md](../PLAN.md)); only the project's own code is translated.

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
lean/Clj/Rt.lean         hand-modeled values and kernel; programs with effects (Prog)
lean/Clj/Sched.lean      the world effects run in: threads, atoms, futures, promises
lean/GenTotal.lean       generated from the kernel example
lean/GenSet.lean         generated from clojure.set and its consumer
lean/GenConc.lean        generated from examples/conc.clj (threads and atoms)
  ▼
lean/MainTotal.lean      the cases, run on the model and on real Clojure
lean/MainSet.lean
lean/MainConc.lean       how each world every interleaving reaches ends, per concurrent case
tests/diff.py            compares the two sides, line by line
tests/conc_diff.py       every result real Clojure gives must be one of the model's
lean/ConcTheorems.lean   theorems over the translated code, for every schedule
```

### Programs, effects and the world

A translated function is a program (`Clj.Prog`, the monad `M`): it finishes with a value, fails
with an error, or asks for an effect (`Clj.Eff`) and continues with the answer. Pure kernel
functions are unchanged (`Run`, lifted), so their theorems stand. The effects so far: `atom`,
`deref`, `swap!` (Atom.swap's read, apply, compare-and-set loop), `reset!`, `compare-and-set!`,
`future-call` (so `future`), `promise`, `deliver`, the STM's `ref`, `dosync`
(`LockingTransaction.runInTransaction`), `alter`, `commute`, `ensure`, `ref-set`, and core.async's
`chan` (with fixed, dropping, sliding and promise buffers), `promise-chan`, `>!!`, `<!!`,
`offer!`, `poll!`, `close!`, `alts!!`, `thread-call` (so `thread`), and `go` with `<!`, `>!`,
`alts!`. Not yet: transducers on channels, `put!`/`take!` with callbacks, `timeout`, `mult`,
`pub`, `pipeline`.

`go` builds an ioc state machine; the translator does not translate it. `tool/analyze.clj`
expands `go` to `(thread-call (fn [] body) :clj2lean/go)` while analyzing, and a go block is a
thread whose `<!`, `>!` and `alts!` (directly in its body, as `go` requires) park: the op's
handler keeps the block's frames, and its callback resumes them on a new thread, as
`run-state-machine-wrapped` does on a dispatch thread. The pool's size is not modeled. The JVM
side runs the real `go`.

`Clj/Sched.lean` is the world that answers them: threads, atoms (a value and a version, the
version standing for the object `AtomicReference` compares), futures (a thread each), promises,
and refs with the STM of `LockingTransaction.java` (1.12.3): read points, each attempt's `Info`,
history rings, read and write locks, `tinfo`, barging, the commit's lock and write steps, and
retries, as `workloads/clojure/stm` models them; and core.async 1.9.865's `ManyToManyChannel`:
its buffer, pending puts and takes, each `put!`, `take!` and `close!` one step under the
channel's mutex as `impl/channels.clj` does them, handlers (`fn-handler`, the alts flag) whose
callbacks deliver the promise the blocked thread waits on, and `alts!!` one port a step in each
order `random-array` can pick; and a heap: objects with identity, mutable fields, array elements
and a re-entrant monitor, each access one step (a reference is `.jobj cls [("@", addr)]`, equal
to another exactly when it is the same object). Threads take turns at effects in any order; a
thread waiting on an unfinished future, an undelivered promise, a ref's lock, a channel or a
monitor cannot step.

The world is data: a thread is a stack of calls, each a function, its arguments and the answers
its effects got so far, its program the call replayed with them. So `W.space` lists every world
a program can reach (two schedules reaching the same world count once), and
`W.checkAll_sound` turns a check that the list is closed under steps, and that a property holds
wherever no thread can step, into a theorem about every run. `W.endsWith_sound` turns one run
found by `W.findEnd` into a theorem that some schedule ends that way.

`examples/conc.clj`, translated, gives in `ConcTheorems.lean` (`decide +kernel`; axioms
`propext`, `Classical.choice`, `Quot.sound`):

- `atomic_incs_two`: two threads each `(swap! a inc)`: every schedule returns 2;
- `racy_incs_can_lose` and `racy_incs_one_or_two`: two threads each `(reset! a (inc @a))`: some
  schedule returns 1 (a lost update), and every one returns 1 or 2;
- `handoff_42`: a future delivers 42 to a promise the caller waits on: every schedule returns 42
  and none deadlocks;
- `transfer_total_ten`: a future moves 3 from ref `a` to ref `b` in a transaction while the
  caller sums both in one: every schedule gives 10 (293 worlds);
- `commute_view_not_snapshot`: a future increments `a` and `b` together; the caller reads `a`,
  then `(commute b inc)`: some schedule gives `[0 1]`, `b` newer than `a` (S1 in
  [../REPROS.md](../REPROS.md), here through translated code);
- `commute_view_fixed`: with S1's fix every schedule gives `[0 0]` or `[1 1]`, unless a
  transaction gave up after its attempts ran out;
- `pingpong_one_two`, `closed_drain`: a `thread` putting 1 and 2 on an unbuffered channel the
  caller takes from gives `[1 2]`; a closed channel gives its values, then `nil`;
- `alts_closed_put_loses`: `b` closed, a future puts 42 on `a` while the caller runs
  `(alts!! [a [b :x]] :priority true)`: some schedule gives the put `true`, the `alts!!`
  `[false b]`, and 42 in no channel (A1 in [../REPROS.md](../REPROS.md), here through translated
  code); `alts_closed_put_fixed`: with A1's fix, every schedule has 42 taken by the `alts!!` or
  left in `a`;
- `go_pingpong_one_two`, `go_value_21`: a go block's puts and takes park and resume;
- `go_alts_runs_twice`: the same race with `alts!` in a go block runs the code after it twice,
  once with 42 and once with `false` (A1's third consequence); `go_alts_once_fixed`: once with
  the fix;
- `shared_lazy_runs_once`: the caller and a future take the first of one lazy seq whose body
  counts its runs: in every schedule it runs once (LazySeq realizes under its lock and keeps its
  value, on the heap; 89 worlds).

Schedules are untimed, so one can starve a transaction that Java's `blockAndBail` would wait
100 ms for, time after time, until it reaches the retry limit (3 attempts here, 10,000 in Java;
`conc-model attempts N` changes it). Those ends are in the model at any bound and not seen on the
JVM. `conc-model fix` runs with S1's and A1's fixes.

On the JVM (`tests/conc_diff.py`, 2,000 runs per case) every result is one of the model's. The
races show up only in some runs: `[0 1]` from `commute-view` came up in a run of 20,000, and the
lost update in CI runs, and A1's `[false false true nil]` in a run of 5,000 here;
`core.async/tests/alts_race.clj` widens A1's window with empty channels between the two ports.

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
| `& rest` | the args past the required ones as a seq, `nil` when none (`difference` with 3+ sets) |
| recursion through vars | a call to a fn defined later (itself, or a cycle such as `even?`/`odd?` through `declare`) goes through `call` with its fuel; other calls are direct |
| a form that cannot be translated | that method fails with `unsupported: ...` when called, recorded in the coverage file; the namespace still translates |
| transients (`transient`, `assoc!`, `persistent!`) | the same value: single-threaded, the observable map is what a transient builds |

`applyCore`/`call` are the only recursion: every generated body takes the dispatcher and fuel,
as in `cpp2lean`, so a definition can later be unfolded in a proof.

The kernel example, `examples/total.clj` (`tests/cases.edn`, 9 cases): `reduce` with `+` as a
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

Control forms, `examples/ctl.clj` (`tests/cases_ctl.edn`, 7 cases): keyword lookup `(:k m)`,
`case` (each checked test compared with `=`; a colliding hash bucket, whose `condp` ends in the
default, stands last), `try`/`catch`/`finally` and `throw` (`Clj.tryV` over programs, so a
`finally` runs on an effect's path too), `ex-info`, `ex-data`, `ex-message`, `ex-cause`. A thrown
exception is a value with its class; the runtime's own errors are thrown as Java's classes
(`ArithmeticException`, `ArityException`, ...), the model's limits are never caught, and a
`catch` narrower than `RuntimeException` of an error whose Java class the runtime does not track
says so. A future's exception comes out of `deref` as an `ExecutionException` with it as the
cause, as `FutureTask.get` does. All 7 agree with real Clojure; an uncaught exception prints as
its class on both sides.

Protocols and types, `examples/types.clj` (`tests/cases_types.edn`, 8 cases): `defprotocol`,
`defrecord`, `deftype`, `extend-protocol` (on `Long` and `nil`), `reify` closing over a local,
`->R`, `map->R`, `(.-f x)`, `(.f x)`, `instance?`, and recursion through a protocol over a tree.
The analyzer lowers `deftype*`/`reify*` with their fields, interfaces and methods (each with the
interfaces that declare it), protocol method vars with their protocol, and class constants; the
driver evaluates each form so a record's expansion finds its protocol. A type's methods for a
protocol become fns of `this` and the params, its fields bound from `this`; a reify's instance
holds its methods' closures, so it keeps what they close over. Each protocol method is a
generated dispatcher (`Clj.protoDispatch`): the reify's own method, else the first class in the
value's chain (its class, supers, interfaces, `Object`; `nil`) with an inline or `extend`
implementation, else the `IllegalArgumentException` Clojure throws. Calls go through `call`, so
recursion through a protocol needs no ordering. A record is its fields, `__meta` and `__extmap`;
`get`, keyword lookup and `=` treat it as defrecord's methods do, and it prints as `#ns.R{...}`;
defrecord's generated map methods are not translated. All 8 agree with real Clojure.

Lazy seqs and clojure.core from its source, `examples/lazy.clj` (`tests/cases_lazy.edn`, 4
cases): `map`, `filter`, `remove`, `take`, `drop`, `take-while`, `drop-while`, `concat`, `keep`,
`iterate`, `repeat`, `range`, `even?`, `odd?` and the rest they use are translated from
`examples/clojure_core.clj` (the pinned commit's `src/clj/clojure/core.clj`, EPL 1.0, verbatim),
selected by `gen.py --closure`: the defs the selected ones use that the runtime does not model by
hand, transitively (`clojure.core/map` and `filter` are selected explicitly, over the hand-written
eager kernels). Of core.clj's 561 fn defs, 556 analyze with no unsupported node (`set!`,
`letfn`, `locking` remain); what is left to model is the Java underneath them.

The runtime's lazy layer: a `LazySeq` is its fn, called when the seq is asked for; a `Cons` is a
first and a rest that may be lazy; `seq`, `first`, `rest`, `next`, `cons`, `nth` and `=` are
lazy-aware (`RT.seq`, `RT.more`, ...). Kernels that take a whole collection see a lazy seq's
spine realized; `=` and printing realize all the way down. `Iterate`, `Repeat` and an endless
`range` are lazy seqs built from the runtime's own steps. `(first (map inc (range)))`,
`(take 4 (filter even? (range)))`, `(nth (iterate #(* 2 %) 1) 10)` and `(take 3 (drop 5
(range)))` agree with real Clojure. A `LazySeq` is a heap object realized as `LazySeq.java`
does it (`force`, `sval`, `unwrap`, `realize` under its lock, the value kept): walking a lazy seq
twice runs its fn once per element (`realized-once`). `identical?` compares heap references by
address, and is decidable without the heap for `nil`, booleans, keywords and cached longs;
`(Object.)` and `volatile!` are heap objects. A difference, by design for now: seqs are never
chunked, so `(map f v)` over a vector realizes one element at a time where the JVM realizes up to
32 (`laziness` uses a list).

`TypesTheorems.lean` holds for every input, not on cases: `(area n)` is `n` for every long,
`(area nil)` is 0, `(scale nil k)` is nil for every `k`, `(area s)` throws
`IllegalArgumentException` for every string; `(scale n k)` on longs is the product when it fits
and an overflow when it is above. Lean unfolds the dispatcher, the class chain and the
implementation; the overflow cases use `checked_in_range`.

Clojure over translated Java, `examples/bclj.clj` (`tests/cases_bclj.edn`, 8 cases):
bifurcan-clj's map, list and set wrappers (aphyr/bifurcan-clj, `fd9185f`) and `clojure.datafy`
from their source, running on bifurcan as `java2lean` translates it (`lean/JGenBifurcan.lean`).
`gen.py --java lean/link-bifurcan.json` links the two: java2lean writes the table (classes,
supertypes, statics, method ids from `--id-base 1000000`), a `.method` call with the analyzer's
erased signature becomes a virtual call on the translated object, static calls, fields and `new`
go to their ids, protocols extended to Java interfaces dispatch over the object's supertypes,
and the Java side calls Clojure fns, `reify`s and deftypes back through its foreign calls. All 8
agree with real Clojure on the same bifurcan commit.

jepsen.history.core's collections, `examples/hcore.clj` (`tests/cases_hcore.edn`, 25 cases):
deftypes the runtime calls through their interfaces. A deftype's instance is a heap object (its
reference marked as a deftype's, `Clj.newTypeObj`); `count`, `nth`, `get`, `seq`, `reduce`,
`conj`, `peek`, `=`, `instance?`, invoking it and protocol dispatch ask the generated tables for
its supertypes (the analyzer's, transitively: potemkin's `def-abstract-type` included) and its
methods (fn ids 95 and 96), and a method that an interface it declares needs and it does not
define is the JVM's `AbstractMethodError`. That is H1 in `../REPROS.md`: `SoftVector` declares
`IReduce` but no `IReduceInit` reduce. The slice is translated twice, as released and with
`tests/history_fix.patch`; all 25 agree with real Clojure on each.

jepsen.history.task, `examples/htask.clj` (`tests/cases_htask.edn`, 10 cases): tasks and the
task executor's state, linked to translated bifurcan as the bifurcan-clj slice is. `Task` and
`Catch` are deftypes with mutable fields: such a field is read from the instance where it is used
and `set!` writes it; `deref`, `realized?` and `hash` ask a deftype's `IDeref`, `IPending` and
`hashCode`. The state is a record (`assoc` on its fields); bifurcan's `DirectedGraph` and `Set`
hash and compare tasks through their `hashCode` and `equals`, Java calling Clojure. Fields the
compiler names the JVM's way (`next_task_id`) are the record's own; fns a macro's expansion defines
inside a top-level form (potemkin's `definterface+`) are found by `--closure`. Tasks are run by
hand here; all 10 agree with real Clojure.

jepsen.history.task's executor, `examples/hexec.clj` (`tests/cases_hexec.edn`, 3 cases): a task
submitted to `t/executor` runs on a `ThreadPoolExecutor`'s worker thread, which takes it from the
`StateQueue` (a deftype `BlockingQueue` over the executor's state atom) under a `ReentrantLock`
and its `Condition`. These JDK classes are modeled by hand from JDK 21's source (`Clj/Rt.lean`):
the pool's `execute`, `addWorker`, `runWorker`, `getTask` and `processWorkerExit` with its worker
count in an atomic integer, workers as world threads; a lock's monitor; a condition's waiters as
heap flags; a timed wait that may time out at any point (no clock). The world runs these
`--atomic-heap`: threads switch only at synchronization actions (locks, monitors, atoms,
promises, threads, compare-and-set, volatiles, a class's first use), each thread's plain heap
accesses running on with it, and each thread allocating from addresses of its own, so that the
interleaving does not decide where an object lives. Every execution of a data-race-free program
is one of these; data races are not explored. `--timeouts 1` lets one timed wait time out in a
run. A single task, returning or throwing, gives its result in every such run (106 worlds each);
a task and one depending on it, submitted in one transaction, give the dependent's result in
every run (14,126 worlds; 2,029 without the timeout). Independently submitted tasks reach tens
of thousands of worlds, which partial-order reduction is next for. The compiled explorer does
not replay a thread's history at each step: `Frame.prog`'s implementation keeps each frame's
program by its answers list and extends it by the newest answer (the kernel reduces the
definition).

## What is not translated yet

The back end refuses these with a line-numbered error; they are not silently approximated:

- metadata (`with-meta`/`meta`), so `clojure.set/project` and `rename` are not selected;
- `extend` at run time (only top-level `extend`, `extend-type` and `extend-protocol` are
  collected), defrecord's map methods beyond `get`/keyword lookup/`=` (`assoc`, `dissoc`,
  `count`, `seq` on records), `set!` of anything but a deftype's mutable field, multimethods;
- vars/namespaces as mutable state, dynamic binding, `set!`, `def` redefinition;
- agents (atoms, futures, promises, refs and channels are effects, above);
- atoms' validators and watches, `future-cancel`, `deref` with a timeout, the executor's limit;
- interop with Java that is neither translated (`--java`) nor modeled in `Clj/Jdk.lean`, `eval`,
  reflection, I/O, time, randomness;
- ratios, BigInt, BigDecimal, chars, UTF-16 string operations, regex.

`map` and `filter` are eager in the runtime. Values agree when the result is fully realized;
realization order, chunking and side effects are not modeled yet. The differential harness
compares values and, for an uncaught exception, its class.

## The reader

`lean/Clj/Reader.lean` is a model of `clojure.lang.LispReader` at the form level, compared with it
on `tests/reader_corpus.txt` (`tests/reader_diff.py`); `lean/Clj/ReaderIO.lean` models a failing
read (the stream is not advanced, `tests/reader_io_diff.py`); `tests/reader_state_diff.py` checks
the reader's state across reads.

## Running it

See [../README.md](../README.md): `tests/run.sh` analyzes both slices, regenerates
`lean/GenTotal.lean`, `lean/GenSet.lean` and their `Main` files, builds the Lean side, and
compares the slices and the reader models with real Clojure. CI also checks that the regenerated
files are the committed ones.

To translate another file:

```sh
tool/run.sh path/to/file.clj /tmp/file.json
python3 gen.py --ir /tmp/file.json --out lean --cases tests/cases.edn --name MySlice
```

`gen.py` writes `lean/coverage-<name>.json`: every top-level def, its file and line, its generated
id, and every call it left external.

## The trust boundary

Clojure's reader, macroexpander and analyzer are the front end and are not modeled, as Clang's
parser and Sema are for clang-repl: a bug in macroexpansion is on both sides of a comparison. The
runtime `lean/Clj/Rt.lean` is trusted, checked by the comparisons with real Clojure; its review
against the source, and the models of the rest of what projects call, are the plan's next steps.
