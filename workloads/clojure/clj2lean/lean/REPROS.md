# Clojure repros

These are **real-Clojure** repros first. Every behavioural gate runs the pinned Clojure JVM and
compares it with the Lean replica; the Lean model is never the oracle. Commands run from
`workloads/clojure/clj2lean` unless noted.

## Setup

```sh
export CLOJURE_HOME=/Users/pfeodrippe/dev/clojure
export CLOJURE_CP="$CLOJURE_HOME/target/classes:$HOME/.m2/repository/org/clojure/spec.alpha/0.6.249/spec.alpha-0.6.249.jar:$HOME/.m2/repository/org/clojure/core.specs.alpha/0.6.148-alpha12/core.specs.alpha-0.6.148-alpha12.jar"
```

`tests/*_diff.py` launch `java -cp "$CLOJURE_CP" clojure.main` / the JVM compiler and compare its
output with the Lean executable. The commands below show the real side directly.

## Direct REPL

```sh
export CLOJURE_HOME=/Users/pfeodrippe/dev/clojure
./examples/repl.sh
./examples/repl.sh examples/runtime.clj
./examples/repl.sh examples/reader.clj
./examples/repl.sh examples/compiler.clj
```

`examples/README.md` has copy-paste snippets for the runtime, hash, binding, reader and compiler
cases.

## Full suite against the real JVM

```sh
tests/run.sh
```

Expected tail:

```
all 9 cases agree
all 28 cases agree
reader: all 32 cases agree
reader-macros: all 8 cases agree
reader-io: all 7 cases agree
reader-state: all 10 cases agree
compiler-analyzer: all 15 cases agree
compiler-analyze: all 85 cases agree
compiler-state: all 10 checks agree
bytecode: all 17 classes ran on the JVM
runtime: all 54 cases agree
classloader: loaded clj/lean/Probe bytes=479 classes=1
```

## Real Clojure repros

### UTF-16 strings and seqs

```sh
java -cp "$CLOJURE_CP" clojure.main -e \
  '(prn (count "😀")) (prn (first "ab")) (prn (rest "ab")) (prn (get "ab" 0))'
```

Real Clojure prints:

```
2
\a
(\b)
\a
```

The Lean side is checked by `python3 tests/runtime_diff.py`, which runs the same expressions on
both sides.

### Collections and MapEntry

```sh
java -cp "$CLOJURE_CP" clojure.main -e \
  '(prn (assoc [10 20] 0 99)) (prn (assoc [10 20] 2 30)) \
   (prn (get (list 10 20) 0)) (prn (conj {:a 1} (first {:b 2}))) \
   (prn (keys {})) (prn (get (first {:a 1}) 0))'
```

Real Clojure prints:

```
[99 20]
[10 20 30]
nil
{:a 1, :b 2}
nil
:a
```

`tests/runtime_diff.py` (54 cases) checks the Lean model against exactly this JVM.

### `hash` / `hasheq`

```sh
java -cp "$CLOJURE_CP" clojure.main -e \
  '(prn (hash 42)) (prn (hash "abc")) (prn (hash :a)) (prn (hash (symbol "a"))) \
   (prn (hash [1 2])) (prn (hash (list 1 2))) (prn (hash {:a 1})) \
   (prn (hash #{1 2})) (prn (hash 1.5))'
```

Real Clojure prints:

```
1871679806
74834163
-2123407586
-482876059
156247261
156247261
1772842048
460223544
1073217536
```

`tests/runtime_diff.py` compares these with `Clj.hashV`; this is the gate that caught the old
Java-hash/xor model.

### Dynamic bindings are thread-local

```sh
java -cp "$CLOJURE_CP" clojure.main -e \
  '(def ^:dynamic *x* 1) \
   (prn (binding [*x* 2] *x*) *x*) \
   (prn (future (binding [*x* 3] *x*)))'
```

Real Clojure prints `2 1` and a future resolving to `3`; the current-thread value remains `1`.
The thread-indexed model and its 14 isolation/fault laws are in `Clj/ConcurrentProofs.lean`.

### Reader forms

```sh
java -cp "$CLOJURE_CP" clojure.main -e \
  '(prn (read-string "(+ 1 2)")) (prn (read-string "[1 {:a 2}]")) \
   (prn (read-string "\\a")) (prn (read-string "#_ignored 42"))'
```

`tests/reader_diff.py`, `reader_macros_diff.py`, `reader_io_diff.py` and `reader_state_diff.py`
run the real reader for their 32/8/7/10 cases and compare the Lean reader.

### Analyzer / compiler

```sh
java -cp "$CLOJURE_CP:tests/classes" clojure.lang.CompilerAnalyzeRun
```

This is the JVM side of `tests/compiler_analyze_diff.py` (85 cases): it analyzes and evaluates
forms with the real `Compiler`, and for `objexpr-structure` compiles a minimal `ObjExpr` and reads
the resulting class back with ASM `ClassReader`. The Python script runs it and the translated
Lean analyzer and requires identical lines.

### Bytecode

```sh
python3 tests/bytecode_diff.py
```

The Lean encoder writes class bytes; `BytecodeRun` loads them on the real JVM and invokes them
(17 classes, including `2^32`, emoji/NUL strings, an identity function, and the recorded
`ObjExpr` constructor/`meta`/`withMeta`/`<clinit>` methods).

### Modeled class loading

```sh
python3 tests/classloader_check.py
```

This checks `Clj.DynamicClassLoader` caches the bytes produced from translated `ObjExpr.compile`
(`loaded clj/lean/Probe bytes=479 classes=1`). The same bytes are loaded by the JVM in
`tests/bytecode_diff.py`; the JVM-side `DynamicClassLoader` itself is not yet modeled.

## Proof gates (Lean only — these are not language behaviour)

```sh
cd lean
lake build Clj
lake build Clj.BytecodeProofs
lake build Clj.DynamicClassLoader
lake build Clj.ClojureProofs
```

Axiom check for a theorem:

```sh
cat > /tmp/Axioms.lean <<'EOF'
import Clj
open Clj
#print axioms pushThread_commute
#print axioms objExprClassBytesFromCalls_magic
#print axioms defineClass_find
EOF
LEAN_PATH=.lake/build/lib/lean lean /tmp/Axioms.lean
```

The accepted axioms are `propext`, `Classical.choice`, `Quot.sound`. Search for placeholders:

```sh
grep -rn "sorry\|admit\|native_decide" Clj/*.lean
```

## Source layout

- runtime and proofs: `lean/Clj/`
- generated analyzer/evaluator/emit: `lean/CompilerAnalyzeGen.lean`
- mechanical Java→Lean generator: `../java2lean/gen_multi.py`
- JVM differential runners: `tests/`
