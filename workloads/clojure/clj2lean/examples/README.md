# Clojure REPL examples

Start a real Clojure REPL on the pinned tree:

```sh
export CLOJURE_HOME=/Users/pfeodrippe/dev/clojure
./examples/repl.sh
```

Then paste any snippet below. The same files are ordinary Clojure scripts:

```sh
./examples/repl.sh examples/runtime.clj
./examples/repl.sh examples/reader.clj
./examples/repl.sh examples/compiler.clj
```

## Runtime / strings / collections

```clojure
(count "😀")                 ; 2 (UTF-16 code units)
(first "ab")                 ; \a
(rest "ab")                  ; (\b)
(get "ab" 0)                 ; \a
(assoc [10 20] 0 99)         ; [99 20]
(assoc [10 20] 2 30)         ; [10 20 30]
(get '(10 20) 0)             ; nil
(conj {:a 1} (first {:b 2})) ; {:a 1, :b 2}
(keys {})                    ; nil
(get (first {:a 1}) 0)       ; :a
```

## Hash values

```clojure
(hash 42)        ; 1871679806
(hash "abc")     ; 74834163
(hash :a)        ; -2123407586
(hash 'a)        ; -482876059
(hash [1 2])     ; 156247261
(hash {:a 1})    ; 1772842048
(hash #{1 2})    ; 460223544
(hash 1.5)       ; 1073217536
```

## Dynamic bindings

```clojure
(def ^:dynamic *x* 1)
(binding [*x* 2] *x*)        ; 2
*x*                          ; 1
@(future (binding [*x* 3] *x*)) ; 3
```

## Reader

```clojure
(read-string "(+ 1 2)")      ; (+ 1 2)
(read-string "[1 {:a 2}]")   ; [1 {:a 2}]
(read-string "\\a")          ; \a
(read-string "#_ignored 42") ; 42
```

## Compiler

```clojure
(eval '(+ 1 2))              ; 3
((fn* [] 42))                ; 42
((fn* [x] x) 7)              ; 7
(let* [x 1] (if x 2 3))      ; 2
(macroexpand '(when true 1)) ; (if true (do 1))
```

## Bytecode / class file

The Lean encoder and its JVM gate live in `../tests/bytecode_diff.py`; run it with:

```sh
python3 tests/bytecode_diff.py
```

It loads the Lean-produced bytes with `java BytecodeRun` and prints the invoked values.
