# clj2lean — Lean 4 model of Clojure

This directory holds the Lean-side replica and its proofs. The project follows the same layout
as the other Lean workloads (`elle`, `flecs`, `clang-repl`): a README, a report, repros, and a
`results/` directory with the current gate output.

## Layout

| Path | Contents |
|---|---|
| `Clj/Rt.lean` | runtime values, equality, hash, strings, collections, seqs |
| `Clj/World.lean` | namespace/Var/root/dynamic-binding state |
| `Clj/Reader.lean`, `Clj/ReaderIO.lean` | reader forms and PushbackReader state |
| `Clj/CompilerState.lean` | analyzer state, local frames, ASM/class recording |
| `Clj/ExprEval.lean` | analyzer-AST executor over explicit local frames |
| `CompilerAnalyzeGen.lean` | mechanically generated analyzer/evaluator/emit |
| `Clj/Bytecode.lean` | real class-file encoder, literal/function/ObjExpr classes |
| `Clj/Classfile.lean` | general constant-pool and field/method assembler |
| `Clj/DynamicClassLoader.lean` | modeled class loader |
| `Clj/*Proofs.lean`, `Clj/Proofs.lean` | kernel-checked laws |
| `Main*.lean` | differentials and JVM-facing model runners |
| `tests/` (parent) | JVM and Python differential gates |

## REPL examples

`examples/repl.sh` starts the pinned real Clojure REPL; paste the snippets in
`examples/README.md`, or run `examples/runtime.clj`, `reader.clj` and `compiler.clj` directly.
These are ordinary Clojure scripts, not Lean model calls.

## Gates

```sh
CLOJURE_CP=... ../tests/run.sh
```

Reports analyzer, reader, bytecode, runtime and classloader results. See `REPROS.md` for each
individual command and `REPORT.md` for what is translated, what was found broken, and what
remains.

## Proofs

Every theorem is kernel-checked; `#print axioms` appears next to each. The accepted axioms are
`propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `axiom`, and `native_decide`
are forbidden.

```sh
lake build Clj
lake build Clj.BytecodeProofs
lake build Clj.ClojureProofs
```
