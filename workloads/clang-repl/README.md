# clang-repl

clang-repl, llvm-project's C++ interpreter (`clang/tools/clang-repl` over `clang/lib/Interpreter`),
at `llvmorg-23.1.0`, the Clang jank pins.

- [lean/](lean/README.md): the Lean replica, its proofs and searches (round 1:
  [REPORT.md](lean/REPORT.md), findings in [REPROS.md](lean/REPROS.md)).
- [tests/](tests/README.md): every prediction as a test of the real clang-repl, with its control,
  and the runs on the 23.1.0 release (`tests/results/`).
