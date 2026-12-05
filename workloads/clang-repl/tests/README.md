# Tests of the real clang-repl

`cases.py` has one case per prediction of the replica: the lines piped to clang-repl, the
documented result asserted, and a control that must pass. `run.py` runs them.
`results/clang-repl-23.1.0-macos.json` is a native 23.1.0 source build on macOS arm64 (the
`long-double-integral` case is not reproduced there: arm64 `long double` is 64-bit):

    python3 run.py /path/to/bin/clang-repl [case ...]

A case is CONFIRMED when the documented result is not seen and its control passes, NOT REPRODUCED
when the documented result is seen, CONTROL FAILED when the control does not pass. The results go
to `results.json`; the run on the 23.1.0 release is `results/clang-repl-23.1.0.json`.

`self_assign.cpp` tests `clang::Value`'s copy assignment through the library. Against a release's
static libraries (`R` the unpacked release; Polly's archives are not in the release, so
`polly_stub.cpp` registers nothing in its place; `-rdynamic` lets the JIT find the value-printing
runtime):

    $R/bin/clang++ -std=c++17 -fno-rtti -rdynamic -I$R/include self_assign.cpp polly_stub.cpp \
      -o $R/bin/self_assign -Wl,--start-group $R/lib/libclang[A-Z]*.a $R/lib/libLLVM*.a \
      -Wl,--end-group -lz -lzstd -lpthread -ldl -lrt -lm   # or libzstd.so.1 by path
    valgrind $R/bin/self_assign                  # the self-assignment
    SELF_ASSIGN=0 valgrind $R/bin/self_assign    # the control

(The binary goes in `$R/bin` so the interpreter finds `$R/lib/clang/23/include`.) The run on
23.1.0 is `results/self_assign.txt`.
