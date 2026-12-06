# cpp2lean: clang-repl's C++, translated to Lean

The hand replica (`../lean/ClangRepl`) is clang-repl rewritten in Lean by reading its source. This
is the other way: a tool that translates the C++ itself, mechanically, so that what is proved or
tested in Lean is about the code Clang compiles, not about a reading of it.

It translates all of clang-repl's own code (`clang/tools/clang-repl` and `clang/lib/Interpreter`
with its headers, at `llvmorg-23.1.0`) and every function of the C++ standard library and of
LLVM's ADT and Support headers that this code reaches: 4,946 functions, 274 of them clang-repl's,
3,148 from libstdc++ (GCC 15.2), 1,524 from LLVM's headers, about 100,000 lines of Lean. A second
slice, `GenJIT`, translates the ORC/LLJIT side of C98 (`LLJIT.cpp`, `Core.cpp`,
`ObjectLinkingLayer.cpp`, `IRCompileLayer.cpp`, with the ORC headers, release `-DNDEBUG`):
5,339 functions. Everything
else (Clang's parser, Sema, CodeGen, and LLVM's JITLink: compiled libraries, not headers) is
*external*: a call to it goes to a model given with the run, or stops the run.

## How

1. **Front end** (`tool/ir.cpp`, a Clang tool). It walks Clang's AST of each source, keeps the
   functions written in the interpreter's files, follows calls into the standard library's and
   LLVM's headers, and writes a resolved form (JSON). Clang decides everything a translator would
   otherwise guess: the function each call resolves to (mangled), every implicit conversion (as
   the cast Clang wrote), every field's byte offset and type's size, each base's offset, which
   temporaries need destroying and with what, the destructors CodeGen runs after a destructor's
   body, each polymorphic class's final overriders, which branch an `if constexpr` took.
2. **Back end** (`gen.py`). Each function becomes a Lean definition over the runtime: an lvalue
   evaluates to an address, a scalar prvalue to a value, an aggregate prvalue into a destination;
   locals, parameters and temporaries are blocks with lifetimes; `return`, `break`, `continue` are
   signals that run the destructors of the scopes they leave. No body is recursive: each takes the
   dispatcher (`call`) and fuel, and the dispatcher (`Gen/Run.lean`) recurses on fuel only, so
   every definition can be unfolded in a proof.
3. **Runtime** (`../lean/Cpp/Rt.lean`). One semantics for the subset of C++ used: values,
   CompCert-style memory (blocks of bytes; a pointer stored as fragments of itself), scopes and
   full expressions with their cleanups, loops with fuel, `switch` with fall-through, virtual calls
   through the dynamic class stored where the vtable pointer is.

What is not modeled: exceptions (a `try` block runs; a `throw` stops the run; LLVM is built
without them), threads (atomics are plain accesses), floating point beyond Lean's `Float`, and
anything the C++ leaves undefined beyond what the memory model catches (a read of a freed, null
or out-of-range block stops the run). File names in string literals (`__FILE__`) are normalized
to `llvm-project/...`, `LLVM-23.1.0-Linux-X64/...` and `libstdc++/...`.

## Checked against the hand replica

`../lean/Diff/Value.lean` runs every operation of the hand replica's `Value` machine on the
generated code of Value.cpp and Value.h, and compares the two after every operation: which slots
hold a value, `IsManuallyAlloc`, which storage each points to, each storage's `RefCnt`, which
storages are freed, every destructor call and the offset it runs at, and the use after free (a
fault in the generated code, an event in the hand replica, at the same operation). They agree on
all 168,420 sequences of up to four of the twenty operations searched, and on the first 1,000,000
of length five (`value-diff 4`, `value-diff 5`).

## Proved about the translated code

`../lean/Diff/Theorems.lean` proves the hand replica's concrete `Value` theorems again, about the
generated code, each by Lean's kernel evaluating it (`decide +kernel`; axioms `propext`,
`Classical.choice`, `Quot.sound`): an object destroyed once at offset 0; an empty class and a
canary-valued object never destroyed (C8, C9); two one-byte objects destroyed at offsets 0 and 4,
the second reading the canary's byte 45 (C10); a copy counting 2; a shared storage destroyed with
its last owner; move assignment, and self move assignment doing nothing; a self copy-assignment
reading the freed block (C12); and the state-for-state agreement on four sequences.

What is not proved: the agreement for every sequence (the hand replica's `refcount_sound`,
transferred). That is a simulation proof over the byte-level heap, the next step; the exhaustive
comparison above is the evidence for it so far.

## Corrections found while proving

The translated REPL reached its driver loop and exposed front-end/back-end corrections, now in
`gen.py` (and the runtime templates it emits):

- **Empty-class assignment.** Assigning an empty class (for example `std::allocator` in
  `__alloc_on_move`) was lowered to a one-byte `memcpy`, which overwrites the first byte of an
  enclosing object's pointer under the empty-base optimization. `gen.py` now emits a no-op for an
  empty record.
- **Named locals and `sret` as full-expression temporaries.** Clang's cleanup list contains a
  named local and the return object alongside real temporaries. Emitting `pushTemp` for them
  destroyed a `std::unique_ptr` before its first use and reset the line editor's
  `std::optional<std::string>` before the driver checked it. `gen.py` skips `pushTemp` for
  `l_*` locals and for `sret`; the scope/`pushCleanup` and the caller own those.
- **Trivial destructors.** The front end passes `unit` where a trivial destructor has no function;
  `callPtr` now treats that as a no-op instead of a fault.
- **Bitfields.** A `storeBits` may be the first write to an uninitialized byte; an `undef` byte
  now contributes zero bits instead of stopping the run.
- **By-reference structured bindings.** A `for (auto &[Name, Ptr] : map)` parent has `ref: true`;
  `var` returned before emitting the `bindings`, so the `Name`/`Ptr` holdings were used but never
  declared. It now emits them for reference parents too (found by the `GenJIT` slice).

`Gen/` is regenerated from the pinned source by the fixed translator (native Clang 23.1.0,
`--target=x86_64-unknown-linux-gnu` with libstdc++ 15.2); see the macOS recipe below.

Still open in the front end: static data that Clang does not put in an initializer expression is
handled for the constant families the REPL reaches (`std::integral_constant`'s values and the two
`npos` constants, in `CONST_INIT`); a general constant evaluator for every header `static
constexpr` is the next step.

## The driver loop slice

`extract-repl-loop.py` copies the actual `ClangRepl.cpp` driver loop (lines 373 and 375-422: the
`std::string Input;` declaration and the interactive `while (std::optional<std::string> Line =
LE.readLine())` loop) verbatim into `slices/ReplLoopSlice.cpp`; only the enclosing function
signature and a `return 0` are added. `extract-repl-loop.sh` translates that slice into
`../lean/GenReplLoop`. `Diff/ReplLoop.lean` runs the actual loop with explicit external models
for the line editor, the interpreter, and the libstdc++ `std::string`/`std::optional`
operations; `llvm::StringRef` itself is translated from LLVM's headers. The full `main` remains
an executable cross-check in `Diff/Driver.lean`, but its kernel reduction does not fit in
memory, so the function-level slice carries the driver proofs.

## The `ParseOrWrapTopLevelDecl` error slice

`slices/ParseOrWrapSlice.cpp` is the function-level slice of `IncrementalParser.cpp` 76-96: the
actual parse loop, the consumer-rejection return, and the `DiagnosticsEngine::hasErrorOccurred`
branch (with `CleanUpPTU` passed as the callback). `extract-parse-wrap.sh` translates it into
`../lean/GenParseWrap`; `Diff/ParseWrap.lean` proves the rejected input's error, the next input's
reset-and-error branch, and the successful control after the reset.

## The `Interpreter::Parse` error slice

`extract-interp-parse.py` copies `Interpreter.cpp:565-571` verbatim — the
`IncrParser->Parse(Code)` result check, the early error return, and the `RegisterPTU` call that
only runs on success — into `slices/InterpParseSlice.cpp`. `extract-interp-parse.sh` translates
it into `../lean/GenInterpParse`; `Diff/InterpParse.lean` proves on the generated code that a
failed incremental parse returns before `RegisterPTU` (with a successful control), and
`Diff/Seam.lean` uses it for C13/C14.

## The ORC/LLJIT slice (C98)

`extract-jit.sh` extracts the ORC side of C98: `LLJIT::addIRModule`, the `JITDylib` symbol
table/materialization core, `ObjectLinkingLayer`, and `IRCompileLayer`, with their ORC headers
(5,339 functions, release `-DNDEBUG`, 0 untranslated constructs). The real JITLink library is
translated separately by `extract-jitlink.sh` (see below); the old reduced
`reduced/JITLinkOneShot.cpp` model was removed when the C98 proof moved to the real
`linkPhase3` path. Regenerate the ORC Lean with:

    R=... S=... OUT=ir-jit ./extract-jit.sh
    python3 gen.py ir-jit/*.json --out ../lean/GenJIT --namespace GenJIT

`../lean/GenJIT` is the checked-in full slice (5,339 functions). The kernel proof uses
`GenJITCore`, the actual release `Core.cpp` `defineImpl` body translated with no header-follow
(214 functions; DenseMap/vector/Error methods external). The external calls are dispatched by
exact mangled names, which keeps the actual body kernel-reducible; `Diff/JitCore.lean`
proves it reaches no link call. The reduced `OrcDefine` source was removed.
`Diff/JitLinkReal.lean` kernel-proves the real `x86_64::applyFixup` Pointer64 write.

## The JITLink one-shot slice

`extract-jitlink.sh` translates the real JITLink source: `JITLink.cpp`, `JITLinkGeneric.cpp`,
`MachO_x86_64.cpp`, and `x86_64.cpp` with their JITLink headers, release `-DNDEBUG` (2,318
functions, 0 untranslated constructs). The generated `GenJITLink` contains the actual
`x86_64::applyFixup`, `MachOJITLinker_x86_64::fixUpBlocks`, `JITLinkerBase::linkPhase3`, and the
`JITLinker<MachOJITLinker_x86_64>::link` entry point. `Diff/JitLinkReal.lean` kernel-proves the
real `x86_64::applyFixup` Pointer64 write, and `Diff/JitLinkPhase3.lean` kernel-proves the real
`linkPhase3`/`fixUpBlocks` path applies it once and consumes the graph ownership.

## Running it

    R=/path/to/LLVM-23.1.0-Linux-X64 ./build-tool.sh          # the front end, against the release
    R=... S=/path/to/llvm-project OUT=ir ./extract.sh         # the resolved form of every source
    python3 gen.py ir/*.json --out ../lean/Gen                # the Lean
    cd ../lean && lake build Gen value-diff && .lake/build/bin/value-diff 4

On macOS there is no 23.1.0 release archive; build Clang 23.1.0 natively and use the build tree.
The extraction target is Linux x86_64 with libstdc++, so install a cross sysroot rather than using
Apple's libc++:

    brew install messense/macos-cross-toolchains/x86_64-unknown-linux-gnu
    TC=/opt/homebrew/Cellar/x86_64-unknown-linux-gnu/15.2.0/toolchain
    SYS=$TC/x86_64-unknown-linux-gnu/sysroot
    cmake -S llvm-project/llvm -B llvm-project/build -G Ninja \
      -DCMAKE_BUILD_TYPE=Release -DLLVM_ENABLE_PROJECTS=clang \
      -DLLVM_TARGETS_TO_BUILD=AArch64 -DLLVM_BUILD_LLVM_DYLIB=OFF \
      -DLLVM_INCLUDE_TESTS=OFF -DLLVM_INCLUDE_EXAMPLES=OFF
    ninja -C llvm-project/build clang clangTooling llvm-config
    R=llvm-project/build CXX=/usr/bin/clang++ \
      SYSTEM_LIBS="-L/opt/homebrew/lib -lz -lzstd -lcurses -lxml2" ./build-tool.sh
    R=llvm-project/build S=llvm-project OUT=ir \
      EXTRA_INC="--target=x86_64-unknown-linux-gnu --sysroot=$SYS \
        -I$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0 \
        -I$TC/x86_64-unknown-linux-gnu/include/c++/15.2.0/x86_64-unknown-linux-gnu \
        -Illvm-project/build/tools/clang/include -Illvm-project/clang/include \
        -Illvm-project/llvm/include -resource-dir $PWD/llvm-project/build/lib/clang/23 \
        -Wno-invalid-constexpr -Wno-unknown-attributes -Wno-deprecated-builtins" \
      ./extract.sh
    python3 gen.py ir/*.json --out ../lean/Gen

`../lean/Gen/coverage.json` lists every function: its file and lines, and any construct the
generator did not translate (none at this commit).

## Rule: generated code first

If a mechanism's source is in the translated slice, its function bodies are the `Gen`
definitions. Do not add a second hand model of that mechanism. Hand-written Lean is limited to
properties and harnesses, the C++ runtime (`Cpp/Rt.lean`), and explicit external stubs for calls
outside the slice. If a property needs a mechanism whose source is available but not yet
translated, add the source file/slice to `FILES`/`KEEP` and regenerate; do not hand-code it.
