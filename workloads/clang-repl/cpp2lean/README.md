# cpp2lean: clang-repl's C++, translated to Lean

The hand replica (`../lean/ClangRepl`) is clang-repl rewritten in Lean by reading its source. This
is the other way: a tool that translates the C++ itself, mechanically, so that what is proved or
tested in Lean is about the code Clang compiles, not about a reading of it.

It translates all of clang-repl's own code (`clang/tools/clang-repl` and `clang/lib/Interpreter`
with its headers, at `llvmorg-23.1.0`) and every function of the C++ standard library and of
LLVM's ADT and Support headers that this code reaches: 4,891 functions, 274 of them clang-repl's,
3,093 from libstdc++, 1,524 from LLVM's headers, about 100,000 lines of Lean. Everything else
(Clang's parser, Sema, CodeGen, LLVM's JIT: compiled libraries, not headers) is *external*: a call
to it goes to a model given with the run, or stops the run.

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
   signals that run the destructors of the scopes they leave. A function-local `static` is the
   global its mangled name (`_ZZ<function>E<length><name>`) names, so its declaration and every
   use reach one object. No body is recursive: each takes the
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

`Diff.Sim.refines` (`../lean/Diff/RefineMain.lean`) proves the agreement for every sequence: for
every sequence of operations a C++ program can do (no self copy-assignment, sizes in range,
constructed bytes inside the payload), on any number of slots below 2^31 and with fuel enough for
the destructor loops, the generated code agrees with the hand replica after every operation and
never faults. So the hand replica's `refcount_sound` holds of the generated code. The proof runs
the generated Lean symbolically, one function at a time (`Diff/Exec.lean`, `Diff/Specs.lean`:
`Release` in each of its four cases, `Retain`, `CreatePayload`, the accessors), and keeps one
relation between the two states (`Diff.Sim.R`: each slot's object and each storage's header and
payload, byte for byte where the code reads them; `Diff/Refine*.lean`).

## Running it

    R=/path/to/LLVM-23.1.0-Linux-X64 ./build-tool.sh          # the front end, against the release
    R=... S=/path/to/llvm-project OUT=ir ./extract.sh         # the resolved form of every source
    python3 gen.py ir/*.json --out ../lean/Gen                # the Lean
    cd ../lean && lake build Gen value-diff && .lake/build/bin/value-diff 4

`../lean/Gen/coverage.json` lists every function: its file and lines, and any construct the
generator did not translate (none at this commit).
