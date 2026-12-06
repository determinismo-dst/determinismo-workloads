import ClangRepl.Driver

/-!
# C42: deferred value printing reads a destroyed temporary

The REPL captures the last value, finishes the input, and only then prints it
(`Interpreter::ParseAndExecute`: `LastValue.dump()` after `Parse`/`Execute`). A `const char*`
returned from a temporary points into the temporary's stack buffer, which is destroyed at the
end of the input's full-expression, before the dump. The print then reads stale/garbage bytes.

Header-free repro:

```
struct S { char b[6]; S(); ~S(); };
S::S(){ b[0]='h'; b[1]='e'; b[2]='l'; b[3]='l'; b[4]='o'; b[5]=0; }
S::~S(){ b[0]='X'; }
const char* get(const S& s){ return s.b; }
get(S{})
```

Seen: `(const char *) "<garbage>"`, then `(int) 1`. Expected: `(const char *) "hello"`.
Control: `S s; get(s)` prints `(const char *) "hello"`. Native
`printf("%s\n", get(S{}))` prints `hello` because the temporary lives through the full
expression.

A `char` array value (`S{}.b`) does not have this problem: the REPL copies the array bytes into
the `Value` at evaluation time. `std::string("hi").c_str()` and `std::format("hi").c_str()`
show the same garbage when the standard headers are available.
-/

namespace ClangRepl.TemporaryLifetime

/-- A temporary's storage; `destroy` represents later stack reuse. -/
structure Buffer where
  text : String
  live : Bool := true
  deriving Repr, DecidableEq

def destroy (b : Buffer) : Buffer := { b with text := "XXXXXX", live := false }

def read (b : Buffer) : String := b.text

/-- The value captured by the REPL: a pointer into a temporary, or copied bytes (arrays). -/
inductive Value where
  | ptr (b : Buffer)
  | copied (text : String)
  deriving Repr, DecidableEq

/-- `printf("%s", get(S{}))`: the temporary is alive during the full expression. -/
def printDuring : Value → String
  | .ptr b => read b
  | .copied s => s

/-- The REPL's deferred dump: pointer temporaries are already destroyed. -/
def printAfter : Value → String
  | .ptr b => read (destroy b)
  | .copied s => s

/-- An lvalue is not destroyed before the deferred dump. -/
def printAfterLvalue (b : Buffer) : String := read b

/-- Native printing during the full expression sees the temporary's bytes. -/
theorem printDuring_ptr : printDuring (.ptr ⟨"hello", true⟩) = "hello" := rfl

/-- The deferred REPL dump reads the destroyed buffer. -/
theorem printAfter_ptr_garbage : printAfter (.ptr ⟨"hello", true⟩) = "XXXXXX" := rfl

/-- A named lvalue is still alive at the deferred dump. -/
theorem printAfter_lvalue : printAfterLvalue ⟨"hello", true⟩ = "hello" := rfl

/-- Array values are copied at evaluation time and survive. -/
theorem printAfter_copied : printAfter (.copied "hello") = "hello" := rfl

/-- The two paths differ observably. -/
theorem deferred_differs_from_native :
    printAfter (.ptr ⟨"hello", true⟩) ≠ printDuring (.ptr ⟨"hello", true⟩) := by
  decide

/-- The driver hands `get(S{})` to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "get(S{})".toList = .act (.parseAndExecute "get(S{})".toList) := by
  decide

end ClangRepl.TemporaryLifetime
