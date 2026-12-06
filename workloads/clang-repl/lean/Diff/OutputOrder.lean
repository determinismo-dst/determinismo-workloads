import Diff.Print

/-!
# C18: values are flushed through `llvm::outs` before buffered libc stdout

The REPL prints a value through `llvm::outs`, which writes immediately.  User `printf` writes to
libc stdout, which is block-buffered when stdout is a pipe.  The generated `Value::print` for the
`(int) 5` value is the value side; the libc buffer is the explicit external model below.
-/

namespace Diff

open Cpp Gen

/-- Run the translated `Value::print` on an `int` value `n`, with the fake Clang type printer
saying `"int"`; this is the immediate value-line output. -/
def genValuePrintN (n : Int) : Option String :=
  let go : M String := do
    let v ← mkIntValue n
    let outStr ← alloc 32 "out string"
    let _ ← printCall Fn.«std::basic_string<char>::basic_string()» [outStr]
    let ss ← alloc 56 "raw_string_ostream"
    let _ ← printCall Fn.«llvm::raw_string_ostream::raw_string_ostream(std::string &)» [ss, outStr]
    let _ ← printCall Fn.«clang::Value::print(llvm::raw_ostream &)» [v, ss]
    readStdString outStr
  match ((go.run).run { ({} : World) with extState := [("builtinKind", .int 469)] }).1 with
  | .ok s => some s
  | .error (.fault m) => some s!"fault: {m}"
  | .error _ => some "stopped"

/-- The translated value line for `int x = printf("init\n")` (the call returns 5). -/
theorem gen_value_print_five : genValuePrintN 5 = some "(int) 5\n" := by
  decide +kernel

/-- The explicit libc stdout buffer. -/
structure Stdout where
  pending : List String := []
  shown : List String := []
  deriving Repr, DecidableEq

def Stdout.effect (s : Stdout) (x : String) : Stdout :=
  { s with pending := s.pending ++ [x] }

def Stdout.value (s : Stdout) (x : String) : Stdout :=
  { s with shown := s.shown ++ [x] }

def Stdout.flush (s : Stdout) : Stdout :=
  { s with shown := s.shown ++ s.pending, pending := [] }

def Stdout.exit (s : Stdout) : List String := s.shown ++ s.pending

/-- Piped stdout without an explicit flush: the immediate value line comes before the buffered
`init`; with `fflush(stdout)` the effect is shown first. -/
def printfPipeRun (flush : Bool) : List String :=
  let s := ({} : Stdout).effect "init\n"
  let s := if flush then s.flush else s
  let s := s.value "(int) 5\n"
  s.exit

/-- **C18 on generated value printing**: the generated `Value::print` line is in `shown` before
the buffered libc `init`; `fflush` moves `init` first. -/
theorem gen_printf_pipe_order :
    printfPipeRun false = ["(int) 5\n", "init\n"] ∧
    printfPipeRun true = ["init\n", "(int) 5\n"] :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
