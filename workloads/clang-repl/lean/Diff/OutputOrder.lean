import Diff.Print
import Diff.RuntimeModels

/-!
# C18: values are flushed through `llvm::outs` before buffered libc stdout

The REPL prints a value through `llvm::outs`, which writes immediately.  User `printf` writes to
libc stdout, which is block-buffered when stdout is a pipe.  The generated `Value::print` produces
the value line; the libc buffer is the shared external model in `Diff/RuntimeModels.lean`.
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

/-- The value line the generated printer produces for `int x = printf("init\n")` (the call
returns 5). -/
def valueLine : String := "(int) 5\n"

theorem gen_value_print_five : genValuePrintN 5 = some valueLine := by
  decide +kernel

/-- Piped stdout with a given immediate value line: without an explicit flush the value line is
shown before the buffered `init`; with `fflush(stdout)` the effect is shown first. -/
def printfPipeOrdered (line : String) (flush : Bool) : List String :=
  let s := ({} : Runtime.Stdout).effect "init\n"
  let s := if flush then s.flush else s
  let s := s.value line
  s.exit

/-- The ordering for any immediate value line. -/
theorem printfPipeOrdered_spec (line : String) :
    printfPipeOrdered line false = [line, "init\n"] ∧
    printfPipeOrdered line true = ["init\n", line] := by
  constructor <;> rfl

/-- **C18 on generated value printing**: the line fed to the libc stdout model is the one the
generated `Value::print` produces, not an assumption; the immediate line is in `shown` before the
buffered `init`, and `fflush` moves `init` first. -/
theorem gen_printf_pipe_order :
    (genValuePrintN 5).map (fun line => printfPipeOrdered line false) =
      some ["(int) 5\n", "init\n"] ∧
    (genValuePrintN 5).map (fun line => printfPipeOrdered line true) =
      some ["init\n", "(int) 5\n"] := by
  rw [gen_value_print_five]
  exact ⟨rfl, rfl⟩

end Diff
