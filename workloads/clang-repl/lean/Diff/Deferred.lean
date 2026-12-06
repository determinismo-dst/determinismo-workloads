import Diff.Print

/-!
# C42: deferred value printing reads the destroyed temporary's bytes

`get(S{})` captures a `const char *` into the temporary's stack buffer.  The REPL finishes the
input and destroys the temporary before `Value::dump` runs, so the generated `CharPtrToString`
reads whatever bytes are left.  This runs the translated printer on the same buffer before and
after the destruction model writes `XXXXXX`; the printer is the generated C++, the buffer
lifetime is the external model.
-/

namespace Diff

open Cpp Gen

/-- Run the translated `CharPtrToString` on a buffer that is still `hello` or has been overwritten
by the temporary's destruction. -/
def deferredPrintRun (destroyed : Bool) : Option String :=
  let go : M String := do
    let buf ← alloc 6 "temporary S::b"
    writeBytes buf "hello".toUTF8.toList
    if destroyed then
      writeBytes buf "Xello".toUTF8.toList
    let sret ← alloc 32 "result string"
    let _ ← printCall charPtrToStringFn [sret, buf]
    readStdString sret
  match ((go.run).run {}).1 with
  | .ok s => some s
  | _ => none

/-- **C42 on generated source**: after the temporary is destroyed, the same generated
`CharPtrToString` reads `Xello` instead of `hello`; before destruction it prints `"hello"`. -/
theorem gen_deferred_print_reads_destroyed :
    deferredPrintRun true = some "\"Xello\"" ∧
    deferredPrintRun false = some "\"hello\"" :=
  ⟨by decide +kernel, by decide +kernel⟩

end Diff
