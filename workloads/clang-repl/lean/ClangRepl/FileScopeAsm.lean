import ClangRepl.Driver

/-!
# C65: file-scope asm is accepted but its symbols are never emitted

```
__asm__(".globl _mydata\n.data\n_mydata: .quad 7");
extern long mydata;
mydata
1
```

The file-scope asm input is accepted without a diagnostic, but clang-repl never emits it into
the JIT, so `_mydata` is missing and the read reports `Symbols not found: [ _mydata ]`; a
file-scope asm function (`_myfn`) fails the same way. A normal definition of the data/function
works, as does asm inside a function or a top-level statement block. Native clang 23 emits the
same file-scope asm (`data=7 fn=7`).
-/

namespace ClangRepl.FileScopeAsm

/-- How the symbol is provided. -/
inductive Definition where
  | fileAsm
  | normalDefinition
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A data symbol defined by file-scope asm or a normal definition. -/
def lookup : Definition → Outcome
  | .fileAsm => .missing "_mydata"
  | .normalDefinition => .value 7

/-- A function symbol defined by file-scope asm or a normal definition. -/
def call : Definition → Outcome
  | .fileAsm => .missing "_myfn"
  | .normalDefinition => .value 7

/-- The asm input itself is accepted (no diagnostic). -/
def accepted (_ : Definition) : Bool := true

/-- Native one-TU compilation emits the asm. -/
def nativeResult : Outcome := .value 7

/-- The file-scope asm data symbol is missing. -/
theorem file_asm_data_missing : lookup .fileAsm = .missing "_mydata" := rfl

/-- A normal data definition works. -/
theorem normal_data_ok : lookup .normalDefinition = .value 7 := rfl

/-- The file-scope asm function symbol is missing. -/
theorem file_asm_fn_missing : call .fileAsm = .missing "_myfn" := rfl

/-- The asm input is accepted without a diagnostic. -/
theorem file_asm_accepted : accepted .fileAsm = true := rfl

/-- The asm and normal definitions differ. -/
theorem asm_differs : lookup .fileAsm ≠ lookup .normalDefinition := by
  decide

/-- Native one-TU compilation emits the asm. -/
theorem native_emits : nativeResult = .value 7 := rfl

/-- The driver hands the asm input to `ParseAndExecute`. -/
theorem asm_line_action :
    ClangRepl.step [] "__asm__(\"nop\");".toList =
      .act (.parseAndExecute "__asm__(\"nop\");".toList) := by
  decide

end ClangRepl.FileScopeAsm
