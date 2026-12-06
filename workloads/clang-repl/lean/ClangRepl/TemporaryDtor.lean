import ClangRepl.Driver

/-!
# C43: a top-level temporary with an inline destructor misses the destructor symbol

A class with a user-provided inline destructor

```
struct S { int x = 1; ~S(){} };
S{}.x
```

fails to materialize:

```
JIT session error: Symbols not found: [ __ZN1SD1Ev ]
```

The top-level `__stmts__` codegen emits the call to the complete-object destructor for the
temporary but does not emit the inline destructor definition. Native clang++ runs the same
expression (exit 0). The `S{}.get()` variant also misses the inline `get`
(`__ZN1S3getEv`).

These work: `S{}` alone (the value is copied, no cleanup), an lvalue `S s; s.x`, an out-of-line
destructor (`~S();` + `S::~S(){}`), a defaulted destructor, a temporary inside a real function
body, and passing the temporary to a function.
-/

namespace ClangRepl.TemporaryDtor

/-- How the class's destructor is provided. -/
inductive Dtor where
  | implicit
  | inline
  | outOfLine
  | defaulted
  deriving Repr, DecidableEq

/-- Where the temporary is used. -/
inductive Use where
  /-- `S{}` as a value: copied, no cleanup. -/
  | objectOnly
  /-- `S{}.x` / `S{}.get()`. -/
  | memberAccess
  /-- `S s; s.x`. -/
  | lvalue
  /-- Inside a real function body. -/
  | functionBody
  deriving Repr, DecidableEq

/-- Whether the path needs a destructor symbol for the temporary. -/
def needsDtor : Use → Bool
  | .objectOnly => false
  | .memberAccess => true
  | .lvalue => false
  | .functionBody => true

/-- Whether that path emits the destructor definition. -/
def emitsDtor : Use → Dtor → Bool
  | .functionBody, _ => true
  | _, .implicit => true
  | _, .outOfLine => true
  | _, .defaulted => true
  | .objectOnly, .inline => true
  | .lvalue, .inline => true
  | .memberAccess, .inline => false

/-- The materialization succeeds unless a needed destructor is not emitted. -/
def ok (u : Use) (d : Dtor) : Bool :=
  !needsDtor u || emitsDtor u d

/-- The failing case: top-level member access + inline destructor. -/
theorem member_inline_missing : ok .memberAccess .inline = false := by
  decide

/-- A bare temporary object is copied and does not need the destructor symbol. -/
theorem object_only_ok : ok .objectOnly .inline = true := by
  decide

/-- An lvalue's destructor is handled outside the top-level temporary path. -/
theorem lvalue_ok : ok .lvalue .inline = true := by
  decide

/-- An out-of-line destructor is emitted as a normal function. -/
theorem out_of_line_ok : ok .memberAccess .outOfLine = true := by
  decide

/-- A defaulted destructor is fine. -/
theorem defaulted_ok : ok .memberAccess .defaulted = true := by
  decide

/-- A temporary inside a function body emits the inline destructor. -/
theorem function_body_ok : ok .functionBody .inline = true := by
  decide

/-- The driver hands `S{}.x` to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "S{}.x".toList = .act (.parseAndExecute "S{}.x".toList) := by
  decide

end ClangRepl.TemporaryDtor
