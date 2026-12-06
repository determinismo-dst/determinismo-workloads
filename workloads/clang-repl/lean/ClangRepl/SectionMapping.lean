import ClangRepl.Driver

/-!
# C35: a function in a custom `__TEXT` section SIGBUSes when called

On Mach-O a function can be placed in a custom text section:

```
__attribute__((section("__TEXT,__mytext"))) int f(){ return 1; }
```

Native clang/ld keeps `__mytext` in the `__TEXT` segment and it is executable; the native
control runs (`otool -l` shows `sectname __mytext`, `segname __TEXT`, native exit 0).

clang-repl's JIT maps the custom section without execute permission (or outside the executable
segment). Defining `f` and taking its address work, but calling it SIGBUSes:

```
#0 llvm::sys::PrintStackTrace(...)
#1 llvm::sys::RunSignalHandlers()
#2 SignalHandler(...)
```

`__TEXT,__text` (the default) works, and a custom `__DATA,__mysec` global works. The same
SIGBUS occurs for a `void` function and for two functions in `__TEXT,__mytext`.
-/

namespace ClangRepl.SectionMapping

/-- Where a function is placed. -/
inductive Section where
  /-- The default `__TEXT,__text`. -/
  | text
  /-- A custom text section, e.g. `__TEXT,__mytext`. -/
  | customText
  /-- A data section, e.g. `__DATA,__mysec`. -/
  | data
  deriving Repr, DecidableEq

/-- The JIT marks only the default text section executable. -/
def jitExecutable : Section → Bool
  | .text => true
  | .customText => false
  | .data => false

/-- Native segment permissions: every `__TEXT` section is executable. -/
def nativeExecutable : Section → Bool
  | .text => true
  | .customText => true
  | .data => false

/-- A function definition exists (and its address can be taken) in every section. -/
def defined (_ : Section) : Bool := true

/-- The result of calling a function in a section. -/
inductive Outcome where
  | value (n : Nat)
  | bus
  deriving Repr, DecidableEq

def call (exec : Section → Bool) (s : Section) : Outcome :=
  if exec s then .value 1 else .bus

/-- Defining a custom-text function is fine. -/
theorem custom_text_defined : defined .customText = true := rfl

/-- The default text section is executable in the JIT. -/
theorem jit_default_text_ok : call jitExecutable .text = .value 1 := rfl

/-- Calling a custom-text function SIGBUSes in the JIT. -/
theorem jit_custom_text_bus : call jitExecutable .customText = .bus := rfl

/-- Data sections are not executable in either mapping. -/
theorem jit_data_bus : call jitExecutable .data = .bus := rfl

/-- Native mapping makes the custom `__TEXT` section executable. -/
theorem native_custom_text_ok : call nativeExecutable .customText = .value 1 := rfl

/-- The JIT and native mappings differ observably on a custom text section. -/
theorem jit_differs_from_native :
    call jitExecutable .customText ≠ call nativeExecutable .customText := by
  decide

/-- The driver hands `f()` to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "f()".toList = .act (.parseAndExecute "f()".toList) := by
  decide

end ClangRepl.SectionMapping
