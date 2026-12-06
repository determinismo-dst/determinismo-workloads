import ClangRepl.Driver

/-!
# C36: an invalid `ifunc` resolver crashes in `GenModule` after the diagnostic

In C++, an `ifunc` resolver must be named by its mangled name. For

```
int impl(){ return 7; }
void *resolver(){ return (void*)impl; }
int f() __attribute__((ifunc("resolver")));
```

Sema correctly emits

```
error: ifunc must point to a defined function
note: the function specified in an ifunc must refer to its mangled name
note: function by that name is mangled as "_Z8resolverv"
```

Native clang++ emits the same diagnostic and fails the compile normally. clang-repl instead
continues into CodeGen and SIGSEGVs:

```
#4 clang::IncrementalAction::GenModule()
#5 clang::IncrementalParser::RegisterPTU(...)
#6 clang::Interpreter::Parse(...)
```

The correct same-PTU forms work: `ifunc("_Z8resolverv")` in C++, and
`extern "C"` with `ifunc("resolver")`. The C front end also works. So the defect is the
missing early return on the Sema-error path: `RegisterPTU` calls `GenModule` even when the
ifunc declaration was diagnosed, and CodeGen dereferences the invalid ifunc value.
-/

namespace ClangRepl.Ifunc

/-- The two linkage forms of the resolver name. -/
inductive Dialect where
  | cpp
  | cLinkage
  deriving Repr, DecidableEq

/-- The name Sema expects for each dialect. -/
def requiredName : Dialect → String
  | .cpp => "_Z8resolverv"
  | .cLinkage => "resolver"

/-- Sema's check of the resolver name. -/
inductive SemaResult where
  | valid (name : String)
  | invalid (wanted : String)
  deriving Repr, DecidableEq

def check (d : Dialect) (name : String) : SemaResult :=
  if name = requiredName d then .valid name else .invalid (requiredName d)

/-- What `GenModule`/`RegisterPTU` produces. `stopOnError` is the correct behavior; the REPL
currently does not stop. -/
inductive Outcome where
  | value (n : Nat)
  | diagnosed
  | crash
  deriving Repr, DecidableEq

def genModule (r : SemaResult) (stopOnError : Bool) : Outcome :=
  match r with
  | .invalid _ => if stopOnError then .diagnosed else .crash
  | .valid _ => .value 7

/-- C++ rejects the unmangled resolver name and asks for `_Z8resolverv`. -/
theorem cpp_unmangled_rejected :
    check .cpp "resolver" = .invalid "_Z8resolverv" := rfl

/-- C++ accepts the mangled name. -/
theorem cpp_mangled_accepted :
    check .cpp "_Z8resolverv" = .valid "_Z8resolverv" := rfl

/-- C linkage accepts the plain name. -/
theorem c_linkage_accepted :
    check .cLinkage "resolver" = .valid "resolver" := rfl

/-- With the buggy missing return, the diagnosed invalid ifunc reaches `GenModule` and crashes. -/
theorem buggy_genmodule_crashes :
    genModule (check .cpp "resolver") false = .crash := rfl

/-- The correct behavior is to stop after the diagnostic and keep the session alive. -/
theorem correct_genmodule_diagnoses :
    genModule (check .cpp "resolver") true = .diagnosed := rfl

/-- A valid ifunc resolves and calls. -/
theorem valid_ifunc_works :
    genModule (check .cpp "_Z8resolverv") false = .value 7 := rfl

/-- Native clang++ follows the diagnostic path (no crash). -/
theorem native_cpp_diagnoses :
    genModule (check .cpp "resolver") true = .diagnosed :=
  correct_genmodule_diagnoses

/-- The driver hands `f()` to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "f()".toList = .act (.parseAndExecute "f()".toList) := by
  decide

end ClangRepl.Ifunc
