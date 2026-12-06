import ClangRepl.Driver

/-!
# C69: JIT symbol lookups consume the thread-local `dlerror` state

```
#include <dlfcn.h>
dlopen("/tmp/determinismo_no_such_lib.dylib", RTLD_NOW);
dlerror() != nullptr
1
```

A failed `dlopen` sets the thread-local `dlerror` state, but the JIT performs its own `dlsym`
lookups between PTUs; those calls clear the state, so the later `dlerror() != nullptr` is false.
Calling `dlopen` and `dlerror` in one input (or storing the result in the same input) reports
the error. Native code reports the error across statements. Relatedly, a symbol defined in the
REPL is not visible to `dlsym(RTLD_DEFAULT, "jitfn")` or `dladdr`, while libc and `%lib`-loaded
symbols are; clang-repl does not register JIT definitions with the dynamic loader.
-/

namespace ClangRepl.DlerrorState

/-- Where the `dlerror()` call is relative to the failing `dlopen`. -/
inductive Placement where
  | samePtu
  | laterPtu
  deriving Repr, DecidableEq

/-- Whether `dlerror()` still reports the failed `dlopen`. -/
def reportsError : Placement → Bool
  | .samePtu => true
  | .laterPtu => false

/-- Where a symbol comes from for `dlsym(RTLD_DEFAULT, ...)`. -/
inductive Symbol where
  | libc
  | jitDefined
  | loadedDylib
  deriving Repr, DecidableEq

/-- Whether `dlsym(RTLD_DEFAULT, ...)` finds the symbol. -/
def dlsymFinds : Symbol → Bool
  | .libc => true
  | .jitDefined => false
  | .loadedDylib => true

/-- Native one-TU behavior: the error is still reported. -/
def nativeReports : Bool := true

/-- The same-input `dlerror()` reports the failure. -/
theorem same_ptu_reports : reportsError .samePtu = true := rfl

/-- A later-input `dlerror()` has been cleared by the JIT. -/
theorem later_ptu_cleared : reportsError .laterPtu = false := rfl

/-- The later-input and same-input results differ. -/
theorem later_differs : reportsError .laterPtu ≠ reportsError .samePtu := by
  decide

/-- Native reports the error. -/
theorem native_reports : nativeReports = true := rfl

/-- A JIT-defined symbol is invisible to `dlsym(RTLD_DEFAULT, ...)`. -/
theorem jit_symbol_invisible : dlsymFinds .jitDefined = false := rfl

/-- A libc symbol is visible. -/
theorem libc_symbol_visible : dlsymFinds .libc = true := rfl

/-- A symbol from a `%lib`-loaded dylib is visible. -/
theorem loaded_symbol_visible : dlsymFinds .loadedDylib = true := rfl

/-- The driver hands the `dlerror` expression to `ParseAndExecute`. -/
theorem dlerror_line_action :
    ClangRepl.step [] "dlerror() != nullptr".toList =
      .act (.parseAndExecute "dlerror() != nullptr".toList) := by
  decide

end ClangRepl.DlerrorState
