import ClangRepl.Driver

/-!
# C98: a later `operator new` replacement does not affect an already-resolved call site

```
#include <cstdio>
#include <cstdlib>
#include <new>
void* alloc(){ return new int(5); }
alloc()
void* operator new(unsigned long n){ printf("NEW %lu\n", n); void* p=std::malloc(n?n:1); if(!p) throw std::bad_alloc(); return p; }
alloc()
1
```

The first `alloc()` necessarily uses libc++'s `operator new`, because the replacement has not
been defined yet. The second `alloc()` runs after the replacement, but still prints no `NEW`:
the call site was resolved on its first use and is not rebound. The same `alloc()` first
called only after the replacement prints `NEW 4`. Native clang++ applies the replacement to
both calls through link-time symbol resolution.

`OrcIncrementalExecutor::addModule` (`OrcIncrementalExecutor.cpp:60-66`) adds every PTU to
the main JITDylib. ORC's lazy call stubs are patched on first use; a strong definition added
to the JITDylib later does not update an already-patched stub. This is the
symbol-interposition counterpart of C55's eager global initializer.
-/

namespace ClangRepl.NewReplacement

/-- Which `operator new` a call site uses. -/
inductive Binding where
  | libcxx
  | replacement
  deriving Repr, DecidableEq

/-- A call site, resolved on first use. -/
structure Site where
  resolved : Option Binding := none
  deriving Repr

/-- Perform one call. An unresolved site binds to the replacement if it exists, otherwise to
libc++; a resolved site keeps its binding even if the replacement appears later. -/
def call (site : Site) (replacementDefined : Bool) : Site × Binding :=
  match site.resolved with
  | some b => (site, b)
  | none =>
      let b := if replacementDefined then Binding.replacement else Binding.libcxx
      ({ resolved := some b }, b)

/-- A call before the replacement, then a call after it. -/
def earlyThenLate : Binding :=
  let (s1, _) := call {} false
  (call s1 true).2

/-- The control: the first call happens after the replacement exists. -/
def lateOnly : Binding := (call {} true).2

/-- Native link-time resolution applies the replacement to every call. -/
def native : Binding := .replacement

/-- An unresolved site with no replacement binds to libc++. -/
theorem early_call_binds_libcxx :
    (call {} false).2 = .libcxx := rfl

/-- The call after the replacement stays on libc++. -/
theorem late_after_early_stays_libcxx :
    earlyThenLate = .libcxx := rfl

/-- A site first used after the replacement binds to it. -/
theorem late_only_uses_replacement :
    lateOnly = .replacement := rfl

/-- Native resolution uses the replacement. -/
theorem native_uses_replacement : native = .replacement := rfl

/-- The bug sequence and the control differ. -/
theorem early_then_late_differs :
    earlyThenLate ≠ lateOnly := by
  decide

/-- A resolved site ignores a later definition. -/
theorem resolved_site_ignores_new_definition :
    (call { resolved := some .libcxx } true).2 = .libcxx := rfl

/-- The driver hands the allocation expression to `ParseAndExecute`. -/
theorem alloc_line_action :
    ClangRepl.step [] "alloc()".toList =
      .act (.parseAndExecute "alloc()".toList) := by
  decide

end ClangRepl.NewReplacement
