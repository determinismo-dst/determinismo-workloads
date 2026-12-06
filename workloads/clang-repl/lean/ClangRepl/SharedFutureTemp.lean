import ClangRepl.Driver

/-!
# C93: a temporary `shared_future` from `future::share()` misses helpers

```
#include <future>
int f(){ return 7; }
auto fut = std::async(std::launch::async, f);
fut.share().valid()
1
```

A top-level temporary `std::shared_future` produced by `future::share()` used for its
value-returning `.valid()` emits the share/valid calls but not the inline libc++ shared-future
helpers; the JIT reports `Symbols not found` and the `(bool) true` line is lost. A named
`auto sf = fut.share(); sf.valid()` and the same temporary inside a function body work. Native
clang++/libc++ returns true. `.share().get()` on a temporary additionally returns a reference
whose shared state is destroyed before deferred printing (the C42 dangling-result pattern).
This is the C44/C74/C76 temporary-helper family for future objects.
-/

namespace ClangRepl.SharedFutureTemp

/-- How the shared future is used. -/
inductive Use where
  | tempShared
  | namedShared
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (b : Bool)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary shared future misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempShared => .missing "shared_future helpers"
  | .namedShared => .value true
  | .functionBody => .value true

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value true

/-- The temporary shared future misses the helpers. -/
theorem temp_shared_missing :
    result .tempShared = .missing "shared_future helpers" := rfl

/-- A named shared future works. -/
theorem named_shared_ok : result .namedShared = .value true := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value true := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempShared ≠ result .namedShared := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value true := rfl

/-- The driver hands the share expression to `ParseAndExecute`. -/
theorem share_line_action :
    ClangRepl.step [] "fut.share().valid()".toList =
      .act (.parseAndExecute "fut.share().valid()".toList) := by
  decide

end ClangRepl.SharedFutureTemp
