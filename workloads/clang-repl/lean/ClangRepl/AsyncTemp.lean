import ClangRepl.Driver

/-!
# C74: a top-level `std::async(...).get()` future misses async helpers

```
#include <future>
int f(){ return 7; }
std::async(std::launch::async, f).get()
1
```

A top-level temporary `std::future` produced by `std::async` emits its construction/destruction
and async-state calls but not the inline future/async helpers; the JIT reports `Symbols not
found` for the thread-struct/default-delete/tuple machinery and the `(int) 7` line is lost. A
named `auto fut = std::async(std::launch::async, f); fut.get()` and the same one-liner inside a
function body work. Named top-level `std::promise`/`std::packaged_task` forms also miss their
helpers while function-body forms work. Native clang++/libc++ returns 7.
-/

namespace ClangRepl.AsyncTemp

/-- How the async/future is used. -/
inductive Use where
  | tempAsync
  | namedFuture
  | functionBody
  | namedPromise
  | namedPackaged
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- Temporary/named top-level async objects miss helpers; named future and function bodies work. -/
def result : Use → Outcome
  | .tempAsync => .missing "std::async helpers"
  | .namedFuture => .value 7
  | .functionBody => .value 7
  | .namedPromise => .missing "std::promise helpers"
  | .namedPackaged => .missing "std::packaged_task helpers"

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 7

/-- The temporary async future misses the helpers. -/
theorem temp_async_missing : result .tempAsync = .missing "std::async helpers" := rfl

/-- A named future works. -/
theorem named_future_ok : result .namedFuture = .value 7 := rfl

/-- The same one-liner inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 7 := rfl

/-- A named top-level promise misses its helpers. -/
theorem named_promise_missing :
    result .namedPromise = .missing "std::promise helpers" := rfl

/-- A named top-level packaged_task misses its helpers. -/
theorem named_packaged_missing :
    result .namedPackaged = .missing "std::packaged_task helpers" := rfl

/-- The temporary async form differs from the named-future form. -/
theorem temp_differs : result .tempAsync ≠ result .namedFuture := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 7 := rfl

/-- The driver hands the async expression to `ParseAndExecute`. -/
theorem async_line_action :
    ClangRepl.step [] "std::async(std::launch::async, f).get()".toList =
      .act (.parseAndExecute "std::async(std::launch::async, f).get()".toList) := by
  decide

end ClangRepl.AsyncTemp
