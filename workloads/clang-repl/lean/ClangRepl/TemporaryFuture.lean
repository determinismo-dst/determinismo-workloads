import ClangRepl.Driver

/-!
# C76: a temporary future from a named promise/packaged_task misses helpers

```
#include <future>
std::promise<int> p;
p.get_future().valid()
1
```

The producer is a named object, but `p.get_future()` returns a temporary `std::future` and the
member call `.valid()` needs its inline future/async helpers. They are not emitted: the JIT
reports `Symbols not found` for `future`/`lock_guard`/`mutex`/shared-count machinery, and the
`(bool) true` line is lost. Storing the future in a named variable (`auto f = p.get_future();
f.valid()`) and the same expression inside a function body work. A named `std::packaged_task`
with `t.get_future().valid()` fails the same way; a named future from it works. Native
clang++/libc++ returns true. Optional/variant/tuple/array temporaries with string payloads fail
the same temporary-helper way.
-/

namespace ClangRepl.TemporaryFuture

/-- The producer object. -/
inductive Producer where
  | promise
  | packagedTask
  deriving Repr, DecidableEq

/-- How the future is used. -/
inductive Form where
  | tempFuture
  | namedFuture
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (b : Bool)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary future misses helpers; named future and function-body forms work. -/
def result : Producer → Form → Outcome
  | _, .tempFuture => .missing "std::future helpers"
  | _, .namedFuture => .value true
  | _, .functionBody => .value true

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value true

/-- A promise temporary future misses the helpers. -/
theorem promise_temp_missing :
    result .promise .tempFuture = .missing "std::future helpers" := rfl

/-- A named future from a promise works. -/
theorem promise_named_ok : result .promise .namedFuture = .value true := rfl

/-- A promise temporary future inside a function body works. -/
theorem promise_fnbody_ok : result .promise .functionBody = .value true := rfl

/-- A packaged_task temporary future misses the helpers. -/
theorem packaged_temp_missing :
    result .packagedTask .tempFuture = .missing "std::future helpers" := rfl

/-- A named future from a packaged_task works. -/
theorem packaged_named_ok : result .packagedTask .namedFuture = .value true := rfl

/-- A packaged_task temporary future inside a function body works. -/
theorem packaged_fnbody_ok : result .packagedTask .functionBody = .value true := rfl

/-- The temporary-future and named-future forms differ. -/
theorem temp_differs :
    result .promise .tempFuture ≠ result .promise .namedFuture := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value true := rfl

/-- The driver hands the get_future expression to `ParseAndExecute`. -/
theorem future_line_action :
    ClangRepl.step [] "p.get_future().valid()".toList =
      .act (.parseAndExecute "p.get_future().valid()".toList) := by
  decide

end ClangRepl.TemporaryFuture
