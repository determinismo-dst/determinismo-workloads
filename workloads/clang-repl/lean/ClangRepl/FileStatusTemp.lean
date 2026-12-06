import ClangRepl.Driver

/-!
# C71: a top-level `file_status` temporary misses its destructor symbol

```
#include <filesystem>
std::filesystem::path p("/tmp");
std::filesystem::status(p).type() == std::filesystem::file_type::directory
1
```

With a named path (so C50's path temporary is not involved), `status(p)` returns a
`file_status` temporary. The value printer/expression emits its complete-object destructor call
but not the destructor definition, so the JIT reports `Symbols not found: [
__ZNSt3__14__fs10filesystem11file_statusD1B8ne180100Ev ]` and the `(bool) true` line is lost. A
named `file_status st = status(p); st.type()` and the same expression inside a function body
work. A temporary `directory_entry(p).exists()` misses `directory_entry::~directory_entry`;
a named `directory_entry` works. `status(p)` alone prints an address but reports the `D2`
destructor missing. This is the C43/C50 temporary-helper family for the filesystem status and
entry classes.
-/

namespace ClangRepl.FileStatusTemp

/-- How the filesystem object is used. -/
inductive Use where
  | tempStatus
  | namedStatus
  | functionBody
  | tempEntry
  | namedEntry
  deriving Repr, DecidableEq

inductive Outcome where
  | value (b : Bool)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- Temporary status/entry objects miss their destructors; named/function-body forms work. -/
def result : Use → Outcome
  | .tempStatus =>
      .missing "__ZNSt3__14__fs10filesystem11file_statusD1B8ne180100Ev"
  | .namedStatus => .value true
  | .functionBody => .value true
  | .tempEntry =>
      .missing "__ZNSt3__14__fs10filesystem15directory_entryD1B8ne180100Ev"
  | .namedEntry => .value true

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value true

/-- The temporary file_status misses its destructor. -/
theorem temp_status_missing :
    result .tempStatus =
      .missing "__ZNSt3__14__fs10filesystem11file_statusD1B8ne180100Ev" := rfl

/-- A named file_status works. -/
theorem named_status_ok : result .namedStatus = .value true := rfl

/-- The same expression inside a function body works. -/
theorem function_body_ok : result .functionBody = .value true := rfl

/-- A temporary directory_entry misses its destructor. -/
theorem temp_entry_missing :
    result .tempEntry =
      .missing "__ZNSt3__14__fs10filesystem15directory_entryD1B8ne180100Ev" := rfl

/-- A named directory_entry works. -/
theorem named_entry_ok : result .namedEntry = .value true := rfl

/-- The temporary status differs from the named status. -/
theorem temp_differs : result .tempStatus ≠ result .namedStatus := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value true := rfl

/-- The driver hands the status expression to `ParseAndExecute`. -/
theorem status_line_action :
    ClangRepl.step [] "std::filesystem::status(p).type()".toList =
      .act (.parseAndExecute "std::filesystem::status(p).type()".toList) := by
  decide

end ClangRepl.FileStatusTemp
