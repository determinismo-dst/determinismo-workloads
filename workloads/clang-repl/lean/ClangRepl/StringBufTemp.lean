import ClangRepl.Driver

/-!
# C83: a temporary `std::stringbuf` misses libc++ stream-buffer helpers

```
#include <sstream>
std::stringbuf("hi").str().size()
1
```

A top-level temporary `std::stringbuf` used for its value-returning `.str().size()` emits its
construction/str calls but not the inline libc++ stream-buffer/string helpers
(`basic_stringbuf::__init_buf_ptrs`, string storage, and related code); the JIT reports
`Symbols not found` and the `(unsigned long) 2` line is lost. A named `std::stringbuf b("hi");
b.str().size()` and the same temporary inside a function body work. Native clang++/libc++ returns
2. `std::match_results` and `recursive_directory_iterator` temporaries show the same helper miss.
This is the C44/C71/C77/C80 temporary-helper family for stream buffers and regex/filesystem
objects.
-/

namespace ClangRepl.StringBufTemp

/-- How the stringbuf is used. -/
inductive Use where
  | tempBuf
  | namedBuf
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary stringbuf misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempBuf => .missing "stringbuf helpers"
  | .namedBuf => .value 2
  | .functionBody => .value 2

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 2

/-- The temporary stringbuf misses the helpers. -/
theorem temp_buf_missing : result .tempBuf = .missing "stringbuf helpers" := rfl

/-- A named stringbuf works. -/
theorem named_buf_ok : result .namedBuf = .value 2 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 2 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempBuf ≠ result .namedBuf := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 2 := rfl

/-- The driver hands the stringbuf expression to `ParseAndExecute`. -/
theorem stringbuf_line_action :
    ClangRepl.step [] "std::stringbuf(\"hi\").str().size()".toList =
      .act (.parseAndExecute "std::stringbuf(\"hi\").str().size()".toList) := by
  decide

end ClangRepl.StringBufTemp
