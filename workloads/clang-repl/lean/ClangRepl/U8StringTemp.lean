import ClangRepl.Driver

/-!
# C72: a top-level temporary `std::u8string` misses libc++ char8_t string helpers

```
#include <string>
std::u8string(u8"/tmp/abc").size()
1
```

A temporary `std::basic_string<char8_t>` at top level emits its constructors/destructor calls
but not the inline libc++ char8_t string helpers; the JIT reports `Symbols not found` for
`basic_string<char8_t>::~basic_string` and `allocator<char8_t>`, `__libcpp_operator_new`,
`__get_short_size`, `__wrap_iter`, and so on, and the `(unsigned long) 8` line is lost. A named
`std::u8string s = u8"/tmp/abc"; s.size()` and the same temporary inside a function body work.
`path::u8string()` on a top-level path fails the same way; storing it in a named u8string
works. C37 is the char8_t value printer; this is the string-helper counterpart for char8_t.
-/

namespace ClangRepl.U8StringTemp

/-- How the char8_t string is used. -/
inductive Use where
  | tempDirect
  | namedDirect
  | functionBody
  | tempPath
  | namedPath
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- Temporary char8_t strings miss helpers; named/function-body forms work. -/
def result : Use → Outcome
  | .tempDirect =>
      .missing "__ZNSt3__112basic_stringIDuNS_11char_traitsIDuEENS_9allocatorIDuEEED1Ev"
  | .namedDirect => .value 8
  | .functionBody => .value 8
  | .tempPath =>
      .missing "__ZNSt3__112basic_stringIDuNS_11char_traitsIDuEENS_9allocatorIDuEEED1Ev"
  | .namedPath => .value 8

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 8

/-- The temporary direct u8string misses the helpers. -/
theorem temp_direct_missing :
    result .tempDirect =
      .missing "__ZNSt3__112basic_stringIDuNS_11char_traitsIDuEENS_9allocatorIDuEEED1Ev" := rfl

/-- A named u8string works. -/
theorem named_direct_ok : result .namedDirect = .value 8 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 8 := rfl

/-- A temporary path::u8string misses the helpers. -/
theorem temp_path_missing :
    result .tempPath =
      .missing "__ZNSt3__112basic_stringIDuNS_11char_traitsIDuEENS_9allocatorIDuEEED1Ev" := rfl

/-- A named path::u8string works. -/
theorem named_path_ok : result .namedPath = .value 8 := rfl

/-- The temporary direct form differs from the named form. -/
theorem temp_differs : result .tempDirect ≠ result .namedDirect := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 8 := rfl

/-- The driver hands the temporary u8string expression to `ParseAndExecute`. -/
theorem u8string_line_action :
    ClangRepl.step [] "std::u8string(u8\"/tmp/abc\").size()".toList =
      .act (.parseAndExecute "std::u8string(u8\"/tmp/abc\").size()".toList) := by
  decide

end ClangRepl.U8StringTemp
