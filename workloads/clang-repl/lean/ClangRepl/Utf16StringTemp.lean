import ClangRepl.Driver

/-!
# C73: temporary UTF-16/UTF-32 strings miss their char16_t/char32_t helpers

```
#include <string>
std::u16string(u"/tmp/abc").size()
1
```

A top-level temporary `std::basic_string<char16_t>` constructed from a literal emits its
constructor/destructor calls but not the inline char16_t string helpers; the JIT reports
`Symbols not found` for `basic_string<char16_t>::~basic_string` and `char_traits<char16_t>`
helpers, and the size line is lost. A named `std::u16string s = u"/tmp/abc"; s.size()` and the
same temporary inside a function body work. `std::u32string` from `U"..."` fails the same way.
`std::wstring` temporaries work, and `path::u16string()`/`path::u32string()` temporaries work
(a different construction path). C15 is the char16_t/char32_t value printer; C72 is the char8_t
string case; this is the UTF-16/UTF-32 string-helper case.
-/

namespace ClangRepl.Utf16StringTemp

/-- The character type. -/
inductive Kind where
  | u16
  | u32
  | w
  deriving Repr, DecidableEq

/-- How the string is used. -/
inductive Use where
  | tempLiteral
  | named
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- Temporary literal strings miss helpers; named/function-body forms work. -/
def result : Kind → Use → Outcome
  | .w, _ => .value 8
  | .u16, .tempLiteral => .missing "u16string::~u16string"
  | .u16, .named => .value 8
  | .u16, .functionBody => .value 8
  | .u32, .tempLiteral => .missing "u32string::~u32string"
  | .u32, .named => .value 8
  | .u32, .functionBody => .value 8

/-- A path::u16string()/u32string() temporary uses a different construction path and works. -/
def pathTempResult (_ : Kind) : Outcome := .value 8

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 8

/-- A temporary u16string from a literal misses the helpers. -/
theorem u16_temp_missing :
    result .u16 .tempLiteral = .missing "u16string::~u16string" := rfl

/-- A named u16string works. -/
theorem u16_named_ok : result .u16 .named = .value 8 := rfl

/-- A u16string temporary inside a function body works. -/
theorem u16_fnbody_ok : result .u16 .functionBody = .value 8 := rfl

/-- A temporary u32string from a literal misses the helpers. -/
theorem u32_temp_missing :
    result .u32 .tempLiteral = .missing "u32string::~u32string" := rfl

/-- A named u32string works. -/
theorem u32_named_ok : result .u32 .named = .value 8 := rfl

/-- A u32string temporary inside a function body works. -/
theorem u32_fnbody_ok : result .u32 .functionBody = .value 8 := rfl

/-- A wstring temporary from a literal works. -/
theorem wstring_temp_ok : result .w .tempLiteral = .value 8 := rfl

/-- A path::u16string()/u32string() temporary works. -/
theorem path_temp_ok : pathTempResult .u16 = .value 8 := rfl

/-- The temporary literal form differs from the named form. -/
theorem temp_differs : result .u16 .tempLiteral ≠ result .u16 .named := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 8 := rfl

/-- The driver hands the temporary u16string expression to `ParseAndExecute`. -/
theorem u16string_line_action :
    ClangRepl.step [] "std::u16string(u\"/tmp/abc\").size()".toList =
      .act (.parseAndExecute "std::u16string(u\"/tmp/abc\").size()".toList) := by
  decide

end ClangRepl.Utf16StringTemp
