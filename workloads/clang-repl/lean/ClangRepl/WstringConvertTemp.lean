import ClangRepl.Driver

/-!
# C79: a temporary `std::wstring_convert` misses libc++ string/codecvt helpers

```
#include <codecvt>
#include <locale>
#include <string>
std::wstring_convert<std::codecvt_utf8<wchar_t>>{}.to_bytes(L"hi").size()
1
```

A top-level temporary `std::wstring_convert` used for its value-returning `.to_bytes(...).size()`
emits the conversion call but not the inline libc++ string/codecvt helpers; the JIT reports
`Symbols not found` and the `(unsigned long) 2` line is lost. A named converter
(`std::wstring_convert<...> c; c.to_bytes(L"hi").size()`) and the same temporary inside a
function body work. Native clang++/libc++ returns 2. The facility is deprecated but still
present in this libc++; this is the C44/C72/C73 temporary-string-helper family for the codecvt
converter.
-/

namespace ClangRepl.WstringConvertTemp

/-- How the converter is used. -/
inductive Use where
  | tempConvert
  | namedConvert
  | functionBody
  deriving Repr, DecidableEq

inductive Outcome where
  | value (n : Nat)
  | missing (sym : String)
  deriving Repr, DecidableEq

/-- A temporary converter misses helpers; named and function-body forms work. -/
def result : Use → Outcome
  | .tempConvert => .missing "wstring_convert helpers"
  | .namedConvert => .value 2
  | .functionBody => .value 2

/-- Native one-TU use works. -/
def nativeResult : Outcome := .value 2

/-- The temporary converter misses the helpers. -/
theorem temp_convert_missing :
    result .tempConvert = .missing "wstring_convert helpers" := rfl

/-- A named converter works. -/
theorem named_convert_ok : result .namedConvert = .value 2 := rfl

/-- The same temporary inside a function body works. -/
theorem function_body_ok : result .functionBody = .value 2 := rfl

/-- The temporary and named forms differ. -/
theorem temp_differs : result .tempConvert ≠ result .namedConvert := by
  decide

/-- Native one-TU use works. -/
theorem native_ok : nativeResult = .value 2 := rfl

/-- The driver hands the converter expression to `ParseAndExecute`. -/
theorem convert_line_action :
    ClangRepl.step []
      "std::wstring_convert<std::codecvt_utf8<wchar_t>>{}.to_bytes(L\"hi\").size()".toList =
      .act (.parseAndExecute
        "std::wstring_convert<std::codecvt_utf8<wchar_t>>{}.to_bytes(L\"hi\").size()".toList) := by
  decide

end ClangRepl.WstringConvertTemp
