import ClangRepl.Driver

/-!
# C56: `#pragma pack(push, ...)` across input lines is rejected under `-Werror`

```
#pragma pack(push,1)
struct S { char c; int i; };
sizeof(S)
1
```

`#pragma pack(push,1)` ends its input line while the pack stack is still pushed, so the
preprocessor diagnoses `unterminated '#pragma pack (push, ...)' at end of file` (and
`the current #pragma pack alignment value is modified in the included file`). With warnings
enabled the packing still applies (`(unsigned long) 5`) but the diagnostics are spurious; with
`-Werror` the directive fails, `struct S` is not declared, and `sizeof(S)` prints nothing.
Native clang++ with `-Werror` accepts the same sequence and gives 5.

A same-line `_Pragma`/struct sequence avoids ending a PTU while pushed and works under
`-Werror`; `__attribute__((packed))` also works. The diagnostics should be emitted for the
whole translation unit, or the pack state should be finalized across PTUs.
-/

namespace ClangRepl.PragmaPack

/-- How the packing pragma is written. -/
inductive Form where
  | lineDirective
  | sameLinePragma
  deriving Repr, DecidableEq

/-- Warning policy. -/
inductive Policy where
  | werror
  | warnings
  | suppressed
  deriving Repr, DecidableEq

/-- What the repro observes. -/
inductive Result where
  | size (n : Nat)
  | rejected
  deriving Repr, DecidableEq

/-- A standalone `#pragma pack` input is finalized as an "unterminated" file under `-Werror`. -/
def result : Form → Policy → Result
  | .lineDirective, .werror => .rejected
  | .lineDirective, .warnings => .size 5
  | .lineDirective, .suppressed => .size 5
  | .sameLinePragma, _ => .size 5

/-- Native one-TU compilation. -/
def nativeResult : Result := .size 5

/-- Under `-Werror` the valid pragma input is rejected. -/
theorem line_werror_rejected : result .lineDirective .werror = .rejected := rfl

/-- With warnings the layout is right, but the diagnostics are spurious. -/
theorem line_warn_packed : result .lineDirective .warnings = .size 5 := rfl

/-- Suppressing the warning restores the packed size. -/
theorem line_suppressed_packed : result .lineDirective .suppressed = .size 5 := rfl

/-- A same-line `_Pragma` sequence works under `-Werror`. -/
theorem same_line_ok : result .sameLinePragma .werror = .size 5 := rfl

/-- Native clang++ returns 5. -/
theorem native_ok : nativeResult = .size 5 := rfl

/-- `-Werror` changes the observable result. -/
theorem werror_changes_result :
    result .lineDirective .werror ≠ result .lineDirective .warnings := by
  decide

/-- The driver hands the `sizeof` line to `ParseAndExecute`. -/
theorem size_line_action :
    ClangRepl.step [] "sizeof(S)".toList = .act (.parseAndExecute "sizeof(S)".toList) := by
  decide

end ClangRepl.PragmaPack
