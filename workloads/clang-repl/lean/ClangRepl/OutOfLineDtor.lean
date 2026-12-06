import ClangRepl.Driver

/-!
# C58: a standalone top-level temporary re-emits an out-of-line destructor

```
#include <cstdio>
struct S { int x; ~S(); };
S::~S(){ printf("dtor\n"); }
S{7}
1
```

The value printer captures the `S{7}` temporary, so CodeGen needs its complete-object destructor
in the current PTU. The out-of-line destructor defined in the earlier PTU is emitted again and
the JIT reports `duplicate definition of symbol '__ZN1SD1Ev'`; the `(S) @...` value line is lost.
The same-PTU form (`struct ...; S::~S(){...} S{7}` on one input), a named object, and a
function-body temporary work. `S{7}.x` (member access, no value capture) also works, which is
C43's out-of-line control; an out-of-line destructor defined *after* the standalone temporary
leaves the value line but misses its cleanup symbol (`__ZN1SD2Ev`). Native clang++ runs the same
sequence.
-/

namespace ClangRepl.OutOfLineDtor

/-- How the temporary is used. -/
inductive Use where
  | memberAccess
  | standalone
  deriving Repr, DecidableEq

/-- Where the out-of-line destructor is defined relative to the use. -/
inductive Dtor where
  | inlineNow
  | outOfLineEarlier
  | outOfLineSamePtu
  | outOfLineLater
  deriving Repr, DecidableEq

/-- The observable result. -/
inductive Outcome where
  | value (n : Nat)
  | valueNoDtor (n : Nat)
  | missing
  | duplicate
  deriving Repr, DecidableEq

/-- `S{7}.x`: the temporary is not captured as a value. -/
def memberResult : Dtor → Outcome
  | .inlineNow => .missing
  | .outOfLineEarlier => .value 7
  | .outOfLineSamePtu => .value 7
  | .outOfLineLater => .missing

/-- A standalone `S{7}` value line, which the printer captures. -/
def standaloneResult : Dtor → Outcome
  | .inlineNow => .value 0
  | .outOfLineEarlier => .duplicate
  | .outOfLineSamePtu => .value 0
  | .outOfLineLater => .valueNoDtor 0

/-- Named objects and function-body temporaries work. -/
def namedResult (_ : Dtor) : Outcome := .value 7

/-- Function-body temporaries work too. -/
def fnBodyResult (_ : Dtor) : Outcome := .value 7

/-- An earlier out-of-line destructor is re-emitted for a standalone temporary. -/
theorem standalone_out_earlier_duplicate :
    standaloneResult .outOfLineEarlier = .duplicate := rfl

/-- A later out-of-line destructor leaves the value line but misses its cleanup symbol. -/
theorem standalone_out_later_value_no_dtor :
    standaloneResult .outOfLineLater = .valueNoDtor 0 := rfl

/-- Same-PTU standalone temporary works. -/
theorem standalone_same_ptu_ok :
    standaloneResult .outOfLineSamePtu = .value 0 := rfl

/-- The member-access form works with an earlier out-of-line destructor (C43). -/
theorem member_out_earlier_ok :
    memberResult .outOfLineEarlier = .value 7 := rfl

/-- An inline destructor on the member-access form misses the symbol (C43). -/
theorem inline_member_missing : memberResult .inlineNow = .missing := rfl

/-- A named object works with an earlier out-of-line destructor. -/
theorem named_ok : namedResult .outOfLineEarlier = .value 7 := rfl

/-- A function-body temporary works with an earlier out-of-line destructor. -/
theorem fnbody_ok : fnBodyResult .outOfLineEarlier = .value 7 := rfl

/-- The duplicate differs from the same-PTU success. -/
theorem duplicate_differs :
    standaloneResult .outOfLineEarlier ≠ standaloneResult .outOfLineSamePtu := by
  decide

/-- The driver hands the standalone temporary to `ParseAndExecute`. -/
theorem use_line_action :
    ClangRepl.step [] "S{7}".toList = .act (.parseAndExecute "S{7}".toList) := by
  decide

end ClangRepl.OutOfLineDtor
