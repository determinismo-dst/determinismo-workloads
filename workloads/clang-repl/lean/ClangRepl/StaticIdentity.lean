import ClangRepl.Driver

/-!
# C63: internal-linkage functions and variables get a fresh copy per PTU

```
static int f(){ static int n = 0; return ++n; }
f()
f()
f()
1
```

`f` has internal linkage, so the later PTUs emit their own copy instead of referring to the one
entity. The static local resets each time: the three calls print `1`, `1`, `1` instead of
`1`, `2`, `3`; `auto p = &f;` then `p == &f` is false; and a write to `static int x` in one PTU
is lost when a later PTU reads its own copy (`x = 1;` then `x` prints 0). Anonymous-namespace
functions behave the same. External, inline, template, and static-member functions share one
entity and count 1, 2, 3; inline/global/constexpr variables have stable addresses. Native C++
counts 1, 2, 3.
-/

namespace ClangRepl.StaticIdentity

inductive Linkage where
  | internalStatic
  | external
  | inlineLinkage
  deriving Repr, DecidableEq

/-- The value returned by call `n` (0-based) of a `static int n = 0; return ++n;` function. -/
def counterValue : Linkage → Nat → Nat
  | .internalStatic, _ => 1
  | .external, n => n + 1
  | .inlineLinkage, n => n + 1

/-- Whether `&f` compares equal across two inputs. -/
def addressStable : Linkage → Bool
  | .internalStatic => false
  | .external => true
  | .inlineLinkage => true

/-- A write to a static global in one PTU, read in a later PTU. -/
def writeThenRead : Linkage → Nat
  | .internalStatic => 0
  | .external => 1
  | .inlineLinkage => 1

/-- Native one-TU counter value after three calls. -/
def nativeValue : Nat := 3

/-- The static counter resets on each PTU. -/
theorem static_counter_resets : counterValue .internalStatic 2 = 1 := rfl

/-- An external function counts up. -/
theorem external_counter_counts : counterValue .external 2 = 3 := rfl

/-- An inline function counts up. -/
theorem inline_counter_counts : counterValue .inlineLinkage 2 = 3 := rfl

/-- The static counter differs from the inline counter. -/
theorem static_differs :
    counterValue .internalStatic 2 ≠ counterValue .inlineLinkage 2 := by
  decide

/-- The static function address is not stable across inputs. -/
theorem static_address_differs : addressStable .internalStatic = false := rfl

/-- A write to a static global is lost in a later PTU. -/
theorem static_write_lost : writeThenRead .internalStatic = 0 := rfl

/-- Native one-TU compilation counts to 3. -/
theorem native_counts : nativeValue = 3 := rfl

/-- The driver hands the call to `ParseAndExecute`. -/
theorem call_line_action :
    ClangRepl.step [] "f()".toList = .act (.parseAndExecute "f()".toList) := by
  decide

end ClangRepl.StaticIdentity
