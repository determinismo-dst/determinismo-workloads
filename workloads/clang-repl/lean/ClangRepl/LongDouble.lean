import ClangRepl.Print

/-!
# Why C5 (`long-double-integral`) is NOT REPRODUCED on arm64

C5 is the printer's `long double` mismatch: `formatFloating` builds `%g`, `%.1f`, and `%#.6g`
without an `L` modifier but passes a `long double` argument. On x86_64 macOS `long double` is
80-bit extended precision, so those conversions read the wrong bytes and print garbage.

On arm64 macOS `long double` is IEEE binary64, exactly `double`:

```
__LDBL_MANT_DIG__      -> (int) 53
__SIZEOF_LONG_DOUBLE__ -> (int) 8
sizeof(long double)    -> (unsigned long) 8
sizeof(double)         -> (unsigned long) 8
long double one = 1; one -> (long double) 1.0L
long double tau = 6.2831853; tau -> (long double) 6.28318530000L
```

The argument is passed as a `double`, so the conversions are correct and the C5 bug cannot
manifest. The real case `long-double-integral` is therefore NOT REPRODUCED on this machine,
not a failure of the prediction.
-/

namespace ClangRepl.LongDouble

/-- The two macOS ABIs relevant to clang-repl. -/
inductive Platform where
  | arm64MacOS
  | x86_64MacOS
  deriving Repr, DecidableEq

/-- The representation of `long double`. -/
inductive Format where
  /-- IEEE binary64, the same as `double`. -/
  | binary64
  /-- x87 80-bit extended precision. -/
  | x87Extended
  deriving Repr, DecidableEq

def format : Platform → Format
  | .arm64MacOS => .binary64
  | .x86_64MacOS => .x87Extended

/-- `sizeof(long double)`. -/
def sizeOf : Format → Nat
  | .binary64 => 8
  | .x87Extended => 16

/-- `__LDBL_MANT_DIG__`. -/
def mantissaBits : Format → Nat
  | .binary64 => 53
  | .x87Extended => 64

/-- The C5 conversion mismatch needs the 80-bit format; on binary64 the conversion is a
`double` conversion and is correct. -/
def c5Applies : Platform → Bool
  | .arm64MacOS => false
  | .x86_64MacOS => true

theorem arm64_size : sizeOf (format .arm64MacOS) = 8 := rfl

theorem arm64_mantissa : mantissaBits (format .arm64MacOS) = 53 := rfl

theorem arm64_longDouble_is_double : format .arm64MacOS = .binary64 := rfl

theorem arm64_c5_not_applicable : c5Applies .arm64MacOS = false := rfl

theorem x86_c5_applicable : c5Applies .x86_64MacOS = true := rfl

/-- On arm64 the `long double` printer sees the same representation as `double`, whose
conversion always matches (`Print.double_ok`). -/
theorem arm64_conversion_is_double (v : ClangRepl.Print.FVal) :
    format .arm64MacOS = .binary64 ∧
      (ClangRepl.Print.formatCall .double v).mismatched = false :=
  ⟨rfl, ClangRepl.Print.double_ok v⟩

end ClangRepl.LongDouble
