/-!
# Value printing (clang/lib/Interpreter/InterpreterValuePrinter.cpp, Value.cpp)

Replicated from llvm-project `llvmorg-23.1.0` (ea7d852a70e8):
- `Value::print` (Value.cpp 263-282): `"(" + type + ") " + data + "\n"`, nothing for `void`.
- `Interpreter::ValueDataToString` (InterpreterValuePrinter.cpp 182-337): the builtin cases, the
  floating-point format chosen by `formatFloating` (236-256), `char` arrays as strings when their
  last element is `'\0'` (194-199), pointers to `char` read as C strings (`CharPtrToString`,
  163-170), other pointers and objects by address. Every builtin type goes to the builtin
  dispatch (234-263) first: one it has no case for, `std::nullptr_t` among them, prints
  `{ error: unknown builtin type '<kind> '}`, so the `nullptr` branch (324-325) is never reached.
- `ParseAndExecute`'s dump (Interpreter.cpp 627-633): `LastValue.dump()` prints to stdout.

Types are printed by Clang's type printer (`QualTypeToString`), not replicated: each value carries
its type's text.

ClangRepl.rst: "To automatically print the value of an expression, simply write the expression in
the global scope **without a semicolon**." Its example: `int a = 1; a` prints `(int) 1`.
-/

namespace ClangRepl.Print

/-- The floating-point kinds (`BuiltinType::Float`, `Double`, `LongDouble`). -/
inductive FKind where
  | float | double | longDouble
  deriving Repr, DecidableEq

/-- What `formatFloating` tests of a value (InterpreterValuePrinter.cpp 240-251). -/
structure FVal where
  /-- `std::isnan(Val) || std::isinf(Val)`. -/
  nanOrInf : Bool := false
  /-- `Val == static_cast<decltype(Val)>(static_cast<int64_t>(Val))`. -/
  integral : Bool := false
  /-- `std::abs(Val) < 1e-4 || std::abs(Val) > 1e6`. -/
  extreme : Bool := false
  /-- The value's text as printed by a correct conversion of the chosen format. -/
  text : String := ""
  deriving Repr, DecidableEq

/-- A captured value, as `ValueDataToString` dispatches on it. -/
inductive PV where
  | bool (b : Bool)
  | int (n : Int)
  | char (c : Char)
  | floating (k : FKind) (v : FVal)
  /-- A `std::nullptr_t` (`BuiltinType::NullPtr`, kind 505 in this release). -/
  | nullptr
  /-- A `char *`: `none` is a null pointer; `some none` an address that does not hold a string
  (not mapped); `some (some s)` a C string. -/
  | charPtr (p : Option (Option String))
  /-- A scalar `wchar_t`/`char16_t`/`char32_t` (`BuiltinType` kind 467/458/459). The generated
  `SetValueNoAlloc` switch has no case for these, so printing one aborts. -/
  | wideChar (kind : Nat)
  /-- A scalar `__int128`/`unsigned __int128`; also absent from the switch. -/
  | int128
  /-- A scalar `__fp16`; also absent from the switch. -/
  | fp16
  /-- A scalar `_Float16`/`__bf16`; it is not printed at all in this release. -/
  | half
  /-- A scalar `char8_t` (builtin kind 457, C++20); the switch has no case for it. -/
  | char8
  /-- A `char8_t` array: the array path prints the unknown-builtin error for each element. -/
  | char8Array (elems : List Char)
  /-- A `char` array, all its elements. -/
  | charArray (elems : List Char)
  /-- A scalar `_BitInt(N)`: it is a builtin integer, but the printer falls through to the
  object/address branch. -/
  | bitInt (a : Nat)
  /-- An `_Atomic(T)` scalar: `AtomicType` is not a `BuiltinType`, so the printer falls
  through to the object/address branch. -/
  | atomic (a : Nat)
  /-- A `_Complex` scalar: `ComplexType` is not a `BuiltinType`, so the printer falls
  through to the object/address branch. -/
  | complex (a : Nat)
  /-- A vector value: `VectorType` is not a `BuiltinType` or array, so the printer falls
  through to the object/address branch. -/
  | vector (a : Nat)
  /-- Any other pointer or object: its address. -/
  | addr (a : Nat)
  /-- `void`. -/
  | void
  deriving Repr, DecidableEq

/-- The five formats `formatFloating` can choose (240-251). -/
inductive Spec where
  | g | f1 | g6 | lg12 | g8
  deriving Repr, DecidableEq

def Spec.text : Spec → String
  | .g => "%g" | .f1 => "%.1f" | .g6 => "%#.6g" | .lg12 => "%#.12Lg" | .g8 => "%#.8g"

/-- Whether the conversion has the `L` length modifier (reads a `long double`). -/
def Spec.long : Spec → Bool
  | .lg12 => true | _ => false

/-- The `printf` call `formatFloating` makes: its format and the type of the argument passed
(the lambda's `auto Val`). -/
structure FmtCall where
  spec : Spec
  arg : FKind
  deriving Repr, DecidableEq

/-- `formatFloating`'s choice of format from the three tests (240-251). `Suffix` is `'f'` for
`float`, `'L'` for `long double`, none for `double` (303-310). -/
def chooseSpec (k : FKind) (nanOrInf integral extreme : Bool) : Spec :=
  if nanOrInf then .g
  else if integral then .f1
  else if extreme || k == .float then .g6
  else if k == .longDouble then .lg12
  else .g8

def formatCall (k : FKind) (v : FVal) : FmtCall :=
  { spec := chooseSpec k v.nanOrInf v.integral v.extreme, arg := k }

/-- A `printf` conversion that reads a `double` (no `L` length modifier) given a `long double`
argument: undefined behavior (C11 7.21.6.1p9). On x86-64 the `long double` is passed in memory and
`%g`/`%f` read a vector register, so what prints is not the value. A `float` is promoted to
`double` through `...`, so it matches. -/
def FmtCall.mismatched (c : FmtCall) : Bool := c.arg == .longDouble && !c.spec.long

/-- The result of printing: text, or a crash (reading memory that is not there). -/
inductive Printed where
  | text (s : String)
  /-- Undefined output: a conversion read an argument of another type. -/
  | garbage
  | crash
  /-- The value line prints nothing at all (not even a newline), as `_Float16`/`__bf16` do. -/
  | silent
  deriving Repr, DecidableEq

/-- `CharPtrToString` (163-170): `"0"` for null, else the C string in quotes. -/
def charPtrToString : Option (Option String) → Printed
  | none => .text "0"
  | some none => .crash
  | some (some s) => .text ("\"" ++ s ++ "\"")

/-- `ValueDataToString` (182-337), for the cases above. -/
def dataToString : PV → Printed
  | .bool b => .text (if b then "true" else "false")
  | .int n => .text (toString n)
  | .char c => .text ("'" ++ c.toString ++ "'")
  | .floating k v =>
    let c := formatCall k v
    if c.mismatched then .garbage
    -- 240-243: NaN and infinities return before the suffix is added (pretty-print.c: `inf`).
    else if v.nanOrInf then .text v.text
    else .text (v.text ++ (match k with | .float => "f" | .longDouble => "L" | .double => ""))
  -- 234, 260-263: `std::nullptr_t` is a builtin type with no case in the switch. (The branch
  -- that returns `"nullptr\n"`, 324-325, comes after and is never reached.)
  | .nullptr => .text "{ error: unknown builtin type '505 '}"
  -- InterpreterValuePrinter.cpp 649-730: no WChar/Char16/Char32/Int128 case,
  -- `llvm_unreachable("unknown type kind!")`.
  | .wideChar _ => .crash
  | .int128 => .crash
  | .fp16 => .crash
  | .half => .silent
  | .char8 => .crash
  | .char8Array es =>
    .text ("{ " ++ ", ".intercalate
      (es.map (fun _ => "{ error: unknown builtin type '457 '}")) ++ " }")
  | .charPtr p => charPtrToString p
  | .charArray es =>
    -- 194-199: a `char` array whose last element is '\0' is printed as the C string at its start.
    if es.getLast? == some '\x00' then .text ("\"" ++ String.ofList (es.takeWhile (· != '\x00')) ++ "\"")
    else .text ("{ " ++ ", ".intercalate (es.map (fun c => "'" ++ c.toString ++ "'")) ++ " }")
  | .bitInt a => .text ("@0x" ++ String.ofList (Nat.toDigits 16 a))
  | .atomic a => .text ("@0x" ++ String.ofList (Nat.toDigits 16 a))
  | .complex a => .text ("@0x" ++ String.ofList (Nat.toDigits 16 a))
  | .vector a => .text ("@0x" ++ String.ofList (Nat.toDigits 16 a))
  | .addr a => .text ("@0x" ++ String.ofList (Nat.toDigits 16 a))
  | .void => .text ""

/-- `Value::print` (Value.cpp 263-282): nothing for `void`, else `(type) data` and a newline. -/
def print (ty : String) (v : PV) : Printed :=
  match v with
  | .void => .text ""
  | _ =>
    match dataToString v with
    | .text d => .text ("(" ++ ty ++ ") " ++ d ++ "\n")
    | .garbage => .garbage
    | .crash => .crash
    | .silent => .silent

/-! ## Theorems -/

/-- **_Float16/__bf16 value printing is silent**: the line produces no output at all, unlike
the aborting `__fp16`; `(float)h` does print (C17). -/
theorem print_half_silent :
    print "_Float16" .half = .silent := by
  decide

/-- `char16_t` (kind 458) hits the same missing switch case. -/
theorem print_char16_crash :
    print "char16_t" (.wideChar 458) = .crash := by
  decide

/-- `char32_t` (kind 459) hits the same missing switch case. -/
theorem print_char32_crash :
    print "char32_t" (.wideChar 459) = .crash := by
  decide

/-- **A scalar `__fp16` aborts the REPL** for the same missing-switch-case reason (C15). -/
theorem print_fp16_crash :
    print "__fp16" .fp16 = .crash := by
  decide

/-- **A scalar `__int128`/`unsigned __int128` aborts the REPL** for the same missing-switch-case
reason (C15). -/
theorem print_int128_crash :
    print "__int128" .int128 = .crash := by
  decide

/-- **A scalar `wchar_t`/`char16_t`/`char32_t` aborts the REPL**: the generated
`__clang_Interpreter_SetValueNoAlloc` switch has no case for those builtin kinds and reaches
`llvm_unreachable("unknown type kind!")` (InterpreterValuePrinter.cpp 649-730). C15. -/
theorem print_wideChar_crash :
    print "wchar_t" (.wideChar 467) = .crash := by
  decide

/-- **`nullptr` prints an error in place of its value** (234, 260-263): `std::nullptr_t` is a
builtin type, so the builtin dispatch takes it before the `isNullPtrType` branch (324-325) and its
switch has no case for it. (A first version of this replica took the `nullptr` branch and
predicted `"nullptr\n"` and a blank line; clang-repl 23.1.0 printed this instead.) -/
theorem print_nullptr :
    print "std::nullptr_t" .nullptr = .text "(std::nullptr_t) { error: unknown builtin type '505 '}\n" := by
  decide

/-- Every other builtin prints on one line. -/
theorem print_int (n : Int) : print "int" (.int n) = .text ("(int) " ++ toString n ++ "\n") := rfl

/-- **`long double` values that are integral, very small or very large are printed with a `double`
conversion** (244-247): the `%.1f`, `%#.6g` and `%g` branches have no `L` modifier, but the lambda
passes its `long double` argument. Only the remaining branch (`%#.12Lg`) is right. -/
theorem longDouble_mismatched (v : FVal) (h : v.nanOrInf = true ∨ v.integral = true ∨ v.extreme = true) :
    (formatCall .longDouble v).mismatched = true := by
  have key : ∀ n i e : Bool, (n = true ∨ i = true ∨ e = true) →
      (FmtCall.mk (chooseSpec .longDouble n i e) .longDouble).mismatched = true := by decide
  exact key _ _ _ h

/-- The one `long double` branch that reads its argument right: a non-integral value between
`1e-4` and `1e6`. -/
theorem longDouble_ok (v : FVal) (h1 : v.nanOrInf = false) (h2 : v.integral = false) (h3 : v.extreme = false) :
    (formatCall .longDouble v).mismatched = false := by
  simp only [formatCall, h1, h2, h3]; decide

/-- `float` and `double` always match their conversion. -/
theorem double_ok (v : FVal) : (formatCall .double v).mismatched = false := rfl

theorem float_ok (v : FVal) : (formatCall .float v).mismatched = false := rfl

/-- So **`(long double)1` prints garbage** (no crash): its value is integral. -/
theorem print_longDouble_one : print "long double" (.floating .longDouble { integral := true, text := "1.0" }) = .garbage := by
  decide

/-- While `1.5L` prints right. -/
theorem print_longDouble_half :
    print "long double" (.floating .longDouble { text := "1.50000000000" }) = .text "(long double) 1.50000000000L\n" := by
  decide

/-- **A `char *` that does not point to a string crashes the REPL** (163-170, 328-330): the
printer reads it as a C string. The expression itself is fine to evaluate (`(const char*)1`). -/
theorem print_bad_charPtr : print "const char *" (.charPtr (some none)) = .crash := rfl

/-- **A `char` array ending in `'\0'` prints only up to its first `'\0'`** (194-199): `{'a', 0, 'b', 0}`
prints as `"a"`, the `b` hidden. -/
theorem print_charArray_hides : print "char[4]" (.charArray ['a', '\x00', 'b', '\x00']) = .text "(char[4]) \"a\"\n" := by
  decide

/-- **A scalar `_BitInt(N)` prints as a stack address, not its value** (C25): the printer
classifies it like an object and emits `@0x...`. Even zero prints an address; a `_BitInt` array
prints the element addresses. -/
theorem bitInt_prints_address (a : Nat) :
    dataToString (.bitInt a) = dataToString (.addr a) := rfl

/-- The exact value line for `_BitInt(17) x = 1; x`. -/
theorem print_bitInt_one :
    print "_BitInt(17)" (.bitInt 1) = .text "(_BitInt(17)) @0x1\n" := by
  decide

/-- The control: casting to `long long` prints the value, so the value itself is fine. -/
theorem print_bitInt_cast : print "long long" (.int 1) = .text "(long long) 1\n" := by
  decide

/-- **An `_Atomic(T)` scalar prints as a stack address, not its value** (C33): `AtomicType` is
not a builtin type and has no printer case, so it falls through to the object/address branch.
`_Atomic int a = 1; a` prints `(_Atomic(int)) @0x...`; an atomic array prints element addresses. -/
theorem atomic_prints_address (a : Nat) :
    dataToString (.atomic a) = dataToString (.addr a) := rfl

/-- The exact shape of an `_Atomic(int)` value line, for an address `a`. -/
theorem print_atomic (a : Nat) :
    print "_Atomic(int)" (.atomic a) =
      .text ("(_Atomic(int)) @0x" ++ String.ofList (Nat.toDigits 16 a) ++ "\n") := rfl

/-- **A scalar `char8_t` aborts the REPL** (C37): kind 457 is absent from the
`SetValueNoAlloc` switch, like the wide-character kinds in C15. -/
theorem print_char8_crash : print "char8_t" .char8 = .crash := by
  decide

set_option maxRecDepth 10000

/-- **A `char8_t` array prints `unknown builtin type '457 '` per element** (C37); the array
path reports the missing kind instead of crashing. -/
theorem print_char8_array :
    print "char8_t[3]" (.char8Array ['A', 'B', '\x00']) =
      .text "(char8_t[3]) { { error: unknown builtin type '457 '}, { error: unknown builtin type '457 '}, { error: unknown builtin type '457 '} }\n" := by
  decide

end ClangRepl.Print

namespace ClangRepl.Print

/-- The documented case (clang/test/Interpreter/pretty-print.c): `long double tau = 6.2831853; tau`
prints `(long double) 6.28318530000L`, the `%#.12Lg` branch. -/
theorem print_tau :
    print "long double" (.floating .longDouble { text := "6.28318530000" }) = .text "(long double) 6.28318530000L\n" := by
  decide

/-- pretty-print.c: `1.0f / 0.0f` prints `(float) inf`, no suffix. -/
theorem print_float_inf : print "float" (.floating .float { nanOrInf := true, text := "inf" }) = .text "(float) inf\n" := by
  decide

/-- A `long double` infinity goes through `%g` with a `long double` argument: garbage too. -/
theorem print_longDouble_inf : print "long double" (.floating .longDouble { nanOrInf := true, text := "inf" }) = .garbage := by
  decide

/-- pretty-print.c: `const char* c_null_str = 0; c_null_str` prints `(const char *) 0`; and
`int * ptr = (int*)0x123; ptr` prints the address. A `char` pointer to the same address crashes. -/
theorem print_null_charPtr : print "const char *" (.charPtr none) = .text "(const char *) 0\n" := rfl

/-- **A `_Complex` scalar prints as a stack address, not its value** (C38): `ComplexType` is
not a builtin type and has no printer case, so it falls through to the object/address branch.
`__real__`/`__imag__` show the components correctly. -/
theorem complex_prints_address (a : Nat) :
    dataToString (.complex a) = dataToString (.addr a) := rfl

/-- The exact shape of a `_Complex double` value line, for an address `a`. -/
theorem print_complex (a : Nat) :
    print "_Complex double" (.complex a) =
      .text ("(_Complex double) @0x" ++ String.ofList (Nat.toDigits 16 a) ++ "\n") := rfl

/-- **A vector value prints as a stack address, not its elements** (C39): `VectorType` is not
a `BuiltinType` or a constant array, so it falls through to the object/address branch. -/
theorem vector_prints_address (a : Nat) :
    dataToString (.vector a) = dataToString (.addr a) := rfl

/-- The exact shape of a vector value line, for a type label `ty` and address `a`. -/
theorem print_vector (ty : String) (a : Nat) :
    print ty (.vector a) =
      .text ((("(" ++ ty ++ ") ") ++ ("@0x" ++ String.ofList (Nat.toDigits 16 a))) ++ "\n") :=
  rfl

end ClangRepl.Print
