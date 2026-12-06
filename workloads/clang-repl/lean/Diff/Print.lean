import Gen.Run
import ClangRepl.Print

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

/-!
# The translated value printer

The hand replica (`ClangRepl.Print`) says what `InterpreterValuePrinter.cpp`'s
`CharPtrToString` and `ValueDataToString` do. This runs the code cpp2lean generated from that
file on a byte-level heap, with models for the calls it makes outside the translated code: libc
(`__builtin_strlen`, `memcpy`, ...), libstdc++'s `std::string` growth (`_M_create`, `_M_append`)
and the few Clang type queries the value printer asks. The fake type is a builtin whose kind is a
parameter: 505 (`std::nullptr_t`), 469 (`int`) and 453 (`bool`) below.

The theorems below are about `Gen.«...»`, the translated C++, not about the hand replica.
-/

namespace Diff

open Cpp Gen

/-- Read a C string (up to its NUL), as a `List Char` the kernel can reduce. -/
def readCString.go : Val → Nat → List Char → M String
  | _, 0, _ => fault "readCString: no NUL"
  | q, k + 1, acc => do
    match ← load q (.int 1 false) with
    | .int 0 => pure (String.ofList acc.reverse)
    | .int c => readCString.go (← ptrAdd q 1) k (Char.ofNat c.toNat :: acc)
    | _ => fault "readCString: a byte that is not known"

def readCString (p : Val) : M String := readCString.go p 100000 []

/-- The bytes at `p`, `n` of them. -/
def readBytes.go : Val → Nat → List UInt8 → M (List UInt8)
  | _, 0, acc => pure acc.reverse
  | q, n + 1, acc => do
    match ← load q (.int 1 false) with
    | .int c => readBytes.go (← ptrAdd q 1) n (UInt8.ofNat c.toNat :: acc)
    | _ => fault "readBytes: a byte that is not known"

def readBytes (p : Val) (n : Nat) : M (List UInt8) := readBytes.go p n []

/-- Write bytes at `p`, then a NUL. -/
def writeBytes.go : Val → List UInt8 → M Unit
  | _, [] => pure ()
  | p, b :: bs => do
    store p (.int 1 false) (.int b.toNat)
    writeBytes.go (← ptrAdd p 1) bs

def writeBytes (p : Val) (bs : List UInt8) : M Unit := do
  writeBytes.go p bs
  store (← ptrAdd p bs.length) (.int 1 false) (.int 0)

/-- The string a `std::string` object holds: its data pointer at 0, its size at 8. -/
def readStdString (p : Val) : M String := do
  let n ← (← load (← ptrAdd p 8) (.int 8 false)).toInt
  let d ← load p .ptr
  let bs ← readBytes d n.toNat
  pure (String.ofList (bs.map fun b => Char.ofNat b.toNat))

/-- Write a `std::string` object at `p` with the given contents (data at 0, size at 8,
capacity at 16). -/
def writeStdString (p : Val) (s : String) : M Unit := do
  let bytes := s.toUTF8.toList
  let data ← alloc (bytes.length + 1) "string buffer"
  writeBytes data bytes
  store p .ptr data
  store (← ptrAdd p 8) (.int 8 false) (.int bytes.length)
  store (← ptrAdd p 16) (.int 8 false) (.int bytes.length)

/-- `std::string::_M_create(size_type &, size_type)`: libstdc++ (basic_string.tcc) allocates the
requested capacity plus one, writes the capacity back through the reference, and returns the
buffer. -/
def mCreate (args : List Val) : M Val := do
  match args with
  | [this, capRef, _old] =>
    let cap ← (← load capRef (.int 8 false)).toInt
    let p ← alloc (cap.toNat + 1) "string buffer"
    store capRef (.int 8 false) (.int cap)
    store this .ptr p
    store (← ptrAdd this 16) (.int 8 false) (.int cap)
    pure p
  | _ => fault "_M_create: arguments"

/-- `std::string::_M_replace(pos, len1, s, len2)`: replace `[pos, pos+len1)` with the `len2`
bytes at `s`. -/
def mReplace (args : List Val) : M Val := do
  match args with
  | [this, pos, len1, s, n] =>
    let pos := (← pos.toInt).toNat
    let len1 := (← len1.toInt).toNat
    let n := (← n.toInt).toNat
    let sz ← load (← ptrAdd this 8) (.int 8 false)
    let oldSize ← sz.toInt
    let oldPtr ← load this .ptr
    let old ← readBytes oldPtr oldSize.toNat
    let new ← readBytes s n
    let pre := old.take pos
    let suf := old.drop (pos + len1)
    let total := pre.length + new.length + suf.length
    let p ← alloc (total + 1) "string buffer"
    for (b, i) in pre.zipIdx do
      store (← ptrAdd p i) (.int 1 false) (.int b.toNat)
    for (b, i) in new.zipIdx do
      store (← ptrAdd p (pre.length + i)) (.int 1 false) (.int b.toNat)
    for (b, i) in suf.zipIdx do
      store (← ptrAdd p (pre.length + new.length + i)) (.int 1 false) (.int b.toNat)
    store (← ptrAdd p total) (.int 1 false) (.int 0)
    store this .ptr p
    store (← ptrAdd this 8) (.int 8 false) (.int total)
    store (← ptrAdd this 16) (.int 8 false) (.int total)
    pure this
  | _ => fault "_M_replace: arguments"

/-- `std::string::_M_assign(const std::string &)`: copy the source's bytes into a new block. -/
def mAssign (args : List Val) : M Val := do
  match args with
  | [this, src] => do
    let sz ← load (← ptrAdd src 8) (.int 8 false)
    let n ← sz.toInt
    let d ← load src .ptr
    let bs ← readBytes d n.toNat
    let p ← alloc (n.toNat + 1) "string buffer"
    for (b, i) in bs.zipIdx do
      store (← ptrAdd p i) (.int 1 false) (.int b.toNat)
    store (← ptrAdd p bs.length) (.int 1 false) (.int 0)
    store this .ptr p
    store (← ptrAdd this 8) (.int 8 false) (.int n)
    store (← ptrAdd this 16) (.int 8 false) (.int n)
    pure this
  | _ => fault "_M_assign: arguments"

/-- `std::string::_M_append(const char *, size_type)`: libstdc++ copies the current string and the
new bytes into a new block and points the object at it. -/
def mAppend (args : List Val) : M Val := do
  match args with
  | [this, s, n] =>
    let n ← match n with
      | .int k => pure k.toNat
      | v => fault s!"mAppend: n = {repr v}, s = {repr s}"
    let sz ← load (← ptrAdd this 8) (.int 8 false)
    let oldSize ← match sz with
      | .int k => pure k
      | v => (fault s!"mAppend: size = {repr v}" : M Int)
    let oldPtr ← load this .ptr
    let old ← readBytes oldPtr oldSize.toNat
    let new ← readBytes s n
    let total := old.length + new.length
    let p ← alloc (total + 1) "string buffer"
    for (b, i) in old.zipIdx do
      store (← ptrAdd p i) (.int 1 false) (.int b.toNat)
    for (b, i) in new.zipIdx do
      store (← ptrAdd p (old.length + i)) (.int 1 false) (.int b.toNat)
    store (← ptrAdd p total) (.int 1 false) (.int 0)
    store this .ptr p
    store (← ptrAdd this 8) (.int 8 false) (.int total)
    store (← ptrAdd this 16) (.int 8 false) (.int total)
    pure this
  | _ => fault "_M_append: arguments"

/-- The `BuiltinType` kind the fake type has, set by a run in `extState` (505 by default). -/
def builtinKind : M Int := do
  match (← get).extState.lookup "builtinKind" with
  | some (.int k) => pure k
  | _ => pure 505

/-- Whether the fake type is a builtin. `typeIsBuiltin = 0` selects the object/address fallback. -/
def typeIsBuiltin : M Bool := do
  match (← get).extState.lookup "typeIsBuiltin" with
  | some (.int 0) => pure false
  | _ => pure true

/-- The `std::string` a `raw_string_ostream` writes into: the pointer at offset 48. -/
def streamString (this : Val) : M Val := do load (← ptrAdd this 48) .ptr

/-- Append bytes to the string a `raw_string_ostream` writes into. -/
def streamAppendBytes (this : Val) (bs : List UInt8) : M Unit := do
  let str ← streamString this
  let p ← alloc (bs.length + 1) "stream bytes"
  for (b, i) in bs.zipIdx do
    store (← ptrAdd p i) (.int 1 false) (.int b.toNat)
  store (← ptrAdd p bs.length) (.int 1 false) (.int 0)
  let _ ← mAppend [str, p, .int bs.length]
  pure ()

def streamAppendString (this : Val) (s : String) : M Unit :=
  streamAppendBytes this (s.toUTF8.toList)

def recordExt (name : String) : M Unit := do
  let w ← get
  let tr := match w.extState.lookup "trace" with
    | some (.fn s) => s
    | _ => ""
  set { w with extState := ("trace", .fn (tr ++ "\n" ++ name)) :: w.extState.filter (fun p => p.1 != "trace") }

def lastTrace (w : World) (n : Nat) : String :=
  let tr := match w.extState.lookup "trace" with
    | some (.fn s) => s
    | _ => ""
  String.intercalate "\n" ((tr.splitOn "\n").reverse.take n).reverse

/-- A `llvm::StringRef`: its data pointer and length. -/
def readStringRef (p : Val) : M (String × Nat) := do
  let d ← load p .ptr
  let n ← (← load (← ptrAdd p 8) (.int 8 false)).toInt
  let bs ← readBytes d n.toNat
  pure (String.ofList (bs.map fun b => Char.ofNat b.toNat), n.toNat)

def findFirstNotOf.go (cs : List Char) (i : Nat) : List Char → Option Nat
  | [] => none
  | c :: rest => if cs.contains c then findFirstNotOf.go cs (i + 1) rest else some i

def findLastNotOf.go (cs : List Char) : List (Char × Nat) → Option Nat
  | [] => none
  | (c, i) :: rest => if cs.contains c then findLastNotOf.go cs rest else some i

/-- `StringRef::find_first_not_of`. -/
def findFirstNotOf (this chars : Val) (startAt : Int) : M Val := do
  let (s, _) ← readStringRef this
  let (cs, _) ← readStringRef chars
  let start := if startAt < 0 then 0 else startAt.toNat
  pure (.int (match findFirstNotOf.go cs.toList start (s.toList.drop start) with
    | some i => i
    | none => -1))

/-- `StringRef::find_last_not_of`. -/
def findLastNotOf (this chars : Val) (startAt : Int) : M Val := do
  let (s, n) ← readStringRef this
  let (cs, _) ← readStringRef chars
  let start := if startAt < 0 || startAt.toNat >= n then (if n == 0 then 0 else n - 1) else startAt.toNat
  let rev := (s.toList.zipIdx).reverse
  let dropped := rev.drop (if n == 0 then 0 else n - 1 - start)
  pure (.int (match findLastNotOf.go cs.toList dropped with
    | some i => i
    | none => -1))

def lowerChar (c : Char) : Char :=
  if c.toNat >= 65 && c.toNat <= 90 then Char.ofNat (c.toNat + 32) else c

def endsWithInsensitive (this suffix : Val) : M Val := do
  let (s, _) ← readStringRef this
  let (t, _) ← readStringRef suffix
  let sl := s.toList.map lowerChar
  let tl := t.toList.map lowerChar
  pure (.int (if tl.isSuffixOf sl then 1 else 0))

/-- `std::string::rfind(const char *, pos, n)`. -/
def rfindFrom (hay needle : List Char) : Nat → Option Nat
  | 0 => if hay.take needle.length == needle then some 0 else none
  | i + 1 =>
    if (hay.drop (i + 1)).take needle.length == needle then some (i + 1)
    else rfindFrom hay needle i

def rfindCStr (this s : Val) (pos n : Nat) : M Val := do
  let (hs, _) ← readStringRef this
  let bytes ← readBytes s n
  let needle := bytes.map fun b => Char.ofNat b.toNat
  let hay := hs.toList
  if hay.length < needle.length then pure (.int (-1))
  else
    let start := min pos (hay.length - needle.length)
    pure (.int (match rfindFrom hay needle start with | some i => i | none => -1))

/-- The external calls the translated printer makes. Anything cpp2lean translated dispatches back
through `call`; anything else is modeled or stops the run. -/
def printExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val := do
  recordExt name
  match name, args with
  | "__builtin_is_constant_evaluated", [] => pure (.int 0)
  | "__builtin_isnan", [v] => match v with
      | .flt x => pure (.int (if x.isNaN then 1 else 0))
      | _ => fault "__builtin_isnan: not a float"
  | "__builtin_isinf", [v] => match v with
      | .flt x => pure (.int (if x.isInf then 1 else 0))
      | _ => fault "__builtin_isinf: not a float"
  | "__builtin_fabsl", [v] => match v with
      | .flt x => pure (.flt (if x < 0.0 then -x else x))
      | _ => fault "__builtin_fabsl: not a float"
  | "_ZN4llvm25llvm_unreachable_internalEPKcS1_j", _ => fault "llvm_unreachable"
  -- The Clang Value ABI boundary: the generated Value ctor calls into a real Interpreter/AST;
  -- the switch under test is the generated SetValueNoAlloc body below.
  | "_ZN5clang5ValueC1EPKNS_11InterpreterEPv", [this, interp, ty]
  | "_ZN5clang5ValueC2EPKNS_11InterpreterEPv", [this, interp, ty] => do
      memset this 0 48
      store (← ptrAdd this 0) .ptr interp
      store (← ptrAdd this 8) .ptr ty
      store (← ptrAdd this 32) (.int 4 false) (.int 1)
      pure .unit
  | "_ZN5clang5ValueaSEOS0_", [this, rhs] => do
      memcpy this rhs 48
      pure this
  | "__builtin_expect", [v, _] => pure v
  -- Clang's type queries: the fake type is a `BuiltinType`, kind 505 (`std::nullptr_t`), and
  -- every predicate not on the nullptr path answers "no".
  | "_ZNK5clang11Interpreter19getCompilerInstanceEv", _ => pure (.ptr 100 0)
  | "_ZNK5clang16CompilerInstance7getSemaEv", _ => pure (.ptr 101 0)
  | "_ZNK5clang4Sema13getASTContextEv", _ => pure (.ptr 102 0)
  | "_ZNK5clang10ASTContext22getAsConstantArrayTypeENS_8QualTypeE", _ => pure .null
  | "_ZN5clang10ASTContext11hasSameTypeENS_8QualTypeES1_", _ => pure (.int 0)
  | "_ZNK5clang7CanQualINS_4TypeEEcvNS_8QualTypeEEv", [_, sret] => do
      store sret .ptr .null; pure sret
  | "_ZN5clang8QualType16getFromOpaquePtrEPKv", [sret, p] => store sret .ptr p; pure sret
  | "_ZNK5clang8QualType16getCanonicalTypeEv", [q, sret] => do
      store sret .ptr (← load q .ptr); pure sret
  | "_ZNK5clang8QualType16getDesugaredTypeERKNS_10ASTContextE", [q, sret, _ctx] => do
      store sret .ptr (← load q .ptr); pure sret
  | "_ZNK5clang8QualType19getNonReferenceTypeEv", [q, sret] => do
      store sret .ptr (← load q .ptr); pure sret
  | "_ZNK5clang8QualType14getAsOpaquePtrEv", [q] => load q .ptr
  | "_ZNK5clang8QualTypeptEv", [q] => load q .ptr
  | "_ZNK5clang4Type5getAsINS_11BuiltinTypeEEEPKT_v", [t] => do
      if (← typeIsBuiltin) then pure t else pure .null
  | "_ZNK5clang4Type13getAsEnumDeclEv", _ => pure .null
  | "_ZNK5clang4Type6castAsINS_11BuiltinTypeEEEPKT_v", [t] => pure t
  -- The type printer is Clang's (`QualTypeToString`); for the int value it says "int".
  | "_ZNK5clang11Interpreter17ValueTypeToStringB5cxx11ERKNS_5ValueE", [_, sret, _] => do
      let name := match (← get).extState.lookup "typeName" with
        | some (.fn s) => s
        | _ => "int"
      let bytes := name.toUTF8.toList
      let p ← alloc (bytes.length + 1) "type name"
      writeBytes p bytes
      store sret .ptr p
      store (← ptrAdd sret 8) (.int 8 false) (.int bytes.length)
      store (← ptrAdd sret 16) (.int 8 false) (.int bytes.length)
      pure sret
  | "_ZNK4llvm9StringRef17find_first_not_ofES0_m", [this, chars, startAt] =>
      findFirstNotOf this chars (← startAt.toInt)
  | "_ZNK4llvm9StringRef16find_last_not_ofES0_m", [this, chars, startAt] =>
      findLastNotOf this chars (← startAt.toInt)
  | "_ZNK4llvm9StringRef21ends_with_insensitiveES0_", [this, suffix] =>
      endsWithInsensitive this suffix
  | "_ZNK5clang4Type10isVoidTypeEv", _ => pure (.int 0)
  | "_ZNK5clang4Type13isBuiltinTypeEv", _ => do
      pure (.int (if (← typeIsBuiltin) then 1 else 0))
  | "_ZNK5clang11BuiltinType7getKindEv", _ => pure (.int (← builtinKind))
  | "_ZNK5clang4Type13isPointerTypeEv", _ => pure (.int 0)
  | "_ZNK5clang4Type19isMemberPointerTypeEv", _ => pure (.int 0)
  | "_ZNK5clang4Type14isFunctionTypeEv", _ => pure (.int 0)
  | "_ZNK5clang4Type14isEnumeralTypeEv", _ => pure (.int 0)
  | "_ZNK5clang4Type13isNullPtrTypeEv", _ => do
      pure (.int (if (← typeIsBuiltin) && (← builtinKind) == 505 then 1 else 0))
  | "_ZNK5clang5Value6getPtrEv", [v] => load (← ptrAdd v 16) .ptr
  | "_ZN4llvm11raw_ostreamlsEPKv", [this, p] => do
      let s := match p with
        | .ptr _ o => "0x" ++ String.ofList (Nat.toDigits 16 o.toNat)
        | _ => "0x0"
      streamAppendString this s
      pure this
  | "__builtin_strlen", [p] => do let s ← readCString p; pure (.int s.length)
  | "strlen", [p] => do let s ← readCString p; pure (.int s.length)
  | "__builtin_memcpy", [d, s, n] => memcpy d s (← n.toInt).toNat; pure d
  | "memcpy", [d, s, n] => memcpy d s (← n.toInt).toNat; pure d
  | "memmove", [d, s, n] => memcpy d s (← n.toInt).toNat; pure d
  | "memset", [d, c, n] => memset d (← c.toInt) (← n.toInt).toNat; pure d
  | "__builtin_memcmp", [a, b, n] => pure (.int (← memcmp a b (← n.toInt).toNat))
  | "memcmp", [a, b, n] => pure (.int (← memcmp a b (← n.toInt).toNat))
  | "_Znwm", [n] | "_Znam", [n] => alloc (← n.toInt).toNat "operator new"
  | "_ZdlPv", [_] | "_ZdaPv", [_] | "_ZdlPvm", [_, _] | "_ZdaPvm", [_, _] => pure .unit
  | "__builtin_operator_delete", _ => pure .unit
  | "__builtin_operator_new", [n] => alloc (← n.toInt).toNat "operator new"
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE9_M_createERmm", args => mCreate args
  | "_ZNKSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE5rfindEPKcmm", [this, s, pos, n] => do
      rfindCStr this s (← pos.toInt).toNat (← n.toInt).toNat
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE9_M_appendEPKcm", args => mAppend args
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE9_M_assignERKS4_", args => mAssign args
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE10_M_replaceEmmPKcm", args => mReplace args
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE12_M_constructEmc", [this, n, c] => do
      let n := (← n.toInt).toNat
      let c := (← c.toInt).toNat
      let data ← if n ≤ 15 then ptrAdd this 16 else alloc (n + 1) "string buffer"
      for i in [0:n] do
        store (← ptrAdd data i) (.int 1 false) (.int c)
      store (← ptrAdd data n) (.int 1 false) (.int 0)
      store this .ptr data
      store (← ptrAdd this 8) (.int 8 false) (.int n)
      if n > 15 then store (← ptrAdd this 16) (.int 8 false) (.int n)
      pure this
  | "_ZNSt7__cxx1112basic_stringIcSt11char_traitsIcESaIcEE12_M_constructEmc", _ => fault "_M_construct: arguments"
  | "_ZN4llvm11raw_ostream16SetBufferAndModeEPcmNS0_10BufferKindE", _ => pure .unit
  | "_ZN4llvm11raw_ostreamD1Ev", _ | "_ZN4llvm11raw_ostreamD2Ev", _ => pure .unit
  | "_ZN4llvm11raw_ostream5flushEv", _ => pure .unit
  | "_ZN4llvm11raw_ostream5writeEPKcm", [this, p, n] => do
      streamAppendBytes this (← readBytes p (← n.toInt).toNat); pure this
  | "_ZN4llvm11raw_ostream5writeEh", [this, c] => do
      streamAppendBytes this [UInt8.ofNat (← c.toInt).toNat]; pure this
  | "_ZN4llvm11raw_ostreamlsEc", [this, c] => do
      streamAppendBytes this [UInt8.ofNat (← c.toInt).toNat]; pure this
  | "_ZN4llvm11raw_ostreamlsEPKc", [this, p] => do
      streamAppendString this (← readCString p); pure this
  | "_ZN4llvm11raw_ostreamlsEl", [this, v]
  | "_ZN4llvm11raw_ostreamlsEx", [this, v] => do
      streamAppendString this (toString (← v.toInt)); pure this
  | "_ZN4llvm11raw_ostreamlsEm", [this, v]
  | "_ZN4llvm11raw_ostreamlsEy", [this, v] => do
      streamAppendString this (toString (← v.toInt)); pure this
  | "_ZN5clang26IncrementalExecutorBuilder22UpdateOrcRuntimePathCBMUlRKNS_6driver11CompilationEE_D1Ev", _ => pure .unit
  | "__assert_fail", _ => fault "assertion failed"
  | "_ZSt19__throw_logic_errorPKc", _ => fault "throw std::logic_error"
  | "_ZSt20__throw_length_errorPKc", _ => fault "throw std::length_error"
  | _, _ =>
    match Fn.ofName name with
    | .ext _ => fault s!"external function without a model: {name}"
    | _ => call name args

/-- Fuel for the generated calls: the printer's deepest path (a `std::string` append) is a few
dozen calls. -/
def printFuel : Nat := 4000

def printCall (f : Fn) (args : List Val) : M Val := run printExt printFuel f args

/-- A dispatcher for the non-builtin printer: the generated `Value::print`/`printData`/
`ValueDataToString` bodies run, while the one library call that needs heap-grown `std::string`
concatenation (`std::operator+(const char *, string &&)`) is modeled directly. This is an
external-library stub; the clang-repl function bodies remain generated. -/
def addrCall : Nat → Fn → List Val → M Val
  | 0, _, _ => throw .fuel
  | n + 1, .c9 .«std::operator+(const char *, basic_string<char, struct std::char_traits<char>, class std::allocator<char> > &&)»,
      [sret, a, b] => do
    let sa ← readCString a
    let sb ← readStdString b
    writeStdString sret (sa ++ sb)
    pure sret
  | _ + 1, .c9 .«std::operator+(const char *, basic_string<char, struct std::char_traits<char>, class std::allocator<char> > &&)», _ =>
    fault "operator+ arguments"
  | n + 1, .c21 .«clang::Interpreter::ValueDataToString(const Value &)», args =>
    Gen.«clang::Interpreter::ValueDataToString(const Value &)» (addrCall n) n args
  | n + 1, .c24 .«clang::Value::printData(llvm::raw_ostream &)», args =>
    Gen.«clang::Value::printData(llvm::raw_ostream &)» (addrCall n) n args
  | n + 1, .ext "_ZNK5clang11Interpreter17ValueDataToStringB5cxx11ERKNS_5ValueE", args =>
    Gen.«clang::Interpreter::ValueDataToString(const Value &)» (addrCall n) n args
  | n + 1, f, args => Gen.run printExt n f args

/-- The external formatting boundary for the long-double `formatFloating` lambda. `llvm::format`
records the chosen format string in the fake `format_object`; `operator<<` appends a marker
`FMT(<format>)`, so the theorem can see the exact conversion the generated branch selected. -/
def fmtCall (n : Nat) : Fn → List Val → M Val
  | .c22 .«llvm::format(const char *, const long double &)», [sret, fmt, _] => do
      store sret .ptr fmt
      pure sret
  | .c22 .«llvm::operator<<(raw_ostream &, format_object<long double>)», [os, obj] => do
      let fmt ← load obj .ptr
      let s ← readCString fmt
      streamAppendString os ("FMT(" ++ s ++ ")")
      pure os
  | f, args => Gen.run printExt n f args

/-- `CharPtrToString(const char *)`'s mangled name is internal to the file; the generated `Fn`
constructor is the direct way in. -/
def charPtrToStringFn : Fn := Fn.«InterpreterValuePrinter.cpp:CharPtrToString(const char *)»

/-- Run the translated `CharPtrToString` on a pointer, with a fresh `std::string` as its return
slot, and read the string back. -/
def genCharPtrToString (p : Val) : Option String :=
  let go : M String := do
    let sret ← alloc 32 "result string"
    let _ ← printCall charPtrToStringFn [sret, p]
    readStdString sret
  match ((go.run).run {}).1 with
  | .ok s => some s
  | .error _ => none

/-- Run the translated `CharPtrToString` on a C string with the given bytes (NUL terminated). -/
def genCharPtrBytes (bs : List UInt8) : Option String :=
  let go : M String := do
    let p ← alloc (bs.length + 1) "c string"
    writeBytes p bs
    let sret ← alloc 32 "result string"
    let _ ← printCall charPtrToStringFn [sret, p]
    readStdString sret
  match ((go.run).run {}).1 with
  | .ok s => some s
  | .error _ => none

/-- A valid C string is printed in quotes. -/
theorem gen_charPtr_hello :
    genCharPtrBytes [104, 101, 108, 108, 111] = some "\"hello\"" := by
  decide +kernel

/-- The empty C string is printed as an empty quoted string. -/
theorem gen_charPtr_empty : genCharPtrBytes [] = some "\"\"" := by
  decide +kernel

/-- The translated `CharPtrToString` on null constructs `"0"`, as the hand replica's
`charPtrToString` says. -/
theorem gen_charPtr_null : genCharPtrToString .null = some "0" := by
  decide +kernel

/-- **A `char *` that is not a C string stops the translated printer**: `CharPtrToString` appends
the pointer to `"` with `std::string::operator+=(const char *)`, whose `char_traits::length` reads
byte by byte from address 1; the runtime stops at the first read outside a block. (The real
clang-repl reads it and segfaults.) -/
theorem gen_charPtr_bad : genCharPtrToString (.ptr 0 1) = none := by
  decide +kernel

/-- What stopped it: the first read of address 1. -/
def charPtrBadFault : Option String :=
  let go : M Unit := do
    let sret ← alloc 32 "result string"
    let _ ← printCall charPtrToStringFn [sret, .ptr 0 1]
    pure ()
  match ((go.run).run {}).1 with
  | .error (.fault m) => some m
  | _ => none

/-- What stopped it: the first read of address 1. -/
theorem gen_charPtr_bad_fault :
    charPtrBadFault = some "load: null or integer address 1" := by
  decide +kernel

/-- A `Value` of a fake `std::nullptr_t` type: kind `K_PtrOrObj` (17), a null pointer, the type's
opaque pointer at 8, `IsManuallyAlloc` false. -/
def mkNullptrValue : M Val := do
  let v ← alloc 48 "Value"
  memset v 0 48
  store (← ptrAdd v 8) .ptr (.ptr 0 505)
  store (← ptrAdd v 16) .ptr .null
  store (← ptrAdd v 32) (.int 4 false) (.int 17)
  store (← ptrAdd v 36) .bool (.int 0)
  pure v

/-- Run the translated `ValueDataToString` on a fake `std::nullptr_t` value and read the string it
returns. -/
def genValueDataNull : Option String :=
  let go : M String := do
    let v ← mkNullptrValue
    let sret ← alloc 32 "result string"
    let _ ← printCall Fn.«clang::Interpreter::ValueDataToString(const Value &)»
      [.ptr 0 99, sret, v]
    readStdString sret
  match ((go.run).run {}).1 with
  | .ok s => some s
  | .error _ => none

/-- A `Value` holding an `int` in its inline storage (offset 16), kind `K_PtrOrObj`. -/
def mkIntValue (n : Int) : M Val := do
  let v ← alloc 48 "Value"
  memset v 0 48
  store (← ptrAdd v 0) .ptr (.ptr 0 99)
  store (← ptrAdd v 8) .ptr (.ptr 0 0x1234)
  store (← ptrAdd v 16) (.int 4 true) (.int n)
  store (← ptrAdd v 32) (.int 4 false) (.int 17)
  pure v

/-- A `Value` holding a `bool` in its inline storage. -/
def mkBoolValue (b : Bool) : M Val := do
  let v ← alloc 48 "Value"
  memset v 0 48
  store (← ptrAdd v 0) .ptr (.ptr 0 99)
  store (← ptrAdd v 8) .ptr (.ptr 0 0x1234)
  store (← ptrAdd v 16) .bool (.int (if b then 1 else 0))
  store (← ptrAdd v 32) (.int 4 false) (.int 17)
  pure v

/-- A `Value` holding a `char` in its inline storage (one byte at offset 16). -/
def mkCharValue (c : Int) : M Val := do
  let v ← alloc 48 "Value"
  memset v 0 48
  store (← ptrAdd v 0) .ptr (.ptr 0 99)
  store (← ptrAdd v 8) .ptr (.ptr 0 0x1234)
  store (← ptrAdd v 16) (.int 1 true) (.int c)
  store (← ptrAdd v 32) (.int 4 false) (.int 17)
  pure v

/-- A `Value` holding a pointer (the object/address fallback path). -/
def mkPtrValue (p : Val) : M Val := do
  let v ← alloc 48 "Value"
  memset v 0 48
  store (← ptrAdd v 0) .ptr (.ptr 0 99)
  store (← ptrAdd v 8) .ptr (.ptr 0 0x1234)
  store (← ptrAdd v 16) .ptr p
  store (← ptrAdd v 32) (.int 4 false) (.int 17)
  pure v

/-- Run the translated `ValueDataToString` with the fake type's kind set to `kind`. -/
def genValueDataWith (kind : Int) (mk : M Val) : Option String :=
  let go : M String := do
    let v ← mk
    let sret ← alloc 32 "result string"
    let _ ← printCall Fn.«clang::Interpreter::ValueDataToString(const Value &)»
      [.ptr 0 99, sret, v]
    readStdString sret
  match ((go.run).run { ({} : World) with extState := [("builtinKind", .int kind)] }).1 with
  | .ok s => some s
  | .error (.fault m) => some s!"fault: {m}"
  | .error _ => some "stopped"

/-- The documented `printf` of an `int` in the translated code. -/
theorem gen_valueData_int_one : genValueDataWith 469 (mkIntValue 1) = some "1" := by
  decide +kernel

theorem gen_valueData_int_neg : genValueDataWith 469 (mkIntValue (-7)) = some "-7" := by
  decide +kernel

theorem gen_valueData_bool_true : genValueDataWith 453 (mkBoolValue true) = some "true" := by
  decide +kernel

theorem gen_valueData_bool_false : genValueDataWith 453 (mkBoolValue false) = some "false" := by
  decide +kernel

/-- **The translated `ValueDataToString` emits a char's raw byte between quotes**: the generated
`Char_S` branch (kind 465) appends `'`, `Value::getChar_S()`, and `'` to the stream with no
escaping. A newline therefore becomes a literal newline inside the quotes. -/
theorem gen_valueData_char_newline :
    genValueDataWith 465 (mkCharValue 10) = some "'\n'" := by
  decide +kernel

/-- The printable control: the generated code emits `'A'`. -/
theorem gen_valueData_char_A :
    genValueDataWith 465 (mkCharValue 65) = some "'A'" := by
  decide +kernel

/-- A quote is emitted raw, so the output is `'''`. -/
theorem gen_valueData_char_quote :
    genValueDataWith 465 (mkCharValue 39) = some "'''" := by
  decide +kernel

/-- A backslash is emitted raw, so the output is `'\'`. -/
theorem gen_valueData_char_backslash :
    genValueDataWith 465 (mkCharValue 92) = some "'\\'" := by
  decide +kernel

/-- Run the translated `Value::print` (Value.cpp) on an `int` value, into a `raw_string_ostream`,
and read what it wrote. `ValueTypeToString` is Clang's type printer, modeled as `"int"`; everything
else is `Value.cpp` and `InterpreterValuePrinter.cpp`. -/
def genValuePrintInt : Option String :=
  let go : M String := do
    let v ← mkIntValue 1
    let outStr ← alloc 32 "out string"
    let _ ← printCall Fn.«std::basic_string<char>::basic_string()» [outStr]
    let ss ← alloc 56 "raw_string_ostream"
    let _ ← printCall Fn.«llvm::raw_string_ostream::raw_string_ostream(std::string &)» [ss, outStr]
    let _ ← printCall Fn.«clang::Value::print(llvm::raw_ostream &)» [v, ss]
    readStdString outStr
  match ((go.run).run { ({} : World) with extState := [("builtinKind", .int 469)] }).1 with
  | .ok s => some s
  | .error (.fault m) => some s!"fault: {m}"
  | .error _ => some "stopped"

/-- **The documented output on the translated code**: `Value::print` on an `int` value writes
`(int) 1\n`. `Value.cpp`'s `print`, `printType`, `printData`, the translated `ValueDataToString`,
the `raw_string_ostream` and `std::string` operations are the generated C++; only Clang's type
printer (`ValueTypeToString`, which says `"int"`) is modeled. -/
theorem gen_value_print_int : genValuePrintInt = some "(int) 1\n" := by
  decide +kernel

/-- Run the translated `Value::print` on a `char` value, with `ValueTypeToString` modeled as
`"char"` and the generated `ValueDataToString` producing the raw byte. -/
def genValuePrintChar : Option String :=
  let go : M String := do
    let v ← mkCharValue 10
    let outStr ← alloc 32 "out string"
    let _ ← printCall Fn.«std::basic_string<char>::basic_string()» [outStr]
    let ss ← alloc 56 "raw_string_ostream"
    let _ ← printCall Fn.«llvm::raw_string_ostream::raw_string_ostream(std::string &)» [ss, outStr]
    let _ ← printCall Fn.«clang::Value::print(llvm::raw_ostream &)» [v, ss]
    readStdString outStr
  match ((go.run).run { ({} : World) with
      extState := [("builtinKind", .int 465), ("typeName", .fn "char")] }).1 with
  | .ok s => some s
  | .error (.fault m) => some s!"fault: {m}"
  | .error _ => some "stopped"

/-- **The full translated `Value::print` line for a char**: the generated `ValueDataToString`
emits the raw newline, and the external type printer contributes `(char) `. -/
theorem gen_value_print_char :
    genValuePrintChar = some "(char) '\n'\n" := by
  decide +kernel

/-- Run the translated `Value::print` on a non-builtin pointer value, with the external type
printer returning `typeName`. This is the shared object/address fallback of C25/C33/C38/C39. -/
def genValuePrintAddress (typeName : String) : Option String :=
  let go : M String := do
    let v ← mkPtrValue (.ptr 0 99)
    let outStr ← alloc 32 "out string"
    let _ ← printCall Fn.«std::basic_string<char>::basic_string()» [outStr]
    let ss ← alloc 56 "raw_string_ostream"
    let _ ← printCall Fn.«llvm::raw_string_ostream::raw_string_ostream(std::string &)» [ss, outStr]
    let _ ← Gen.«clang::Value::print(llvm::raw_ostream &)» (addrCall 4000) 4000 [v, ss]
    readStdString outStr
  match ((go.run).run { ({} : World) with extState :=
      [("typeIsBuiltin", .int 0), ("builtinKind", .int 469),
       ("typeName", .fn typeName)] }).1 with
  | .ok s => some s
  | .error (.fault m) => some s!"fault: {m}"
  | .error _ => some "stopped"

/-- The generated object/address fallback for `_Atomic(int)` (C33). -/
theorem gen_value_print_atomic :
    genValuePrintAddress "_Atomic(int)" = some "(_Atomic(int)) @0x63\n" := by
  decide +kernel

/-- The generated object/address fallback for `_BitInt(17)` (C25). -/
theorem gen_value_print_bitint :
    genValuePrintAddress "_BitInt(17)" = some "(_BitInt(17)) @0x63\n" := by
  decide +kernel

/-- The generated object/address fallback for `_Complex double` (C38). -/
theorem gen_value_print_complex :
    genValuePrintAddress "_Complex double" = some "(_Complex double) @0x63\n" := by
  decide +kernel

/-- The generated object/address fallback for a vector type (C39). The exact type text is the
external `ValueTypeToString` model; the value path is generated. -/
theorem gen_value_print_vector :
    genValuePrintAddress "v4si" = some "(v4si) @0x63\n" := by
  decide +kernel

/-- Call the generated long-double `formatFloating` lambda with the external format boundary.
`suffix` is `'L'` (76) for `long double`. -/
def genLongDoubleFormat (x : Float) (suffix : Int) : Option String :=
  let go : M String := do
    let sret ← alloc 32 "result string"
    let _ ← Gen.«InterpreterValuePrinter.cpp:clang::Interpreter::ValueDataToString(const Value &)::(lambda)::operator()(long double, char)»
      (fmtCall 4000) 4000 [.null, sret, .flt x, .int suffix]
    readStdString sret
  match ((go.run).run { ({} : World) with extState := [("typeName", .fn "long double")] }).1 with
  | .ok s => some s
  | .error (.fault m) => some s!"fault: {m}"
  | .error _ => some "stopped"

/-- **The generated long-double integral branch selects `%.1f` without the `L` modifier**:
`1.0L` is integral, so the formatFloating lambda calls `llvm::format("%.1f", Val)`; on x86-64
this is the C5 ABI mismatch. -/
theorem gen_longDouble_integral_format :
    genLongDoubleFormat 1.0 76 = some "FMT(%.1f)L" := by
  decide +kernel

/-- The non-integral control selects the correct `%#.12Lg` (with `L`). -/
theorem gen_longDouble_tau_format :
    genLongDoubleFormat 6.2831853 76 = some "FMT(%#.12Lg)L" := by
  decide +kernel

/-- The generated `ConvertQualTypeToKind` default path has `assert(false)` before returning
`K_Unspecified`. The real binary is an optimized build, so assertions are compiled out: this
dispatcher models NDEBUG by treating `__assert_fail` as a no-op (all other externals still go
through `printExt`). -/
def releaseExt (call : String → List Val → M Val) (name : String) (args : List Val) : M Val :=
  if name == "__assert_fail" then pure .unit else printExt call name args

/-- `printCall` with NDEBUG assertion semantics. -/
def releaseCall (f : Fn) (args : List Val) : M Val := run releaseExt printFuel f args

/-- Run the generated `ConvertQualTypeToKind` on a builtin type of the given `BuiltinType::Kind`.
The fake `ASTContext`/`QualType` only feed the stubbed Clang queries; the switch is generated. -/
def genConvertKind (kind : Int) : Option Int :=
  let go : M Int := do
    let ctx ← alloc 19008 "ASTContext"
    memset ctx 0 19008
    let qt ← alloc 8 "QualType"
    store qt .ptr (.ptr 0 0x1234)
    let r ← Gen.«Value.cpp:clang::ConvertQualTypeToKind(const ASTContext &, QualType)»
      releaseCall 4000 [ctx, qt]
    r.toInt
  match ((go.run).run { ({} : World) with extState := [("builtinKind", .int kind)] }).1 with
  | .ok k => some k
  | .error (.fault m) => some (-1)
  | .error _ => none

/-- A `Value` whose `ValueKind` is `K_Unspecified` (18), with a non-null opaque type. -/
def mkInvalidValue : M Val := do
  let v ← alloc 48 "Value"
  memset v 0 48
  store (← ptrAdd v 0) .ptr (.ptr 0 99)
  store (← ptrAdd v 8) .ptr (.ptr 0 0x1234)
  store (← ptrAdd v 32) (.int 4 false) (.int 18)
  pure v

/-- Run the generated `Value::print` on an invalid (K_Unspecified) value. -/
def genValuePrintInvalid : Option String :=
  let go : M String := do
    let v ← mkInvalidValue
    let outStr ← alloc 32 "out string"
    let _ ← printCall Fn.«std::basic_string<char>::basic_string()» [outStr]
    let ss ← alloc 56 "raw_string_ostream"
    let _ ← printCall Fn.«llvm::raw_string_ostream::raw_string_ostream(std::string &)» [ss, outStr]
    let _ ← printCall Fn.«clang::Value::print(llvm::raw_ostream &)» [v, ss]
    readStdString outStr
  match ((go.run).run { ({} : World) with extState := [("builtinKind", .int 501)] }).1 with
  | .ok s => some s
  | .error (.fault m) => some s!"fault: {m}"
  | .error _ => some "stopped"

/-- **C17: `_Float16`/`__bf16` value lines are silent.** The generated
`ConvertQualTypeToKind` has no `Float16` (501) or `BFloat16` (502) case and returns
`K_Unspecified` (18) on its default path (NDEBUG); the generated `Value::print` returns before
`printType`/`printData` for an invalid value. The optimized binary's unchecked jump table also
explains why the generated `SetValueNoAlloc` default does not trap: 501/502 index past the
48-entry table (453..500), and the adjacent zero bytes alias the shared 8-byte store path. -/
theorem gen_float16_bfloat16_silent :
    genConvertKind 501 = some 18 ∧ genConvertKind 502 = some 18 ∧
    genValuePrintInvalid = some "" := by
  decide +kernel

/-- Call the generated `__clang_Interpreter_SetValueNoAlloc` switch with a fake `Value` and type
kind. Returns the fault message for a missing switch case. -/
def genSetValueFault (kind : Int) : Option String :=
  let go : M Unit := do
    let this ← alloc 8 "Interp"
    store this .ptr .null
    let v ← alloc 48 "Value"
    memset v 0 48
    let _ ← printCall Fn.«__clang_Interpreter_SetValueNoAlloc(void *, void *, void *)»
      [this, v, .ptr 0 0x1234, .int 65]
  match ((go.run).run { ({} : World) with extState := [("builtinKind", .int kind)] }).1 with
  | .error (.fault m) => some m
  | _ => none

/-- The generated switch has no `WChar` case. -/
theorem gen_setValue_wchar : genSetValueFault 467 = some "llvm_unreachable" := by
  decide +kernel

/-- The generated switch has no `Char16` case. -/
theorem gen_setValue_char16 : genSetValueFault 458 = some "llvm_unreachable" := by
  decide +kernel

/-- The generated switch has no `Char32` case. -/
theorem gen_setValue_char32 : genSetValueFault 459 = some "llvm_unreachable" := by
  decide +kernel

/-- The generated switch has no `Char8` case (C37). -/
theorem gen_setValue_char8 : genSetValueFault 457 = some "llvm_unreachable" := by
  decide +kernel

/-- The generated switch has no `Int128` case. -/
theorem gen_setValue_int128 : genSetValueFault 472 = some "llvm_unreachable" := by
  decide +kernel

/-- The generated switch has no `Half`/`__fp16` (497) case. -/
theorem gen_setValue_fp16 : genSetValueFault 497 = some "llvm_unreachable" := by
  decide +kernel

/-- `Interpreter::getEffectivePTUSize` on a zeroed `Interpreter`: the PTU list is empty and
`InitPTUSize` is 0. -/
def genEffectivePTUSizeZero : Option Int :=
  let go : M Int := do
    let interp ← alloc 88 "Interpreter"
    memset interp 0 88
    let r ← printCall Fn.«clang::Interpreter::getEffectivePTUSize()» [interp]
    r.toInt
  match ((go.run).run {}).1 with
  | .ok n => some n
  | .error _ => none

/-- The translated `Interpreter::getEffectivePTUSize` on a zeroed interpreter is `0`: the PTU list
is empty and `InitPTUSize` is `0`. -/
theorem gen_effectivePTUSize_empty : genEffectivePTUSizeZero = some 0 := by
  decide +kernel

/-- **The translated `ValueDataToString` prints the `nullptr` error string**: `std::nullptr_t` is
a builtin type (`BuiltinType::NullPtr`, kind 505), the builtin dispatch runs first, and its switch
has no case for it, so the `nullptr` branch after it is never reached. This is the generated
`InterpreterValuePrinter.cpp`'s answer, not the hand replica's. -/
theorem gen_valueData_nullptr :
    genValueDataNull = some "{ error: unknown builtin type '505 '}" := by
  decide +kernel

end Diff
