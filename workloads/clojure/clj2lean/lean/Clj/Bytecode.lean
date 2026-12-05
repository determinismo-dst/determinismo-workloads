import Clj.Rt

/-! A minimal real JVM class-file encoder for literal expressions.

This starts the bytecode-assembly stage: instead of only recording ASM calls, it emits a valid
`clj/lean/Lit.class` whose static `value()Ljava/lang/Object;` returns `nil`, a long, or a string.
The bytecode differential loads the bytes on the JVM and invokes the method. -/
namespace Clj

def u1 (n : Nat) : List UInt8 := [UInt8.ofNat n]
def u2 (n : Nat) : List UInt8 := [UInt8.ofNat (n / 256), UInt8.ofNat n]
def u4 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256), UInt8.ofNat n]

def utf8Bytes (s : String) : List UInt8 := s.toUTF8.toList

def cpUtf8 (s : String) : List UInt8 := u1 1 ++ u2 (utf8Bytes s).length ++ utf8Bytes s
def cpClass (idx : Nat) : List UInt8 := u1 7 ++ u2 idx
def cpString (idx : Nat) : List UInt8 := u1 8 ++ u2 idx
def cpLong (n : Nat) : List UInt8 := u1 5 ++ u4 0 ++ u4 n

inductive Lit where
  | nil
  | long (n : Nat)
  | str (s : String)
  deriving Repr, Inhabited

def baseCP (desc : String) : List UInt8 :=
  cpUtf8 "clj/lean/Lit" ++ cpClass 1 ++
  cpUtf8 "java/lang/Object" ++ cpClass 3 ++
  cpUtf8 "value" ++ cpUtf8 desc ++ cpUtf8 "Code"

def classBytes (lit : Lit) : List UInt8 :=
  let (extra, count, code, maxStack, desc) :=
    match lit with
    | .nil => ([], 8, u1 0x01 ++ u1 0xB0, 1, "()Ljava/lang/Object;")
    | .str s => (cpUtf8 s ++ cpString 8, 10, u1 0x12 ++ u1 0x09 ++ u1 0xB0, 1, "()Ljava/lang/Object;")
    | .long n => (cpLong n, 10, u1 0x14 ++ u2 8 ++ u1 0xAD, 2, "()J")
  let cp := baseCP desc ++ extra
  let codeAttr := u2 7 ++ u4 (12 + code.length) ++ u2 maxStack ++
                  u2 0 ++ u4 code.length ++ code ++ u2 0 ++ u2 0
  let method := u2 0x0009 ++ u2 5 ++ u2 6 ++ u2 1 ++ codeAttr
  u4 0xCAFEBABE ++ u2 0 ++ u2 52 ++ u2 count ++ cp ++
  u2 0x0021 ++ u2 2 ++ u2 4 ++ u2 0 ++ u2 0 ++ u2 1 ++ method ++ u2 0

end Clj
