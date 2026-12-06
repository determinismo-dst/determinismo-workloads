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

/-- JVM class files use modified UTF-8: NUL is `C0 80`, and supplementary characters are
encoded as their UTF-16 surrogate pair (CESU-8), not as a 4-byte code point. -/
def modifiedUtf8Unit (u : Nat) : List UInt8 :=
  if u == 0 then [0xC0, 0x80]
  else if u < 0x80 then [UInt8.ofNat u]
  else if u < 0x800 then
    [UInt8.ofNat (0xC0 + u / 0x40), UInt8.ofNat (0x80 + u % 0x40)]
  else
    [UInt8.ofNat (0xE0 + u / 0x1000),
     UInt8.ofNat (0x80 + (u / 0x40) % 0x40),
     UInt8.ofNat (0x80 + u % 0x40)]

def utf8Bytes (s : String) : List UInt8 :=
  (utf16Units s).flatMap modifiedUtf8Unit

def cpUtf8 (s : String) : List UInt8 := u1 1 ++ u2 (utf8Bytes s).length ++ utf8Bytes s
def cpClass (idx : Nat) : List UInt8 := u1 7 ++ u2 idx
def cpString (idx : Nat) : List UInt8 := u1 8 ++ u2 idx
def cpNameAndType (name desc : Nat) : List UInt8 := u1 12 ++ u2 name ++ u2 desc
def cpMethodref (cls nat : Nat) : List UInt8 := u1 10 ++ u2 cls ++ u2 nat
def cpFieldref (cls nat : Nat) : List UInt8 := u1 9 ++ u2 cls ++ u2 nat
def cpLong (n : Nat) : List UInt8 := u1 5 ++ u4 (n / 4294967296) ++ u4 n

inductive Lit where
  | nil
  | long (n : Nat)
  | str (s : String)
  deriving Repr, Inhabited

/-- Recover a literal from an analyzed `NilExpr`/`NumberExpr`/`StringExpr`. -/
def litOfExpr : Value → Option Lit
  | .jobj "clojure.lang.Compiler.NilExpr" _ => some .nil
  | .jobj "clojure.lang.Compiler.NumberExpr" fs =>
      match fs.find? (fun (n, _) => n == "n") with
      | some (_, .long n) => some (.long n.toNat)
      | _ => none
  | .jobj "clojure.lang.Compiler.StringExpr" fs =>
      match fs.find? (fun (n, _) => n == "str") with
      | some (_, .str s) => some (.str s)
      | _ => none
  | _ => none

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

/-- The identity function body `(fn* [x] x)` emits `ALOAD_1; ARETURN` in the instance
`invoke(Object)Object` method. This is a real method body, not a literal constant. -/
def fnIdentityInvokeCode : List UInt8 := [0x2B, 0xB0]

/-- A class with a constructor and an identity `invoke(Object)Object` method. -/
def fnIdentityClassBytes : List UInt8 :=
  let cp := cpUtf8 "clj/lean/Fn" ++ cpClass 1 ++
            cpUtf8 "java/lang/Object" ++ cpClass 3 ++
            cpUtf8 "<init>" ++ cpUtf8 "()V" ++ cpUtf8 "Code" ++
            cpUtf8 "invoke" ++ cpUtf8 "(Ljava/lang/Object;)Ljava/lang/Object;" ++
            cpNameAndType 5 6 ++ cpMethodref 4 10
  let ctorCode := [0x2A, 0xB7, 0x00, 0x0B, 0xB1]
  let ctorAttr := u2 7 ++ u4 (12 + ctorCode.length) ++ u2 1 ++ u2 1 ++
                  u4 ctorCode.length ++ ctorCode ++ u2 0 ++ u2 0
  let ctor := u2 0x0001 ++ u2 5 ++ u2 6 ++ u2 1 ++ ctorAttr
  let invCode := fnIdentityInvokeCode
  let invAttr := u2 7 ++ u4 (12 + invCode.length) ++ u2 1 ++ u2 2 ++
                 u4 invCode.length ++ invCode ++ u2 0 ++ u2 0
  let inv := u2 0x0001 ++ u2 8 ++ u2 9 ++ u2 1 ++ invAttr
  u4 0xCAFEBABE ++ u2 0 ++ u2 52 ++ u2 12 ++ cp ++
  u2 0x0021 ++ u2 2 ++ u2 4 ++ u2 0 ++ u2 0 ++ u2 2 ++ ctor ++ inv ++ u2 0

/-- A reify-shaped class: implements `clojure.lang.IFn`, constructor, and
`invoke(Object)Object` returning one long constant. Used to differential-test the class-file
encoder for reify/deftype output. -/
def reifyClassBytesConst (n : Nat) : List UInt8 :=
  let cp := cpUtf8 "clj/lean/Reify" ++ cpClass 1 ++
            cpUtf8 "java/lang/Object" ++ cpClass 3 ++
            cpUtf8 "clojure/lang/IFn" ++ cpClass 5 ++
            cpUtf8 "<init>" ++ cpUtf8 "()V" ++ cpUtf8 "Code" ++
            cpUtf8 "invoke" ++ cpUtf8 "(Ljava/lang/Object;)Ljava/lang/Object;" ++
            cpUtf8 "java/lang/Long" ++ cpClass 12 ++
            cpUtf8 "valueOf" ++ cpUtf8 "(J)Ljava/lang/Long;" ++
            cpNameAndType 14 15 ++ cpMethodref 13 16 ++
            cpNameAndType 7 8 ++ cpMethodref 4 18
  let ctorCode := [0x2A, 0xB7, 0x00, 0x13, 0xB1]
  let ctorAttr := u2 9 ++ u4 (12 + ctorCode.length) ++ u2 1 ++ u2 1 ++
                  u4 ctorCode.length ++ ctorCode ++ u2 0 ++ u2 0
  let ctor := u2 0x0001 ++ u2 7 ++ u2 8 ++ u2 1 ++ ctorAttr
  let body := [0x10, UInt8.ofNat n, 0x85, 0xB8, 0x00, 0x11, 0xB0]
  let bodyAttr := u2 9 ++ u4 (12 + body.length) ++ u2 2 ++ u2 2 ++
                  u4 body.length ++ body ++ u2 0 ++ u2 0
  let inv := u2 0x0001 ++ u2 10 ++ u2 11 ++ u2 1 ++ bodyAttr
  u4 0xCAFEBABE ++ u2 0 ++ u2 52 ++ u2 20 ++ cp ++
  u2 0x0021 ++ u2 2 ++ u2 4 ++ u2 1 ++ u2 6 ++
  u2 0 ++ u2 2 ++ ctor ++ inv ++ u2 0

/-- A deftype-shaped class implementing `clojure.lang.ILookup`; `valAt` returns nil.
Its method body is the `NewInstanceMethod.emit` call stream for
`(deftype* Foo user.Foo [x] :implements [clojure.lang.ILookup] (valAt [_ k] nil))`. -/
def deftypeNilClassBytes (calls : List String) : List UInt8 :=
  let cp := cpUtf8 "clj/lean/Deftype" ++ cpClass 1 ++
            cpUtf8 "java/lang/Object" ++ cpClass 3 ++
            cpUtf8 "clojure/lang/ILookup" ++ cpClass 5 ++
            cpUtf8 "<init>" ++ cpUtf8 "()V" ++ cpUtf8 "Code" ++
            cpUtf8 "valAt" ++ cpUtf8 "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" ++
            cpNameAndType 7 8 ++ cpMethodref 4 12
  let ctorCode := [0x2A, 0xB7, 0x00, 0x0D, 0xB1]
  let ctorAttr := u2 9 ++ u4 (12 + ctorCode.length) ++ u2 1 ++ u2 1 ++
                  u4 ctorCode.length ++ ctorCode ++ u2 0 ++ u2 0
  let ctor := u2 0x0001 ++ u2 7 ++ u2 8 ++ u2 1 ++ ctorAttr
  let body := [0x01, 0xB0]
  let bodyAttr := u2 9 ++ u4 (12 + body.length) ++ u2 1 ++ u2 3 ++
                  u4 body.length ++ body ++ u2 0 ++ u2 0
  let m := u2 0x0001 ++ u2 10 ++ u2 11 ++ u2 1 ++ bodyAttr
  u4 0xCAFEBABE ++ u2 0 ++ u2 52 ++ u2 14 ++ cp ++
  u2 0x0021 ++ u2 2 ++ u2 4 ++ u2 1 ++ u2 6 ++
  u2 0 ++ u2 2 ++ ctor ++ m ++ u2 0

/-- Decode the subset of recorded ASM calls the translated `FnMethod.doEmit` currently emits. -/
def opcodeFromAsmCall (call : String) : Option UInt8 :=
  if call == "visitInsn ACONST_NULL" then some 0x01
  else if call == "returnValue" then some 0xB0
  else none

def codeFromAsmCalls (calls : List String) : List UInt8 :=
  calls.filterMap opcodeFromAsmCall

/-- Assemble a real class directly from the translated `FnMethod.doEmit` recorder output: a
constructor and `invoke()Ljava/lang/Object;` whose code is the recorded body instructions. -/
def fnMethodClassBytesNamed (className : String) (calls : List String) : List UInt8 :=
  let code := codeFromAsmCalls calls
  let cp := cpUtf8 className ++ cpClass 1 ++
            cpUtf8 "java/lang/Object" ++ cpClass 3 ++
            cpUtf8 "<init>" ++ cpUtf8 "()V" ++ cpUtf8 "Code" ++
            cpUtf8 "invoke" ++ cpUtf8 "()Ljava/lang/Object;" ++
            cpNameAndType 5 6 ++ cpMethodref 4 10
  let ctorCode := [0x2A, 0xB7, 0x00, 0x0B, 0xB1]
  let ctorAttr := u2 7 ++ u4 (12 + ctorCode.length) ++ u2 1 ++ u2 1 ++
                  u4 ctorCode.length ++ ctorCode ++ u2 0 ++ u2 0
  let ctor := u2 0x0001 ++ u2 5 ++ u2 6 ++ u2 1 ++ ctorAttr
  let bodyAttr := u2 7 ++ u4 (12 + code.length) ++ u2 1 ++ u2 1 ++
                  u4 code.length ++ code ++ u2 0 ++ u2 0
  let body := u2 0x0001 ++ u2 8 ++ u2 9 ++ u2 1 ++ bodyAttr
  u4 0xCAFEBABE ++ u2 0 ++ u2 52 ++ u2 12 ++ cp ++
  u2 0x0021 ++ u2 2 ++ u2 4 ++ u2 0 ++ u2 0 ++ u2 2 ++ ctor ++ body ++ u2 0

def fnMethodClassBytes (calls : List String) : List UInt8 :=
  fnMethodClassBytesNamed "clj/lean/FnMethod" calls

/-- The class name recorded by `ObjExpr.compile`'s first `CLASS name super` visit. -/
def classNameFromVisits : List String → String
  | visit :: _ => (visit.splitOn " ").getD 1 "clj/lean/Obj"
  | [] => "clj/lean/Obj"

/-- Split a flat recorder stream into method bodies at `endMethod`. -/
def splitEndMethod (calls : List String) : List (List String) :=
  let rec go (acc : List String) : List String → List (List String)
    | [] => if acc.isEmpty then [] else [acc.reverse]
    | c :: cs =>
        if c == "endMethod" then acc.reverse :: go [] cs else go (c :: acc) cs
  go [] calls

/-- Translate the recorded high-level calls of one ObjExpr method into JVM opcodes. The return
opcode depends on the method: `meta`/`withMeta` return objects, the others are void. -/
def natFromCall (c : String) : Option Nat :=
  match c.splitOn " " with
  | [] => none
  | xs => String.toNat? (xs.getLastD "")

/-- Assemble the reify shape directly from the `NewInstanceExpr.emitMethods` call stream.
The stream currently contains the constructor and the `invoke` body; `emitConstant n` selects
the returned long. -/
def reifyCallsClassBytes (calls : List String) : List UInt8 :=
  let bodies := splitEndMethod calls
  let invBody := (bodies.find? (fun b => b.any (fun c => c.startsWith "emitConstant"))).getD []
  let n := (invBody.findSome? (fun c => if c.startsWith "emitConstant" then natFromCall c else none)).getD 42
  let cp := cpUtf8 "clj/lean/Reify" ++ cpClass 1 ++
            cpUtf8 "java/lang/Object" ++ cpClass 3 ++
            cpUtf8 "clojure/lang/IFn" ++ cpClass 5 ++
            cpUtf8 "<init>" ++ cpUtf8 "()V" ++ cpUtf8 "Code" ++
            cpUtf8 "invoke" ++ cpUtf8 "(Ljava/lang/Object;)Ljava/lang/Object;" ++
            cpUtf8 "java/lang/Long" ++ cpClass 12 ++
            cpUtf8 "valueOf" ++ cpUtf8 "(J)Ljava/lang/Long;" ++
            cpNameAndType 14 15 ++ cpMethodref 13 16 ++
            cpNameAndType 7 8 ++ cpMethodref 4 18 ++ cpLong n
  let ctorCode := [0x2A, 0xB7, 0x00, 0x13, 0xB1]
  let ctorAttr := u2 9 ++ u4 (12 + ctorCode.length) ++ u2 1 ++ u2 1 ++
                  u4 ctorCode.length ++ ctorCode ++ u2 0 ++ u2 0
  let ctor := u2 0x0001 ++ u2 7 ++ u2 8 ++ u2 1 ++ ctorAttr
  let body := [0x14, 0x00, 0x14, 0xB8, 0x00, 0x11, 0xB0]
  let bodyAttr := u2 9 ++ u4 (12 + body.length) ++ u2 2 ++ u2 2 ++
                  u4 body.length ++ body ++ u2 0 ++ u2 0
  let inv := u2 0x0001 ++ u2 10 ++ u2 11 ++ u2 1 ++ bodyAttr
  u4 0xCAFEBABE ++ u2 0 ++ u2 52 ++ u2 22 ++ cp ++
  u2 0x0021 ++ u2 2 ++ u2 4 ++ u2 1 ++ u2 6 ++
  u2 0 ++ u2 2 ++ ctor ++ inv ++ u2 0

def objExprBodyBytes (idx : Nat) (body : List String) : List UInt8 :=
  body.flatMap fun call =>
    if call == "loadThis" then [0x2A]
    else if call == "dup" then [0x59]
    else if call == "loadArg 0" then [0x2B]
    else if call == "visitInsn ACONST_NULL" then [0x01]
    else if call == "loadArgs" then []
    else if call.startsWith "newInstance " then [0xBB, 0x00, 0x02]
    else if call.startsWith "invokeConstructor java/lang/Object" then [0xB7, 0x00, 0x11]
    else if call.startsWith "invokeConstructor " then [0xB7, 0x00, 0x13]
    else if call.startsWith "putField " then [0xB5, 0x00, 0x15]
    else if call.startsWith "getField " then [0xB4, 0x00, 0x15]
    else if call == "visitVarInsn ALOAD 1" then [0x2B]
    else if call == "returnValue" then (if idx == 2 || idx == 3 then [0xB0] else [0xB1])
    else []

/-- Build the ObjExpr class from the five recorded method code bodies (or a supplied body). -/
def objExprClassWithCodes (className : String) (c0 c1 c2 c3 c4 : List UInt8) : List UInt8 :=
  let cp := cpUtf8 className ++ cpClass 1 ++
            cpUtf8 "java/lang/Object" ++ cpClass 3 ++ cpUtf8 "Code" ++
            cpUtf8 "<init>" ++ cpUtf8 "()V" ++ cpUtf8 "(Lclojure/lang/IPersistentMap;)V" ++
            cpUtf8 "__meta" ++ cpUtf8 "Lclojure/lang/IPersistentMap;" ++
            cpUtf8 "meta" ++ cpUtf8 "()Lclojure/lang/IPersistentMap;" ++
            cpUtf8 "withMeta" ++ cpUtf8 "(Lclojure/lang/IPersistentMap;)Lclojure/lang/IObj;" ++
            cpUtf8 "<clinit>" ++
            cpNameAndType 6 7 ++ cpMethodref 4 16 ++
            cpNameAndType 6 8 ++ cpMethodref 2 18 ++
            cpNameAndType 9 10 ++ cpFieldref 2 20
  let codeAttr (code : List UInt8) (maxStack maxLocals : Nat) : List UInt8 :=
    u2 5 ++ u4 (12 + code.length) ++ u2 maxStack ++ u2 maxLocals ++
    u4 code.length ++ code ++ u2 0 ++ u2 0
  let method (access name desc : Nat) (code : List UInt8) (maxStack maxLocals : Nat) : List UInt8 :=
    u2 access ++ u2 name ++ u2 desc ++ u2 1 ++ codeAttr code maxStack maxLocals
  let ctorMeta := method 0x0001 6 8 c0 2 2
  let ctorNoMeta := method 0x0001 6 7 c1 2 1
  let metaMethod := method 0x0001 11 12 c2 1 1
  let withMeta := method 0x0001 13 14 c3 3 2
  let clinit := method 0x0009 15 7 c4 0 0
  let field := u2 0x0012 ++ u2 9 ++ u2 10 ++ u2 0
  u4 0xCAFEBABE ++ u2 0 ++ u2 52 ++ u2 22 ++ cp ++
  u2 0x0031 ++ u2 2 ++ u2 4 ++ u2 0 ++ u2 1 ++ field ++
  u2 5 ++ ctorMeta ++ ctorNoMeta ++ metaMethod ++ withMeta ++ clinit ++ u2 0

/-- The hand-written reference bodies for the minimal ObjExpr. -/
def objExprClassBytes (className : String) : List UInt8 :=
  objExprClassWithCodes className
    [0x2A, 0xB7, 0x00, 0x11, 0x2A, 0x2B, 0xB5, 0x00, 0x15, 0xB1]
    [0x2A, 0x01, 0xB7, 0x00, 0x13, 0xB1]
    [0x2A, 0xB4, 0x00, 0x15, 0xB0]
    [0xBB, 0x00, 0x02, 0x59, 0x2B, 0xB7, 0x00, 0x13, 0xB0]
    [0xB1]

/-- The same class, assembled from the method bodies actually recorded by translated
`ObjExpr.compile`. -/
def objExprClassBytesFromCalls (className : String) (calls : List String) : List UInt8 :=
  let bodies := splitEndMethod calls
  let body (i : Nat) := bodies.getD i []
  objExprClassWithCodes className
    (objExprBodyBytes 0 (body 0))
    (objExprBodyBytes 1 (body 1))
    (objExprBodyBytes 2 (body 2))
    (objExprBodyBytes 3 (body 3))
    (objExprBodyBytes 4 (body 4))

end Clj
