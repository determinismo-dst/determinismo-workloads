import Clj.Bytecode

/-! A general JVM class-file assembler: a constant pool allocated by name, descriptors, and a
method/field table. Unlike the early literal encoder, this allocates entries for arbitrary
recorded methods and supports the two-slot `Long` constant used by non-nil function bodies. -/

namespace Clj

inductive CPEntry where
  | utf8 (s : String)
  | cls (name : Nat)
  | string (s : Nat)
  | fieldref (cls nt : Nat)
  | methodref (cls nt : Nat)
  | nameAndType (name desc : Nat)
  | long (n : Nat)
  deriving Repr

structure CP where
  entries : List CPEntry := []
  next : Nat := 1
  deriving Repr

def CP.add (cp : CP) (e : CPEntry) : CP × Nat :=
  ({ cp with entries := cp.entries ++ [e], next := cp.next + 1 }, cp.next)

/-- A `Long` constant occupies two constant-pool slots. -/
def CP.addLong (cp : CP) (n : Nat) : CP × Nat :=
  ({ cp with entries := cp.entries ++ [.long n], next := cp.next + 2 }, cp.next)

def CP.utf8 (cp : CP) (s : String) : CP × Nat := cp.add (.utf8 s)

def CP.class (cp : CP) (name : String) : CP × Nat :=
  let (cp, ni) := cp.utf8 name
  cp.add (.cls ni)

def CP.nameAndType (cp : CP) (name desc : String) : CP × Nat :=
  let (cp, ni) := cp.utf8 name
  let (cp, di) := cp.utf8 desc
  cp.add (.nameAndType ni di)

def CP.methodref (cp : CP) (owner name desc : String) : CP × Nat :=
  let (cp, ci) := cp.class owner
  let (cp, nti) := cp.nameAndType name desc
  cp.add (.methodref ci nti)

def CP.fieldref (cp : CP) (owner name desc : String) : CP × Nat :=
  let (cp, ci) := cp.class owner
  let (cp, nti) := cp.nameAndType name desc
  cp.add (.fieldref ci nti)

def CP.entryBytes : CPEntry → List UInt8
  | .utf8 s => u1 1 ++ u2 (utf8Bytes s).length ++ utf8Bytes s
  | .cls i => u1 7 ++ u2 i
  | .string i => u1 8 ++ u2 i
  | .fieldref c nt => u1 9 ++ u2 c ++ u2 nt
  | .methodref c nt => u1 10 ++ u2 c ++ u2 nt
  | .nameAndType n d => u1 12 ++ u2 n ++ u2 d
  | .long n => u1 5 ++ u4 (n / 4294967296) ++ u4 n

def CP.bytes (cp : CP) : List UInt8 := cp.entries.flatMap CP.entryBytes

structure FieldDef where
  access : Nat
  name : Nat
  desc : Nat
  deriving Repr

structure MethodDef where
  access : Nat
  name : Nat
  desc : Nat
  code : List UInt8
  maxStack : Nat
  maxLocals : Nat
  deriving Repr

def codeAttribute (codeName : Nat) (code : List UInt8) (maxStack maxLocals : Nat) : List UInt8 :=
  u2 codeName ++ u4 (12 + code.length) ++ u2 maxStack ++ u2 maxLocals ++
  u4 code.length ++ code ++ u2 0 ++ u2 0

def fieldInfo (f : FieldDef) : List UInt8 :=
  u2 f.access ++ u2 f.name ++ u2 f.desc ++ u2 0

def methodInfo (codeName : Nat) (m : MethodDef) : List UInt8 :=
  u2 m.access ++ u2 m.name ++ u2 m.desc ++ u2 1 ++
  codeAttribute codeName m.code m.maxStack m.maxLocals

def classFileBytes (cp : CP) (codeName access thisClass superClass : Nat)
    (fields : List FieldDef) (methods : List MethodDef) : List UInt8 :=
  u4 0xCAFEBABE ++ u2 0 ++ u2 52 ++ u2 cp.next ++ cp.bytes ++
  u2 access ++ u2 thisClass ++ u2 superClass ++ u2 0 ++
  u2 fields.length ++ fields.flatMap fieldInfo ++
  u2 methods.length ++ methods.flatMap (methodInfo codeName) ++ u2 0

/-- A one-argument function class returning the long constant `n` from `invoke()Object`.

This is the class-file shape Clojure emits for `(fn* [] 42)`: the boxed constant lives in a
static `const__0` field initialized in `<clinit>`, and `invoke` loads it. -/
def constFnClassBytes (n : Nat) : List UInt8 :=
  let (cp1, thisC) := CP.class {} "clj/lean/ConstFn"
  let (cp2, superC) := CP.class cp1 "java/lang/Object"
  let (cp3, initName) := cp2.utf8 "<init>"
  let (cp4, initDesc) := cp3.utf8 "()V"
  let (cp5, invokeName) := cp4.utf8 "invoke"
  let (cp6, invokeDesc) := cp5.utf8 "()Ljava/lang/Object;"
  let (cp7, clinitName) := cp6.utf8 "<clinit>"
  let (cp8, constName) := cp7.utf8 "const__0"
  let (cp9, constDesc) := cp8.utf8 "Ljava/lang/Long;"
  let (cp10, longC) := CP.class cp9 "java/lang/Long"
  let (cp11, valueOf) := CP.methodref cp10 "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;"
  let (cp12, objInit) := CP.methodref cp11 "java/lang/Object" "<init>" "()V"
  let (cp13, field) := CP.fieldref cp12 "clj/lean/ConstFn" "const__0" "Ljava/lang/Long;"
  let (cp14, longIdx) := CP.addLong cp13 n
  let (cp15, codeName) := cp14.utf8 "Code"
  let ctor := { access := 0x0001, name := initName, desc := initDesc,
                code := [0x2A] ++ [0xB7] ++ u2 objInit ++ [0xB1], maxStack := 1, maxLocals := 1 }
  let clinitCode := [0x14] ++ u2 longIdx ++ [0xB8] ++ u2 valueOf ++ [0xB3] ++ u2 field ++ [0xB1]
  let clinit := { access := 0x0009, name := clinitName, desc := initDesc,
                  code := clinitCode, maxStack := 2, maxLocals := 0 }
  let invoke := { access := 0x0001, name := invokeName, desc := invokeDesc,
                  code := [0xB2] ++ u2 field ++ [0xB0], maxStack := 1, maxLocals := 1 }
  let fieldDef := { access := 0x0009, name := constName, desc := constDesc }
  classFileBytes cp15 codeName 0x0031 thisC superC [fieldDef] [ctor, clinit, invoke]

end Clj
