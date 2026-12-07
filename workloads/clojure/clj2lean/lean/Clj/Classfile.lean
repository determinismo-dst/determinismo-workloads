import Clj.Bytecode
import Clj.HostMethods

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

def CP.string (cp : CP) (s : String) : CP × Nat :=
  let (cp, si) := cp.utf8 s
  cp.add (.string si)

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

def classFileBytesIVer (version : Nat) (cp : CP) (codeName access thisClass superClass : Nat)
    (interfaces : List Nat) (fields : List FieldDef) (methods : List MethodDef) : List UInt8 :=
  u4 0xCAFEBABE ++ u2 0 ++ u2 version ++ u2 cp.next ++ cp.bytes ++
  u2 access ++ u2 thisClass ++ u2 superClass ++
  u2 interfaces.length ++ interfaces.flatMap u2 ++
  u2 fields.length ++ fields.flatMap fieldInfo ++
  u2 methods.length ++ methods.flatMap (methodInfo codeName) ++ u2 0

def classFileBytesI (cp : CP) (codeName access thisClass superClass : Nat)
    (interfaces : List Nat) (fields : List FieldDef) (methods : List MethodDef) : List UInt8 :=
  classFileBytesIVer 52 cp codeName access thisClass superClass interfaces fields methods

def classFileBytes (cp : CP) (codeName access thisClass superClass : Nat)
    (fields : List FieldDef) (methods : List MethodDef) : List UInt8 :=
  classFileBytesI cp codeName access thisClass superClass [] fields methods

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

/-- Native branch encoder for a one-argument boolean conditional function.  The analyzed
`IfExpr` shape `(if x thenB elseB)` compiles to `RT.booleanCast`, a conditional branch, and
the two boxed Boolean constants.  This is the first branch/label bytecode path; it avoids the
recorded ASM stream because that stream does not retain label identities yet. -/
def ifBooleanClassBytes (className : String) (whenTrue whenFalse : Bool) : List UInt8 :=
  let (cp1, thisC) := CP.class {} className
  let (cp2, superC) := CP.class cp1 "java/lang/Object"
  let (cp3, ifaceC) := CP.class cp2 "clojure/lang/IFn"
  let (cp4, codeName) := cp3.utf8 "Code"
  let (cp5, initName) := cp4.utf8 "<init>"
  let (cp6, initDesc) := cp5.utf8 "()V"
  let (cp7, invokeName) := cp6.utf8 "invoke"
  let (cp8, invokeDesc) := cp7.utf8 "(Ljava/lang/Object;)Ljava/lang/Object;"
  let (cp9, objInit) := CP.methodref cp8 "java/lang/Object" "<init>" "()V"
  let (cp10, boolCast) := CP.methodref cp9 "clojure/lang/RT" "booleanCast" "(Ljava/lang/Object;)Z"
  let (cp11, trueField) := CP.fieldref cp10 "java/lang/Boolean" "TRUE" "Ljava/lang/Boolean;"
  let (cp12, falseField) := CP.fieldref cp11 "java/lang/Boolean" "FALSE" "Ljava/lang/Boolean;"
  let trueIdx := if whenTrue then trueField else falseField
  let falseIdx := if whenFalse then trueField else falseField
  let code := [0x2B, 0xB8] ++ u2 boolCast ++ [0x99, 0x00, 0x07, 0xB2] ++ u2 trueIdx ++
              [0xB0, 0xB2] ++ u2 falseIdx ++ [0xB0]
  let ctor : MethodDef :=
    { access := 0x0001, name := initName, desc := initDesc,
      code := ([0x2A, 0xB7] ++ u2 objInit ++ [0xB1]), maxStack := 1, maxLocals := 1 }
  let invoke : MethodDef :=
    { access := 0x0001, name := invokeName, desc := invokeDesc,
      code := code, maxStack := 1, maxLocals := 2 }
  classFileBytesIVer 49 cp12 codeName 0x0021 thisC superC [ifaceC] [] [ctor, invoke]

/-- A one-argument numeric function compiled from `(. clojure.lang.Numbers (inc x))`: the
native static method calls `Numbers.inc(Object)Number`, and the wrapper invokes it. -/
def numbersIncClassBytes (className : String) : List UInt8 :=
  let (cp1, thisC) := CP.class {} className
  let (cp2, superC) := CP.class cp1 "java/lang/Object"
  let (cp3, ifaceC) := CP.class cp2 "clojure/lang/IFn"
  let (cp4, codeName) := cp3.utf8 "Code"
  let (cp5, initName) := cp4.utf8 "<init>"
  let (cp6, initDesc) := cp5.utf8 "()V"
  let (cp7, objInit) := CP.methodref cp6 "java/lang/Object" "<init>" "()V"
  let (cp8, invokeName) := cp7.utf8 "invoke"
  let (cp9, invokeDesc) := cp8.utf8 "(Ljava/lang/Object;)Ljava/lang/Object;"
  let (cp10, staticName) := cp9.utf8 "invokeStatic"
  let (cp11, numbersRef) := CP.methodref cp10 "clojure/lang/Numbers" "inc" "(Ljava/lang/Object;)Ljava/lang/Number;"
  let (cp12, staticRef) := CP.methodref cp11 className "invokeStatic" "(Ljava/lang/Object;)Ljava/lang/Object;"
  let ctor : MethodDef :=
    { access := 0x0001, name := initName, desc := initDesc,
      code := ([0x2A, 0xB7] ++ u2 objInit ++ [0xB1]), maxStack := 1, maxLocals := 1 }
  let staticMethod : MethodDef :=
    { access := 0x0009, name := staticName, desc := invokeDesc,
      code := ([0x2A, 0xB8] ++ u2 numbersRef ++ [0xB0]), maxStack := 1, maxLocals := 1 }
  let invoke : MethodDef :=
    { access := 0x0001, name := invokeName, desc := invokeDesc,
      code := ([0x2B, 0xB8] ++ u2 staticRef ++ [0xB0]), maxStack := 1, maxLocals := 2 }
  classFileBytesIVer 49 cp12 codeName 0x0021 thisC superC [ifaceC] [] [ctor, staticMethod, invoke]

/-- General one-argument numeric class for `clojure.lang.Numbers` binary operations with a
constant second operand: `add`, `minus`, and `lt`. The static method loads the argument, boxes
the constant, calls the Numbers static method, and boxes a boolean result when needed. -/
def numbersBinaryClassBytes (className op : String) (k : Nat) (resultBool : Bool) : List UInt8 :=
  let (cp1, thisC) := CP.class {} className
  let (cp2, superC) := CP.class cp1 "java/lang/Object"
  let (cp3, ifaceC) := CP.class cp2 "clojure/lang/IFn"
  let (cp4, codeName) := cp3.utf8 "Code"
  let (cp5, initName) := cp4.utf8 "<init>"
  let (cp6, initDesc) := cp5.utf8 "()V"
  let (cp7, objInit) := CP.methodref cp6 "java/lang/Object" "<init>" "()V"
  let (cp8, invokeName) := cp7.utf8 "invoke"
  let (cp9, invokeDesc) := cp8.utf8 "(Ljava/lang/Object;)Ljava/lang/Object;"
  let (cp10, staticName) := cp9.utf8 "invokeStatic"
  let (cp11, longC) := CP.class cp10 "java/lang/Long"
  let (cp12, valueOf) := CP.methodref cp11 "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;"
  let (cp13, boolC) := CP.class cp12 "java/lang/Boolean"
  let (cp14, boolValueOf) := CP.methodref cp13 "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;"
  let desc := if resultBool then "(Ljava/lang/Object;Ljava/lang/Object;)Z"
              else "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Number;"
  let (cp15, numbersRef) := CP.methodref cp14 "clojure/lang/Numbers" op desc
  let (cp16, longIdx) := CP.addLong cp15 k
  let (cp17, staticRef) := CP.methodref cp16 className "invokeStatic" "(Ljava/lang/Object;)Ljava/lang/Object;"
  let boolBox := if resultBool then [0xB8] ++ u2 boolValueOf else []
  let staticCode := [0x2A, 0x14] ++ u2 longIdx ++ [0xB8] ++ u2 valueOf ++ [0xB8] ++ u2 numbersRef ++ boolBox ++ [0xB0]
  let ctor : MethodDef :=
    { access := 0x0001, name := initName, desc := initDesc,
      code := ([0x2A, 0xB7] ++ u2 objInit ++ [0xB1]), maxStack := 1, maxLocals := 1 }
  let staticMethod : MethodDef :=
    { access := 0x0009, name := staticName, desc := invokeDesc,
      code := staticCode, maxStack := 3, maxLocals := 1 }
  let invoke : MethodDef :=
    { access := 0x0001, name := invokeName, desc := invokeDesc,
      code := ([0x2B, 0xB8] ++ u2 staticRef ++ [0xB0]), maxStack := 1, maxLocals := 2 }
  classFileBytesIVer 49 cp17 codeName 0x0021 thisC superC [ifaceC] [] [ctor, staticMethod, invoke]

/-- General two-argument numeric class for `clojure.lang.Numbers` binary operations:
`add`, `minus`, and `lt`. Both boxed arguments are loaded from the analyzed local slots. -/
def numbersBinary2ClassBytes (className op : String) (resultBool : Bool) : List UInt8 :=
  let (cp1, thisC) := CP.class {} className
  let (cp2, superC) := CP.class cp1 "java/lang/Object"
  let (cp3, ifaceC) := CP.class cp2 "clojure/lang/IFn"
  let (cp4, codeName) := cp3.utf8 "Code"
  let (cp5, initName) := cp4.utf8 "<init>"
  let (cp6, initDesc) := cp5.utf8 "()V"
  let (cp7, objInit) := CP.methodref cp6 "java/lang/Object" "<init>" "()V"
  let (cp8, invokeName) := cp7.utf8 "invoke"
  let (cp9, invokeDesc) := cp8.utf8 "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;"
  let (cp10, staticName) := cp9.utf8 "invokeStatic"
  let (cp11, boolC) := CP.class cp10 "java/lang/Boolean"
  let (cp12, boolValueOf) := CP.methodref cp11 "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;"
  let desc := if resultBool then "(Ljava/lang/Object;Ljava/lang/Object;)Z"
              else "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Number;"
  let (cp13, numbersRef) := CP.methodref cp12 "clojure/lang/Numbers" op desc
  let (cp14, staticRef) := CP.methodref cp13 className "invokeStatic"
    "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;"
  let boolBox := if resultBool then [0xB8] ++ u2 boolValueOf else []
  let staticCode := [0x2A, 0x2B, 0xB8] ++ u2 numbersRef ++ boolBox ++ [0xB0]
  let ctor : MethodDef :=
    { access := 0x0001, name := initName, desc := initDesc,
      code := ([0x2A, 0xB7] ++ u2 objInit ++ [0xB1]), maxStack := 1, maxLocals := 1 }
  let staticMethod : MethodDef :=
    { access := 0x0009, name := staticName, desc := invokeDesc,
      code := staticCode, maxStack := 3, maxLocals := 2 }
  let invoke : MethodDef :=
    { access := 0x0001, name := invokeName, desc := invokeDesc,
      code := ([0x2B, 0x2C, 0xB8] ++ u2 staticRef ++ [0xB0]), maxStack := 2, maxLocals := 3 }
  classFileBytesIVer 49 cp14 codeName 0x0021 thisC superC [ifaceC] [] [ctor, staticMethod, invoke]

def hfieldD (e : Value) (n : String) : Value := (jget? e n).getD .nil

def hmemberName (e : Value) : String :=
  match hfieldD e "member" with
  | .sym s => s
  | .jobj "clojure.lang.Symbol" _ => valueString (hfieldD (hfieldD e "member") "name")
  | _ => ""

def hargs (e : Value) : List Value :=
  match hfieldD e "args" with
  | .vec xs => xs
  | .lst xs => xs
  | _ => []

partial def numbersOpsOf : Value → List (String × Nat)
  | e@(.jobj "clj.lean.HostMethod" _) =>
      let op := hmemberName e
      let as := hargs e
      (op, as.length) :: as.flatMap numbersOpsOf
  | e@(.jobj "clojure.lang.Compiler.BodyExpr" _) =>
      match hfieldD e "exprs" with
      | .vec xs => xs.flatMap numbersOpsOf
      | _ => []
  | _ => []

partial def numbersLongsOf : Value → List Nat
  | e@(.jobj "clojure.lang.Compiler.NumberExpr" _) =>
      match hfieldD e "n" with
      | .long n => [n.toNat]
      | _ => []
  | e@(.jobj "clj.lean.HostMethod" _) => (hargs e).flatMap numbersLongsOf
  | e@(.jobj "clojure.lang.Compiler.BodyExpr" _) =>
      match hfieldD e "exprs" with
      | .vec xs => xs.flatMap numbersLongsOf
      | _ => []
  | _ => []

def numbersMethodDesc (op : String) (ar : Nat) : Option (String × Bool) :=
  match op, ar with
  | "inc", 1 => some ("(Ljava/lang/Object;)Ljava/lang/Number;", false)
  | "minus", 1 => some ("(Ljava/lang/Object;)Ljava/lang/Number;", false)
  | "add", 2 => some ("(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Number;", false)
  | "minus", 2 => some ("(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Number;", false)
  | "lt", 2 => some ("(Ljava/lang/Object;Ljava/lang/Object;)Z", true)
  | _, _ => none

def addNumberRefs (cp : CP) (ops : List (String × Nat)) :
    CP × List (String × Nat × Nat) :=
  match ops with
  | [] => (cp, [])
  | (op, ar) :: rest =>
      let desc := (numbersMethodDesc op ar).map (fun p => p.1) |>.getD "()V"
      let (cp', idx) := CP.methodref cp "clojure/lang/Numbers" op desc
      let (cp'', rest') := addNumberRefs cp' rest
      (cp'', (op, ar, idx) :: rest')

def addLongRefs (cp : CP) (ns : List Nat) : CP × List (Nat × Nat) :=
  match ns with
  | [] => (cp, [])
  | n :: rest =>
      let (cp', idx) := CP.addLong cp n
      let (cp'', rest') := addLongRefs cp' rest
      (cp'', (n, idx) :: rest')

def objectArgsDesc (n : Nat) : String :=
  "(" ++ String.join (List.replicate n "Ljava/lang/Object;") ++ ")Ljava/lang/Object;"

partial def numbersCode (base : Nat) (refs : List (String × Nat × Nat))
    (longs : List (Nat × Nat)) (trueField falseField valueOf boolValueOf : Nat)
    (e : Value) : Option (List UInt8) :=
  match e with
  | e@(.jobj "clojure.lang.Compiler.LocalBindingExpr" _) =>
      let b := hfieldD e "b"
      match hfieldD b "idx" with
      | .long n =>
          let slot := n.toNat - base
          if n.toNat < base then none
          else if slot <= 3 then some [UInt8.ofNat (0x2A + slot)]
          else some [0x19, UInt8.ofNat slot]
      | _ => none
  | e@(.jobj "clojure.lang.Compiler.NumberExpr" _) =>
      match hfieldD e "n" with
      | .long n =>
          match longs.find? (fun p => p.1 == n.toNat) with
          | some (_, idx) => some ([0x14] ++ u2 idx ++ [0xB8] ++ u2 valueOf)
          | none => none
      | _ => none
  | e@(.jobj "clojure.lang.Compiler.BooleanExpr" _) =>
      match hfieldD e "val" with
      | .bool b => some ([0xB2] ++ u2 (if b then trueField else falseField))
      | _ => none
  | e@(.jobj "clj.lean.HostMethod" _) =>
      let op := hmemberName e
      let as := hargs e
      match numbersMethodDesc op as.length with
      | some (_, resultBool) =>
          match as.mapM (numbersCode base refs longs trueField falseField valueOf boolValueOf) with
          | some codes =>
              match refs.find? (fun p => p.1 == op && p.2.1 == as.length) with
              | some (_, _, idx) =>
                  let box := if resultBool then [0xB8] ++ u2 boolValueOf else []
                  some (codes.flatten ++ [0xB8] ++ u2 idx ++ box)
              | none => none
          | none => none
      | none => none
  | e@(.jobj "clojure.lang.Compiler.BodyExpr" _) =>
      match hfieldD e "exprs" with
      | .vec xs =>
          match xs.reverse with
          | [] => some []
          | x :: _ => numbersCode base refs longs trueField falseField valueOf boolValueOf x
      | _ => none
  | _ => none

/-- AST-driven numeric class emitter: derives Numbers descriptors, constants, argument slots,
and boolean boxing from the analyzed HostMethod/StaticMethodExpr body. -/
def numbersExprClassBytes (className : String) (argCount : Nat) (body : Value) : Option (List UInt8) :=
  let ops := numbersOpsOf body
  let lns := numbersLongsOf body
  let (cp1, thisC) := CP.class {} className
  let (cp2, superC) := CP.class cp1 "java/lang/Object"
  let (cp3, ifaceC) := CP.class cp2 "clojure/lang/IFn"
  let (cp4, codeName) := cp3.utf8 "Code"
  let (cp5, initName) := cp4.utf8 "<init>"
  let (cp6, initDesc) := cp5.utf8 "()V"
  let (cp7, objInit) := CP.methodref cp6 "java/lang/Object" "<init>" "()V"
  let (cp8, invokeName) := cp7.utf8 "invoke"
  let (cp9, invokeDesc) := cp8.utf8 (objectArgsDesc argCount)
  let (cp10, staticName) := cp9.utf8 "invokeStatic"
  let (cp11, trueField) := CP.fieldref cp10 "java/lang/Boolean" "TRUE" "Ljava/lang/Boolean;"
  let (cp12, falseField) := CP.fieldref cp11 "java/lang/Boolean" "FALSE" "Ljava/lang/Boolean;"
  let (cp13, longC) := CP.class cp12 "java/lang/Long"
  let (cp14, valueOf) := CP.methodref cp13 "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;"
  let (cp15, boolC) := CP.class cp14 "java/lang/Boolean"
  let (cp16, boolValueOf) := CP.methodref cp15 "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;"
  let (cp17, refs) := addNumberRefs cp16 ops
  let (cp18, longs) := addLongRefs cp17 lns
  let (cp19, staticRef) := CP.methodref cp18 className "invokeStatic" (objectArgsDesc argCount)
  match numbersCode 1 refs longs trueField falseField valueOf boolValueOf body with
  | none => none
  | some staticCode =>
      let wrapperLoads := (List.range argCount).map (fun i => UInt8.ofNat (0x2B + i))
      let wrapperCode := wrapperLoads ++ [0xB8] ++ u2 staticRef ++ [0xB0]
      let ctor : MethodDef :=
        { access := 0x0001, name := initName, desc := initDesc,
          code := ([0x2A, 0xB7] ++ u2 objInit ++ [0xB1]), maxStack := 1, maxLocals := 1 }
      let staticMethod : MethodDef :=
        { access := 0x0009, name := staticName, desc := invokeDesc,
          code := staticCode ++ [0xB0], maxStack := 4, maxLocals := argCount + 1 }
      let invoke : MethodDef :=
        { access := 0x0001, name := invokeName, desc := invokeDesc,
          code := wrapperCode, maxStack := argCount + 1, maxLocals := argCount + 1 }
      some (classFileBytesIVer 49 cp19 codeName 0x0021 thisC superC [ifaceC] [] [ctor, staticMethod, invoke])

/-- Zero-argument host-method class for `Integer.parseInt("42")`. Static host call, integer
result boxing, and no Numbers dependency. -/
def hostParseIntClassBytes (className : String) : List UInt8 :=
  let (cp1, thisC) := CP.class {} className
  let (cp2, superC) := CP.class cp1 "java/lang/Object"
  let (cp3, ifaceC) := CP.class cp2 "clojure/lang/IFn"
  let (cp4, codeName) := cp3.utf8 "Code"
  let (cp5, initName) := cp4.utf8 "<init>"
  let (cp6, initDesc) := cp5.utf8 "()V"
  let (cp7, objInit) := CP.methodref cp6 "java/lang/Object" "<init>" "()V"
  let (cp8, invokeName) := cp7.utf8 "invoke"
  let (cp9, invokeDesc) := cp8.utf8 "()Ljava/lang/Object;"
  let (cp10, staticName) := cp9.utf8 "invokeStatic"
  let (cp11, strIdx) := CP.string cp10 "42"
  let (cp12, intC) := CP.class cp11 "java/lang/Integer"
  let (cp13, parseInt) := CP.methodref cp12 "java/lang/Integer" "parseInt" "(Ljava/lang/String;)I"
  let (cp14, valueOf) := CP.methodref cp13 "java/lang/Integer" "valueOf" "(I)Ljava/lang/Integer;"
  let (cp15, staticRef) := CP.methodref cp14 className "invokeStatic" "()Ljava/lang/Object;"
  let ldc := if strIdx <= 255 then [0x12, UInt8.ofNat strIdx] else [0x13] ++ u2 strIdx
  let ctor : MethodDef :=
    { access := 0x0001, name := initName, desc := initDesc,
      code := ([0x2A, 0xB7] ++ u2 objInit ++ [0xB1]), maxStack := 1, maxLocals := 1 }
  let staticMethod : MethodDef :=
    { access := 0x0009, name := staticName, desc := invokeDesc,
      code := (ldc ++ [0xB8] ++ u2 parseInt ++ [0xB8] ++ u2 valueOf ++ [0xB0]), maxStack := 1, maxLocals := 0 }
  let invoke : MethodDef :=
    { access := 0x0001, name := invokeName, desc := invokeDesc,
      code := ([0xB8] ++ u2 staticRef ++ [0xB0]), maxStack := 1, maxLocals := 1 }
  classFileBytesIVer 49 cp15 codeName 0x0021 thisC superC [ifaceC] [] [ctor, staticMethod, invoke]

/-- Zero-argument host-method class for `(. "hello" (length))`. Instance host call and
integer boxing. -/
def hostStringLengthClassBytes (className : String) (s : String) : List UInt8 :=
  let (cp1, thisC) := CP.class {} className
  let (cp2, superC) := CP.class cp1 "java/lang/Object"
  let (cp3, ifaceC) := CP.class cp2 "clojure/lang/IFn"
  let (cp4, codeName) := cp3.utf8 "Code"
  let (cp5, initName) := cp4.utf8 "<init>"
  let (cp6, initDesc) := cp5.utf8 "()V"
  let (cp7, objInit) := CP.methodref cp6 "java/lang/Object" "<init>" "()V"
  let (cp8, invokeName) := cp7.utf8 "invoke"
  let (cp9, invokeDesc) := cp8.utf8 "()Ljava/lang/Object;"
  let (cp10, staticName) := cp9.utf8 "invokeStatic"
  let (cp11, strIdx) := CP.string cp10 s
  let (cp12, strC) := CP.class cp11 "java/lang/String"
  let (cp13, lengthRef) := CP.methodref cp12 "java/lang/String" "length" "()I"
  let (cp14, intC) := CP.class cp13 "java/lang/Integer"
  let (cp15, valueOf) := CP.methodref cp14 "java/lang/Integer" "valueOf" "(I)Ljava/lang/Integer;"
  let (cp16, staticRef) := CP.methodref cp15 className "invokeStatic" "()Ljava/lang/Object;"
  let ldc := if strIdx <= 255 then [0x12, UInt8.ofNat strIdx] else [0x13] ++ u2 strIdx
  let ctor : MethodDef :=
    { access := 0x0001, name := initName, desc := initDesc,
      code := ([0x2A, 0xB7] ++ u2 objInit ++ [0xB1]), maxStack := 1, maxLocals := 1 }
  let staticMethod : MethodDef :=
    { access := 0x0009, name := staticName, desc := invokeDesc,
      code := (ldc ++ [0xB6] ++ u2 lengthRef ++ [0xB8] ++ u2 valueOf ++ [0xB0]), maxStack := 1, maxLocals := 0 }
  let invoke : MethodDef :=
    { access := 0x0001, name := invokeName, desc := invokeDesc,
      code := ([0xB8] ++ u2 staticRef ++ [0xB0]), maxStack := 1, maxLocals := 1 }
  classFileBytesIVer 49 cp16 codeName 0x0021 thisC superC [ifaceC] [] [ctor, staticMethod, invoke]

/-- Descriptor-table entry for a modeled host method. -/
structure HostSig where
  owner : String
  name : String
  desc : String
  isStatic : Bool
  ret : String
  deriving Repr

def hostOwnerOf (target : Value) : String :=
  match target with
  | .jobj "clojure.lang.Compiler.StringExpr" _ => "java/lang/String"
  | .jobj "java.lang.Class" _ => (valueString (hfieldD target "name")).replace "." "/"
  | .jobj "clojure.lang.Symbol" _ => (valueString (hfieldD target "name")).replace "." "/"
  | .sym s => if s.contains "." then s.replace "." "/" else "java/lang/" ++ s
  | .str _ => "java/lang/String"
  | _ => "java/lang/Object"

/-- Look up a method descriptor from the generated Java method-metadata table. -/
def hostSigOf (owner member : String) (arity : Nat) : Option HostSig :=
  let owner := owner.replace "." "/"
  match hostMethodTable.find? (fun m => m.owner == owner && m.name == member && m.arity == arity) with
  | some m => some { owner := m.owner, name := m.name, desc := m.desc, isStatic := m.isStatic, ret := m.ret }
  | none =>
      match hostMethodTable.find? (fun m => m.name == member && m.arity == arity) with
      | some m => some { owner := m.owner, name := m.name, desc := m.desc, isStatic := m.isStatic, ret := m.ret }
      | none => none

partial def hostStringsOf : Value → List String
  | e@(.jobj "clojure.lang.Compiler.StringExpr" _) =>
      match hfieldD e "str" with | .str s => [s] | _ => []
  | e@(.jobj "clj.lean.HostMethod" _) =>
      hostStringsOf (hfieldD e "target") ++ (hargs e).flatMap hostStringsOf
  | e@(.jobj "clj.lean.HostMember" _) => hostStringsOf (hfieldD e "target")
  | e@(.jobj "clojure.lang.Compiler.BodyExpr" _) =>
      match hfieldD e "exprs" with | .vec xs => xs.flatMap hostStringsOf | _ => []
  | _ => []

partial def hostLongsOf : Value → List Nat
  | e@(.jobj "clojure.lang.Compiler.NumberExpr" _) =>
      match hfieldD e "n" with | .long n => [n.toNat] | _ => []
  | e@(.jobj "clj.lean.HostMethod" _) =>
      hostLongsOf (hfieldD e "target") ++ (hargs e).flatMap hostLongsOf
  | e@(.jobj "clj.lean.HostMember" _) => hostLongsOf (hfieldD e "target")
  | e@(.jobj "clojure.lang.Compiler.BodyExpr" _) =>
      match hfieldD e "exprs" with | .vec xs => xs.flatMap hostLongsOf | _ => []
  | _ => []

def addStringRefs (cp : CP) (ss : List String) : CP × List (String × Nat) :=
  match ss with
  | [] => (cp, [])
  | s :: rest =>
      let (cp', idx) := CP.string cp s
      let (cp'', rest') := addStringRefs cp' rest
      (cp'', (s, idx) :: rest')

def addHostRefs (cp : CP) (sigs : List HostSig) : CP × List (HostSig × Nat) :=
  match sigs with
  | [] => (cp, [])
  | sig :: rest =>
      let (cp', idx) := CP.methodref cp sig.owner "" sig.desc
      -- the method name is supplied separately; this helper is only used below with names
      let (cp'', rest') := addHostRefs cp' rest
      (cp'', (sig, idx) :: rest')

partial def hostSigsOf (e : Value) : List HostSig :=
  match e with
  | e@(.jobj "clj.lean.HostMethod" _) =>
      let sig := hostSigOf (hostOwnerOf (hfieldD e "target")) (hmemberName e) (hargs e).length
      (match sig with | some s => [s] | none => []) ++
        hostSigsOf (hfieldD e "target") ++ (hargs e).flatMap hostSigsOf
  | e@(.jobj "clj.lean.HostMember" _) =>
      let sig := hostSigOf (hostOwnerOf (hfieldD e "target")) (hmemberName e) 0
      (match sig with | some s => [s] | none => []) ++ hostSigsOf (hfieldD e "target")
  | e@(.jobj "clojure.lang.Compiler.BodyExpr" _) =>
      match hfieldD e "exprs" with | .vec xs => xs.flatMap hostSigsOf | _ => []
  | _ => []

def addSigRefs (cp : CP) (sigs : List HostSig) : CP × List (String × String × Nat) :=
  match sigs with
  | [] => (cp, [])
  | sig :: rest =>
      let (cp', idx) := CP.methodref cp sig.owner sig.name sig.desc
      let (cp'', rest') := addSigRefs cp' rest
      (cp'', (sig.owner, sig.name, idx) :: rest')

partial def hostCode (base : Nat) (longs : List (Nat × Nat)) (strings : List (String × Nat))
    (refs : List (String × String × Nat)) (trueField falseField intValueOf : Nat)
    (e : Value) : Option (List UInt8) :=
  match e with
  | e@(.jobj "clojure.lang.Compiler.LocalBindingExpr" _) =>
      let b := hfieldD e "b"
      match hfieldD b "idx" with
      | .long n =>
          if n.toNat < base then none
          else
            let slot := n.toNat - base
            if slot <= 3 then some [UInt8.ofNat (0x2A + slot)]
            else some [0x19, UInt8.ofNat slot]
      | _ => none
  | e@(.jobj "clojure.lang.Compiler.StringExpr" _) =>
      match hfieldD e "str" with
      | .str s =>
          match strings.find? (fun p => p.1 == s) with
          | some (_, idx) => some (if idx <= 255 then [0x12, UInt8.ofNat idx] else [0x13] ++ u2 idx)
          | none => none
      | _ => none
  | e@(.jobj "clojure.lang.Compiler.NumberExpr" _) =>
      match hfieldD e "n" with
      | .long n =>
          match longs.find? (fun p => p.1 == n.toNat) with
          | some (_, idx) => some ([0x14] ++ u2 idx ++ [0xB8] ++ u2 intValueOf)
          | none => none
      | _ => none
  | e@(.jobj "clojure.lang.Compiler.BooleanExpr" _) =>
      match hfieldD e "val" with
      | .bool b => some ([0xB2] ++ u2 (if b then trueField else falseField))
      | _ => none
  | e@(.jobj "clj.lean.HostMethod" _) =>
      let op := hmemberName e
      let as := hargs e
      match hostSigOf (hostOwnerOf (hfieldD e "target")) op as.length with
      | some sig =>
          let targetCode? : Option (List UInt8) :=
            if sig.isStatic then some [] else hostCode base longs strings refs trueField falseField intValueOf (hfieldD e "target")
          match targetCode? with
          | none => none
          | some targetCode =>
              match as.mapM (hostCode base longs strings refs trueField falseField intValueOf) with
              | some ac =>
                  match refs.find? (fun p => p.1 == sig.owner && p.2.1 == op) with
                  | some (_, _, idx) =>
                      let invokeOp := if sig.isStatic then 0xB8 else 0xB6
                      let box := if sig.ret == "I" then [0xB8] ++ u2 intValueOf else []
                      some (targetCode ++ ac.flatten ++ [invokeOp] ++ u2 idx ++ box)
                  | none => none
              | none => none
      | none => none
  | e@(.jobj "clj.lean.HostMember" _) =>
      let op := hmemberName e
      match hostSigOf (hostOwnerOf (hfieldD e "target")) op 0 with
      | some sig =>
          let targetCode? : Option (List UInt8) :=
            if sig.isStatic then some [] else hostCode base longs strings refs trueField falseField intValueOf (hfieldD e "target")
          match targetCode? with
          | none => none
          | some targetCode =>
              match refs.find? (fun p => p.1 == sig.owner && p.2.1 == op) with
              | some (_, _, idx) =>
                  let invokeOp := if sig.isStatic then 0xB8 else 0xB6
                  let box := if sig.ret == "I" then [0xB8] ++ u2 intValueOf else []
                  some (targetCode ++ [invokeOp] ++ u2 idx ++ box)
              | none => none
      | none => none
  | e@(.jobj "clojure.lang.Compiler.BodyExpr" _) =>
      match hfieldD e "exprs" with
      | .vec xs => match xs.reverse with | [] => some [] | x :: _ => hostCode base longs strings refs trueField falseField intValueOf x
      | _ => none
  | _ => none

/-- General descriptor-table host-method class emitter: parses the analyzed HostMethod target,
member, and arguments, uses `hostSigOf` for owner/descriptor/staticness, loads local/string/
number/boolean operands, boxes integer returns, and emits static/wrapper methods. -/
def hostExprClassBytes (className : String) (argCount : Nat) (body : Value) : Option (List UInt8) :=
  let (cp1, thisC) := CP.class {} className
  let (cp2, superC) := CP.class cp1 "java/lang/Object"
  let (cp3, ifaceC) := CP.class cp2 "clojure/lang/IFn"
  let (cp4, codeName) := cp3.utf8 "Code"
  let (cp5, initName) := cp4.utf8 "<init>"
  let (cp6, initDesc) := cp5.utf8 "()V"
  let (cp7, objInit) := CP.methodref cp6 "java/lang/Object" "<init>" "()V"
  let (cp8, invokeName) := cp7.utf8 "invoke"
  let (cp9, invokeDesc) := cp8.utf8 (objectArgsDesc argCount)
  let (cp10, staticName) := cp9.utf8 "invokeStatic"
  let (cp11, trueField) := CP.fieldref cp10 "java/lang/Boolean" "TRUE" "Ljava/lang/Boolean;"
  let (cp12, falseField) := CP.fieldref cp11 "java/lang/Boolean" "FALSE" "Ljava/lang/Boolean;"
  let (cp13, intC) := CP.class cp12 "java/lang/Integer"
  let (cp14, intValueOf) := CP.methodref cp13 "java/lang/Integer" "valueOf" "(I)Ljava/lang/Integer;"
  let (cp15, refs) := addSigRefs cp14 (hostSigsOf body)
  let (cp16, strings) := addStringRefs cp15 (hostStringsOf body)
  let (cp17, longs) := addLongRefs cp16 (hostLongsOf body)
  let (cp18, staticRef) := CP.methodref cp17 className "invokeStatic" (objectArgsDesc argCount)
  match hostCode 1 longs strings refs trueField falseField intValueOf body with
  | none => none
  | some bodyCode =>
      let wrapperLoads := (List.range argCount).map (fun i => UInt8.ofNat (0x2B + i))
      let wrapperCode := wrapperLoads ++ [0xB8] ++ u2 staticRef ++ [0xB0]
      let ctor : MethodDef :=
        { access := 0x0001, name := initName, desc := initDesc,
          code := ([0x2A, 0xB7] ++ u2 objInit ++ [0xB1]), maxStack := 1, maxLocals := 1 }
      let staticMethod : MethodDef :=
        { access := 0x0009, name := staticName, desc := invokeDesc,
          code := bodyCode ++ [0xB0], maxStack := 4, maxLocals := argCount + 1 }
      let invoke : MethodDef :=
        { access := 0x0001, name := invokeName, desc := invokeDesc,
          code := wrapperCode, maxStack := argCount + 1, maxLocals := argCount + 1 }
      some (classFileBytesIVer 49 cp18 codeName 0x0021 thisC superC [ifaceC] [] [ctor, staticMethod, invoke])

/-- Parse a `visitMethod <access> <name(desc)ret>` recorder header. -/
def parseAsmMethodHeader (c : String) : Option (Nat × String × Option String) :=
  match c.splitOn " " with
  | "visitMethod" :: acc :: m :: _ =>
      let parts := m.splitOn "("
      let name := parts.headD m
      let desc := if parts.length > 1 then
          some ("(" ++ String.intercalate "(" (parts.drop 1))
        else none
      let flags := if acc.contains "ACC_STATIC" then 0x0009 else 0x0001
      some (flags, name, desc)
  | _ => none

/-- Parse a `L<n>` label token from a recorded call. -/
def labelOfCall (c : String) : Option Nat :=
  match (c.splitOn " ").reverse with
  | x :: _ =>
      if x.startsWith "L" then String.toNat? (x.drop 1).toString else none
  | [] => none

def branchOpcode (op : String) : Option Nat :=
  match op with
  | "IFEQ" => some 0x99 | "IFNE" => some 0x9A | "IFLT" => some 0x9B
  | "IFGE" => some 0x9C | "IFGT" => some 0x9D | "IFLE" => some 0x9E
  | "IF_ICMPEQ" => some 0x9F | "IF_ICMPNE" => some 0xA0
  | "IF_ICMPLT" => some 0xA1 | "IF_ICMPGE" => some 0xA2
  | "IF_ICMPGT" => some 0xA3 | "IF_ICMPLE" => some 0xA4
  | "IF_ACMPEQ" => some 0xA5 | "IF_ACMPNE" => some 0xA6
  | "IFNULL" => some 0xC6 | "IFNONNULL" => some 0xC7
  | _ => none

def callSize (desc : String) (c : String) : Nat :=
  if c.startsWith "loadArg " then
    match natFromCall c with
    | some n => if n + 1 <= 3 then 1 else 2
    | none => 0
  else if c == "dup" || c == "pop" || c == "returnValue" || c == "loadThis" ||
          c == "visitInsn ACONST_NULL" then 1
  else if c.startsWith "getStatic " || c.startsWith "ifNull " ||
          c.startsWith "goTo " || c.startsWith "visitJumpInsn " ||
          c.startsWith "invokeStatic " then 3
  else if c.startsWith "visitVarInsn " then
    match natFromCall c with
    | some n => if n <= 3 then 1 else 2
    | none => 0
  else if c == "emitConstant" then
    if desc.endsWith ")Ljava/lang/Object;" then 6 else 3
  else 0

def labelOffsets (desc : String) : List String → Nat → List (Nat × Nat) × Nat
  | [], off => ([], off)
  | c :: cs, off =>
      if c.startsWith "mark " then
        match labelOfCall c with
        | some id =>
            let (rest, lastOff) := labelOffsets desc cs off
            ((id, off) :: rest, lastOff)
        | none =>
            let (rest, lastOff) := labelOffsets desc cs off
            (rest, lastOff)
      else
        let (rest, lastOff) := labelOffsets desc cs (off + callSize desc c)
        (rest, lastOff)

def jumpBytes (opcode : Nat) (target off : Nat) : List UInt8 :=
  let raw : Int := (target : Int) - (off : Int)
  let n : Int := if raw < 0 then raw + 65536 else raw
  [UInt8.ofNat opcode, UInt8.ofNat ((n.toNat / 256) % 256), UInt8.ofNat (n.toNat % 256)]

/-- Assemble one method body, resolving recorded labels and jumps. Classes that can branch
use class-file version 49 (see `asmClassBytesD`) so no StackMapTable is required. -/
def asmBodyBytes (objInit valueOf trueField falseField argBase staticRef : Nat) (consts : List Nat)
    (desc : String) (calls : List String) : List UInt8 :=
  let (labels, _) := labelOffsets desc calls 0
  let findLabel (id : Nat) : Nat := (labels.find? (fun p => p.1 == id)).map (fun p => p.2) |>.getD 0
  let rec go (cs consts out off) : List UInt8 :=
    match cs with
    | [] => out
    | c :: rest =>
        if c.startsWith "visitMethod" || c == "mark" || c.startsWith "mark " ||
           c == "visitCode" || c.startsWith "visitLineNumber" ||
           c.startsWith "visitLocalVariable" || c.startsWith "newLabel" then
          go rest consts out off
        else if c == "loadThis" then go rest consts (out ++ [0x2A]) (off + 1)
        else if c.startsWith "loadArg " then
          match natFromCall c with
          | some n =>
              let i := n + argBase
              if i <= 3 then go rest consts (out ++ [UInt8.ofNat (0x2A + i)]) (off + 1)
              else go rest consts (out ++ [0x19, UInt8.ofNat i]) (off + 2)
          | none => go rest consts out off
        else if c.startsWith "visitVarInsn " then
          match c.splitOn " " with
          | _ :: op :: _ =>
              match natFromCall c with
              | some n =>
                  let base := if op == "ALOAD" then 0x2A
                              else if op == "ASTORE" then 0x4B
                              else if op == "ILOAD" then 0x15
                              else if op == "ISTORE" then 0x36
                              else if op == "LLOAD" then 0x16
                              else if op == "LSTORE" then 0x37
                              else 0x2A
                  if n <= 3 then go rest consts (out ++ [UInt8.ofNat (base + n)]) (off + 1)
                  else
                    let opc := if op == "ALOAD" then 0x19 else if op == "ASTORE" then 0x3A
                               else if op == "ILOAD" then 0x15 else if op == "ISTORE" then 0x36
                               else if op == "LLOAD" then 0x16 else 0x37
                    go rest consts (out ++ [UInt8.ofNat opc, UInt8.ofNat n]) (off + 2)
              | none => go rest consts out off
          | _ => go rest consts out off
        else if c == "visitInsn ACONST_NULL" then go rest consts (out ++ [0x01]) (off + 1)
        else if c == "dup" then go rest consts (out ++ [0x59]) (off + 1)
        else if c == "pop" || c == "unbox nil" then
          go rest consts (if c == "pop" then out ++ [0x57] else out) (if c == "pop" then off + 1 else off)
        else if c.startsWith "invokeConstructor java/lang/Object" then
          go rest consts (out ++ [0xB7] ++ u2 objInit) (off + 3)
        else if c.startsWith "getStatic " then
          let ci := if c.contains " TRUE " then trueField
                    else if c.contains " FALSE " then falseField else 0
          if ci == 0 then go rest consts out off
          else go rest consts (out ++ [0xB2] ++ u2 ci) (off + 3)
        else if c.startsWith "invokeStatic " then
          go rest consts (out ++ [0xB8] ++ u2 staticRef) (off + 3)
        else if c.startsWith "ifNull " then
          match labelOfCall c with
          | some id => go rest consts (out ++ jumpBytes 0xC6 (findLabel id) off) (off + 3)
          | none => go rest consts out off
        else if c.startsWith "goTo " then
          match labelOfCall c with
          | some id => go rest consts (out ++ jumpBytes 0xA7 (findLabel id) off) (off + 3)
          | none => go rest consts out off
        else if c.startsWith "visitJumpInsn " then
          match c.splitOn " " with
          | _ :: op :: _ =>
              match branchOpcode op, labelOfCall c with
              | some opc, some id => go rest consts (out ++ jumpBytes opc (findLabel id) off) (off + 3)
              | _, _ => go rest consts out off
          | _ => go rest consts out off
        else if c == "emitConstant" then
          match consts with
          | idx :: is =>
              let boxed := if desc.endsWith ")Ljava/lang/Object;" then [0xB8] ++ u2 valueOf else []
              go rest is (out ++ [0x14] ++ u2 idx ++ boxed) (off + 3 + boxed.length)
          | [] => go rest consts out off
        else if c == "returnValue" then
          go rest consts (out ++ (if desc.endsWith ")V" then [0xB1] else [0xB0])) (off + 1)
        else go rest consts out off
  go calls consts [] 0

/-- Native static function class: emits `invokeStatic` with the translated body and an
`invoke` wrapper that calls it.  The body call stream is the one recorded by the instance
`FnMethod.emit` fallback, but `loadArg n` is rebased to the static argument slots. -/
def staticWrapperClassBytes (className : String) (consts : List Nat)
    (bodyCalls : List String) : List UInt8 :=
  let (cp1, thisC) := CP.class {} className
  let (cp2, superC) := CP.class cp1 "java/lang/Object"
  let (cp3, ifaceC) := CP.class cp2 "clojure/lang/IFn"
  let (cp4, codeName) := cp3.utf8 "Code"
  let (cp5, initName) := cp4.utf8 "<init>"
  let (cp6, initDesc) := cp5.utf8 "()V"
  let (cp7, objInit) := CP.methodref cp6 "java/lang/Object" "<init>" "()V"
  let (cp8, trueField) := CP.fieldref cp7 "java/lang/Boolean" "TRUE" "Ljava/lang/Boolean;"
  let (cp9, falseField) := CP.fieldref cp8 "java/lang/Boolean" "FALSE" "Ljava/lang/Boolean;"
  let (cp10, valueOf) := CP.methodref cp9 "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;"
  let (cp11, invokeName) := cp10.utf8 "invoke"
  let (cp12, invokeDesc) := cp11.utf8 "(Ljava/lang/Object;)Ljava/lang/Object;"
  let (cp13, staticName) := cp12.utf8 "invokeStatic"
  let (cp14, staticRef) := CP.methodref cp13 className "invokeStatic" "(Ljava/lang/Object;)Ljava/lang/Object;"
  let rec addLongs (cp) (ns) : CP × List Nat :=
    match ns with
    | [] => (cp, [])
    | n :: rest =>
        let (cp', i) := CP.addLong cp n
        let (cp'', is) := addLongs cp' rest
        (cp'', i :: is)
  let (cp15, constIdxs) := addLongs cp14 consts
  let bodyCode := asmBodyBytes objInit valueOf trueField falseField 0 0 constIdxs
    "(Ljava/lang/Object;)Ljava/lang/Object;" bodyCalls
  let wrapperCode := [0x2B, 0xB8] ++ u2 staticRef ++ [0xB0]
  let ctor : MethodDef :=
    { access := 0x0001, name := initName, desc := initDesc,
      code := ([0x2A, 0xB7] ++ u2 objInit ++ [0xB1]), maxStack := 1, maxLocals := 1 }
  let staticMethod : MethodDef :=
    { access := 0x0009, name := staticName, desc := invokeDesc,
      code := bodyCode, maxStack := 3, maxLocals := 4 }
  let invoke : MethodDef :=
    { access := 0x0001, name := invokeName, desc := invokeDesc,
      code := wrapperCode, maxStack := 1, maxLocals := 2 }
  classFileBytesIVer 49 cp15 codeName 0x0021 thisC superC [ifaceC] [] [ctor, staticMethod, invoke]

/-- Generic class encoder over an ASM recorder stream. Method headers and bodies come from
recorded `visitMethod` lines; `consts` supplies the long constants in `emitConstant` order. -/
def asmClassBytesD (className interfaceName : String) (consts : List Nat)
    (descs : List (String × String)) (calls : List String) : List UInt8 :=
  let (cp1, thisC) := CP.class {} className
  let (cp2, superC) := CP.class cp1 "java/lang/Object"
  let (cp3, ifaceC) := CP.class cp2 interfaceName
  let (cp4, codeName) := cp3.utf8 "Code"
  let (cp5, objInit) := CP.methodref cp4 "java/lang/Object" "<init>" "()V"
  let (cp5b, trueField) := CP.fieldref cp5 "java/lang/Boolean" "TRUE" "Ljava/lang/Boolean;"
  let (cp5c, falseField) := CP.fieldref cp5b "java/lang/Boolean" "FALSE" "Ljava/lang/Boolean;"
  let (cp6, valueOf) := CP.methodref cp5c "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;"
  let (cp6b, staticRef) := CP.methodref cp6 className "invokeStatic" "(Ljava/lang/Object;)Ljava/lang/Object;"
  let rec addLongs (cp) (ns) : CP × List Nat :=
    match ns with
    | [] => (cp, [])
    | n :: rest =>
        let (cp', i) := CP.addLong cp n
        let (cp'', is) := addLongs cp' rest
        (cp'', i :: is)
  let (cp7, constIdxs) := addLongs cp6b consts
  let bodies := splitEndMethod calls
  let rec addMethods (cp) (bs) (ms) : CP × List MethodDef :=
    match bs with
    | [] => (cp, ms)
    | b :: rest =>
        match b.findSome? (fun c => if c.startsWith "visitMethod" then parseAsmMethodHeader c else none) with
        | some (access, name, hdesc) =>
            let desc := match hdesc with
              | some d => d
              | none => (descs.find? (fun (n, _) => n == name)).map (fun (_, d) => d) |>.getD "()V"
            let (cp1, ni) := cp.utf8 name
            let (cp2, di) := cp1.utf8 desc
            let code := asmBodyBytes objInit valueOf trueField falseField (if access == 0x0009 then 0 else 1) staticRef constIdxs desc b
            let m : MethodDef := { access := access, name := ni, desc := di, code := code,
                                   maxStack := 3, maxLocals := 4 }
            addMethods cp2 rest (ms ++ [m])
        | none => addMethods cp rest ms
  let (cp8, methods) := addMethods cp7 bodies []
  let hasCtor := bodies.any (fun b => b.any (fun c =>
    c.startsWith "visitMethod" &&
      (match parseAsmMethodHeader c with
       | some (_, n, _) => n == "<init>"
       | none => false)))
  let (cp9, initName) := cp8.utf8 "<init>"
  let (cp10, initDesc) := cp9.utf8 "()V"
  let ctorCode := [0x2A, 0xB7] ++ u2 objInit ++ [0xB1]
  let ctor : MethodDef := { access := 0x0001, name := initName, desc := initDesc,
                            code := ctorCode, maxStack := 1, maxLocals := 1 }
  let methods := if hasCtor then methods else methods ++ [ctor]
  classFileBytesIVer 49 cp10 codeName 0x0021 thisC superC [ifaceC] [] methods

def asmClassBytes (className interfaceName : String) (consts : List Nat)
    (calls : List String) : List UInt8 :=
  asmClassBytesD className interfaceName consts [] calls

end Clj
