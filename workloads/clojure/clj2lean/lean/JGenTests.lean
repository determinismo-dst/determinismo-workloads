import Clj

set_option linter.unusedVariables false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace JGenTests

open Clj

/-- Each translated class's direct supertypes. -/
def supersOf (c : String) : List String :=
  match c with
  | "Arith" => ["java.lang.Object"]
  | "Arrays1" => ["java.lang.Object"]
  | "Control" => ["java.lang.Object"]
  | "Control$Color" => ["java.lang.Enum"]
  | "Control$MyEx" => ["java.lang.RuntimeException"]
  | "Inner" => ["java.lang.Object", "java.lang.Iterable"]
  | "Inner$1" => ["java.lang.Object", "java.util.Iterator"]
  | "Inner$1Local" => ["java.lang.Object"]
  | "Inner$Counter" => ["java.lang.Object"]
  | "Objects1" => ["java.lang.Object"]
  | "Objects1$Base" => ["java.lang.Object", "Objects1$Shape"]
  | "Objects1$Init" => ["java.lang.Object"]
  | "Objects1$Rect" => ["Objects1$Base", "Objects1$Tagged"]
  | "Objects1$Shape" => ["java.lang.Object"]
  | "Objects1$Square" => ["Objects1$Base"]
  | "Objects1$Tagged" => ["java.lang.Object"]
  | "Strings" => ["java.lang.Object"]
  | _ => []

/-- A class and its supertypes, breadth first (its superclass before its interfaces). -/
def allSupers (c : String) : List String :=
  go 256 [c] []
where
  go : Nat → List String → List String → List String
    | 0, _, seen => seen
    | _, [], seen => seen
    | n + 1, x :: todo, seen =>
      if seen.contains x then go n todo seen else go n (todo ++ supersOf x) (seen ++ [x])

/-- `c` is `d` or below it: the translated classes, then the JDK's. -/
def isSub (c d : String) : Bool := Java.isSubWith supersOf c d

/-- The method a call of `sig` on an object of class `c` runs (JLS 15.12.4.4). -/
def vtable (c : String) (sig : String) : Option Nat :=
  match c with
  | "Control$Color" =>
    match sig with
    | "next()" => some 112
    | _ => none
  | "Inner" =>
    match sig with
    | "iterator()" => some 117
    | "times(long)" => some 120
    | _ => none
  | "Inner$1" =>
    match sig with
    | "hasNext()" => some 123
    | "next()" => some 124
    | _ => none
  | "Inner$1Local" =>
    match sig with
    | "go(long)" => some 126
    | _ => none
  | "Inner$Counter" =>
    match sig with
    | "next()" => some 128
    | _ => none
  | "Objects1$Base" =>
    match sig with
    | "describe()" => some 140
    | "name()" => some 132
    | "toString()" => some 133
    | _ => none
  | "Objects1$Rect" =>
    match sig with
    | "area()" => some 137
    | "describe()" => some 138
    | "name()" => some 132
    | "tag()" => some 139
    | "toString()" => some 133
    | _ => none
  | "Objects1$Shape" =>
    match sig with
    | "describe()" => some 140
    | _ => none
  | "Objects1$Square" =>
    match sig with
    | "area()" => some 142
    | "describe()" => some 140
    | "name()" => some 143
    | "toString()" => some 133
    | _ => none
  | "Objects1$Tagged" =>
    match sig with
    | "tag()" => some 144
    | _ => none
  | _ => none

/-- A class's static initializer. -/
def clinitOf (c : String) : Option Nat :=
  match c with
  | "Control$Color" => some 158
  | "Objects1" => some 169
  | "Objects1$Init" => some 170
  | _ => none

/-- A class's statics object, its initializer run the first time (JLS 12.4.2). -/
def statics (call : Value → List Value → M Value) (cls : String) : M Value := do
  match ← perform (.classStatics cls) with
  | .vec [s, .bool true] => do
    match clinitOf cls with
    | some i => let _ ← call (Value.closure i []) [s]
    | none => pure ()
    let _ ← perform (.classInitDone cls)
    pure s
  | .vec [s, _] => pure s
  | _ => .error (.unsupported "class statics")

/-- A virtual or interface call (JLS 15.12.4): the receiver's class's method, a lambda's
function or its interface's default method, else what the JDK provides. -/
def dispatch (call : Value → List Value → M Value) (args : List Value) : M Value :=
  match args with
  | recv :: .str owner :: .str sig :: rest =>
    match recv with
    | .nil => .error (.thrown (exceptionV "java.lang.NullPointerException" (.str s!"Cannot invoke {owner}.{sig} on null")))
    | _ =>
      match vtable (Java.classOf recv) sig with
      | some i => call (Value.closure i []) (recv :: rest)
      | none =>
        match Java.lambdaParts recv with
        | some (iface, sam, fn) =>
          match vtable iface sig with
          | some i => call (Value.closure i []) (recv :: rest)
          | none =>
            if Java.sameMethod sig sam then call fn rest
            else call (Value.closure 97 []) args
        -- a value no translated class made: the code this translation is linked with (Clojure's
        -- objects), else the JDK (`foreign`)
        | none => call (Value.closure 97 []) args
  | _ => .error (.unsupported "virtual call")

/-- A call on a value no translated class made, when nothing else is linked: the JDK's. -/
def foreign (call : Value → List Value → M Value) (args : List Value) : M Value :=
  match args with
  | recv :: .str owner :: .str sig :: rest => Jdk.invoke call recv owner sig rest
  | _ => .error (.unsupported "foreign call")

/-- `Arith.<init>()` -/
def m_100 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Object" "<init>()" [])
        )
        pure ()
      )
      pure ()
    )

/-- `Arith.run()` -/
def m_101 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody []
    (do
      (do
        let v ← (do
          Java.lift (Jdk.new call "java.lang.StringBuilder" "<init>()" [])
        )
        Java.jset 0 v
      )
      (do
        let v ← pure (Value.long 2147483647)
        Java.jset 1 v
      )
      (do
        let _ ← (do
          let old ← Java.jget 1
          let rv ← pure (Value.long 1)
          let v0 ← Java.liftR (Java.intOp "int" "+" old rv)
          let v := Java.convert "int" v0
          Java.jset 1 v
          pure v
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 0
            let a2 ← Java.jget 1
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a2])
          )
          let a1 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a1])
        )
        pure ()
      )
      (do
        let v ← pure (Value.long (-9223372036854775808))
        Java.jset 2 v
      )
      (do
        let _ ← (do
          let old ← Java.jget 2
          let rv ← pure (Value.long 1)
          let v0 ← Java.liftR (Java.intOp "long" "-" old rv)
          let v := Java.convert "long" v0
          Java.jset 2 v
          pure v
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 0
            let a4 ← Java.jget 2
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a4])
          )
          let a3 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a3])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let recv ← (do
                    let recv ← Java.jget 0
                    let a10 ← (do
                      let a ← pure (Value.long (-7))
                      let b ← pure (Value.long 2)
                      Java.liftR (Java.intOp "int" "/" a b)
                    )
                    Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a10])
                  )
                  let a9 ← pure (Value.long 32)
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a9])
                )
                let a8 ← (do
                  let a ← pure (Value.long (-7))
                  let b ← pure (Value.long 2)
                  Java.liftR (Java.intOp "int" "%" a b)
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a8])
              )
              let a7 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a7])
            )
            let a6 ← (do
              let a ← pure (Value.long 7)
              let b ← pure (Value.long (-2))
              Java.liftR (Java.intOp "int" "%" a b)
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a6])
          )
          let a5 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a5])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← Java.jget 0
                let a14 ← (do
                  let a ← pure (Value.long (-7))
                  let b ← pure (Value.long 2)
                  Java.liftR (Java.intOp "long" "/" a b)
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a14])
              )
              let a13 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a13])
            )
            let a12 ← (do
              let a ← pure (Value.long (-7))
              let b ← pure (Value.long 2)
              Java.liftR (Java.intOp "long" "%" a b)
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a12])
          )
          let a11 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a11])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← Java.jget 0
                let a18 ← (do
                  let a ← pure (Value.long 1)
                  let b ← pure (Value.long 33)
                  Java.liftR (Java.intOp "int" "<<" a b)
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a18])
              )
              let a17 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a17])
            )
            let a16 ← (do
              let a ← pure (Value.long 1)
              let b ← pure (Value.long 33)
              Java.liftR (Java.intOp "long" "<<" a b)
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a16])
          )
          let a15 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a15])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let recv ← (do
                    let recv ← Java.jget 0
                    let a24 ← (do
                      let a ← pure (Value.long (-16))
                      let b ← pure (Value.long 2)
                      Java.liftR (Java.intOp "int" ">>" a b)
                    )
                    Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a24])
                  )
                  let a23 ← pure (Value.long 32)
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a23])
                )
                let a22 ← (do
                  let a ← pure (Value.long (-16))
                  let b ← pure (Value.long 28)
                  Java.liftR (Java.intOp "int" ">>>" a b)
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a22])
              )
              let a21 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a21])
            )
            let a20 ← (do
              let a ← pure (Value.long (-16))
              let b ← pure (Value.long 60)
              Java.liftR (Java.intOp "long" ">>>" a b)
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a20])
          )
          let a19 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a19])
        )
        pure ()
      )
      (do
        let v ← pure (Value.long 120)
        Java.jset 3 v
      )
      (do
        let _ ← (do
          let old ← Java.jget 3
          let rv ← pure (Value.long 10)
          let v0 ← Java.liftR (Java.intOp "int" "+" old rv)
          let v := Java.convert "byte" v0
          Java.jset 3 v
          pure v
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 0
            let a26 ← Java.jget 3
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a26])
          )
          let a25 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a25])
        )
        pure ()
      )
      (do
        let v ← (do
          let x ← pure (Value.long 70000)
          pure (Java.convert "short" x)
        )
        Java.jset 4 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 0
            let a28 ← Java.jget 4
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a28])
          )
          let a27 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a27])
        )
        pure ()
      )
      (do
        let v ← pure (Value.long 97)
        Java.jset 5 v
      )
      (do
        let _ ← (do
          let old ← Java.jget 5
          let rv ← pure (Value.long 2)
          let v0 ← Java.liftR (Java.intOp "int" "+" old rv)
          let v := Java.convert "char" v0
          Java.jset 5 v
          pure v
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let recv ← (do
                    let recv ← Java.jget 0
                    let a34 ← Java.jget 5
                    Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a34])
                  )
                  let a33 ← pure (Value.long 32)
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a33])
                )
                let a32 ← (do
                  let a ← Java.jget 5
                  let b ← pure (Value.long 1)
                  Java.liftR (Java.intOp "int" "+" a b)
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a32])
              )
              let a31 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a31])
            )
            let a30 ← (do
              let x ← (do
                let a ← Java.jget 5
                let b ← pure (Value.long 1)
                Java.liftR (Java.intOp "int" "+" a b)
              )
              pure (Java.convert "char" x)
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a30])
          )
          let a29 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a29])
        )
        pure ()
      )
      (do
        let v ← pure (Value.long 5)
        Java.jset 6 v
      )
      (do
        let v ← (do
          let a ← (do
            let old ← Java.jget 6
            let v0 ← Java.liftR (Java.intOp "int" "+" old (Value.long 1))
            let v := Java.convert "int" v0
            Java.jset 6 v
            pure old
          )
          let b ← (do
            let old ← Java.jget 6
            let v0 ← Java.liftR (Java.intOp "int" "+" old (Value.long 1))
            let v := Java.convert "int" v0
            Java.jset 6 v
            pure v
          )
          Java.liftR (Java.intOp "int" "+" a b)
        )
        Java.jset 7 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← Java.jget 0
                let a38 ← Java.jget 6
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a38])
              )
              let a37 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a37])
            )
            let a36 ← Java.jget 7
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a36])
          )
          let a35 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a35])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let recv ← (do
                    let recv ← Java.jget 0
                    let a44 ← (do
                      let x ← pure (Value.double (3.99))
                      pure (Java.convert "int" x)
                    )
                    Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a44])
                  )
                  let a43 ← pure (Value.long 32)
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a43])
                )
                let a42 ← (do
                  let x ← (do
                    let x ← pure (Value.double (3.99))
                    pure (Value.double (-(Java.asFloat x)))
                  )
                  pure (Java.convert "int" x)
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a42])
              )
              let a41 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a41])
            )
            let a40 ← (do
              let x ← pure (Value.double (1e+19))
              pure (Java.convert "long" x)
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a40])
          )
          let a39 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a39])
        )
        pure ()
      )
      (do
        let v ← (do
          let a ← pure (Value.double (7.5))
          let b ← pure (Value.long 2)
          Java.liftR (Java.floatRem a b)
        )
        Java.jset 8 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let recv ← (do
                    let recv ← Java.jget 0
                    let a50 ← Java.jget 8
                    Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(double)" [a50])
                  )
                  let a49 ← pure (Value.long 32)
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a49])
                )
                let a48 ← (do
                  let a ← pure (Value.double (1.0))
                  let b ← pure (Value.long 3)
                  Java.liftR (Java.floatOp "/" a b)
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(double)" [a48])
              )
              let a47 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a47])
            )
            let a46 ← (do
              let a ← pure (Value.double (0.1))
              let b ← pure (Value.double (0.2))
              Java.liftR (Java.floatOp "+" a b)
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(double)" [a46])
          )
          let a45 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a45])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let recv ← (do
                    let recv ← (do
                      let recv ← (do
                        let recv ← Java.jget 0
                        let a58 ← (do
                          let x ← pure (Value.long 5)
                          Java.liftR (Java.intOp "int" "^" x (Value.long (-1)))
                        )
                        Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a58])
                      )
                      let a57 ← pure (Value.long 32)
                      Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a57])
                    )
                    let a56 ← (do
                      let a ← pure (Value.long 5)
                      let b ← pure (Value.long 3)
                      Java.liftR (Java.intOp "int" "&" a b)
                    )
                    Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a56])
                  )
                  let a55 ← pure (Value.long 32)
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a55])
                )
                let a54 ← (do
                  let a ← pure (Value.long 5)
                  let b ← pure (Value.long 3)
                  Java.liftR (Java.intOp "int" "|" a b)
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a54])
              )
              let a53 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a53])
            )
            let a52 ← (do
              let a ← pure (Value.long 5)
              let b ← pure (Value.long 3)
              Java.liftR (Java.intOp "int" "^" a b)
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a52])
          )
          let a51 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a51])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← Java.jget 0
                let a63 ← (do
                  let a64 ← pure (Value.long 255)
                  Java.lift (Jdk.static call "java.lang.Integer" "bitCount(int)" [a64])
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a63])
              )
              let a62 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a62])
            )
            let a60 ← (do
              let a61 ← pure (Value.long 64)
              Java.lift (Jdk.static call "java.lang.Long" "numberOfTrailingZeros(long)" [a61])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a60])
          )
          let a59 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a59])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← Java.jget 0
                let a70 ← (do
                  let a71 ← pure (Value.long 3)
                  let a72 ← pure (Value.long (-4))
                  Java.lift (Jdk.static call "java.lang.Math" "min(int,int)" [a71, a72])
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a70])
              )
              let a69 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a69])
            )
            let a66 ← (do
              let a67 ← pure (Value.long 3)
              let a68 ← pure (Value.long 9)
              Java.lift (Jdk.static call "java.lang.Math" "max(long,long)" [a67, a68])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a66])
          )
          let a65 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a65])
        )
        pure ()
      )
      Java.jtry isSub
        (do
          (do
            let v ← pure (Value.long 0)
            Java.jset 9 v
          )
          (do
            let _ ← (do
              let recv ← Java.jget 0
              let a75 ← (do
                let a ← pure (Value.long 1)
                let b ← Java.jget 9
                Java.liftR (Java.intOp "int" "/" a b)
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a75])
            )
            pure ()
          )
        )
        [(["java.lang.ArithmeticException"], 10,
            (do
              (do
                let _ ← (do
                  let recv ← (do
                    let recv ← Java.jget 0
                    let a74 ← pure (Value.str "div0:")
                    Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a74])
                  )
                  let a73 ← (do
                    let recv ← Java.jget 10
                    Java.lift (Java.virt call recv "java.lang.Throwable" "getMessage()" [])
                  )
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a73])
                )
                pure ()
              )
            ))]
        none
      (do
        let v ← (do
          let recv ← Java.jget 0
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "toString()" [])
        )
        Java.jret v
      )
    )

/-- `Arrays1.<init>()` -/
def m_102 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Object" "<init>()" [])
        )
        pure ()
      )
      pure ()
    )

/-- `Arrays1.run()` -/
def m_103 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody []
    (do
      (do
        let v ← (do
          Java.lift (Jdk.new call "java.lang.StringBuilder" "<init>()" [])
        )
        Java.jset 11 v
      )
      (do
        let v ← (do
          let n ← pure (Value.long 5)
          Java.newArray "int" n
        )
        Java.jset 12 v
      )
      (do
        (do
          let v ← pure (Value.long 0)
          Java.jset 13 v
        )
        Java.jloop [] (do return Java.truthy (← (do
          let a ← Java.jget 13
          let b ← (do
            let a ← Java.jget 12
            Java.alength a
          )
          Java.liftR (Java.intOp "int" "<" a b)
        )))
          (do
            let _ ← (do
              let a ← Java.jget 12
              let i ← Java.jget 13
              let v ← (do
                let a ← Java.jget 13
                let b ← Java.jget 13
                Java.liftR (Java.intOp "int" "*" a b)
              )
              Java.aset a i v
              pure v
            )
            pure ()
          )
          (do
            (do
              let _ ← (do
                let old ← Java.jget 13
                let v0 ← Java.liftR (Java.intOp "int" "+" old (Value.long 1))
                let v := Java.convert "int" v0
                Java.jset 13 v
                pure old
              )
              pure ()
            )
          ) 100000000
      )
      (do
        let _ ← (do
          let a1 ← Java.jget 12
          let a2 ← pure (Value.long 0)
          let a3 ← Java.jget 12
          let a4 ← pure (Value.long 1)
          let a5 ← pure (Value.long 4)
          Java.lift (Jdk.static call "java.lang.System" "arraycopy(java.lang.Object,int,java.lang.Object,int,int)" [a1, a2, a3, a4, a5])
        )
        pure ()
      )
      (do
        let arr ← Java.jget 12
        Java.nonNull arr
        Java.jset 10000001 arr
        Java.jset 10000002 (← Java.alength arr)
        Java.jset 10000003 (Value.long 0)
        Java.jloop [] (do return Java.truthy (← Java.liftR (Java.intOp "int" "<" (← Java.jget 10000003) (← Java.jget 10000002))))
          (do
            let x ← Java.aget (← Java.jget 10000001) (← Java.jget 10000003)
            Java.jset 14 x
            (do
              let _ ← (do
                let recv ← (do
                  let recv ← Java.jget 11
                  let a7 ← Java.jget 14
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a7])
                )
                let a6 ← pure (Value.long 44)
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a6])
              )
              pure ()
            )
          )
          (do Java.jset 10000003 (← Java.liftR (Java.intOp "int" "+" (← Java.jget 10000003) (Value.long 1)))) 100000000
      )
      (do
        let v ← (do
          let a8 ← pure (Value.long 3)
          let a9 ← pure (Value.long 4)
          Java.newArrayN "long" [a8, a9]
        )
        Java.jset 15 v
      )
      (do
        let _ ← (do
          let a ← (do
            let a ← Java.jget 15
            let i ← pure (Value.long 2)
            Java.aget a i
          )
          let i ← pure (Value.long 3)
          let v ← pure (Value.long 7)
          Java.aset a i v
          pure v
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let recv ← Java.jget 11
                  let a14 ← pure (Value.long 32)
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a14])
                )
                let a13 ← (do
                  let a ← Java.jget 15
                  Java.alength a
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a13])
              )
              let a12 ← (do
                let a ← (do
                  let a ← Java.jget 15
                  let i ← pure (Value.long 0)
                  Java.aget a i
                )
                Java.alength a
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a12])
            )
            let a11 ← (do
              let a ← (do
                let a ← Java.jget 15
                let i ← pure (Value.long 2)
                Java.aget a i
              )
              let i ← pure (Value.long 3)
              Java.aget a i
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a11])
          )
          let a10 ← (do
            let a ← (do
              let a ← Java.jget 15
              let i ← pure (Value.long 1)
              Java.aget a i
            )
            let i ← pure (Value.long 1)
            Java.aget a i
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a10])
        )
        pure ()
      )
      (do
        let v ← (do
          let a15 ← pure (Value.str "a")
          let a16 ← pure Value.nil
          let a17 ← pure (Value.long 3)
          Java.arrayOf "java.lang.Object" [a15, a16, a17]
        )
        Java.jset 16 v
      )
      (do
        let v ← (do
          let recv ← Java.jget 16
          Java.lift (Java.virt call recv "Array" "clone()" [])
        )
        Java.jset 17 v
      )
      (do
        let _ ← (do
          let a ← Java.jget 17
          let i ← pure (Value.long 0)
          let v ← pure (Value.str "b")
          Java.aset a i v
          pure v
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let recv ← Java.jget 11
                  let a22 ← pure (Value.long 32)
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a22])
                )
                let a21 ← (do
                  let a ← Java.jget 16
                  let i ← pure (Value.long 0)
                  Java.aget a i
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.Object)" [a21])
              )
              let a20 ← (do
                let a ← Java.jget 17
                let i ← pure (Value.long 0)
                Java.aget a i
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.Object)" [a20])
            )
            let a19 ← (do
              let a ← Java.jget 17
              let i ← pure (Value.long 1)
              Java.aget a i
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.Object)" [a19])
          )
          let a18 ← (do
            let a ← Java.jget 17
            Java.alength a
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a18])
        )
        pure ()
      )
      (do
        let v ← (do
          let n ← pure (Value.long 2)
          Java.newArray "java.lang.String" n
        )
        Java.jset 18 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 11
            let a24 ← pure (Value.long 32)
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a24])
          )
          let a23 ← (do
            let a ← Java.jget 18
            let i ← pure (Value.long 1)
            Java.aget a i
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a23])
        )
        pure ()
      )
      Java.jtry isSub
        (do
          (do
            let _ ← (do
              let a ← Java.jget 12
              let i ← pure (Value.long 5)
              let v ← pure (Value.long 1)
              Java.aset a i v
              pure v
            )
            pure ()
          )
        )
        [(["java.lang.ArrayIndexOutOfBoundsException"], 19,
            (do
              (do
                let _ ← (do
                  let recv ← Java.jget 11
                  let a25 ← pure (Value.str " oob")
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a25])
                )
                pure ()
              )
            ))]
        none
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← Java.jget 11
                let a35 ← pure (Value.long 32)
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a35])
              )
              let a30 ← (do
                let a31 ← (do
                  let a32 ← pure (Value.long 1)
                  let a33 ← pure (Value.str "x")
                  let a34 ← pure Value.nil
                  Java.arrayOf "java.lang.Object" [a32, a33, a34]
                )
                Java.lift (Jdk.static call "java.util.Objects" "hash(java.lang.Object[])" [a31])
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a30])
            )
            let a29 ← pure (Value.long 32)
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a29])
          )
          let a26 ← (do
            let a27 ← pure Value.nil
            let a28 ← pure Value.nil
            Java.lift (Jdk.static call "java.util.Objects" "equals(java.lang.Object,java.lang.Object)" [a27, a28])
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(boolean)" [a26])
        )
        pure ()
      )
      (do
        let v ← (do
          let n ← pure (Value.long 2)
          Java.newArray "boolean" n
        )
        Java.jset 20 v
      )
      (do
        let _ ← (do
          let a ← Java.jget 20
          let i ← pure (Value.long 1)
          let old ← Java.aget a i
          let rv ← pure (Value.bool true)
          let v0 ← pure (Java.bor old rv)
          let v := Java.convert "boolean" v0
          Java.aset a i v
          pure v
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← Java.jget 11
              let a38 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a38])
            )
            let a37 ← (do
              let a ← Java.jget 20
              let i ← pure (Value.long 0)
              Java.aget a i
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(boolean)" [a37])
          )
          let a36 ← (do
            let a ← Java.jget 20
            let i ← pure (Value.long 1)
            Java.aget a i
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(boolean)" [a36])
        )
        pure ()
      )
      (do
        let v ← (do
          let n ← pure (Value.long 3)
          Java.newArray "int" n
        )
        Java.jset 21 v
      )
      (do
        let _ ← (do
          let a ← Java.jget 21
          let i ← pure (Value.long 1)
          let old ← Java.aget a i
          let rv ← pure (Value.long 5)
          let v0 ← Java.liftR (Java.intOp "int" "+" old rv)
          let v := Java.convert "int" v0
          Java.aset a i v
          pure v
        )
        pure ()
      )
      (do
        let _ ← (do
          let a ← Java.jget 21
          let i ← pure (Value.long 1)
          let old ← Java.aget a i
          let v0 ← Java.liftR (Java.intOp "int" "+" old (Value.long 1))
          let v := Java.convert "int" v0
          Java.aset a i v
          pure old
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 11
            let a40 ← pure (Value.long 32)
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a40])
          )
          let a39 ← (do
            let a ← Java.jget 21
            let i ← pure (Value.long 1)
            Java.aget a i
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a39])
        )
        pure ()
      )
      (do
        let v ← (do
          let recv ← Java.jget 11
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "toString()" [])
        )
        Java.jret v
      )
    )

/-- `Control.<init>()` -/
def m_104 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Object" "<init>()" [])
        )
        pure ()
      )
      pure ()
    )

/-- `Control.sw(int)` -/
def m_105 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody [((24 : Nat), args.getD 0 Value.nil)]
    (do
      (do
        let v ← (do
          Java.lift (Jdk.new call "java.lang.StringBuilder" "<init>()" [])
        )
        Java.jset 25 v
      )
      (do
        let sel ← Java.jget 24
        Java.jswitch sel [
          ([pure (Value.long 1)], false, false,
            (do
              (do
                let _ ← (do
                  let recv ← Java.jget 25
                  let a1 ← pure (Value.str "one")
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a1])
                )
                pure ()
              )
            )),
          ([pure (Value.long 2)], false, false,
            (do
              (do
                let _ ← (do
                  let recv ← Java.jget 25
                  let a2 ← pure (Value.str "two")
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a2])
                )
                pure ()
              )
              Java.jbrk none
            )),
          ([pure (Value.long 3)], false, false,
            (pure ())),
          ([pure (Value.long 4)], false, false,
            (do
              (do
                let _ ← (do
                  let recv ← Java.jget 25
                  let a3 ← pure (Value.str "3or4")
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a3])
                )
                pure ()
              )
              Java.jbrk none
            )),
          ([], true, false,
            (do
              (do
                let _ ← (do
                  let recv ← Java.jget 25
                  let a4 ← pure (Value.str "other")
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a4])
                )
                pure ()
              )
            ))]
      )
      (do
        let v ← (do
          let recv ← Java.jget 25
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "toString()" [])
        )
        Java.jret v
      )
    )

/-- `Control.strSw(java.lang.String)` -/
def m_106 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody [((26 : Nat), args.getD 0 Value.nil)]
    (do
      (do
        let sel ← Java.jget 26
        Java.jswitch sel [
          ([pure (Value.str "a")], false, false,
            (do
              (do
                let v ← pure (Value.long 1)
                Java.jret v
              )
            )),
          ([pure (Value.str "b")], false, false,
            (do
              (do
                let v ← pure (Value.long 2)
                Java.jret v
              )
            )),
          ([], true, false,
            (do
              (do
                let v ← pure (Value.long 0)
                Java.jret v
              )
            ))]
      )
    )

/-- `Control.colorSw(Control$Color)` -/
def m_107 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody [((27 : Nat), args.getD 0 Value.nil)]
    (do
      (do
        let v ← (do
          let sel ← Java.jget 27
          Java.jswitchExpr sel [
            ([Java.enumLabel "RED"], false, true,
              (do
                let v ← pure (Value.str "r")
                Java.jyield v
              )),
            ([Java.enumLabel "GREEN"], false, true,
              (do
                (do
                  let v ← pure (Value.str "g")
                  Java.jset 28 v
                )
                (do
                  let v ← (do
                    let a ← Java.jget 28
                    let b ← Java.jget 28
                    Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                  )
                  Java.jyield v
                )
              )),
            ([], true, true,
              (do
                let v ← pure (Value.str "b")
                Java.jyield v
              ))]
        )
        Java.jret v
      )
    )

/-- `Control.thrower(int)` -/
def m_108 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody [((29 : Nat), args.getD 0 Value.nil)]
    (do
      (do
        let c ← (do
          let a ← Java.jget 29
          let b ← pure (Value.long 2)
          Java.liftR (Java.intOp "int" ">" a b)
        )
        if Java.truthy c then
          (do
            let v ← (do
              let a1 ← (do
                let a ← pure (Value.str "big ")
                let b ← Java.jget 29
                Jdk.concatJ call "java.lang.String" a "int" b
              )
              let a2 ← Java.jget 29
              let o ← Java.lift (perform (.heapNew "Control$MyEx" [("code@Control$MyEx", Java.defaultOf "int")] []))
              let _ ← Java.lift (call (Value.closure 115 []) (o :: [a1, a2]))
              pure o
            )
            Java.jthrowValue v
          )
        else
          pure ()
      )
      (do
        let c ← (do
          let a ← Java.jget 29
          let b ← pure (Value.long 0)
          Java.liftR (Java.intOp "int" "<" a b)
        )
        if Java.truthy c then
          (do
            let v ← (do
              let a3 ← pure (Value.str "neg")
              Java.lift (Jdk.new call "java.lang.IllegalArgumentException" "<init>(java.lang.String)" [a3])
            )
            Java.jthrowValue v
          )
        else
          pure ()
      )
      (do
        let v ← Java.jget 29
        Java.jret v
      )
    )

/-- `Control.tryIt(int,java.lang.StringBuilder)` -/
def m_109 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody [((30 : Nat), args.getD 0 Value.nil), ((31 : Nat), args.getD 1 Value.nil)]
    (do
      Java.jtry isSub
        (do
          (do
            let _ ← (do
              let recv ← Java.jget 31
              let a4 ← pure (Value.str "t")
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a4])
            )
            pure ()
          )
          (do
            let v ← (do
              let a ← pure (Value.str "ok")
              let b ← (do
                let a5 ← Java.jget 30
                Java.lift (call (Value.closure 108 []) [a5])
              )
              Jdk.concatJ call "java.lang.String" a "int" b
            )
            Java.jret v
          )
        )
        [(["Control$MyEx"], 32,
            (do
              (do
                let _ ← (do
                  let recv ← (do
                    let recv ← Java.jget 31
                    let a2 ← pure (Value.str "c")
                    Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a2])
                  )
                  let a1 ← (do
                    let r ← Java.jget 32
                    Java.getFieldNN r "code@Control$MyEx"
                  )
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a1])
                )
                pure ()
              )
              (do
                let v ← (do
                  let a ← pure (Value.str "my:")
                  let b ← (do
                    let recv ← Java.jget 32
                    Java.lift (Java.virt call recv "java.lang.Throwable" "getMessage()" [])
                  )
                  Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                )
                Java.jret v
              )
            )),
        (["java.lang.RuntimeException"], 33,
            (do
              (do
                let v ← (do
                  let a ← pure (Value.str "rt:")
                  let b ← (do
                    let recv ← Java.jget 33
                    Java.lift (Java.virt call recv "java.lang.Throwable" "getMessage()" [])
                  )
                  Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                )
                Java.jret v
              )
            ))]
        (some (do
          (do
            let _ ← (do
              let recv ← Java.jget 31
              let a3 ← pure (Value.str "f")
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a3])
            )
            pure ()
          )
        ))
    )

/-- `Control.run()` -/
def m_110 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody []
    (do
      (do
        let v ← (do
          Java.lift (Jdk.new call "java.lang.StringBuilder" "<init>()" [])
        )
        Java.jset 34 v
      )
      (do
        (do
          let v ← pure (Value.long 0)
          Java.jset 35 v
        )
        Java.jloop ["outer"] (do return Java.truthy (← (do
          let a ← Java.jget 35
          let b ← pure (Value.long 5)
          Java.liftR (Java.intOp "int" "<" a b)
        )))
          (do
            (do
              (do
                let v ← pure (Value.long 0)
                Java.jset 36 v
              )
              Java.jloop [] (do return Java.truthy (← (do
                let a ← Java.jget 36
                let b ← pure (Value.long 5)
                Java.liftR (Java.intOp "int" "<" a b)
              )))
                (do
                  (do
                    let c ← (do
                      let a ← Java.jget 36
                      let b ← pure (Value.long 3)
                      Java.liftR (Java.intOp "int" "==" a b)
                    )
                    if Java.truthy c then
                      Java.jcont (some "outer")
                    else
                      pure ()
                  )
                  (do
                    let c ← (do
                      let a ← Java.jget 35
                      let b ← pure (Value.long 3)
                      Java.liftR (Java.intOp "int" "==" a b)
                    )
                    if Java.truthy c then
                      Java.jbrk (some "outer")
                    else
                      pure ()
                  )
                  (do
                    let _ ← (do
                      let recv ← (do
                        let recv ← Java.jget 34
                        let a2 ← (do
                          let a ← (do
                            let a ← Java.jget 35
                            let b ← pure (Value.long 10)
                            Java.liftR (Java.intOp "int" "*" a b)
                          )
                          let b ← Java.jget 36
                          Java.liftR (Java.intOp "int" "+" a b)
                        )
                        Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a2])
                      )
                      let a1 ← pure (Value.long 44)
                      Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a1])
                    )
                    pure ()
                  )
                )
                (do
                  (do
                    let _ ← (do
                      let old ← Java.jget 36
                      let v0 ← Java.liftR (Java.intOp "int" "+" old (Value.long 1))
                      let v := Java.convert "int" v0
                      Java.jset 36 v
                      pure old
                    )
                    pure ()
                  )
                ) 100000000
            )
          )
          (do
            (do
              let _ ← (do
                let old ← Java.jget 35
                let v0 ← Java.liftR (Java.intOp "int" "+" old (Value.long 1))
                let v := Java.convert "int" v0
                Java.jset 35 v
                pure old
              )
              pure ()
            )
          ) 100000000
      )
      (do
        let v ← pure (Value.long 0)
        Java.jset 37 v
      )
      Java.jdoWhile []
        (do
          (do
            let _ ← (do
              let old ← Java.jget 37
              let rv ← pure (Value.long 3)
              let v0 ← Java.liftR (Java.intOp "int" "+" old rv)
              let v := Java.convert "int" v0
              Java.jset 37 v
              pure v
            )
            pure ()
          )
        )
        (do return Java.truthy (← (do
        let a ← Java.jget 37
        let b ← pure (Value.long 10)
        Java.liftR (Java.intOp "int" "<" a b)
      ))) 100000000
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 34
            let a4 ← pure (Value.str " k=")
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a4])
          )
          let a3 ← Java.jget 37
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a3])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let recv ← Java.jget 34
                  let a13 ← pure (Value.long 32)
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a13])
                )
                let a11 ← (do
                  let a12 ← pure (Value.long 1)
                  Java.lift (call (Value.closure 105 []) [a12])
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a11])
              )
              let a9 ← (do
                let a10 ← pure (Value.long 2)
                Java.lift (call (Value.closure 105 []) [a10])
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a9])
            )
            let a7 ← (do
              let a8 ← pure (Value.long 4)
              Java.lift (call (Value.closure 105 []) [a8])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a7])
          )
          let a5 ← (do
            let a6 ← pure (Value.long 9)
            Java.lift (call (Value.closure 105 []) [a6])
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a5])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← Java.jget 34
              let a18 ← pure (Value.long 32)
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a18])
            )
            let a16 ← (do
              let a17 ← pure (Value.str "b")
              Java.lift (call (Value.closure 106 []) [a17])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a16])
          )
          let a14 ← (do
            let a15 ← pure (Value.str "z")
            Java.lift (call (Value.closure 106 []) [a15])
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a14])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← Java.jget 34
                let a25 ← pure (Value.long 32)
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a25])
              )
              let a23 ← (do
                let a24 ← (do
                  let s ← Java.lift (statics call "Control$Color")
                  Java.getField s "RED@Control$Color"
                )
                Java.lift (call (Value.closure 107 []) [a24])
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a23])
            )
            let a21 ← (do
              let a22 ← (do
                let s ← Java.lift (statics call "Control$Color")
                Java.getField s "GREEN@Control$Color"
              )
              Java.lift (call (Value.closure 107 []) [a22])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a21])
          )
          let a19 ← (do
            let a20 ← (do
              let s ← Java.lift (statics call "Control$Color")
              Java.getField s "BLUE@Control$Color"
            )
            Java.lift (call (Value.closure 107 []) [a20])
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a19])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← Java.jget 34
                let a30 ← pure (Value.long 32)
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a30])
              )
              let a29 ← (do
                let recv ← (do
                  let s ← Java.lift (statics call "Control$Color")
                  Java.getField s "BLUE@Control$Color"
                )
                Java.lift (Java.virt call recv "Control$Color" "next()" [])
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.Object)" [a29])
            )
            let a27 ← (do
              let recv ← (do
                let a28 ← pure (Value.str "GREEN")
                Java.lift (call (Value.closure 114 []) [a28])
              )
              Java.lift (Java.virt call recv "java.lang.Enum" "ordinal()" [])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a27])
          )
          let a26 ← (do
            let a ← (do
              Java.lift (call (Value.closure 113 []) [])
            )
            Java.alength a
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a26])
        )
        pure ()
      )
      (do
        let v ← (do
          Java.lift (Jdk.new call "java.lang.StringBuilder" "<init>()" [])
        )
        Java.jset 38 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let recv ← (do
                    let recv ← Java.jget 34
                    let a42 ← pure (Value.long 32)
                    Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a42])
                  )
                  let a39 ← (do
                    let a40 ← pure (Value.long 1)
                    let a41 ← Java.jget 38
                    Java.lift (call (Value.closure 109 []) [a40, a41])
                  )
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a39])
                )
                let a36 ← (do
                  let a37 ← pure (Value.long 5)
                  let a38 ← Java.jget 38
                  Java.lift (call (Value.closure 109 []) [a37, a38])
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a36])
              )
              let a33 ← (do
                let a34 ← pure (Value.long (-1))
                let a35 ← Java.jget 38
                Java.lift (call (Value.closure 109 []) [a34, a35])
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a33])
            )
            let a32 ← pure (Value.long 32)
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a32])
          )
          let a31 ← Java.jget 38
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.CharSequence)" [a31])
        )
        pure ()
      )
      Java.jtry isSub
        (do
          (do
            let _ ← (do
              let a45 ← pure (Value.str "PINK")
              Java.lift (call (Value.closure 114 []) [a45])
            )
            pure ()
          )
        )
        [(["java.lang.IllegalArgumentException"], 39,
            (do
              (do
                let _ ← (do
                  let recv ← (do
                    let recv ← Java.jget 34
                    let a44 ← pure (Value.long 32)
                    Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a44])
                  )
                  let a43 ← (do
                    let recv ← Java.jget 39
                    Java.lift (Java.virt call recv "java.lang.Throwable" "getMessage()" [])
                  )
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a43])
                )
                pure ()
              )
            ))]
        none
      (do
        let v ← pure (Value.long 0)
        Java.jset 40 v
      )
      Java.jloop [] (do return Java.truthy (← pure (Value.bool true)))
        (do
          (do
            let c ← (do
              let a ← (do
                let old ← Java.jget 40
                let v0 ← Java.liftR (Java.intOp "int" "+" old (Value.long 1))
                let v := Java.convert "int" v0
                Java.jset 40 v
                pure v
              )
              let b ← pure (Value.long 4)
              Java.liftR (Java.intOp "int" ">" a b)
            )
            if Java.truthy c then
              Java.jbrk none
            else
              pure ()
          )
        )
        (pure ()) 100000000
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 34
            let a47 ← pure (Value.long 32)
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a47])
          )
          let a46 ← Java.jget 40
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a46])
        )
        pure ()
      )
      Java.jlabeled "blk"
        (do
          (do
            let c ← (do
              let a ← Java.jget 40
              let b ← pure (Value.long 0)
              Java.liftR (Java.intOp "int" ">" a b)
            )
            if Java.truthy c then
              Java.jbrk (some "blk")
            else
              pure ()
          )
          (do
            let _ ← (do
              let recv ← Java.jget 34
              let a48 ← pure (Value.str "never")
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a48])
            )
            pure ()
          )
        )
      (do
        let v ← (do
          let recv ← Java.jget 34
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "toString()" [])
        )
        Java.jret v
      )
    )

/-- `Control$Color.<init>()` -/
def m_111 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Enum" "<init>(java.lang.String,int)" [])
        )
        pure ()
      )
      pure ()
    )

/-- `Control$Color.next()` -/
def m_112 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← (do
          let a ← (do
            Java.lift (call (Value.closure 113 []) [])
          )
          let i ← (do
            let a ← (do
              let a ← (do
                let recv ← pure this
                Java.lift (Java.virt call recv "java.lang.Enum" "ordinal()" [])
              )
              let b ← pure (Value.long 1)
              Java.liftR (Java.intOp "int" "+" a b)
            )
            let b ← (do
              let a ← (do
                Java.lift (call (Value.closure 113 []) [])
              )
              Java.alength a
            )
            Java.liftR (Java.intOp "int" "%" a b)
          )
          Java.aget a i
        )
        Java.jret v
      )
    )

/-- `Control$Color.values()` -/
def m_113 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody []
    (do
      let s ← Java.lift (statics call "Control$Color")
      let k0 ← Java.getField s "RED@Control$Color"
      let k1 ← Java.getField s "GREEN@Control$Color"
      let k2 ← Java.getField s "BLUE@Control$Color"
      let a ← Java.arrayOf "Control$Color" [k0, k1, k2]
      Java.jret a
    )

/-- `Control$Color.valueOf(String)` -/
def m_114 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody [((0 : Nat), args.getD 0 Value.nil)]
    (do
      let s ← Java.lift (statics call "Control$Color")
      let k0 ← Java.getField s "RED@Control$Color"
      let k1 ← Java.getField s "GREEN@Control$Color"
      let k2 ← Java.getField s "BLUE@Control$Color"
      let nm ← Java.jget 0
      Java.nonNull nm
      if SEq.beq nm (Value.str "RED") then Java.jret k0 else pure ()
      if SEq.beq nm (Value.str "GREEN") then Java.jret k1 else pure ()
      if SEq.beq nm (Value.str "BLUE") then Java.jret k2 else pure ()
      let msg ← Jdk.concatJ call "java.lang.String" (Value.str "No enum constant Control.Color.") "java.lang.String" nm
      Java.jthrow (.thrown (exceptionV "java.lang.IllegalArgumentException" msg))
    )

/-- `Control$MyEx.<init>(java.lang.String,int)` -/
def m_115 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody [((22 : Nat), args.getD 1 Value.nil), ((23 : Nat), args.getD 2 Value.nil)]
    (do
      (do
        let _ ← (do
          let a1 ← Java.jget 22
          Java.lift (Jdk.superInit call this "java.lang.RuntimeException" "<init>(java.lang.String)" [a1])
        )
        pure ()
      )
      pure ()
      (do
        let _ ← (do
          let r ← pure this
          let v ← Java.jget 23
          Java.setFieldNN r "code@Control$MyEx" v
          pure v
        )
        pure ()
      )
    )

/-- `Inner.<init>(long)` -/
def m_116 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody [((41 : Nat), args.getD 1 Value.nil)]
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Object" "<init>()" [])
        )
        pure ()
      )
      pure ()
      (do
        let _ ← (do
          let r ← pure this
          let v ← Java.jget 41
          Java.setFieldNN r "n@Inner" v
          pure v
        )
        pure ()
      )
    )

/-- `Inner.iterator()` -/
def m_117 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← pure (Value.long 10)
        Java.jset 42 v
      )
      (do
        let v ← (do
          let o ← Java.lift (perform (.heapNew "Inner$1" [("i@Inner$1", Java.defaultOf "long")] []))
          let encl ← pure this
          Java.setField o "this$0@Inner$1" encl
          let cv1 ← Java.jget 42
          Java.setField o "cap$42@Inner$1" cv1
          let _ ← Java.lift (call (Value.closure 122 []) (o :: []))
          pure o
        )
        Java.jret v
      )
    )

/-- `Inner.twice(java.util.function.LongUnaryOperator,long)` -/
def m_118 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody [((43 : Nat), args.getD 0 Value.nil), ((44 : Nat), args.getD 1 Value.nil)]
    (do
      (do
        let v ← (do
          let recv ← Java.jget 43
          let a1 ← (do
            let recv ← Java.jget 43
            let a2 ← Java.jget 44
            Java.lift (Java.virt call recv "java.util.function.LongUnaryOperator" "applyAsLong(long)" [a2])
          )
          Java.lift (Java.virt call recv "java.util.function.LongUnaryOperator" "applyAsLong(long)" [a1])
        )
        Java.jret v
      )
    )

/-- `Inner.plus(long,long)` -/
def m_119 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody [((45 : Nat), args.getD 0 Value.nil), ((46 : Nat), args.getD 1 Value.nil)]
    (do
      (do
        let v ← (do
          let a ← Java.jget 45
          let b ← Java.jget 46
          Java.liftR (Java.intOp "long" "+" a b)
        )
        Java.jret v
      )
    )

/-- `Inner.times(long)` -/
def m_120 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody [((47 : Nat), args.getD 1 Value.nil)]
    (do
      (do
        let v ← (do
          let a ← Java.jget 47
          let b ← (do
            let r ← pure this
            Java.getFieldNN r "n@Inner"
          )
          Java.liftR (Java.intOp "long" "*" a b)
        )
        Java.jret v
      )
    )

/-- `Inner.run()` -/
def m_121 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody []
    (do
      (do
        let v ← (do
          Java.lift (Jdk.new call "java.lang.StringBuilder" "<init>()" [])
        )
        Java.jset 48 v
      )
      (do
        let v ← (do
          let a1 ← pure (Value.long 3)
          let o ← Java.lift (perform (.heapNew "Inner" [("n@Inner", Java.defaultOf "long")] []))
          let _ ← Java.lift (call (Value.closure 116 []) (o :: [a1]))
          pure o
        )
        Java.jset 49 v
      )
      (do
        let v ← (do
          let o ← Java.lift (perform (.heapNew "Inner$Counter" [("k@Inner$Counter", Java.defaultOf "long")] []))
          let encl ← Java.jget 49
          Java.nonNull encl
          Java.setField o "this$0@Inner$Counter" encl
          let _ ← Java.lift (call (Value.closure 127 []) (o :: []))
          pure o
        )
        Java.jset 50 v
      )
      (do
        let _ ← (do
          let recv ← Java.jget 50
          Java.lift (Java.virt call recv "Inner$Counter" "next()" [])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 48
            let a3 ← (do
              let recv ← Java.jget 50
              Java.lift (Java.virt call recv "Inner$Counter" "next()" [])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a3])
          )
          let a2 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a2])
        )
        pure ()
      )
      (do
        let coll ← Java.jget 49
        Java.jset 10000004 (← Java.lift (Java.virt call coll "java.lang.Iterable" "iterator()" []))
        Java.jloop [] (do return Java.truthy (← Java.lift (Java.virt call (← Java.jget 10000004) "java.util.Iterator" "hasNext()" [])))
          (do
            let x ← Java.lift (Java.virt call (← Java.jget 10000004) "java.util.Iterator" "next()" [])
            Java.jset 51 x
            (do
              let _ ← (do
                let recv ← (do
                  let recv ← Java.jget 48
                  let a5 ← Java.jget 51
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a5])
                )
                let a4 ← pure (Value.long 44)
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a4])
              )
              pure ()
            )
          )
          (pure ()) 100000000
      )
      (do
        let v ← pure (Value.long 5)
        Java.jset 52 v
      )
      (do
        let v ← (do
          let c6 ← Java.jget 52
          pure (Java.lambda "java.util.function.LongUnaryOperator" "applyAsLong(long)" (Value.closure 159 [Value.nil, c6]))
        )
        Java.jset 53 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 48
            let a8 ← (do
              let a9 ← Java.jget 53
              let a10 ← pure (Value.long 1)
              Java.lift (call (Value.closure 118 []) [a9, a10])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a8])
          )
          let a7 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a7])
        )
        pure ()
      )
      (do
        let v ← (do
          pure (Java.lambda "java.util.function.LongBinaryOperator" "applyAsLong(long,long)" (Value.closure 160 [Value.nil, Value.nil]))
        )
        Java.jset 55 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 48
            let a12 ← (do
              let recv ← Java.jget 55
              let a13 ← pure (Value.long 2)
              let a14 ← pure (Value.long 40)
              Java.lift (Java.virt call recv "java.util.function.LongBinaryOperator" "applyAsLong(long,long)" [a13, a14])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a12])
          )
          let a11 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a11])
        )
        pure ()
      )
      (do
        let v ← (do
          let q ← Java.jget 49
          Java.nonNull q
          pure (Java.lambda "java.util.function.LongUnaryOperator" "applyAsLong(long)" (Value.closure 161 [Value.nil, q]))
        )
        Java.jset 56 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 48
            let a16 ← (do
              let recv ← Java.jget 56
              let a17 ← pure (Value.long 7)
              Java.lift (Java.virt call recv "java.util.function.LongUnaryOperator" "applyAsLong(long)" [a17])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a16])
          )
          let a15 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a15])
        )
        pure ()
      )
      (do
        let v ← (do
          pure (Java.lambda "java.util.function.Function" "apply(java.lang.Object)" (Value.closure 162 [Value.nil]))
        )
        Java.jset 57 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 48
            let a19 ← (do
              let recv ← Java.jget 57
              let a20 ← (do
                let a21 ← pure (Value.long 9)
                let o ← Java.lift (perform (.heapNew "Inner" [("n@Inner", Java.defaultOf "long")] []))
                let _ ← Java.lift (call (Value.closure 116 []) (o :: [a21]))
                pure o
              )
              Java.lift (Java.virt call recv "java.util.function.Function" "apply(java.lang.Object)" [a20])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.Object)" [a19])
          )
          let a18 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a18])
        )
        pure ()
      )
      (do
        let v ← (do
          pure (Java.lambda "java.util.function.LongFunction" "apply(long)" (Value.closure 163 [Value.nil, Value.nil]))
        )
        Java.jset 59 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 48
            let a23 ← (do
              let recv ← (do
                let recv ← Java.jget 59
                let a25 ← pure (Value.long 4)
                Java.lift (Java.virt call recv "java.util.function.LongFunction" "apply(long)" [a25])
              )
              let a24 ← pure (Value.long 2)
              Java.lift (Java.virt call recv "Inner" "times(long)" [a24])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a23])
          )
          let a22 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a22])
        )
        pure ()
      )
      (do
        let v ← (do
          let c26 ← Java.jget 52
          pure (Java.lambda "java.util.function.Supplier" "get()" (Value.closure 164 [Value.nil, c26]))
        )
        Java.jset 60 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 48
            let a28 ← (do
              let recv ← Java.jget 60
              Java.lift (Java.virt call recv "java.util.function.Supplier" "get()" [])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a28])
          )
          let a27 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a27])
        )
        pure ()
      )
      (do
        let v ← (do
          pure (Java.lambda "java.util.function.Function" "apply(java.lang.Object)" (Value.closure 165 [Value.nil]))
        )
        Java.jset 61 v
      )
      (do
        let v ← (do
          let recv ← Java.jget 61
          let a29 ← (do
            pure (Java.lambda "java.util.function.Function" "apply(java.lang.Object)" (Value.closure 166 [Value.nil]))
          )
          Java.lift (Java.virt call recv "java.util.function.Function" "andThen(java.util.function.Function)" [a29])
        )
        Java.jset 63 v
      )
      pure ()
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 48
            let a31 ← (do
              let recv ← (do
                let o ← Java.lift (perform (.heapNew "Inner$1Local" [] []))
                let cv33 ← Java.jget 49
                Java.setField o "cap$49@Inner$1Local" cv33
                let cv34 ← Java.jget 52
                Java.setField o "cap$52@Inner$1Local" cv34
                let _ ← Java.lift (call (Value.closure 125 []) (o :: []))
                pure o
              )
              let a32 ← pure (Value.long 1)
              Java.lift (Java.virt call recv "Inner$1Local" "go(long)" [a32])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a31])
          )
          let a30 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a30])
        )
        pure ()
      )
      (do
        let v ← (do
          pure (Java.lambda "java.util.function.BiFunction" "apply(java.lang.Object,java.lang.Object)" (Value.closure 167 [Value.nil]))
        )
        Java.jset 66 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← Java.jget 48
            let a36 ← (do
              let recv ← Java.jget 66
              let a37 ← pure (Value.long 1)
              let a38 ← pure (Value.long 5)
              Java.lift (Java.virt call recv "java.util.function.BiFunction" "apply(java.lang.Object,java.lang.Object)" [a37, a38])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.Object)" [a36])
          )
          let a35 ← pure (Value.long 32)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a35])
        )
        pure ()
      )
      (do
        let v ← (do
          let c39 ← Java.jget 48
          pure (Java.lambda "java.lang.Runnable" "run()" (Value.closure 168 [Value.nil, c39]))
        )
        Java.jset 71 v
      )
      (do
        let _ ← (do
          let recv ← Java.jget 71
          Java.lift (Java.virt call recv "java.lang.Runnable" "run()" [])
        )
        pure ()
      )
      (do
        let v ← (do
          let recv ← Java.jget 48
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "toString()" [])
        )
        Java.jret v
      )
    )

/-- `Inner$1.<init>()` -/
def m_122 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Object" "<init>()" [])
        )
        pure ()
      )
      (do
        (do
          let v ← pure (Value.long 0)
          Java.setField this "i@Inner$1" v
        )
      )
    )

/-- `Inner$1.hasNext()` -/
def m_123 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← (do
          let a ← (do
            let r ← pure this
            Java.getFieldNN r "i@Inner$1"
          )
          let b ← (do
            let r ← (do
              let o ← pure this
              Java.getField o "this$0@Inner$1"
            )
            Java.getFieldNN r "n@Inner"
          )
          Java.liftR (Java.intOp "long" "<" a b)
        )
        Java.jret v
      )
    )

/-- `Inner$1.next()` -/
def m_124 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← (do
          let a ← Java.getField this "cap$42@Inner$1"
          let b ← (do
            let r ← pure this
            let old ← Java.getFieldNN r "i@Inner$1"
            let v0 ← Java.liftR (Java.intOp "long" "+" old (Value.long 1))
            let v := Java.convert "long" v0
            Java.setFieldNN r "i@Inner$1" v
            pure old
          )
          Java.liftR (Java.intOp "long" "+" a b)
        )
        Java.jret v
      )
    )

/-- `Inner$1Local.<init>()` -/
def m_125 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Object" "<init>()" [])
        )
        pure ()
      )
      pure ()
    )

/-- `Inner$1Local.go(long)` -/
def m_126 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody [((65 : Nat), args.getD 1 Value.nil)]
    (do
      (do
        let v ← (do
          let a ← (do
            let a ← Java.jget 65
            let b ← Java.getField this "cap$52@Inner$1Local"
            Java.liftR (Java.intOp "long" "+" a b)
          )
          let b ← (do
            let r ← Java.getField this "cap$49@Inner$1Local"
            Java.getFieldNN r "n@Inner"
          )
          Java.liftR (Java.intOp "long" "+" a b)
        )
        Java.jret v
      )
    )

/-- `Inner$Counter.<init>()` -/
def m_127 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Object" "<init>()" [])
        )
        pure ()
      )
      (do
        (do
          let v ← pure (Value.long 0)
          Java.setField this "k@Inner$Counter" v
        )
      )
    )

/-- `Inner$Counter.next()` -/
def m_128 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          let r ← pure this
          let old ← Java.getFieldNN r "k@Inner$Counter"
          let rv ← (do
            let r ← (do
              let o ← pure this
              Java.getField o "this$0@Inner$Counter"
            )
            Java.getFieldNN r "n@Inner"
          )
          let v0 ← Java.liftR (Java.intOp "long" "+" old rv)
          let v := Java.convert "long" v0
          Java.setFieldNN r "k@Inner$Counter" v
          pure v
        )
        pure ()
      )
      (do
        let v ← (do
          let r ← pure this
          Java.getFieldNN r "k@Inner$Counter"
        )
        Java.jret v
      )
    )

/-- `Objects1.<init>()` -/
def m_129 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Object" "<init>()" [])
        )
        pure ()
      )
      pure ()
    )

/-- `Objects1.run()` -/
def m_130 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody []
    (do
      (do
        let v ← (do
          let a1 ← pure (Value.long 3)
          let o ← Java.lift (perform (.heapNew "Objects1$Square" [("w@Objects1$Base", Java.defaultOf "long")] []))
          let _ ← Java.lift (call (Value.closure 141 []) (o :: [a1]))
          pure o
        )
        Java.jset 77 v
      )
      (do
        let v ← (do
          let a2 ← pure (Value.long 4)
          let o ← Java.lift (perform (.heapNew "Objects1$Rect" [("h@Objects1$Rect", Java.defaultOf "long"), ("hits@Objects1$Rect", Java.defaultOf "int"), ("w@Objects1$Base", Java.defaultOf "long")] []))
          let _ ← Java.lift (call (Value.closure 136 []) (o :: [a2]))
          pure o
        )
        Java.jset 78 v
      )
      (do
        let v ← (do
          let a3 ← Java.jget 77
          let a4 ← Java.jget 78
          let a5 ← (do
            let a6 ← pure (Value.long 2)
            let a7 ← pure (Value.long 5)
            let o ← Java.lift (perform (.heapNew "Objects1$Rect" [("h@Objects1$Rect", Java.defaultOf "long"), ("hits@Objects1$Rect", Java.defaultOf "int"), ("w@Objects1$Base", Java.defaultOf "long")] []))
            let _ ← Java.lift (call (Value.closure 135 []) (o :: [a6, a7]))
            pure o
          )
          Java.arrayOf "Objects1$Shape" [a3, a4, a5]
        )
        Java.jset 79 v
      )
      (do
        let v ← pure (Value.long 0)
        Java.jset 80 v
      )
      (do
        let arr ← Java.jget 79
        Java.nonNull arr
        Java.jset 10000005 arr
        Java.jset 10000006 (← Java.alength arr)
        Java.jset 10000007 (Value.long 0)
        Java.jloop [] (do return Java.truthy (← Java.liftR (Java.intOp "int" "<" (← Java.jget 10000007) (← Java.jget 10000006))))
          (do
            let x ← Java.aget (← Java.jget 10000005) (← Java.jget 10000007)
            Java.jset 81 x
            (do
              let _ ← (do
                let old ← Java.jget 80
                let rv ← (do
                  let recv ← Java.jget 81
                  Java.lift (Java.virt call recv "Objects1$Shape" "area()" [])
                )
                let v0 ← Java.liftR (Java.intOp "long" "+" old rv)
                let v := Java.convert "long" v0
                Java.jset 80 v
                pure v
              )
              pure ()
            )
          )
          (do Java.jset 10000007 (← Java.liftR (Java.intOp "int" "+" (← Java.jget 10000007) (Value.long 1)))) 100000000
      )
      (do
        let _ ← (do
          let recv ← (do
            let s ← Java.lift (statics call "Objects1")
            Java.getField s "log@Objects1"
          )
          let a8 ← pure (Value.str "|")
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a8])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let recv ← (do
                    let recv ← (do
                      let s ← Java.lift (statics call "Objects1")
                      Java.getField s "log@Objects1"
                    )
                    let a14 ← Java.jget 77
                    Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.Object)" [a14])
                  )
                  let a13 ← Java.jget 78
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.Object)" [a13])
                )
                let a12 ← (do
                  let recv ← (do
                    let a ← Java.jget 79
                    let i ← pure (Value.long 2)
                    Java.aget a i
                  )
                  Java.lift (Java.virt call recv "Objects1$Shape" "describe()" [])
                )
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a12])
              )
              let a11 ← (do
                let recv ← Java.jget 78
                Java.lift (Java.virt call recv "Objects1$Rect" "tag()" [])
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a11])
            )
            let a10 ← pure (Value.str " hits=")
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a10])
          )
          let a9 ← (do
            let r ← Java.jget 78
            Java.getFieldNN r "hits@Objects1$Rect"
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a9])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let s ← Java.lift (statics call "Objects1")
              Java.getField s "log@Objects1"
            )
            let a16 ← pure (Value.str " total=")
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a16])
          )
          let a15 ← Java.jget 80
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a15])
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let s ← Java.lift (statics call "Objects1")
                  Java.getField s "log@Objects1"
                )
                let a20 ← pure (Value.str " ")
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a20])
              )
              let a19 ← (do
                let x ← Java.jget 77
                let b := Java.instanceOfJ isSub x "Objects1$Base"
                pure (Value.bool b)
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(boolean)" [a19])
            )
            let a18 ← (do
              let x ← Java.jget 77
              let b := Java.instanceOfJ isSub x "Objects1$Rect"
              pure (Value.bool b)
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(boolean)" [a18])
          )
          let a17 ← (do
            let c ← (do
              let x ← (do
                let a ← Java.jget 79
                let i ← pure (Value.long 1)
                Java.aget a i
              )
              let b := Java.instanceOfJ isSub x "Objects1$Rect"
              if b then Java.jset 82 x else pure ()
              pure (Value.bool b)
            )
            if Java.truthy c then
              (do
                let r ← Java.jget 82
                Java.getFieldNN r "h@Objects1$Rect"
              )
            else
              pure (Value.long (-1))
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a17])
        )
        pure ()
      )
      Java.jtry isSub
        (do
          (do
            let v ← (do
              let x ← Java.jget 77
              Java.checkCast isSub "Objects1$Rect" x
            )
            Java.jset 83 v
          )
          (do
            let _ ← (do
              let recv ← (do
                let s ← Java.lift (statics call "Objects1")
                Java.getField s "log@Objects1"
              )
              let a22 ← (do
                let r ← Java.jget 83
                Java.getFieldNN r "h@Objects1$Rect"
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a22])
            )
            pure ()
          )
        )
        [(["java.lang.ClassCastException"], 84,
            (do
              (do
                let _ ← (do
                  let recv ← (do
                    let s ← Java.lift (statics call "Objects1")
                    Java.getField s "log@Objects1"
                  )
                  let a21 ← pure (Value.str " cce")
                  Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a21])
                )
                pure ()
              )
            ))]
        none
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let s ← Java.lift (statics call "Objects1")
                Java.getField s "log@Objects1"
              )
              let a25 ← pure (Value.str " ")
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a25])
            )
            let a24 ← (do
              let s ← Java.lift (statics call "Objects1$Init")
              Java.getField s "c@Objects1$Init"
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a24])
          )
          let a23 ← (do
            let s ← Java.lift (statics call "Objects1$Init")
            Java.getField s "b@Objects1$Init"
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a23])
        )
        pure ()
      )
      (do
        let v ← (do
          Java.lift (Jdk.new call "java.lang.Object" "<init>()" [])
        )
        Java.jset 85 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let recv ← (do
                  let s ← Java.lift (statics call "Objects1")
                  Java.getField s "log@Objects1"
                )
                let a31 ← pure (Value.str " ")
                Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a31])
              )
              let a29 ← (do
                let recv ← Java.jget 85
                let a30 ← Java.jget 85
                Java.lift (Java.virt call recv "java.lang.Object" "equals(java.lang.Object)" [a30])
              )
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(boolean)" [a29])
            )
            let a27 ← (do
              let recv ← Java.jget 85
              let a28 ← (do
                Java.lift (Jdk.new call "java.lang.Object" "<init>()" [])
              )
              Java.lift (Java.virt call recv "java.lang.Object" "equals(java.lang.Object)" [a28])
            )
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(boolean)" [a27])
          )
          let a26 ← (do
            let a ← Java.jget 85
            let b ← Java.jget 85
            pure (Value.bool (Java.refEq a b))
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(boolean)" [a26])
        )
        pure ()
      )
      (do
        let v ← (do
          let recv ← (do
            let s ← Java.lift (statics call "Objects1")
            Java.getField s "log@Objects1"
          )
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "toString()" [])
        )
        Java.jret v
      )
    )

/-- `Objects1$Base.<init>(long)` -/
def m_131 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody [((72 : Nat), args.getD 1 Value.nil)]
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Object" "<init>()" [])
        )
        pure ()
      )
      pure ()
      (do
        let _ ← (do
          let r ← pure this
          let v ← Java.jget 72
          Java.setFieldNN r "w@Objects1$Base" v
          pure v
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← (do
                let s ← Java.lift (statics call "Objects1")
                Java.getField s "log@Objects1"
              )
              let a3 ← pure (Value.str "Base(")
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a3])
            )
            let a2 ← Java.jget 72
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(long)" [a2])
          )
          let a1 ← pure (Value.str ")")
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a1])
        )
        pure ()
      )
    )

/-- `Objects1$Base.name()` -/
def m_132 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← pure (Value.str "base")
        Java.jret v
      )
    )

/-- `Objects1$Base.toString()` -/
def m_133 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← (do
          let a ← (do
            let a ← pure (Value.str "<")
            let b ← (do
              let recv ← pure this
              Java.lift (Java.virt call recv "Objects1$Shape" "describe()" [])
            )
            Jdk.concatJ call "java.lang.String" a "java.lang.String" b
          )
          let b ← pure (Value.str ">")
          Jdk.concatJ call "java.lang.String" a "java.lang.String" b
        )
        Java.jret v
      )
    )

/-- `Objects1$Init.<init>()` -/
def m_134 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Object" "<init>()" [])
        )
        pure ()
      )
      pure ()
    )

/-- `Objects1$Rect.<init>(long,long)` -/
def m_135 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody [((74 : Nat), args.getD 1 Value.nil), ((75 : Nat), args.getD 2 Value.nil)]
    (do
      (do
        let _ ← (do
          let a1 ← Java.jget 74
          Java.lift (call (Value.closure 131 []) (this :: [a1]))
        )
        pure ()
      )
      (do
        (do
          let v ← pure (Value.long 0)
          Java.setField this "hits@Objects1$Rect" v
        )
      )
      (do
        let _ ← (do
          let r ← pure this
          let v ← Java.jget 75
          Java.setFieldNN r "h@Objects1$Rect" v
          pure v
        )
        pure ()
      )
    )

/-- `Objects1$Rect.<init>(long)` -/
def m_136 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody [((76 : Nat), args.getD 1 Value.nil)]
    (do
      (do
        let _ ← (do
          let a1 ← Java.jget 76
          let a2 ← pure (Value.long 1)
          Java.lift (call (Value.closure 135 []) (this :: [a1, a2]))
        )
        pure ()
      )
      (do
        let _ ← (do
          let recv ← (do
            let s ← Java.lift (statics call "Objects1")
            Java.getField s "log@Objects1"
          )
          let a3 ← pure (Value.str "Rect1")
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a3])
        )
        pure ()
      )
    )

/-- `Objects1$Rect.area()` -/
def m_137 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          let r ← pure this
          let old ← Java.getFieldNN r "hits@Objects1$Rect"
          let v0 ← Java.liftR (Java.intOp "int" "+" old (Value.long 1))
          let v := Java.convert "int" v0
          Java.setFieldNN r "hits@Objects1$Rect" v
          pure old
        )
        pure ()
      )
      (do
        let v ← (do
          let a ← (do
            let r ← pure this
            Java.getFieldNN r "w@Objects1$Base"
          )
          let b ← (do
            let r ← pure this
            Java.getFieldNN r "h@Objects1$Rect"
          )
          Java.liftR (Java.intOp "long" "*" a b)
        )
        Java.jret v
      )
    )

/-- `Objects1$Rect.describe()` -/
def m_138 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← (do
          let a ← pure (Value.str "rect ")
          let b ← (do
            Java.lift (call (Value.closure 140 []) (this :: []))
          )
          Jdk.concatJ call "java.lang.String" a "java.lang.String" b
        )
        Java.jret v
      )
    )

/-- `Objects1$Rect.tag()` -/
def m_139 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← (do
          let a ← pure (Value.str "R")
          let b ← (do
            Java.lift (call (Value.closure 144 []) (this :: []))
          )
          Jdk.concatJ call "java.lang.String" a "java.lang.String" b
        )
        Java.jret v
      )
    )

/-- `Objects1$Shape.describe()` -/
def m_140 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← (do
          let a ← (do
            let a ← (do
              let recv ← pure this
              Java.lift (Java.virt call recv "Objects1$Shape" "name()" [])
            )
            let b ← pure (Value.str ":")
            Jdk.concatJ call "java.lang.String" a "java.lang.String" b
          )
          let b ← (do
            let recv ← pure this
            Java.lift (Java.virt call recv "Objects1$Shape" "area()" [])
          )
          Jdk.concatJ call "java.lang.String" a "long" b
        )
        Java.jret v
      )
    )

/-- `Objects1$Square.<init>(long)` -/
def m_141 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody [((73 : Nat), args.getD 1 Value.nil)]
    (do
      (do
        let _ ← (do
          let a1 ← Java.jget 73
          Java.lift (call (Value.closure 131 []) (this :: [a1]))
        )
        pure ()
      )
      pure ()
      (do
        let _ ← (do
          let recv ← (do
            let s ← Java.lift (statics call "Objects1")
            Java.getField s "log@Objects1"
          )
          let a2 ← pure (Value.str "Square")
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a2])
        )
        pure ()
      )
    )

/-- `Objects1$Square.area()` -/
def m_142 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← (do
          let a ← (do
            let r ← pure this
            Java.getFieldNN r "w@Objects1$Base"
          )
          let b ← (do
            let r ← pure this
            Java.getFieldNN r "w@Objects1$Base"
          )
          Java.liftR (Java.intOp "long" "*" a b)
        )
        Java.jret v
      )
    )

/-- `Objects1$Square.name()` -/
def m_143 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← (do
          let a ← pure (Value.str "square/")
          let b ← (do
            Java.lift (call (Value.closure 132 []) (this :: []))
          )
          Jdk.concatJ call "java.lang.String" a "java.lang.String" b
        )
        Java.jret v
      )
    )

/-- `Objects1$Tagged.tag()` -/
def m_144 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let v ← pure (Value.str "T")
        Java.jret v
      )
    )

/-- `Strings.<init>()` -/
def m_145 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := args.getD 0 Value.nil
  Java.runBody []
    (do
      (do
        let _ ← (do
          Java.lift (Jdk.superInit call this "java.lang.Object" "<init>()" [])
        )
        pure ()
      )
      pure ()
    )

/-- `Strings.run()` -/
def m_146 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  Java.runBody []
    (do
      (do
        let v ← (do
          let a ← (do
            let a ← (do
              let a ← (do
                let a ← (do
                  let a ← (do
                    let a ← pure (Value.str "ab")
                    let b ← pure (Value.long 99)
                    Jdk.concatJ call "java.lang.String" a "char" b
                  )
                  let b ← pure (Value.long 1)
                  Jdk.concatJ call "java.lang.String" a "int" b
                )
                let b ← pure (Value.long 2)
                Jdk.concatJ call "java.lang.String" a "long" b
              )
              let b ← pure (Value.bool true)
              Jdk.concatJ call "java.lang.String" a "boolean" b
            )
            let b ← pure Value.nil
            Jdk.concatJ call "java.lang.String" a "null" b
          )
          let b ← pure (Value.double (1.5))
          Jdk.concatJ call "java.lang.String" a "double" b
        )
        Java.jset 86 v
      )
      (do
        let v ← (do
          let a ← (do
            let a ← (do
              let a ← (do
                let a ← pure (Value.long 1)
                let b ← pure (Value.long 2)
                Java.liftR (Java.intOp "int" "+" a b)
              )
              let b ← pure (Value.str "x")
              Jdk.concatJ call "int" a "java.lang.String" b
            )
            let b ← pure (Value.long 1)
            Jdk.concatJ call "java.lang.String" a "int" b
          )
          let b ← pure (Value.long 2)
          Jdk.concatJ call "java.lang.String" a "int" b
        )
        Java.jset 87 v
      )
      (do
        let v ← (do
          let a1 ← pure (Value.long 104)
          let a2 ← pure (Value.long 105)
          Java.arrayOf "char" [a1, a2]
        )
        Java.jset 88 v
      )
      (do
        let v ← (do
          let a3 ← Java.jget 88
          Java.lift (Jdk.new call "java.lang.String" "<init>(char[])" [a3])
        )
        Java.jset 89 v
      )
      (do
        let v ← pure Value.nil
        Java.jset 90 v
      )
      (do
        let v ← (do
          let a ← pure (Value.str "v")
          let b ← Java.jget 90
          Jdk.concatJ call "java.lang.String" a "java.lang.Object" b
        )
        Java.jset 91 v
      )
      (do
        let v ← (do
          let a4 ← pure (Value.str "sb:")
          Java.lift (Jdk.new call "java.lang.StringBuilder" "<init>(java.lang.String)" [a4])
        )
        Java.jset 92 v
      )
      (do
        let _ ← (do
          let recv ← (do
            let recv ← (do
              let recv ← Java.jget 92
              let a7 ← pure (Value.str "x")
              Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a7])
            )
            let a6 ← pure (Value.long 3)
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(int)" [a6])
          )
          let a5 ← pure (Value.long 121)
          Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(char)" [a5])
        )
        pure ()
      )
      (do
        let v ← (do
          let a ← (do
            let a ← (do
              let a ← (do
                let a ← (do
                  let a ← (do
                    let a ← (do
                      let a ← (do
                        let a ← (do
                          let a ← (do
                            let a ← (do
                              let a ← (do
                                let a ← (do
                                  let a ← (do
                                    let a ← (do
                                      let a ← (do
                                        let a ← (do
                                          let a ← (do
                                            let a ← (do
                                              let a ← (do
                                                let a ← (do
                                                  let a ← (do
                                                    let a ← (do
                                                      let a ← (do
                                                        let a ← (do
                                                          let a ← (do
                                                            let a ← Java.jget 86
                                                            let b ← pure (Value.str "|")
                                                            Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                                                          )
                                                          let b ← Java.jget 87
                                                          Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                                                        )
                                                        let b ← pure (Value.str "|")
                                                        Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                                                      )
                                                      let b ← Java.jget 89
                                                      Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                                                    )
                                                    let b ← pure (Value.str "|")
                                                    Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                                                  )
                                                  let b ← Java.jget 91
                                                  Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                                                )
                                                let b ← pure (Value.str "|")
                                                Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                                              )
                                              let b ← (do
                                                let recv ← pure (Value.str "hello")
                                                Java.lift (Java.virt call recv "java.lang.String" "hashCode()" [])
                                              )
                                              Jdk.concatJ call "java.lang.String" a "int" b
                                            )
                                            let b ← pure (Value.str "|")
                                            Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                                          )
                                          let b ← (do
                                            let recv ← pure (Value.str "")
                                            Java.lift (Java.virt call recv "java.lang.String" "hashCode()" [])
                                          )
                                          Jdk.concatJ call "java.lang.String" a "int" b
                                        )
                                        let b ← pure (Value.str "|")
                                        Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                                      )
                                      let b ← (do
                                        let recv ← pure (Value.str "apple")
                                        let a8 ← pure (Value.str "apricot")
                                        Java.lift (Java.virt call recv "java.lang.String" "compareTo(java.lang.String)" [a8])
                                      )
                                      Jdk.concatJ call "java.lang.String" a "int" b
                                    )
                                    let b ← pure (Value.str "|")
                                    Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                                  )
                                  let b ← (do
                                    let recv ← pure (Value.str "ab")
                                    let a9 ← pure (Value.str "abc")
                                    Java.lift (Java.virt call recv "java.lang.String" "compareTo(java.lang.String)" [a9])
                                  )
                                  Jdk.concatJ call "java.lang.String" a "int" b
                                )
                                let b ← pure (Value.str "|")
                                Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                              )
                              let b ← (do
                                let recv ← pure (Value.str "hello")
                                let a10 ← pure (Value.long 1)
                                let a11 ← pure (Value.long 3)
                                Java.lift (Java.virt call recv "java.lang.String" "substring(int,int)" [a10, a11])
                              )
                              Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                            )
                            let b ← pure (Value.str "|")
                            Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                          )
                          let b ← (do
                            let recv ← pure (Value.str "hello")
                            let a12 ← pure (Value.long 4)
                            Java.lift (Java.virt call recv "java.lang.String" "charAt(int)" [a12])
                          )
                          Jdk.concatJ call "java.lang.String" a "char" b
                        )
                        let b ← pure (Value.str "|")
                        Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                      )
                      let b ← (do
                        let recv ← pure (Value.str "hello")
                        Java.lift (Java.virt call recv "java.lang.String" "length()" [])
                      )
                      Jdk.concatJ call "java.lang.String" a "int" b
                    )
                    let b ← pure (Value.str "|")
                    Jdk.concatJ call "java.lang.String" a "java.lang.String" b
                  )
                  let b ← Java.jget 92
                  Jdk.concatJ call "java.lang.String" a "java.lang.StringBuilder" b
                )
                let b ← pure (Value.str "|")
                Jdk.concatJ call "java.lang.String" a "java.lang.String" b
              )
              let b ← (do
                let recv ← pure (Value.str "x")
                let a13 ← pure (Value.str "x")
                Java.lift (Java.virt call recv "java.lang.String" "equals(java.lang.Object)" [a13])
              )
              Jdk.concatJ call "java.lang.String" a "boolean" b
            )
            let b ← pure (Value.str "|")
            Jdk.concatJ call "java.lang.String" a "java.lang.String" b
          )
          let b ← (do
            let recv ← pure (Value.str "日本")
            Java.lift (Java.virt call recv "java.lang.String" "hashCode()" [])
          )
          Jdk.concatJ call "java.lang.String" a "int" b
        )
        Java.jret v
      )
    )

/-- `new Arith` with `<init>()`, as a function of its arguments -/
def m_147 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := Value.nil
  Java.runExpr [] (do
      let o ← Java.lift (perform (.heapNew "Arith" [] []))
      let _ ← Java.lift (call (Value.closure 100 []) (o :: []))
      pure o
    )

/-- `new Arrays1` with `<init>()`, as a function of its arguments -/
def m_148 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := Value.nil
  Java.runExpr [] (do
      let o ← Java.lift (perform (.heapNew "Arrays1" [] []))
      let _ ← Java.lift (call (Value.closure 102 []) (o :: []))
      pure o
    )

/-- `new Control` with `<init>()`, as a function of its arguments -/
def m_149 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := Value.nil
  Java.runExpr [] (do
      let o ← Java.lift (perform (.heapNew "Control" [] []))
      let _ ← Java.lift (call (Value.closure 104 []) (o :: []))
      pure o
    )

/-- `new Control$MyEx` with `<init>(java.lang.String,int)`, as a function of its arguments -/
def m_150 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := Value.nil
  Java.runExpr [] (do
      let o ← Java.lift (perform (.heapNew "Control$MyEx" [("code@Control$MyEx", Java.defaultOf "int")] []))
      let _ ← Java.lift (call (Value.closure 115 []) (o :: [args.getD 0 Value.nil, args.getD 1 Value.nil]))
      pure o
    )

/-- `new Inner` with `<init>(long)`, as a function of its arguments -/
def m_151 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := Value.nil
  Java.runExpr [] (do
      let o ← Java.lift (perform (.heapNew "Inner" [("n@Inner", Java.defaultOf "long")] []))
      let _ ← Java.lift (call (Value.closure 116 []) (o :: [args.getD 0 Value.nil]))
      pure o
    )

/-- `new Objects1` with `<init>()`, as a function of its arguments -/
def m_152 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := Value.nil
  Java.runExpr [] (do
      let _ ← Java.lift (statics call "Objects1")
      let o ← Java.lift (perform (.heapNew "Objects1" [] []))
      let _ ← Java.lift (call (Value.closure 129 []) (o :: []))
      pure o
    )

/-- `new Objects1$Init` with `<init>()`, as a function of its arguments -/
def m_153 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := Value.nil
  Java.runExpr [] (do
      let _ ← Java.lift (statics call "Objects1$Init")
      let o ← Java.lift (perform (.heapNew "Objects1$Init" [] []))
      let _ ← Java.lift (call (Value.closure 134 []) (o :: []))
      pure o
    )

/-- `new Objects1$Rect` with `<init>(long,long)`, as a function of its arguments -/
def m_154 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := Value.nil
  Java.runExpr [] (do
      let o ← Java.lift (perform (.heapNew "Objects1$Rect" [("h@Objects1$Rect", Java.defaultOf "long"), ("hits@Objects1$Rect", Java.defaultOf "int"), ("w@Objects1$Base", Java.defaultOf "long")] []))
      let _ ← Java.lift (call (Value.closure 135 []) (o :: [args.getD 0 Value.nil, args.getD 1 Value.nil]))
      pure o
    )

/-- `new Objects1$Rect` with `<init>(long)`, as a function of its arguments -/
def m_155 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := Value.nil
  Java.runExpr [] (do
      let o ← Java.lift (perform (.heapNew "Objects1$Rect" [("h@Objects1$Rect", Java.defaultOf "long"), ("hits@Objects1$Rect", Java.defaultOf "int"), ("w@Objects1$Base", Java.defaultOf "long")] []))
      let _ ← Java.lift (call (Value.closure 136 []) (o :: [args.getD 0 Value.nil]))
      pure o
    )

/-- `new Objects1$Square` with `<init>(long)`, as a function of its arguments -/
def m_156 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := Value.nil
  Java.runExpr [] (do
      let o ← Java.lift (perform (.heapNew "Objects1$Square" [("w@Objects1$Base", Java.defaultOf "long")] []))
      let _ ← Java.lift (call (Value.closure 141 []) (o :: [args.getD 0 Value.nil]))
      pure o
    )

/-- `new Strings` with `<init>()`, as a function of its arguments -/
def m_157 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := Value.nil
  Java.runExpr [] (do
      let o ← Java.lift (perform (.heapNew "Strings" [] []))
      let _ ← Java.lift (call (Value.closure 145 []) (o :: []))
      pure o
    )

/-- `Control$Color`'s static initializer -/
def m_158 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let s := args.getD 0 Value.nil
  Java.runBody []
    (do
      Java.setField s "RED@Control$Color" (Java.defaultOf "Control$Color")
      Java.setField s "GREEN@Control$Color" (Java.defaultOf "Control$Color")
      Java.setField s "BLUE@Control$Color" (Java.defaultOf "Control$Color")
      (do
        let v ← (do
          let _ ← Java.lift (statics call "Control$Color")
          let o ← Java.lift (perform (.heapNew "Control$Color" [("name@java.lang.Enum", Value.str "RED"), ("ordinal@java.lang.Enum", Value.long 0)] []))
          let _ ← Java.lift (call (Value.closure 111 []) (o :: []))
          pure o
        )
        Java.setField s "RED@Control$Color" v
      )
      (do
        let v ← (do
          let _ ← Java.lift (statics call "Control$Color")
          let o ← Java.lift (perform (.heapNew "Control$Color" [("name@java.lang.Enum", Value.str "GREEN"), ("ordinal@java.lang.Enum", Value.long 1)] []))
          let _ ← Java.lift (call (Value.closure 111 []) (o :: []))
          pure o
        )
        Java.setField s "GREEN@Control$Color" v
      )
      (do
        let v ← (do
          let _ ← Java.lift (statics call "Control$Color")
          let o ← Java.lift (perform (.heapNew "Control$Color" [("name@java.lang.Enum", Value.str "BLUE"), ("ordinal@java.lang.Enum", Value.long 2)] []))
          let _ ← Java.lift (call (Value.closure 111 []) (o :: []))
          pure o
        )
        Java.setField s "BLUE@Control$Color" v
      )
    )

/-- a lambda in `Inner` -/
def m_159 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := env.getD 0 Value.nil
  Java.runBody [((52 : Nat), env.getD 1 Value.nil), ((54 : Nat), args.getD 0 Value.nil)]
    (do
      let v ← (do
        let a ← Java.jget 54
        let b ← Java.jget 52
        Java.liftR (Java.intOp "long" "+" a b)
      )
      Java.jret v
    )

/-- a method reference in `Inner` -/
def m_160 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := env.getD 0 Value.nil
  call (Value.closure 119 []) [args.getD 0 Value.nil, args.getD 1 Value.nil]

/-- a method reference in `Inner` -/
def m_161 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := env.getD 0 Value.nil
  Java.virt call (env.getD 1 Value.nil) "Inner" "times(long)" [args.getD 0 Value.nil]

/-- a lambda in `Inner` -/
def m_162 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := env.getD 0 Value.nil
  Java.runBody [((58 : Nat), args.getD 0 Value.nil)]
    (do
      let v ← (do
        let r ← Java.jget 58
        Java.getFieldNN r "n@Inner"
      )
      Java.jret v
    )

/-- a method reference in `Inner` -/
def m_163 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := env.getD 0 Value.nil
  Java.runExpr [] (do
    let o ← Java.lift (perform (.heapNew "Inner" [("n@Inner", Java.defaultOf "long")] []))
    let _ ← Java.lift (call (Value.closure 116 []) (o :: [args.getD 0 Value.nil]))
    pure o
  )

/-- a lambda in `Inner` -/
def m_164 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := env.getD 0 Value.nil
  Java.runBody [((52 : Nat), env.getD 1 Value.nil)]
    (do
      let v ← (do
        let a ← pure (Value.str "s")
        let b ← Java.jget 52
        Jdk.concatJ call "java.lang.String" a "long" b
      )
      Java.jret v
    )

/-- a lambda in `Inner` -/
def m_165 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := env.getD 0 Value.nil
  Java.runBody [((62 : Nat), args.getD 0 Value.nil)]
    (do
      let v ← (do
        let a ← Java.jget 62
        let b ← pure (Value.long 1)
        Java.liftR (Java.intOp "long" "+" a b)
      )
      Java.jret v
    )

/-- a lambda in `Inner` -/
def m_166 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := env.getD 0 Value.nil
  Java.runBody [((64 : Nat), args.getD 0 Value.nil)]
    (do
      let v ← (do
        let a ← Java.jget 64
        let b ← pure (Value.long 10)
        Java.liftR (Java.intOp "long" "*" a b)
      )
      Java.jret v
    )

/-- a lambda in `Inner` -/
def m_167 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := env.getD 0 Value.nil
  Java.runBody [((67 : Nat), args.getD 0 Value.nil), ((68 : Nat), args.getD 1 Value.nil)]
    (do
      (do
        let v ← pure (Value.long 0)
        Java.jset 69 v
      )
      (do
        (do
          let v ← Java.jget 67
          Java.jset 70 v
        )
        Java.jloop [] (do return Java.truthy (← (do
          let a ← Java.jget 70
          let b ← Java.jget 68
          Java.liftR (Java.intOp "long" "<" a b)
        )))
          (do
            let _ ← (do
              let old ← Java.jget 69
              let rv ← Java.jget 70
              let v0 ← Java.liftR (Java.intOp "long" "+" old rv)
              let v := Java.convert "long" v0
              Java.jset 69 v
              pure v
            )
            pure ()
          )
          (do
            (do
              let _ ← (do
                let old ← Java.jget 70
                let v0 ← Java.liftR (Java.intOp "long" "+" old (Value.long 1))
                let v := Java.convert "long" v0
                Java.jset 70 v
                pure old
              )
              pure ()
            )
          ) 100000000
      )
      (do
        let v ← Java.jget 69
        Java.jret v
      )
    )

/-- a lambda in `Inner` -/
def m_168 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let this := env.getD 0 Value.nil
  Java.runBody [((48 : Nat), env.getD 1 Value.nil)]
    (do
      let _ ← (do
        let recv ← Java.jget 48
        let a1 ← pure (Value.str "ran")
        Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a1])
      )
      pure ()
    )

/-- `Objects1`'s static initializer -/
def m_169 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let s := args.getD 0 Value.nil
  Java.runBody []
    (do
      Java.setField s "log@Objects1" (Java.defaultOf "java.lang.StringBuilder")
      (do
        let v ← (do
          Java.lift (Jdk.new call "java.lang.StringBuilder" "<init>()" [])
        )
        Java.setField s "log@Objects1" v
      )
    )

/-- `Objects1$Init`'s static initializer -/
def m_170 (call : Value → List Value → M Value) (env : List Value) (args : List Value) : M Value :=
  let s := args.getD 0 Value.nil
  Java.runBody []
    (do
      Java.setField s "a@Objects1$Init" (Java.defaultOf "int")
      Java.setField s "b@Objects1$Init" (Java.defaultOf "int")
      Java.setField s "c@Objects1$Init" (Java.defaultOf "int")
      (do
        let v ← pure (Value.long 1)
        Java.setField s "a@Objects1$Init" v
      )
      (do
        (do
          let _ ← (do
            let s ← Java.lift (statics call "Objects1$Init")
            let v ← (do
              let a ← (do
                let s ← Java.lift (statics call "Objects1$Init")
                Java.getField s "a@Objects1$Init"
              )
              let b ← pure (Value.long 10)
              Java.liftR (Java.intOp "int" "+" a b)
            )
            Java.setField s "b@Objects1$Init" v
            pure v
          )
          pure ()
        )
        (do
          let _ ← (do
            let recv ← (do
              let s ← Java.lift (statics call "Objects1")
              Java.getField s "log@Objects1"
            )
            let a1 ← pure (Value.str "Init")
            Java.lift (Java.virt call recv "java.lang.StringBuilder" "append(java.lang.String)" [a1])
          )
          pure ()
        )
      )
      (do
        let v ← (do
          let a ← (do
            let s ← Java.lift (statics call "Objects1$Init")
            Java.getField s "b@Objects1$Init"
          )
          let b ← pure (Value.long 2)
          Java.liftR (Java.intOp "int" "*" a b)
        )
        Java.setField s "c@Objects1$Init" v
      )
    )

def applyGenerated (call : Value → List Value → M Value) (id : Nat) (env : List Value) (args : List Value) : Option (M Value) :=
  if id < 134 then
    if id < 115 then
      if id < 106 then
        if id < 101 then
          if id < 99 then
            if id < 98 then
              if id == 97 then some (foreign call args) else none
            else
              if id == 98 then some (Jdk.applyFn call env args) else none
          else
            if id < 100 then
              if id == 99 then some (dispatch call args) else none
            else
              if id == 100 then some (m_100 call env args) else none
        else
          if id < 103 then
            if id < 102 then
              if id == 101 then some (m_101 call env args) else none
            else
              if id == 102 then some (m_102 call env args) else none
          else
            if id < 104 then
              if id == 103 then some (m_103 call env args) else none
            else
              if id < 105 then
                if id == 104 then some (m_104 call env args) else none
              else
                if id == 105 then some (m_105 call env args) else none
      else
        if id < 110 then
          if id < 108 then
            if id < 107 then
              if id == 106 then some (m_106 call env args) else none
            else
              if id == 107 then some (m_107 call env args) else none
          else
            if id < 109 then
              if id == 108 then some (m_108 call env args) else none
            else
              if id == 109 then some (m_109 call env args) else none
        else
          if id < 112 then
            if id < 111 then
              if id == 110 then some (m_110 call env args) else none
            else
              if id == 111 then some (m_111 call env args) else none
          else
            if id < 113 then
              if id == 112 then some (m_112 call env args) else none
            else
              if id < 114 then
                if id == 113 then some (m_113 call env args) else none
              else
                if id == 114 then some (m_114 call env args) else none
    else
      if id < 124 then
        if id < 119 then
          if id < 117 then
            if id < 116 then
              if id == 115 then some (m_115 call env args) else none
            else
              if id == 116 then some (m_116 call env args) else none
          else
            if id < 118 then
              if id == 117 then some (m_117 call env args) else none
            else
              if id == 118 then some (m_118 call env args) else none
        else
          if id < 121 then
            if id < 120 then
              if id == 119 then some (m_119 call env args) else none
            else
              if id == 120 then some (m_120 call env args) else none
          else
            if id < 122 then
              if id == 121 then some (m_121 call env args) else none
            else
              if id < 123 then
                if id == 122 then some (m_122 call env args) else none
              else
                if id == 123 then some (m_123 call env args) else none
      else
        if id < 129 then
          if id < 126 then
            if id < 125 then
              if id == 124 then some (m_124 call env args) else none
            else
              if id == 125 then some (m_125 call env args) else none
          else
            if id < 127 then
              if id == 126 then some (m_126 call env args) else none
            else
              if id < 128 then
                if id == 127 then some (m_127 call env args) else none
              else
                if id == 128 then some (m_128 call env args) else none
        else
          if id < 131 then
            if id < 130 then
              if id == 129 then some (m_129 call env args) else none
            else
              if id == 130 then some (m_130 call env args) else none
          else
            if id < 132 then
              if id == 131 then some (m_131 call env args) else none
            else
              if id < 133 then
                if id == 132 then some (m_132 call env args) else none
              else
                if id == 133 then some (m_133 call env args) else none
  else
    if id < 152 then
      if id < 143 then
        if id < 138 then
          if id < 136 then
            if id < 135 then
              if id == 134 then some (m_134 call env args) else none
            else
              if id == 135 then some (m_135 call env args) else none
          else
            if id < 137 then
              if id == 136 then some (m_136 call env args) else none
            else
              if id == 137 then some (m_137 call env args) else none
        else
          if id < 140 then
            if id < 139 then
              if id == 138 then some (m_138 call env args) else none
            else
              if id == 139 then some (m_139 call env args) else none
          else
            if id < 141 then
              if id == 140 then some (m_140 call env args) else none
            else
              if id < 142 then
                if id == 141 then some (m_141 call env args) else none
              else
                if id == 142 then some (m_142 call env args) else none
      else
        if id < 147 then
          if id < 145 then
            if id < 144 then
              if id == 143 then some (m_143 call env args) else none
            else
              if id == 144 then some (m_144 call env args) else none
          else
            if id < 146 then
              if id == 145 then some (m_145 call env args) else none
            else
              if id == 146 then some (m_146 call env args) else none
        else
          if id < 149 then
            if id < 148 then
              if id == 147 then some (m_147 call env args) else none
            else
              if id == 148 then some (m_148 call env args) else none
          else
            if id < 150 then
              if id == 149 then some (m_149 call env args) else none
            else
              if id < 151 then
                if id == 150 then some (m_150 call env args) else none
              else
                if id == 151 then some (m_151 call env args) else none
    else
      if id < 161 then
        if id < 156 then
          if id < 154 then
            if id < 153 then
              if id == 152 then some (m_152 call env args) else none
            else
              if id == 153 then some (m_153 call env args) else none
          else
            if id < 155 then
              if id == 154 then some (m_154 call env args) else none
            else
              if id == 155 then some (m_155 call env args) else none
        else
          if id < 158 then
            if id < 157 then
              if id == 156 then some (m_156 call env args) else none
            else
              if id == 157 then some (m_157 call env args) else none
          else
            if id < 159 then
              if id == 158 then some (m_158 call env args) else none
            else
              if id < 160 then
                if id == 159 then some (m_159 call env args) else none
              else
                if id == 160 then some (m_160 call env args) else none
      else
        if id < 166 then
          if id < 163 then
            if id < 162 then
              if id == 161 then some (m_161 call env args) else none
            else
              if id == 162 then some (m_162 call env args) else none
          else
            if id < 164 then
              if id == 163 then some (m_163 call env args) else none
            else
              if id < 165 then
                if id == 164 then some (m_164 call env args) else none
              else
                if id == 165 then some (m_165 call env args) else none
        else
          if id < 168 then
            if id < 167 then
              if id == 166 then some (m_166 call env args) else none
            else
              if id == 167 then some (m_167 call env args) else none
          else
            if id < 169 then
              if id == 168 then some (m_168 call env args) else none
            else
              if id < 170 then
                if id == 169 then some (m_169 call env args) else none
              else
                if id == 170 then some (m_170 call env args) else none

def call (fuel : Nat) (f : Value) (args : List Value) : M Value :=
  match fuel with
  | 0 => .error .fuel
  | n + 1 =>
    match f with
    | .closure id env =>
        -- (the runtime's own functions have ids below 98; testing that first keeps the kernel
        -- from unfolding `applyCore` on every call)
        if id < 97 then
          match Clj.applyCore (call n) id (env ++ args) with
          | some r => r
          | none => .error (.external s!"no runtime function with id {id}")
        else
          match applyGenerated (call n) id env args with
          | some r => r
          | none => .error (.external s!"no generated function with id {id}")
    | f => match Clj.applyValue f args with
        | some r => liftRun r
        | none => .error (.type "apply on a non-function")

/-- The translated methods by class and signature (static methods and constructors). -/
def methodId (cls sig : String) : Option Nat :=
  match cls, sig with
  | "Arith", "<init>()" => some 100
  | "Arith", "run()" => some 101
  | "Arrays1", "<init>()" => some 102
  | "Arrays1", "run()" => some 103
  | "Control", "<init>()" => some 104
  | "Control", "colorSw(Control$Color)" => some 107
  | "Control", "run()" => some 110
  | "Control", "strSw(java.lang.String)" => some 106
  | "Control", "sw(int)" => some 105
  | "Control", "thrower(int)" => some 108
  | "Control", "tryIt(int,java.lang.StringBuilder)" => some 109
  | "Control$Color", "<init>()" => some 111
  | "Control$Color", "next()" => some 112
  | "Control$Color", "valueOf(java.lang.String)" => some 114
  | "Control$Color", "values()" => some 113
  | "Control$MyEx", "<init>(java.lang.String,int)" => some 115
  | "Inner", "<init>(long)" => some 116
  | "Inner", "iterator()" => some 117
  | "Inner", "plus(long,long)" => some 119
  | "Inner", "run()" => some 121
  | "Inner", "times(long)" => some 120
  | "Inner", "twice(java.util.function.LongUnaryOperator,long)" => some 118
  | "Inner$1", "<init>()" => some 122
  | "Inner$1", "hasNext()" => some 123
  | "Inner$1", "next()" => some 124
  | "Inner$1Local", "<init>()" => some 125
  | "Inner$1Local", "go(long)" => some 126
  | "Inner$Counter", "<init>()" => some 127
  | "Inner$Counter", "next()" => some 128
  | "Objects1", "<init>()" => some 129
  | "Objects1", "run()" => some 130
  | "Objects1$Base", "<init>(long)" => some 131
  | "Objects1$Base", "name()" => some 132
  | "Objects1$Base", "toString()" => some 133
  | "Objects1$Init", "<init>()" => some 134
  | "Objects1$Rect", "<init>(long)" => some 136
  | "Objects1$Rect", "<init>(long,long)" => some 135
  | "Objects1$Rect", "area()" => some 137
  | "Objects1$Rect", "describe()" => some 138
  | "Objects1$Rect", "tag()" => some 139
  | "Objects1$Shape", "describe()" => some 140
  | "Objects1$Square", "<init>(long)" => some 141
  | "Objects1$Square", "area()" => some 142
  | "Objects1$Square", "name()" => some 143
  | "Objects1$Tagged", "tag()" => some 144
  | "Strings", "<init>()" => some 145
  | "Strings", "run()" => some 146
  | "Arith", "<new>()" => some 147
  | "Arrays1", "<new>()" => some 148
  | "Control", "<new>()" => some 149
  | "Control$MyEx", "<new>(java.lang.String,int)" => some 150
  | "Inner", "<new>(long)" => some 151
  | "Objects1", "<new>()" => some 152
  | "Objects1$Init", "<new>()" => some 153
  | "Objects1$Rect", "<new>(long)" => some 155
  | "Objects1$Rect", "<new>(long,long)" => some 154
  | "Objects1$Square", "<new>(long)" => some 156
  | "Strings", "<new>()" => some 157
  | _, _ => none

end JGenTests
