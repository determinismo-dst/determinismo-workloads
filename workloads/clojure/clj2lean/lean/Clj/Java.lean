import Clj.Sched
import Clj.Render

/-!
# Java in the world: the runtime `java2lean`'s output runs on

A translated Java method is a program in the world (`M`): its objects are heap objects, its
static fields live in its class's statics object (initialized on first use), its calls go
through the same dispatcher (`call`) translated Clojure uses.

Inside a method, Java's statements run in `JM`: the method's locals (by the id the front end
gave each variable) threaded as state, and abrupt completion (JLS 14.1: `return`, `break`,
`continue`, a thrown exception) as `JThrow`, carrying the locals as they were, so a `catch` or a
loop sees what the body assigned before it ended.

Values: `boolean` is `Value.bool`; `byte`, `short`, `char`, `int` and `long` are `Value.long`,
kept in their type's range by every operation (Java's arithmetic wraps); `float` and `double`
are `Value.double` (`float` is not rounded to single precision yet); `null` is `Value.nil`; a
`String` is `Value.str`; an object or array is a heap reference; a lambda or method reference
is `.jobj "java.lang.invoke.Lambda"` with its interface, the method it implements and its fn.
-/

namespace Clj.Java

open Clj

/-- A method's locals, by id. -/
abbrev JEnv := List (Nat × Value)

/-- How a statement completes abruptly (JLS 14.1), with the locals at that point. -/
inductive JThrow where
  | exc (e : Err) (env : JEnv)
  | ret (v : Value)
  | brk (label : Option String) (env : JEnv)
  | cont (label : Option String) (env : JEnv)

abbrev JM := StateT JEnv (ExceptT JThrow Prog)

def jget (id : Nat) : JM Value := do pure (((← get).lookup id).getD .nil)

def jset (id : Nat) (v : Value) : JM Unit :=
  modify fun env => (id, v) :: env.filter (·.1 != id)

/-- A program's error as a value. -/
def attempt {α : Type} : Prog α → Prog (Except Err α)
  | .ok a => .ok (.ok a)
  | .error e => .ok (.error e)
  | .eff e k => .eff e (fun v => attempt (k v))

/-- A program of the runtime or a callee, in a method: its error becomes a Java throw. -/
def lift (p : M Value) : JM Value := fun env => ExceptT.mk (do
  match ← attempt p with
  | .ok v => pure (.ok (v, env))
  | .error e => pure (.error (.exc e env)))

def liftR (r : Run Value) : JM Value := lift (liftRun r)

def throwJ {α : Type} (t : JThrow) : JM α := throwThe JThrow t

def jthrow {α : Type} (e : Err) : JM α := do throwJ (.exc e (← get))

def jret (v : Value) : JM Unit := throwJ (.ret v)
def jbrk (l : Option String) : JM Unit := do throwJ (.brk l (← get))
def jcont (l : Option String) : JM Unit := do throwJ (.cont l (← get))

def throwEnv (t : JThrow) (dflt : JEnv) : JEnv :=
  match t with
  | .exc _ e | .brk _ e | .cont _ e => e
  | .ret _ => dflt

/-- `body`; if it completes abruptly, `h` with the locals it had. -/
def jcatch {α : Type} (body : JM α) (h : JThrow → JM α) : JM α := fun env => ExceptT.mk (do
  match ← (body env).run with
  | .ok r => pure (.ok r)
  | .error t => (h t (throwEnv t env)).run)

/-- A method's body, its parameters bound: its value (`return`), `nil` for a void method that
falls off its end, or its exception. -/
def runBody (env : JEnv) (body : JM Unit) : M Value := do
  match ← (body env).run with
  | .ok _ => pure .nil
  | .error (.ret v) => pure v
  | .error (.exc e _) => .error e
  | .error _ => .error (.unsupported "break or continue out of a method")

/-- An expression evaluated in a method: its value, or its throw. -/
def runExpr (env : JEnv) (e : JM Value) : M Value := do
  match ← (e env).run with
  | .ok (v, _) => pure v
  | .error (.exc err _) => .error err
  | .error _ => .error (.unsupported "abrupt completion out of an expression")

/-! ## Loops (JLS 14.12-14.14) -/

/-- What a loop does when its body completes abruptly: `some true` go on, `some false` stop. -/
def loopCatch (labels : List String) (t : JThrow) : JM Bool :=
  match t with
  | .brk none _ => pure false
  | .brk (some l) _ => if labels.contains l then pure false else throwJ t
  | .cont none _ => pure true
  | .cont (some l) _ => if labels.contains l then pure true else throwJ t
  | t => throwJ t

/-- `while (cond) body` (and `for`, with `step` after each iteration that goes on); `labels` are
the loop's labels; `fuel` bounds the iterations. -/
def jloop (labels : List String) (cond : JM Bool) (body : JM Unit) (step : JM Unit) :
    Nat → JM Unit
  | 0 => jthrow .fuel
  | n + 1 => do
    if ← cond then
      let go ← jcatch (do body; pure true) (loopCatch labels)
      if go then
        step
        jloop labels cond body step n
      else pure ()
    else pure ()

/-- `do body while (cond)`. -/
def jdoWhile (labels : List String) (body : JM Unit) (cond : JM Bool) : Nat → JM Unit
  | 0 => jthrow .fuel
  | n + 1 => do
    let go ← jcatch (do body; pure true) (loopCatch labels)
    if go then
      if ← cond then jdoWhile labels body cond n else pure ()
    else pure ()

/-- A labeled statement that is not a loop: `break l` ends it. -/
def jlabeled (l : String) (s : JM Unit) : JM Unit :=
  jcatch s (fun t => match t with
    | .brk (some l') _ => if l == l' then pure () else throwJ t
    | t => throwJ t)

/-! ## Primitive arithmetic (JLS 15.15-15.22) -/

def wrap32 (n : Int) : Int :=
  let m := n % 4294967296
  if m ≥ 2147483648 then m - 4294967296 else m

def toU32 (n : Int) : UInt32 := UInt32.ofNat (n % 4294967296).toNat

def ofU32 (u : UInt32) : Int :=
  let n : Int := u.toNat
  if n ≥ 2147483648 then n - 4294967296 else n

def asInt : Value → Int
  | .long n => n
  | .bool b => if b then 1 else 0
  | _ => 0

def arith (msg : String) : Err := .thrown (exceptionV "java.lang.ArithmeticException" (.str msg))

def int (n : Int) : Value := .long (wrap32 n)
def lng (n : Int) : Value := .long (wrap64 n)

/-- An `int` or `long` operation; `ty` is the promoted type. -/
def intOp (ty : String) (op : String) (a b : Value) : Run Value :=
  let x := asInt a
  let y := asInt b
  let w : Int → Value := if ty == "long" then lng else int
  let bits : Nat := if ty == "long" then 64 else 32
  match op with
  | "+" => .ok (w (x + y))
  | "-" => .ok (w (x - y))
  | "*" => .ok (w (x * y))
  | "/" => if y == 0 then .error (arith "/ by zero") else .ok (w (Int.tdiv x y))
  | "%" => if y == 0 then .error (arith "/ by zero") else .ok (w (Int.tmod x y))
  | "&" => .ok (if ty == "long" then .long (ofU64 (i64U x &&& i64U y)) else .long (ofU32 (toU32 x &&& toU32 y)))
  | "|" => .ok (if ty == "long" then .long (ofU64 (i64U x ||| i64U y)) else .long (ofU32 (toU32 x ||| toU32 y)))
  | "^" => .ok (if ty == "long" then .long (ofU64 (i64U x ^^^ i64U y)) else .long (ofU32 (toU32 x ^^^ toU32 y)))
  | "<<" => .ok (w (x * (2 ^ (y % bits).toNat)))
  | ">>" => .ok (w (x / (2 ^ (y % bits).toNat)))  -- arithmetic: floor division by a power of two
  | ">>>" =>
    let s := (y % bits).toNat
    if ty == "long" then .ok (.long (ofU64 (i64U x >>> UInt64.ofNat s)))
    else .ok (.long (ofU32 (toU32 x >>> UInt32.ofNat s)))
  | "<" => .ok (.bool (x < y))
  | ">" => .ok (.bool (x > y))
  | "<=" => .ok (.bool (x ≤ y))
  | ">=" => .ok (.bool (x ≥ y))
  | "==" => .ok (.bool (x == y))
  | "!=" => .ok (.bool (x != y))
  | _ => .error (.unsupported s!"int operator {op}")

def asFloat : Value → Float
  | .double f => f
  | .long n => Float.ofInt n
  | _ => 0

/-- A `double` (and `float`, as double) operation. -/
def floatOp (op : String) (a b : Value) : Run Value :=
  let x := asFloat a
  let y := asFloat b
  match op with
  | "+" => .ok (.double (x + y))
  | "-" => .ok (.double (x - y))
  | "*" => .ok (.double (x * y))
  | "/" => .ok (.double (x / y))
  | "<" => .ok (.bool (x < y))
  | ">" => .ok (.bool (x > y))
  | "<=" => .ok (.bool (x ≤ y))
  | ">=" => .ok (.bool (x ≥ y))
  | "==" => .ok (.bool (x == y))
  | "!=" => .ok (.bool (x != y))
  | _ => .error (.unsupported s!"double operator {op}")

/-- `==` on references (JLS 15.21.3): heap objects by identity. A string is compared by value
(interning is not modeled); other values (a boxed number, a Clojure value) by equality. -/
def refEq (a b : Value) : Bool :=
  match heapAddr a, heapAddr b with
  | some x, some y => x == y
  | none, none => SEq.beq a b
  | _, _ => false

/-- A primitive conversion (JLS 5.1.2-5.1.3) to `ty`. -/
def convert (ty : String) (v : Value) : Value :=
  match ty, v with
  | "int", .long n => int n
  | "long", .long n => .long n
  | "short", .long n => .long (let m := n % 65536; if m ≥ 32768 then m - 65536 else m)
  | "byte", .long n => .long (let m := n % 256; if m ≥ 128 then m - 256 else m)
  | "char", .long n => .long (n % 65536)
  | "double", .long n => .double (Float.ofInt n)
  | "float", .long n => .double (Float.ofInt n)
  | "long", .double f => .long (if f.isNaN then 0 else wrap64 f.toInt64.toInt)
  | "int", .double f => .long (if f.isNaN then 0 else wrap32 f.toInt64.toInt)
  | _, v => v

/-! ## `Double.toString` (JDK 19+: the shortest decimal that rounds to the double) -/

/-- `x ≤ y` for `a·10^ka / da` against `b / db` (all natural numbers, `ka` an exponent of 10). -/
def decLe (a : Nat) (ka : Int) (da : Nat) (b : Nat) (db : Nat) : Bool :=
  if ka ≥ 0 then a * 10 ^ ka.toNat * db ≤ b * da
  else a * db ≤ b * da * 10 ^ (-ka).toNat

def decLt (a : Nat) (ka : Int) (da : Nat) (b : Nat) (db : Nat) : Bool :=
  if ka ≥ 0 then a * 10 ^ ka.toNat * db < b * da
  else a * db < b * da * 10 ^ (-ka).toNat

/-- The shortest decimal `d·10^k` in a positive finite double's rounding interval, the closest to
it (ties: an even last digit); with one digit enough, the closest of one or two digits
(`Double.toString`'s spec). -/
def shortestDecimal (f : Float) : Nat × Int :=
  let bits : Nat := f.toBits.toNat
  let bexp : Nat := (bits / 2 ^ 52) % 2048
  let frac : Nat := bits % 2 ^ 52
  let (m, e) : Nat × Int := if bexp == 0 then (frac, -1074) else (frac + 2 ^ 52, (bexp : Int) - 1075)
  let narrow := frac == 0 && bexp > 1
  -- v = V / (4D); the interval [V - lg, V + hg] / (4D), its ends included when m is even
  let (V, lg, hg, D) : Nat × Nat × Nat × Nat :=
    if e ≥ 0 then (4 * m * 2 ^ e.toNat, (if narrow then 1 else 2) * 2 ^ e.toNat, 2 * 2 ^ e.toNat, 1)
    else (4 * m, if narrow then 1 else 2, 2, 2 ^ (-e).toNat)
  let den := 4 * D
  let incl := m % 2 == 0
  -- the decimal exponent of v's first digit: 10^q ≤ v < 10^(q+1)
  let est : Int := (Float.floor (Float.log10 f)).toInt64.toInt
  let q0 := if decLe 1 est 1 V den then est else est - 1
  let q := if decLe 1 (q0 + 1) 1 V den then q0 + 1 else q0
  let inR (d : Nat) (k : Int) : Bool :=
    (if incl then !(decLt d k 1 (V - lg) den) else !(decLe d k 1 (V - lg) den)) &&
    (if incl then decLe d k 1 (V + hg) den else decLt d k 1 (V + hg) den)
  -- the p-digit decimal nearest v: d = round(v / 10^k), k = q - (p - 1)
  let nearest (p : Nat) : Nat × Int :=
    let k : Int := q - ((p : Int) - 1)
    -- v / 10^k = V / (den · 10^k) = num / dd
    let (num, dd) := if k ≥ 0 then (V, den * 10 ^ k.toNat) else (V * 10 ^ (-k).toNat, den)
    let d0 := num / dd
    let r := num % dd
    let d := if 2 * r > dd || (2 * r == dd && d0 % 2 == 1) then d0 + 1 else d0
    (d, k)
  let rec search : Nat → Nat → Nat × Int
    | 0, _ => nearest 17
    | fuel + 1, p =>
      let (d, k) := nearest p
      if inR d k then
        if p == 1 then nearest 2 else (d, k)
      else search fuel (p + 1)
  let (d, k) := search 17 1
  -- trailing zeros dropped
  let rec strip : Nat → Nat → Int → Nat × Int
    | 0, d, k => (d, k)
    | n + 1, d, k => if d > 0 && d % 10 == 0 then strip n (d / 10) (k + 1) else (d, k)
  strip 20 d k

/-- `Double.toString(f)`. -/
def javaDouble (f : Float) : String :=
  if f.isNaN then "NaN"
  else if f.isInf then (if f < 0 then "-Infinity" else "Infinity")
  else if f == 0 then (if 1 / f < 0 then "-0.0" else "0.0")
  else
    let neg := f < 0
    let a := if neg then -f else f
    let (d, k) := shortestDecimal a
    let ds := toString d
    let n := ds.length
    let sci : Int := k + n - 1
    let body :=
      if -3 ≤ sci && sci < 7 then
        if sci ≥ 0 then
          let ip := sci.toNat + 1
          let intPart := if n ≤ ip then ds ++ String.ofList (List.replicate (ip - n) '0') else (ds.take ip).toString
          let fracPart := if n ≤ ip then "0" else (ds.drop ip).toString
          intPart ++ "." ++ fracPart
        else "0." ++ String.ofList (List.replicate ((-sci).toNat - 1) '0') ++ ds
      else
        let rest := (ds.drop 1).toString
        (ds.take 1).toString ++ "." ++ (if rest.isEmpty then "0" else rest) ++ "E" ++ toString sci
    if neg then "-" ++ body else body

/-! ## Strings -/

/-- A string from UTF-16 code units (surrogate pairs combined). -/
def ofUnits : List Nat → String
  | [] => ""
  | h :: l :: rest =>
    if 0xD800 ≤ h && h < 0xDC00 && 0xDC00 ≤ l && l < 0xE000 then
      String.singleton (Char.ofNat (0x10000 + (h - 0xD800) * 0x400 + (l - 0xDC00))) ++ ofUnits rest
    else String.singleton (Char.ofNat h) ++ ofUnits (l :: rest)
  | [h] => String.singleton (Char.ofNat h)

/-- `String.valueOf` of a primitive of type `ty` (JLS 5.1.11); a reference is `toString`'d by
the caller. -/
def primStr (ty : String) (v : Value) : String :=
  match ty, v with
  | "char", .long n => ofUnits [n.toNat]
  | _, .long n => toString n
  | _, .bool b => if b then "true" else "false"
  | _, .double f => javaDouble f
  | _, .str s => s
  | _, .nil => "null"
  | _, _ => "?"

/-! ## Lambdas and method references -/

def lambda (iface sam : String) (fn : Value) : Value :=
  .jobj "java.lang.invoke.Lambda" [("iface", .str iface), ("sam", .str sam), ("fn", fn)]

def lambdaParts : Value → Option (String × String × Value)
  | .jobj "java.lang.invoke.Lambda" [("iface", .str i), ("sam", .str s), ("fn", f)] => some (i, s, f)
  | _ => none

/-! ## Exceptions -/

/-- The class of what a `throw` carried, and the exception value a `catch` binds. -/
def thrownClass (e : Err) : Option (String × Value × Bool) :=
  match e with
  | .thrown v =>
    match v with
    | .jobj c _ => some (c, v, true)
    | _ => none
  | _ => e.exception

/-- The first `catch` of `catches` (its classes, its variable, its handler) that catches `e`;
`isSub` is the class hierarchy (translated classes and the JDK's). A runtime error whose Java
class is not known is caught only by a `catch` of `RuntimeException` or above. -/
def findCatch (isSub : String → String → Bool) (catches : List (List String × Nat × JM Unit))
    (e : Err) : Option (Except Err (Nat × Value × JM Unit)) :=
  match thrownClass e with
  | none => none
  | some (c, v, typed) =>
    catches.findSome? fun (cls, var, h) =>
      if cls.any (fun k => isSub c k) then some (.ok (var, v, h))
      else if !typed && cls.any (fun k => isSub k "java.lang.RuntimeException") then
        some (.error (.unsupported s!"catch {cls} of an untyped runtime error: {e.brief}"))
      else none

/-- `try body catch... finally fin` (JLS 14.20). -/
def jtry (isSub : String → String → Bool) (body : JM Unit)
    (catches : List (List String × Nat × JM Unit)) (fin : Option (JM Unit)) : JM Unit := do
  let caught : JM Unit := jcatch body fun t =>
    match t with
    | .exc e _ =>
      match findCatch isSub catches e with
      | some (.ok (var, v, h)) => do jset var v; h
      | some (.error err) => jthrow err
      | none => throwJ t
    | t => throwJ t
  match fin with
  | none => caught
  | some f => do
    let r ← jcatch (do caught; pure none) (fun t => pure (some t))
    f
    match r with
    | none => pure ()
    | some t => throwJ t

/-- `throw v`: `null` throws `NullPointerException`. -/
def jthrowValue {α : Type} (v : Value) : JM α :=
  match v with
  | .nil => jthrow (.thrown (exceptionV "java.lang.NullPointerException" .nil))
  | _ => jthrow (.thrown v)

/-! ## Objects and arrays -/

def npe : Err := .thrown (exceptionV "java.lang.NullPointerException" .nil)

/-- A field's default value by its type (JLS 4.12.5). -/
def defaultOf (ty : String) : Value :=
  match ty with
  | "boolean" => .bool false
  | "byte" | "short" | "char" | "int" | "long" => .long 0
  | "float" | "double" => .double 0
  | _ => .nil

/-- A new array of `n` elements of type `elem`, defaults. -/
def newArray (elem : String) (n : Value) : JM Value := do
  match n with
  | .long k =>
    if k < 0 then jthrow (.thrown (exceptionV "java.lang.NegativeArraySizeException" (.str (toString k))))
    else lift (perform (.heapNew (elem ++ "[]") [] (List.replicate k.toNat (defaultOf elem))))
  | _ => jthrow (.unsupported "array size")

def arrayOf (elem : String) (xs : List Value) : JM Value :=
  lift (perform (.heapNew (elem ++ "[]") [] xs))

def aget (a i : Value) : JM Value := lift (performH (.arrGet a (asInt i)))
def aset (a i v : Value) : JM Unit := do let _ ← lift (performH (.arrSet a (asInt i) v))
def alength (a : Value) : JM Value := lift (performH (.arrLen a))
def getField (r : Value) (f : String) : JM Value := lift (performH (.heapGet r f))
def setField (r : Value) (f : String) (v : Value) : JM Unit := do let _ ← lift (performH (.heapSet r f v))

/-- The class of a reference, for dispatch: a heap object's, a lambda's, a value's own. -/
def classOf (v : Value) : String :=
  match v with
  | .jobj c [("@", _)] => c
  | _ => match lambdaParts v with
    | some _ => "java.lang.invoke.Lambda"
    | none => match v with
      | .str _ => "java.lang.String"
      | .long _ => "java.lang.Long"
      | .bool _ => "java.lang.Boolean"
      | .double _ => "java.lang.Double"
      | _ => className v

/-- A reference's `null` check, for a field access or a call (JLS 15.11.1). -/
def nonNull (r : Value) : JM Unit :=
  match r with
  | .nil => jthrow (.thrown (exceptionV "java.lang.NullPointerException" (.str "null reference")))
  | _ => pure ()

def getFieldNN (r : Value) (f : String) : JM Value :=
  match r with
  | .nil => jthrow (.thrown (exceptionV "java.lang.NullPointerException" (.str s!"Cannot read field {f}")))
  | _ => getField r f
def setFieldNN (r : Value) (f : String) (v : Value) : JM Unit :=
  match r with
  | .nil => jthrow (.thrown (exceptionV "java.lang.NullPointerException" (.str s!"Cannot assign field {f}")))
  | _ => setField r f v

def truthy : Value → Bool
  | .bool b => b
  | _ => false

def band (a b : Value) : Value := .bool (truthy a && truthy b)
def bor (a b : Value) : Value := .bool (truthy a || truthy b)
def bxor (a b : Value) : Value := .bool (truthy a != truthy b)
def beq (a b : Value) : Value := .bool (truthy a == truthy b)
def bne (a b : Value) : Value := .bool (truthy a != truthy b)

/-- `%` on doubles (JLS 15.17.3): the sign of the dividend, `x - y * trunc(x / y)`. -/
def floatRem (a b : Value) : Run Value :=
  let x := asFloat a
  let y := asFloat b
  if y == 0 || x.isNaN || y.isNaN || x.isInf then .ok (.double (0.0 / 0.0))
  else if y.isInf then .ok (.double x)
  else
    let q := x / y
    let t := if q < 0 then Float.ceil q else Float.floor q
    .ok (.double (x - y * t))

/-- A multi-dimensional array `new T[d1][d2]...` (JLS 15.10.2). -/
def newArrayN (elem : String) : List Value → JM Value
  | [] => pure .nil
  | [n] => newArray elem n
  | n :: rest => do
    let inner := elem ++ String.join (rest.map (fun _ => "[]"))
    let a ← newArray inner n
    let k := asInt n
    for i in List.range k.toNat do
      let x ← newArrayN elem rest
      aset a (.long i) x
    pure a

/-- `c` is `d` or below it: `supers` (the translated classes' direct supertypes), then the JDK's
classes the runtime knows. -/
def isSubWith (supers : String → List String) (c d : String) : Bool :=
  go 64 c
where
  go : Nat → String → Bool
    | 0, _ => false
    | n + 1, x =>
      x == d || d == "java.lang.Object" ||
      (match supers x with
       | [] => isSubclass x d || jdkSub x d
       | ss => ss.any (go n))
  jdkSub (x d : String) : Bool :=
    (jdkSupers x).any (fun y => y == d || isSubclass y d || (jdkSupers y).contains d)
  jdkSupers (x : String) : List String :=
    match x with
    | "java.util.PrimitiveIterator$OfInt" | "java.util.PrimitiveIterator$OfLong" =>
      ["java.util.PrimitiveIterator", "java.util.Iterator"]
    | "java.util.ListIterator" => ["java.util.Iterator"]
    | "java.util.List" | "java.util.Set" | "java.util.Queue" => ["java.util.Collection", "java.lang.Iterable"]
    | "java.util.Collection" => ["java.lang.Iterable"]
    | "java.lang.String" => ["java.lang.CharSequence", "java.lang.Comparable"]
    | "java.lang.Long" | "java.lang.Integer" | "java.lang.Double" => ["java.lang.Number", "java.lang.Comparable"]
    | "java.lang.Enum" => ["java.lang.Comparable"]
    | _ => []

/-- A method's name and its number of parameters, from its signature `name(T1,T2)`. -/
def sigShape (sig : String) : String × Nat :=
  match sig.splitOn "(" with
  | [n, ps] =>
    let ps := (ps.dropEnd 1).toString
    (n, if ps.isEmpty then 0 else (ps.splitOn ",").length)
  | _ => (sig, 0)

/-- A call of `sig` is a call of a lambda's method `sam`: the same name and arity (a lambda
implements one abstract method). -/
def sameMethod (sig sam : String) : Bool := sigShape sig == sigShape sam

/-- `x instanceof C` (JLS 15.20.2): not `null`, and its class below `C`. -/
def instanceOfJ (isSub : String → String → Bool) (x : Value) (c : String) : Bool :=
  match x with
  | .nil => false
  | _ =>
    match lambdaParts x with
    | some (iface, _, _) => isSub iface c
    | none => isSub (classOf x) c

/-- A reference cast (JLS 5.5): `null`, or an object of a class below `C`; else
`ClassCastException`. Arrays and type variables (erased to their bound) are not checked. -/
def checkCast (isSub : String → String → Bool) (c : String) (x : Value) : JM Value :=
  if c.endsWith "[]" then pure x
  else if instanceOfJ isSub x c || (match x with | .nil => true | _ => false) then pure x
  else
    match x with
    | .jobj _ [("@", _)] => jthrow (.thrown (exceptionV "java.lang.ClassCastException"
        (.str s!"class {classOf x} cannot be cast to class {c}")))
    | _ => pure x  -- a value whose class the model does not track exactly

/-! ## Switches (JLS 14.11, 15.28) -/

/-- An enum constant as a `case` label: its name. -/
def enumLabel (n : String) : JM Value := pure (.jobj "java2lean.EnumLabel" [("name", .str n)])

/-- The selector matches a label: an enum constant by name, a string by value, a number. -/
def caseMatch (sel lbl : Value) : JM Bool := do
  match lbl with
  | .jobj "java2lean.EnumLabel" [("name", .str n)] =>
    match sel with
    | .nil => jthrow npe
    | _ => do
      let m ← getField sel "java.lang.Enum.name"
      pure (SEq.beq m (.str n))
  | _ =>
    match sel with
    | .nil => jthrow npe
    | _ => pure (SEq.beq sel lbl)

/-- The index of the case a selector picks: the first whose label matches, else `default`. -/
def pickCase (sel : Value) (cases : List (List (JM Value) × Bool × Bool × JM Unit)) : JM (Option Nat) := do
  let mut i := 0
  for (labels, _, _, _) in cases do
    for l in labels do
      if ← caseMatch sel (← l) then return some i
    i := i + 1
  i := 0
  for (_, dflt, _, _) in cases do
    if dflt then return some i
    i := i + 1
  match sel with
  | .nil => jthrow npe
  | _ => pure none

/-- A switch statement: the picked case's body and, for `case L:` cases, the bodies after it
until a `break`. -/
def jswitch (sel : Value) (cases : List (List (JM Value) × Bool × Bool × JM Unit)) : JM Unit := do
  match ← pickCase sel cases with
  | none => pure ()
  | some i =>
    let run : JM Unit :=
      match cases[i]? with
      | some (_, _, true, body) => body
      | _ => do
        for (_, _, _, body) in cases.drop i do body
    jcatch run fun t => match t with
      | .brk none _ => pure ()
      | t => throwJ t

/-- A switch expression: the value the picked case yields (`yield` is `jret` here: a switch
expression cannot contain a `return`). -/
def jswitchExpr (sel : Value) (cases : List (List (JM Value) × Bool × Bool × JM Unit)) : JM Value := do
  match ← pickCase sel cases with
  | none => jthrow (.thrown (exceptionV "java.lang.MatchException" .nil))
  | some i =>
    let run : JM Unit := do
      match cases[i]? with
      | some (_, _, true, body) => body
      | _ => for (_, _, _, body) in cases.drop i do body
    jcatch (do run; pure .nil) fun t => match t with
      | .ret v => pure v
      | t => throwJ t

def jyield (v : Value) : JM Unit := jret v

/-- `synchronized (lk) body` (JLS 14.19): the monitor held while `body` runs, released however
it ends. -/
def jsynchronized (lk : Value) (body : JM Unit) : JM Unit := do
  nonNull lk
  let _ ← lift (performH (.monitorEnter lk))
  let r ← jcatch (do body; pure none) (fun t => pure (some t))
  let _ ← lift (performH (.monitorExit lk))
  match r with
  | none => pure ()
  | some t => throwJ t

/-! ## Calls -/

/-- The dispatcher's id for a virtual call: `(recv, owner, sig, args...)`. -/
def virtId : Nat := 99

/-- The dispatcher's id for the functions the JDK makes (`Function.andThen`,
`Comparator.naturalOrder`, ...): `Jdk.applyFn`. -/
def jdkFnId : Nat := 98

abbrev Call := Value → List Value → M Value

/-- A virtual or interface call (JLS 15.12.4), through the dispatcher: the generated module
resolves it. -/
def virt (call : Call) (recv : Value) (owner sig : String) (args : List Value) : M Value :=
  call (.closure virtId []) (recv :: .str owner :: .str sig :: args)

/-! ## One thread, run directly

A single-threaded program run to its end: each effect answered as the world answers it
(`W.plainStep`, the same heap and class statics), the program continued from its continuation
rather than replayed (a world's frames replay their answers, which a long run cannot afford). -/

/-- An effect answered by the world: the world after it, and the answer or the error. -/
def soloStep (call : Call) (w : W) (e : Eff) : Option (W × Except Err Value) :=
  -- (the world is not kept alive past the probe, so its heap is updated in place)
  let ths := w.threads
  let probe : W := { w with threads := [{ frames := [{ fn := .jobj "java2lean.Solo" [], args := [] }] }] }
  match probe.plainStep call 0 e with
  | [w'] =>
    match (w'.th 0).frames with
    | f :: _ =>
      match f.answers with
      | v :: _ => some ({ w' with threads := ths }, .ok v)
      | [] => none
    | [] =>
      match (w'.th 0).result with
      | .error err => some ({ w' with threads := ths }, .error err)
      | .ok _ => none
  | _ => none

def runSolo (call : Call) (w : W) : Prog Value → Nat → W × Except Err Value
  | _, 0 => (w, .error .fuel)
  | .ok v, _ => (w, .ok v)
  | .error e, _ => (w, .error e)
  | .eff e k, n + 1 =>
    match soloStep call w e with
    | some (w', .ok v) => runSolo call w' (k v) n
    | some (w', .error err) => (w', .error err)
    | none => (w, .error (.unsupported "an effect a single thread cannot take"))

end Clj.Java
