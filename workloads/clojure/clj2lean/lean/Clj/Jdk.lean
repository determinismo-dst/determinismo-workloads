import Clj.Java

/-!
# The JDK, as translated Java code sees it

What `java2lean`'s output calls that is not translated: `java.lang` (`Object`, `String`, the boxed
numbers, `Math`, `System.arraycopy`, `StringBuilder`, exceptions), `java.util` (`Objects`,
`Arrays`, `Optional`, `OptionalLong`, iterators' default methods), and the functional
interfaces' default methods. Each method here follows its Javadoc in JDK 21; what is not here
fails with `unsupported` where it runs.

Values (see `Clj/Java.lean`): a JDK exception is `exceptionV cls msg` (as the Clojure runtime
throws them); a `StringBuilder`, an `AtomicLong`, a `PriorityQueue` or a `new Object()` is a
heap object; a boxed number is the number (`Integer` and `Long` are not told apart: `hashCode`
is `Long`'s).
-/

set_option linter.unusedVariables false

namespace Clj.Jdk

open Clj Clj.Java

/-! ## Strings as UTF-16 -/

def utf16 (s : String) : List Nat :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 0x10000 then [n]
    else let m := n - 0x10000; [0xD800 + m / 0x400, 0xDC00 + m % 0x400]

/-- `String.hashCode` (`s[0]*31^(n-1) + ... + s[n-1]`, as an `int`). -/
def strHash (s : String) : Int :=
  (utf16 s).foldl (fun (h : Int) (u : Nat) => wrap32 (h * 31 + (u : Int))) 0

/-- `String.compareTo`: the first differing UTF-16 unit's difference, else the lengths'. -/
def strCompare (a b : String) : Int :=
  go (utf16 a) (utf16 b)
where
  go : List Nat → List Nat → Int
    | [], ys => -(ys.length : Int)
    | xs, [] => xs.length
    | x :: xs, y :: ys => if x == y then go xs ys else (x : Int) - y

def sioobe (msg : String) : Err :=
  .thrown (exceptionV "java.lang.StringIndexOutOfBoundsException" (.str msg))

def isNil : Value → Bool
  | .nil => true
  | _ => false

def throwNew {α : Type} (cls : String) (msg : Value) : M α := .error (.thrown (exceptionV cls msg))

def unsupported {α : Type} (what : String) : M α := .error (.unsupported s!"jdk: {what}")

/-! ## `Object`'s methods -/

/-- An object's identity hash: its heap address (the JVM's is arbitrary). -/
def identityHash (v : Value) : Int :=
  match heapAddr v with
  | some a => a
  | none => 0

def hexOf (n : Nat) : String :=
  if n < 16 then String.singleton (Nat.digitChar n) else hexOf (n / 16) ++ String.singleton (Nat.digitChar (n % 16))

/-- `Long.hashCode(x)`: `(int)(x ^ (x >>> 32))`. -/
def longHash (x : Int) : Int :=
  let u := i64U x
  ofU32 (UInt32.ofNat ((u ^^^ (u >>> 32)).toNat % 4294967296))

/-- `Double.doubleToLongBits` (NaN canonical). -/
def doubleBits (f : Float) : Int :=
  if f.isNaN then 0x7ff8000000000000 else ofU64 f.toBits

def doubleHash (f : Float) : Int := longHash (doubleBits f)

/-- `Util.hashCombine(seed, hash)` (Java ints): `seed ^ (hash + 0x9e3779b9 + (seed << 6) + (seed >> 2))`. -/
def hashCombine (seed hash : Int) : Int :=
  let sh := wrap32 (seed * 64)
  let sr := seed / 4  -- `>>` on an int: floor division (Int's `/` rounds toward -∞ for a positive divisor)
  let rhs := wrap32 (hash + 0x9e3779b9 + sh + sr)
  ofU32 (toU32 seed ^^^ toU32 rhs)

/-- `Keyword.hashCode()` (Keyword.java 84): its symbol's `hashCode` (Symbol.java 86:
`hashCombine(name.hashCode(), Util.hash(ns))`) plus `0x9e3779b9`. A keyword's text is `ns/name` or
`name`, split at the first `/` as `Symbol.intern` does. -/
def keywordHash (k : String) : Int :=
  let (ns, nm) := match k.splitOn "/" with
    | [n] => (none, n)
    | n :: rest => if n.isEmpty then (none, k) else (some n, "/".intercalate rest)
    | [] => (none, k)
  let nsHash : Int := match ns with | some n => strHash n | none => 0
  wrap32 (hashCombine (strHash nm) nsHash + 0x9e3779b9)

/-- `Boolean.hashCode`. -/
def boolHash (b : Bool) : Int := if b then 1231 else 1237

/-- `String.valueOf(x)` for a reference: `toString()`, `null` as `"null"`. -/
def toStr (call : Call) (v : Value) : M String := do
  match v with
  | .nil => pure "null"
  | .str s => pure s
  | .long n => pure (toString n)
  | .bool b => pure (if b then "true" else "false")
  | .double f => pure (javaDouble f)
  | _ =>
    match ← virt call v "java.lang.Object" "toString()" [] with
    | .str s => pure s
    | .nil => pure "null"
    | _ => .error (.unsupported "toString did not return a string")

/-- `a.equals(b)`. -/
def equalsV (call : Call) (a b : Value) : M Bool := do
  match a with
  | .nil => .error npe
  | _ => pure (truthy (← virt call a "java.lang.Object" "equals(java.lang.Object)" [b]))

/-- `Objects.equals(a, b)`. -/
def objectsEquals (call : Call) (a b : Value) : M Bool :=
  if refEq a b then pure true
  else match a with
    | .nil => pure false
    | _ => equalsV call a b

/-- `Objects.hashCode(x)`: `x.hashCode()`, 0 for `null`. -/
def hashOf (call : Call) (v : Value) : M Int := do
  match v with
  | .nil => pure 0
  | _ => pure (asInt (← virt call v "java.lang.Object" "hashCode()" []))

/-- `Object`'s own methods, on any reference. -/
def objectMethod (call : Call) (recv : Value) (sig : String) (args : List Value) : Option (M Value) :=
  match sig, args with
  | "equals(java.lang.Object)", [o] =>
    some (pure (.bool (match recv, o with
      | .double x, .double y => doubleBits x == doubleBits y
      | _, _ => refEq recv o)))
  | "hashCode()", [] =>
    some (pure (.long (match recv with
      | .str s => strHash s
      | .long n => longHash n
      | .double f => doubleHash f
      | .bool b => boolHash b
      | .kw k => keywordHash k
      | v => identityHash v)))
  | "toString()", [] =>
    some (match recv with
      | .str s => pure (.str s)
      | .long n => pure (.str (toString n))
      | .bool b => pure (.str (if b then "true" else "false"))
      | .double f => pure (.str (javaDouble f))
      | v =>
        match heapAddr v with
        | some a => pure (.str s!"{classOf v}@{hexOf a}")
        | none => pure (.str (classOf v)))
  | "getClass()", [] => some (pure (.jobj "java.lang.Class" [("name", .str (classOf recv))]))
  | _, _ => none

/-! ## Strings and `StringBuilder` -/

/-- `xs` occurs in `ys`. -/
def isInfixChars (xs : List Char) : List Char → Bool
  | [] => xs.isEmpty
  | y :: ys => xs.isPrefixOf (y :: ys) || isInfixChars xs ys

def stringMethod (recv : Value) (sig : String) (args : List Value) : Option (M Value) :=
  match recv with
  | .str s =>
    let us := utf16 s
    match sig, args with
    | "length()", [] => some (pure (.long us.length))
    | "isEmpty()", [] => some (pure (.bool s.isEmpty))
    | "charAt(int)", [.long i] =>
      some (if i < 0 || i ≥ us.length then .error (sioobe s!"Index {i} out of bounds for length {us.length}")
            else pure (.long (us.getD i.toNat 0)))
    | "substring(int,int)", [.long b, .long e] =>
      some (if b < 0 || e > us.length || b > e then
              .error (sioobe s!"begin {b}, end {e}, length {us.length}")
            else pure (.str (ofUnits ((us.drop b.toNat).take (e - b).toNat))))
    | "substring(int)", [.long b] =>
      some (if b < 0 || b > us.length then .error (sioobe s!"begin {b}, end {us.length}, length {us.length}")
            else pure (.str (ofUnits (us.drop b.toNat))))
    | "compareTo(java.lang.String)", [.str t] => some (pure (.long (strCompare s t)))
    | "compareTo(java.lang.Object)", [.str t] => some (pure (.long (strCompare s t)))
    | "equals(java.lang.Object)", [o] => some (pure (.bool (SEq.beq o (.str s))))
    | "concat(java.lang.String)", [.str t] => some (pure (.str (s ++ t)))
    | "startsWith(java.lang.String)", [.str t] => some (pure (.bool (s.startsWith t)))
    | "endsWith(java.lang.String)", [.str t] => some (pure (.bool (s.endsWith t)))
    | "contains(java.lang.CharSequence)", [.str t] => some (pure (.bool (isInfixChars t.toList s.toList)))
    | "toString()", [] => some (pure (.str s))
    | _, _ => none
  | _ => none

def sbGet (sb : Value) : M String := do
  match ← performH (.heapGet sb "s") with
  | .str s => pure s
  | _ => pure ""

def sbSet (sb : Value) (s : String) : M Value := do
  let _ ← performH (.heapSet sb "s" (.str s))
  pure sb

def stringBuilderMethod (call : Call) (recv : Value) (sig : String) (args : List Value) : Option (M Value) :=
  let app (t : String) : M Value := do sbSet recv ((← sbGet recv) ++ t)
  match sig, args with
  | "append(java.lang.String)", [v] => some (do app (← toStr call v))
  | "append(java.lang.Object)", [v] => some (do app (← toStr call v))
  | "append(java.lang.CharSequence)", [v] => some (do app (← toStr call v))
  | "append(char)", [v] => some (app (primStr "char" v))
  | "append(int)", [v] => some (app (primStr "int" v))
  | "append(long)", [v] => some (app (primStr "long" v))
  | "append(boolean)", [v] => some (app (primStr "boolean" v))
  | "append(double)", [v] => some (app (primStr "double" v))
  | "toString()", [] => some (do pure (.str (← sbGet recv)))
  | "length()", [] => some (do pure (.long (utf16 (← sbGet recv)).length))
  | "charAt(int)", [.long i] => some (do
      let us := utf16 (← sbGet recv)
      if i < 0 || i ≥ us.length then .error (sioobe s!"index {i},length {us.length}")
      else pure (.long (us.getD i.toNat 0)))
  | _, _ => none

/-- `s1 + s2` (JLS 15.18.1): each operand converted by its static type. -/
def concatJ (call : Call) (lty : String) (a : Value) (rty : String) (b : Value) : JM Value := do
  let s (ty : String) (v : Value) : M String :=
    if ty == "char" || ty == "int" || ty == "long" || ty == "short" || ty == "byte" ||
       ty == "boolean" || ty == "double" || ty == "float" then pure (primStr ty v)
    else toStr call v
  let x ← lift (do pure (.str (← s lty a)))
  let y ← lift (do pure (.str (← s rty b)))
  match x, y with
  | .str x, .str y => pure (.str (x ++ y))
  | _, _ => pure .nil

/-! ## Numbers -/

def popcount (u : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => u % 2 + popcount (u / 2) n

def bitsOf (bits : Nat) (x : Int) : Nat := (x % (2 ^ bits : Int)).toNat

def ntz (bits : Nat) (x : Int) : Int :=
  let u := bitsOf bits x
  if u == 0 then bits else go u bits
where
  go (u : Nat) : Nat → Int
    | 0 => 0
    | n + 1 => if u % 2 == 1 then 0 else 1 + go (u / 2) n

def nlz (bits : Nat) (x : Int) : Int :=
  let u := bitsOf bits x
  (bits : Int) - (Nat.log2 u + (if u == 0 then 0 else 1) : Nat)

def highestOneBit (bits : Nat) (x : Int) : Int :=
  let u := bitsOf bits x
  if u == 0 then 0 else
    let h := 2 ^ Nat.log2 u
    if bits == 64 then ofU64 (UInt64.ofNat h) else ofU32 (UInt32.ofNat h)

/-! ## The functions the JDK makes

A function the JDK returns (`f.andThen(g)`, `Comparator.naturalOrder()`, ...) is a lambda whose
fn is `.closure jdkFnId (kind :: parts)`, run by `applyFn`. -/

def fn (iface sam kind : String) (parts : List Value) : Value :=
  lambda iface sam (.closure jdkFnId (.str kind :: parts))

def cmpOwner : String := "java.util.Comparator"
def cmpSig : String := "compare(java.lang.Object,java.lang.Object)"

/-- `Double.compare`. -/
def doubleCompare (x y : Float) : Int :=
  if x < y then -1 else if x > y then 1 else
    let a := doubleBits x
    let b := doubleBits y
    if a == b then 0 else if a < b then -1 else 1

/-- `a.compareTo(b)` (`Comparable`). -/
def compareNatural (call : Call) (a b : Value) : M Value :=
  virt call a "java.lang.Comparable" "compareTo(java.lang.Object)" [b]

def compareWith (call : Call) (c : Value) (a b : Value) : M Value :=
  match c with
  | .nil => compareNatural call a b
  | c => virt call c cmpOwner cmpSig [a, b]

def applyFn (call : Call) (env args : List Value) : M Value :=
  let a := args.getD 0 .nil
  let b := args.getD 1 .nil
  match env with
  | [.str "then", f, .str fo, .str fs, g, .str go, .str gs] => do
    let r ← virt call f fo fs args
    virt call g go gs [r]
  | [.str "both", f, .str fo, .str fs, g, .str go, .str gs] => do
    let _ ← virt call f fo fs args
    virt call g go gs args
  | [.str "identity"] => pure a
  | [.str "negate", p, .str po, .str ps] => do pure (.bool !(truthy (← virt call p po ps args)))
  | [.str "and", p, .str po, .str ps, q] => do
    if truthy (← virt call p po ps args) then virt call q po ps args else pure (.bool false)
  | [.str "or", p, .str po, .str ps, q] => do
    if truthy (← virt call p po ps args) then pure (.bool true) else virt call q po ps args
  | [.str "natural"] => compareNatural call a b
  | [.str "reverse"] => compareNatural call b a
  | [.str "reversed", c] => virt call c cmpOwner cmpSig [b, a]
  | [.str "comparing", k, .str ko, .str ks, c] => do
    let x ← virt call k ko ks [a]
    let y ← virt call k ko ks [b]
    compareWith call c x y
  | [.str "comparingDouble", k, .str ko, .str ks] => do
    let x ← virt call k ko ks [a]
    let y ← virt call k ko ks [b]
    pure (.long (doubleCompare (asFloat x) (asFloat y)))
  | [.str "comparingLong", k, .str ko, .str ks] => do
    let x := asInt (← virt call k ko ks [a])
    let y := asInt (← virt call k ko ks [b])
    pure (.long (if x < y then -1 else if x == y then 0 else 1))
  | [.str "thenComparing", c1, c2] => do
    let r ← virt call c1 cmpOwner cmpSig [a, b]
    if asInt r != 0 then pure r else compareWith call c2 a b
  | _ => .error (.unsupported "jdk: a function the JDK makes")

def fnSig : String := "apply(java.lang.Object)"
def fnI : String := "java.util.function.Function"

/-- The default methods of the JDK's functional interfaces (on a lambda or a translated class). -/
def functionalDefault (recv : Value) (owner sig : String) (args : List Value) : Option Value :=
  match owner, sig, args with
  | "java.util.function.Function", "andThen(java.util.function.Function)", [g] =>
    some (fn fnI fnSig "then" [recv, .str fnI, .str fnSig, g, .str fnI, .str fnSig])
  | "java.util.function.Function", "compose(java.util.function.Function)", [g] =>
    some (fn fnI fnSig "then" [g, .str fnI, .str fnSig, recv, .str fnI, .str fnSig])
  | "java.util.function.BiFunction", "andThen(java.util.function.Function)", [g] =>
    let bi := "apply(java.lang.Object,java.lang.Object)"
    some (fn "java.util.function.BiFunction" bi "then" [recv, .str owner, .str bi, g, .str fnI, .str fnSig])
  | "java.util.function.Consumer", "andThen(java.util.function.Consumer)", [g] =>
    let acc := "accept(java.lang.Object)"
    some (fn owner acc "both" [recv, .str owner, .str acc, g, .str owner, .str acc])
  | "java.util.function.Predicate", "negate()", [] =>
    let t := "test(java.lang.Object)"
    some (fn owner t "negate" [recv, .str owner, .str t])
  | "java.util.function.Predicate", "and(java.util.function.Predicate)", [q] =>
    let t := "test(java.lang.Object)"
    some (fn owner t "and" [recv, .str owner, .str t, q])
  | "java.util.function.Predicate", "or(java.util.function.Predicate)", [q] =>
    let t := "test(java.lang.Object)"
    some (fn owner t "or" [recv, .str owner, .str t, q])
  | "java.util.Comparator", "reversed()", [] => some (fn cmpOwner cmpSig "reversed" [recv])
  | "java.util.Comparator", "thenComparing(java.util.Comparator)", [c] =>
    some (fn cmpOwner cmpSig "thenComparing" [recv, c])
  | _, _, _ => none

/-- `Integer`, `Long`, `Double` and `Boolean`'s own methods (a boxed number is the number). -/
def numberMethod (recv : Value) (sig : String) (args : List Value) : Option Value :=
  match recv, sig, args with
  | .long n, "longValue()", [] => some (.long n)
  | .long n, "intValue()", [] => some (int n)
  | .long n, "doubleValue()", [] => some (.double (Float.ofInt n))
  | .double f, "doubleValue()", [] => some (.double f)
  | .double f, "longValue()", [] => some (Java.convert "long" (.double f))
  | .double f, "intValue()", [] => some (Java.convert "int" (.double f))
  | .long n, "compareTo(java.lang.Object)", [.long m] => some (.long (if n < m then -1 else if n == m then 0 else 1))
  | .long n, "compareTo(java.lang.Long)", [.long m] => some (.long (if n < m then -1 else if n == m then 0 else 1))
  | .long n, "compareTo(java.lang.Integer)", [.long m] => some (.long (if n < m then -1 else if n == m then 0 else 1))
  | .double x, "compareTo(java.lang.Object)", [.double y] => some (.long (doubleCompare x y))
  | .double x, "compareTo(java.lang.Double)", [.double y] => some (.long (doubleCompare x y))
  | .bool x, "booleanValue()", [] => some (.bool x)
  | .bool x, "compareTo(java.lang.Object)", [.bool y] => some (.long (if x == y then 0 else if x then 1 else -1))
  | _, _, _ => none

/-! ## Streams (sequential)

A stream is `java2lean.Stream` over an iterator; intermediate operations wrap the iterator in an
iterator the runtime makes (a heap object of class `java2lean.MapIter`, `FilterIter`,
`FlatIter`, `RangeIter` or `ArrayIter`), so a stream stays lazy and short-circuits as the JDK's
sequential streams do; terminal operations run it. -/

def streamOf (it : Value) : Value := .jobj "java2lean.Stream" [("it", it)]

def streamIt (s : Value) : Value :=
  match s with
  | .jobj "java2lean.Stream" [("it", it)] => it
  | _ => .nil

def mkIter (cls : String) (fs : List (String × Value)) : M Value := perform (.heapNew cls fs [])

def hasNextV (call : Call) (it : Value) : M Bool := do
  pure (truthy (← virt call it "java.util.Iterator" "hasNext()" []))

def nextV (call : Call) (it : Value) : M Value := virt call it "java.util.Iterator" "next()" []

def iterFuel : Nat := 100000000

/-- Over an iterator's remaining elements, a state threaded through `f` until it says stop
(`false`) or the elements run out (at most `fuel` of them: the kernel reduces this, unlike a
`while`). -/
def iterFold {σ : Type} (call : Call) (it : Value) (f : σ → Value → M (Bool × σ)) : Nat → σ → M σ
  | 0, s => pure s
  | n + 1, s => do
    if !(← hasNextV call it) then pure s
    else
      let (go, s') ← f s (← nextV call it)
      if go then iterFold call it f n s' else pure s'

/-- Each remaining element, until `f` says stop. -/
def iterEach (call : Call) (it : Value) (f : Value → M Bool) : M Unit := do
  let _ ← iterFold call it (fun (_ : Unit) x => do pure (← f x, ())) iterFuel ()

/-- An iterator the runtime makes: `hasNext()` and `next()`. -/
def runtimeIter (call : Call) (recv : Value) (cls sig : String) : M Value := do
  let get (f : String) : M Value := performH (.heapGet recv f)
  let set (f : String) (v : Value) : M Unit := do let _ ← performH (.heapSet recv f v)
  match cls, sig with
  | "java2lean.MapIter", "hasNext()" => do pure (.bool (← hasNextV call (← get "it")))
  | "java2lean.MapIter", "next()" => do
    let x ← nextV call (← get "it")
    match ← get "fo", ← get "fs" with
    | .str fo, .str fs => virt call (← get "f") fo fs [x]
    | _, _ => unsupported "map iterator"
  | "java2lean.FilterIter", "hasNext()" => do
    if truthy (← get "ready") then pure (.bool true) else do
      let it ← get "it"
      let p ← get "p"
      let ps := match ← get "ps" with | .str s => s | _ => "test(java.lang.Object)"
      let found ← iterFold call it (fun (_ : Bool) x => do
        if truthy (← virt call p "java.util.function.Predicate" ps [x]) then
          set "ahead" x
          set "ready" (.bool true)
          pure (false, true)
        else pure (true, false)) iterFuel false
      pure (.bool found)
  | "java2lean.FilterIter", "next()" => do
    let ok ← virt call recv "java.util.Iterator" "hasNext()" []
    if !truthy ok then throwNew "java.util.NoSuchElementException" .nil else do
      set "ready" (.bool false)
      get "ahead"
  | "java2lean.FlatIter", "hasNext()" => do
    let it ← get "it"
    let cur ← get "cur"
    if !(isNil cur) && (← hasNextV call cur) then pure (.bool true)
    else do
      -- the next element's stream with an element, if any
      let found ← iterFold call it (fun (_ : Bool) x => do
        let s ← virt call (← get "f") "java.util.function.Function" "apply(java.lang.Object)" [x]
        set "cur" (streamIt s)
        if ← hasNextV call (streamIt s) then pure (false, true) else pure (true, false)) iterFuel false
      pure (.bool found)
  | "java2lean.FlatIter", "next()" => do
    let ok ← virt call recv "java.util.Iterator" "hasNext()" []
    if !truthy ok then throwNew "java.util.NoSuchElementException" .nil else nextV call (← get "cur")
  | "java2lean.RangeIter", "hasNext()" => do pure (.bool (asInt (← get "i") < asInt (← get "end")))
  | "java2lean.RangeIter", "next()" => do
    let i ← get "i"
    if asInt i < asInt (← get "end") then do set "i" (.long (asInt i + 1)); pure i
    else throwNew "java.util.NoSuchElementException" .nil
  | "java2lean.RangeIter", "nextInt()" => virt call recv "java.util.Iterator" "next()" []
  | "java2lean.ArrayIter", "hasNext()" => do
    pure (.bool (asInt (← get "i") < asInt (← performH (.arrLen (← get "arr")))))
  | "java2lean.ArrayIter", "next()" => do
    let i ← get "i"
    let arr ← get "arr"
    if asInt i < asInt (← performH (.arrLen arr)) then do
      set "i" (.long (asInt i + 1))
      performH (.arrGet arr (asInt i))
    else throwNew "java.util.NoSuchElementException" .nil
  | _, "forEachRemaining(java.util.function.Consumer)" => unsupported s!"{cls}.forEachRemaining"
  | _, _ => unsupported s!"{cls}.{sig}"

def isRuntimeIter (cls : String) : Bool :=
  cls == "java2lean.MapIter" || cls == "java2lean.FilterIter" || cls == "java2lean.FlatIter" ||
  cls == "java2lean.RangeIter" || cls == "java2lean.ArrayIter"

def optionalOf (cls : String) (v : Option Value) : Value :=
  if cls == "java.util.Optional" then .jobj cls [("value", v.getD .nil)]
  else match v with
    | some x => .jobj cls [("present", .bool true), ("value", x)]
    | none => .jobj cls [("present", .bool false), ("value", .long 0)]

/-- A stream's own methods. -/
def streamMethod (call : Call) (recv : Value) (sig : String) (args : List Value) : M Value := do
  let it := streamIt recv
  let mapped (fo fs : String) (f : Value) : M Value := do
    pure (streamOf (← mkIter "java2lean.MapIter" [("it", it), ("f", f), ("fo", .str fo), ("fs", .str fs)]))
  let filtered (ps : String) (p : Value) : M Value := do
    pure (streamOf (← mkIter "java2lean.FilterIter"
      [("it", it), ("p", p), ("ps", .str ps), ("ahead", .nil), ("ready", .bool false)]))
  -- each element, until `f` says stop (returns false)
  let each (f : Value → M Bool) : M Unit := iterEach call it f
  let reduce1 (os : String) (opOwner opSig : String) (op : Value) : M Value := do
    let acc ← iterFold call it (fun (acc : Option Value) x => do
      match acc with
      | none => pure (true, some x)
      | some a => pure (true, some (← virt call op opOwner opSig [a, x]))) iterFuel none
    pure (optionalOf os acc)
  match sig, args with
  | "map(java.util.function.Function)", [f] => mapped fnI fnSig f
  | "mapToLong(java.util.function.ToLongFunction)", [f] =>
    mapped "java.util.function.ToLongFunction" "applyAsLong(java.lang.Object)" f
  | "mapToInt(java.util.function.ToIntFunction)", [f] =>
    mapped "java.util.function.ToIntFunction" "applyAsInt(java.lang.Object)" f
  | "filter(java.util.function.Predicate)", [p] => filtered "test(java.lang.Object)" p
  | "filter(java.util.function.IntPredicate)", [p] => filtered "test(int)" p
  | "flatMap(java.util.function.Function)", [f] => do
    pure (streamOf (← mkIter "java2lean.FlatIter" [("it", it), ("f", f), ("cur", .nil)]))
  | "iterator()", [] => pure it
  | "allMatch(java.util.function.Predicate)", [p] => do
    let r ← iterFold call it (fun (_ : Bool) x => do
      if truthy (← virt call p "java.util.function.Predicate" "test(java.lang.Object)" [x]) then pure (true, true)
      else pure (false, false)) iterFuel true
    pure (.bool r)
  | "anyMatch(java.util.function.Predicate)", [p] => do
    let r ← iterFold call it (fun (_ : Bool) x => do
      if truthy (← virt call p "java.util.function.Predicate" "test(java.lang.Object)" [x]) then pure (false, true)
      else pure (true, false)) iterFuel false
    pure (.bool r)
  | "forEach(java.util.function.Consumer)", [c] => do
    each fun x => do let _ ← virt call c "java.util.function.Consumer" "accept(java.lang.Object)" [x]; pure true
    pure .nil
  | "forEach(java.util.function.IntConsumer)", [c] => do
    each fun x => do let _ ← virt call c "java.util.function.IntConsumer" "accept(int)" [x]; pure true
    pure .nil
  | "findFirst()", [] => do
    if ← hasNextV call it then pure (optionalOf "java.util.OptionalInt" (some (← nextV call it)))
    else pure (optionalOf "java.util.OptionalInt" none)
  | "reduce(java.util.function.BinaryOperator)", [op] =>
    reduce1 "java.util.Optional" "java.util.function.BinaryOperator" "apply(java.lang.Object,java.lang.Object)" op
  | "reduce(java.util.function.LongBinaryOperator)", [op] =>
    reduce1 "java.util.OptionalLong" "java.util.function.LongBinaryOperator" "applyAsLong(long,long)" op
  | "reduce(int,java.util.function.IntBinaryOperator)", [z, op] =>
    iterFold call it (fun acc x => do
      pure (true, ← virt call op "java.util.function.IntBinaryOperator" "applyAsInt(int,int)" [acc, x])) iterFuel z
  | "collect(java.util.stream.Collector)", [c] => do
    -- ReferencePipeline.collect, sequential: supplier, accumulator per element, then the
    -- finisher unless the collector says IDENTITY_FINISH
    let co := "java.util.stream.Collector"
    let sup ← virt call c co "supplier()" []
    let acc ← virt call c co "accumulator()" []
    let box ← virt call sup "java.util.function.Supplier" "get()" []
    each fun x => do
      let _ ← virt call acc "java.util.function.BiConsumer" "accept(java.lang.Object,java.lang.Object)" [box, x]
      pure true
    let chars ← virt call c co "characteristics()" []
    let ident ← virt call chars "java.util.Set" "contains(java.lang.Object)" [characteristic "IDENTITY_FINISH"]
    if truthy ident then pure box
    else do
      let fin ← virt call c co "finisher()" []
      virt call fin fnI fnSig [box]
  | "count()", [] => do
    let n ← iterFold call it (fun (n : Int) _ => pure (true, n + 1)) iterFuel 0
    pure (.long n)
  | _, _ => unsupported s!"Stream.{sig}"
where
  characteristic (n : String) : Value := .jobj "java.util.stream.Collector$Characteristics" [("name", .str n)]

/-- `EnumSet.of(...)` of the JDK's enums (as values). -/
def enumSet (xs : List Value) : Value := .jobj "java2lean.EnumSet" [("items", .vec xs)]

/-- A static method of the JDK. -/
def static (call : Call) (owner sig : String) (args : List Value) : M Value :=
  match owner, sig, args with
  | "java.lang.Math", "min(int,int)", [.long a, .long b] => pure (.long (min a b))
  | "java.lang.Math", "min(long,long)", [.long a, .long b] => pure (.long (min a b))
  | "java.lang.Math", "max(int,int)", [.long a, .long b] => pure (.long (max a b))
  | "java.lang.Math", "max(long,long)", [.long a, .long b] => pure (.long (max a b))
  | "java.lang.Math", "min(double,double)", [a, b] =>
    let x := asFloat a; let y := asFloat b
    pure (.double (if x.isNaN || y.isNaN then 0.0 / 0.0 else if x ≤ y then x else y))
  | "java.lang.Math", "max(double,double)", [a, b] =>
    let x := asFloat a; let y := asFloat b
    pure (.double (if x.isNaN || y.isNaN then 0.0 / 0.0 else if x ≥ y then x else y))
  | "java.lang.Math", "abs(int)", [.long a] => pure (int (if a < 0 then -a else a))
  | "java.lang.Math", "abs(long)", [.long a] => pure (lng (if a < 0 then -a else a))
  | "java.lang.Math", "ceil(double)", [a] => pure (.double (Float.ceil (asFloat a)))
  | "java.lang.Math", "floor(double)", [a] => pure (.double (Float.floor (asFloat a)))
  | "java.lang.Integer", "bitCount(int)", [.long a] => pure (.long (popcount (bitsOf 32 a) 32))
  | "java.lang.Long", "bitCount(long)", [.long a] => pure (.long (popcount (bitsOf 64 a) 64))
  | "java.lang.Integer", "numberOfTrailingZeros(int)", [.long a] => pure (.long (ntz 32 a))
  | "java.lang.Long", "numberOfTrailingZeros(long)", [.long a] => pure (.long (ntz 64 a))
  | "java.lang.Integer", "numberOfLeadingZeros(int)", [.long a] => pure (.long (nlz 32 a))
  | "java.lang.Long", "numberOfLeadingZeros(long)", [.long a] => pure (.long (nlz 64 a))
  | "java.lang.Integer", "highestOneBit(int)", [.long a] => pure (.long (highestOneBit 32 a))
  | "java.lang.Long", "highestOneBit(long)", [.long a] => pure (.long (highestOneBit 64 a))
  | "java.lang.Long", "compare(long,long)", [.long a, .long b] =>
    pure (.long (if a < b then -1 else if a == b then 0 else 1))
  | "java.lang.Integer", "compare(int,int)", [.long a, .long b] =>
    pure (.long (if a < b then -1 else if a == b then 0 else 1))
  | "java.lang.Long", "sum(long,long)", [.long a, .long b] => pure (lng (a + b))
  | "java.lang.Long", "remainderUnsigned(long,long)", [.long a, .long b] =>
    if b == 0 then throwNew "java.lang.ArithmeticException" (.str "/ by zero")
    else pure (lng ((bitsOf 64 a % bitsOf 64 b : Nat) : Int))
  | "java.lang.Long", "divideUnsigned(long,long)", [.long a, .long b] =>
    if b == 0 then throwNew "java.lang.ArithmeticException" (.str "/ by zero")
    else pure (lng ((bitsOf 64 a / bitsOf 64 b : Nat) : Int))
  | "java.lang.Long", "compareUnsigned(long,long)", [.long a, .long b] =>
    let x := bitsOf 64 a; let y := bitsOf 64 b
    pure (.long (if x < y then -1 else if x == y then 0 else 1))
  | "java.lang.Integer", "remainderUnsigned(int,int)", [.long a, .long b] =>
    if b == 0 then throwNew "java.lang.ArithmeticException" (.str "/ by zero")
    else pure (int ((bitsOf 32 a % bitsOf 32 b : Nat) : Int))
  | "java.lang.Integer", "compareUnsigned(int,int)", [.long a, .long b] =>
    let x := bitsOf 32 a; let y := bitsOf 32 b
    pure (.long (if x < y then -1 else if x == y then 0 else 1))
  | "java.lang.Long", "hashCode(long)", [.long a] => pure (.long (longHash a))
  | "java.lang.Integer", "valueOf(int)", [v] => pure v
  | "java.lang.Long", "valueOf(long)", [v] => pure v
  | "java.lang.Boolean", "valueOf(boolean)", [v] => pure v
  | "java.lang.Double", "valueOf(double)", [v] => pure v
  | "java.lang.Double", "isNaN(double)", [v] => pure (.bool (asFloat v).isNaN)
  | "java.lang.Double", "doubleToLongBits(double)", [v] => pure (.long (doubleBits (asFloat v)))
  | "java.lang.Double", "doubleToRawLongBits(double)", [v] => pure (.long (ofU64 (asFloat v).toBits))
  | "java.lang.Double", "longBitsToDouble(long)", [.long a] => pure (.double (Float.ofBits (i64U a)))
  | "java.lang.Character", "isHighSurrogate(char)", [.long c] => pure (.bool (0xD800 ≤ c && c < 0xDC00))
  | "java.lang.Character", "isBmpCodePoint(int)", [.long c] => pure (.bool (0 ≤ c && c < 0x10000))
  | "java.lang.Character", "highSurrogate(int)", [.long c] => pure (.long ((c - 0x10000) / 0x400 + 0xD800))
  | "java.lang.Character", "lowSurrogate(int)", [.long c] => pure (.long ((c - 0x10000) % 0x400 + 0xDC00))
  | "java.lang.Character", "toCodePoint(char,char)", [.long h, .long l] =>
    pure (.long ((h - 0xD800) * 0x400 + (l - 0xDC00) + 0x10000))
  | "java.lang.String", "valueOf(java.lang.Object)", [v] => do pure (.str (← toStr call v))
  | "java.lang.String", "valueOf(int)", [v] => pure (.str (primStr "int" v))
  | "java.lang.String", "valueOf(long)", [v] => pure (.str (primStr "long" v))
  | "java.lang.String", "valueOf(char)", [v] => pure (.str (primStr "char" v))
  | "java.lang.String", "valueOf(boolean)", [v] => pure (.str (primStr "boolean" v))
  | "java.util.Objects", "equals(java.lang.Object,java.lang.Object)", [a, b] => do
    pure (.bool (← objectsEquals call a b))
  | "java.util.Objects", "hashCode(java.lang.Object)", [a] => do pure (.long (← hashOf call a))
  | "java.util.Objects", "toString(java.lang.Object)", [a] => do pure (.str (← toStr call a))
  | "java.util.Objects", "hash(java.lang.Object[])", [arr] => do
    -- `Arrays.hashCode(values)`: 31 * h + hashCode(e), from 1
    let n ← performH (.arrLen arr)
    let mut h : Int := 1
    for i in List.range (asInt n).toNat do
      let e ← performH (.arrGet arr i)
      h := wrap32 (31 * h + (← hashOf call e))
    pure (.long h)
  | "java.util.Objects", "requireNonNull(java.lang.Object)", [a] =>
    match a with
    | .nil => .error npe
    | _ => pure a
  | "java.lang.System", "arraycopy(java.lang.Object,int,java.lang.Object,int,int)", [src, .long sp, dst, .long dp, .long n] => do
    match src, dst with
    | .nil, _ | _, .nil => .error npe
    | _, _ => do
      let sl := asInt (← performH (.arrLen src))
      let dl := asInt (← performH (.arrLen dst))
      if sp < 0 || dp < 0 || n < 0 || sp + n > sl || dp + n > dl then
        throwNew "java.lang.ArrayIndexOutOfBoundsException"
          (.str s!"arraycopy: last source index {sp + n} out of bounds for length {sl}")
      else do
        -- as if copied through a temporary array (the ranges may overlap)
        let mut tmp : List Value := []
        for i in List.range n.toNat do
          tmp := tmp ++ [← performH (.arrGet src (sp + i))]
        let mut i : Int := 0
        for v in tmp do
          let _ ← performH (.arrSet dst (dp + i) v)
          i := i + 1
        pure .nil
  | "java.util.Arrays", "fill(java.lang.Object[],java.lang.Object)", [arr, v] => do
    let n := asInt (← performH (.arrLen arr))
    for i in List.range n.toNat do
      let _ ← performH (.arrSet arr i v)
    pure .nil
  | "java.util.Arrays", "fill(long[],long)", [arr, v] => do
    let n := asInt (← performH (.arrLen arr))
    for i in List.range n.toNat do
      let _ ← performH (.arrSet arr i v)
    pure .nil
  | "java.util.function.Function", "identity()", [] => pure (fn fnI fnSig "identity" [])
  | "java.util.function.UnaryOperator", "identity()", [] =>
    pure (fn "java.util.function.UnaryOperator" fnSig "identity" [])
  | "java.util.Comparator", "naturalOrder()", [] => pure (fn cmpOwner cmpSig "natural" [])
  | "java.util.Comparator", "reverseOrder()", [] => pure (fn cmpOwner cmpSig "reverse" [])
  | "java.util.Collections", "reverseOrder()", [] => pure (fn cmpOwner cmpSig "reverse" [])
  | "java.util.Comparator", "comparing(java.util.function.Function)", [k] =>
    pure (fn cmpOwner cmpSig "comparing" [k, .str fnI, .str fnSig, .nil])
  | "java.util.Comparator", "comparing(java.util.function.Function,java.util.Comparator)", [k, c] =>
    pure (fn cmpOwner cmpSig "comparing" [k, .str fnI, .str fnSig, c])
  | "java.util.Comparator", "comparingDouble(java.util.function.ToDoubleFunction)", [k] =>
    pure (fn cmpOwner cmpSig "comparingDouble" [k, .str "java.util.function.ToDoubleFunction",
      .str "applyAsDouble(java.lang.Object)"])
  | "java.util.Comparator", "comparingLong(java.util.function.ToLongFunction)", [k] =>
    pure (fn cmpOwner cmpSig "comparingLong" [k, .str "java.util.function.ToLongFunction",
      .str "applyAsLong(java.lang.Object)"])
  | "java.util.Comparator", "comparingInt(java.util.function.ToIntFunction)", [k] =>
    pure (fn cmpOwner cmpSig "comparingLong" [k, .str "java.util.function.ToIntFunction",
      .str "applyAsInt(java.lang.Object)"])
  | "java.lang.Double", "compare(double,double)", [a, b] => pure (.long (doubleCompare (asFloat a) (asFloat b)))
  | "java.util.Spliterators", "spliterator(java.util.Iterator,long,int)", [it, _, _] =>
    pure (.jobj "java2lean.Spliterator" [("it", it)])
  | "java.util.Spliterators", "spliterator(java.util.PrimitiveIterator$OfInt,long,int)", [it, _, _] =>
    pure (.jobj "java2lean.Spliterator" [("it", it)])
  | "java.util.stream.StreamSupport", "stream(java.util.Spliterator,boolean)", [.jobj "java2lean.Spliterator" [("it", it)], _] =>
    pure (streamOf it)
  | "java.util.stream.StreamSupport", "intStream(java.util.Spliterator$OfInt,boolean)", [.jobj "java2lean.Spliterator" [("it", it)], _] =>
    pure (streamOf it)
  | "java.util.stream.IntStream", "range(int,int)", [a, b] => do
    pure (streamOf (← mkIter "java2lean.RangeIter" [("i", a), ("end", b)]))
  | "java.util.Arrays", "stream(java.lang.Object[])", [arr] => do
    pure (streamOf (← mkIter "java2lean.ArrayIter" [("arr", arr), ("i", .long 0)]))
  | "java.util.EnumSet", "of(java.lang.Enum)", [a] => pure (enumSet [a])
  | "java.util.EnumSet", "of(java.lang.Enum,java.lang.Enum)", [a, b] => pure (enumSet [a, b])
  | "java.util.EnumSet", "noneOf(java.lang.Class)", [_] => pure (enumSet [])
  | "java.util.OptionalLong", "empty()", [] => pure (.jobj "java.util.OptionalLong" [("present", .bool false), ("value", .long 0)])
  | "java.util.OptionalLong", "of(long)", [v] => pure (.jobj "java.util.OptionalLong" [("present", .bool true), ("value", v)])
  | "java.util.Optional", "empty()", [] => pure (.jobj "java.util.Optional" [("value", .nil)])
  | "java.util.Optional", "of(java.lang.Object)", [v] =>
    match v with
    | .nil => .error npe
    | _ => pure (.jobj "java.util.Optional" [("value", v)])
  | "java.util.Optional", "ofNullable(java.lang.Object)", [v] => pure (.jobj "java.util.Optional" [("value", v)])
  | _, _, _ => unsupported s!"static {owner}.{sig}"

/-! ## Exceptions -/

def isThrowable (c : String) : Bool :=
  isSubclass c "java.lang.Throwable" || c.endsWith "Exception" || c.endsWith "Error"

/-- An exception's message: a JDK exception's, or a translated subclass's (set by its
`Throwable` constructor). -/
def messageOf (recv : Value) : M Value :=
  match heapAddr recv with
  | some _ => performH (.heapGet recv "message@java.lang.Throwable")
  | none =>
    match recv with
    | .jobj _ fs => pure ((fs.lookup "message").getD .nil)
    | _ => pure .nil

/-! ## Construction -/

/-- `new C(args)` of a JDK class. -/
def new (call : Call) (cls sig : String) (args : List Value) : M Value :=
  match cls, args with
  | "java.lang.Object", [] => perform (.heapNew "java.lang.Object" [] [])
  | "java.lang.StringBuilder", [] => perform (.heapNew cls [("s", .str "")] [])
  | "java.lang.StringBuilder", [.long _] => perform (.heapNew cls [("s", .str "")] [])
  | "java.lang.StringBuilder", [v] => do perform (.heapNew cls [("s", .str (← toStr call v))] [])
  | "java.lang.String", [arr] => do
    if sig == "<init>(char[])" then do
      let n := asInt (← performH (.arrLen arr))
      let mut us : List Nat := []
      for i in List.range n.toNat do
        us := us ++ [(asInt (← performH (.arrGet arr i))).toNat]
      pure (.str (ofUnits us))
    else do pure (.str (← toStr call arr))
  | "java.util.concurrent.atomic.AtomicLong", [v] => perform (.heapNew cls [("value", v)] [])
  | "java.util.concurrent.atomic.AtomicLong", [] => perform (.heapNew cls [("value", .long 0)] [])
  | c, [] => if isThrowable c then pure (exceptionV c .nil) else unsupported s!"new {c}{sig}"
  | c, [msg] =>
    if isThrowable c then
      match msg with
      | .str _ | .nil => pure (exceptionV c msg)
      | cause => do pure (.jobj c [("message", .str (← toStr call cause)), ("data", .nil), ("cause", cause)])
    else unsupported s!"new {c}{sig}"
  | c, [msg, cause] =>
    if isThrowable c then pure (.jobj c [("message", msg), ("data", .nil), ("cause", cause)])
    else unsupported s!"new {c}{sig}"
  | c, _ => unsupported s!"new {c}{sig}"

/-- A JDK superclass's constructor, run on a translated object (`super(...)`). -/
def superInit (call : Call) (this : Value) (cls sig : String) (args : List Value) : M Value :=
  match cls, args with
  | "java.lang.Object", _ => pure .nil
  | "java.lang.Enum", _ => pure .nil  -- the name and ordinal are set when the constant is made
  | c, args =>
    if isThrowable c then do
      match args with
      | [] => pure .nil
      | [.str m] => do let _ ← performH (.heapSet this "message@java.lang.Throwable" (.str m)); pure .nil
      | [.nil] => pure .nil
      | [cause] => do
        let _ ← performH (.heapSet this "message@java.lang.Throwable" (.str (← toStr call cause)))
        let _ ← performH (.heapSet this "cause@java.lang.Throwable" cause)
        pure .nil
      | [m, cause] => do
        let _ ← performH (.heapSet this "message@java.lang.Throwable" m)
        let _ ← performH (.heapSet this "cause@java.lang.Throwable" cause)
        pure .nil
      | _ => unsupported s!"super {c}{sig}"
    else unsupported s!"super {c}{sig}"

/-! ## Instance methods -/

/-- A call of `owner.sig` on `recv` that no translated class implements: the JDK's method for
`recv`'s kind of value, or a default method of a JDK interface run on a translated object. -/
def invoke (call : Call) (recv : Value) (owner sig : String) (args : List Value) : M Value :=
  match stringMethod recv sig args with
  | some r => r
  | none =>
  match numberMethod recv sig args with
  | some v => pure v
  | none =>
  match functionalDefault recv owner sig args with
  | some v => pure v
  | none =>
  let cls := classOf recv
  if cls == "java2lean.Stream" then streamMethod call recv sig args
  else if isRuntimeIter cls then runtimeIter call recv cls sig
  else if cls == "java2lean.EnumSet" then
    match recv, sig, args with
    | .jobj _ [("items", .vec xs)], "contains(java.lang.Object)", [x] => pure (.bool (xs.any (SEq.beq x)))
    | _, _, _ => unsupported s!"EnumSet.{sig}"
  else if sig == "stream()" then do
    pure (streamOf (← virt call recv "java.lang.Iterable" "iterator()" []))
  else if cls == "java.lang.StringBuilder" then
    match stringBuilderMethod call recv sig args with
    | some r => r
    | none => unsupported s!"{owner}.{sig} on a StringBuilder"
  else if cls.endsWith "[]" && sig == "clone()" then do
    let n := asInt (← performH (.arrLen recv))
    let mut xs : List Value := []
    for i in List.range n.toNat do
      xs := xs ++ [← performH (.arrGet recv i)]
    perform (.heapNew cls [] xs)
  else if (isThrowable cls || (heapAddr recv).isSome) && (sig == "getMessage()" || sig == "getLocalizedMessage()") then
    messageOf recv
  else if (isThrowable cls || (heapAddr recv).isSome) && sig == "getCause()" then
    match heapAddr recv with
    | some _ => performH (.heapGet recv "cause@java.lang.Throwable")
    | none => match recv with
      | .jobj _ fs => pure ((fs.lookup "cause").getD .nil)
      | _ => pure .nil
  else if cls == "java.util.OptionalLong" || cls == "java.util.OptionalInt" then
    match recv, sig, args with
    | .jobj _ [("present", .bool p), ("value", v)], "isPresent()", [] => pure (.bool p)
    | .jobj _ [("present", .bool p), ("value", v)], "isEmpty()", [] => pure (.bool !p)
    | .jobj _ [("present", .bool p), ("value", v)], "getAsLong()", [] =>
      if p then pure v else throwNew "java.util.NoSuchElementException" (.str "No value present")
    | .jobj _ [("present", .bool p), ("value", v)], "getAsInt()", [] =>
      if p then pure v else throwNew "java.util.NoSuchElementException" (.str "No value present")
    | .jobj _ [("present", .bool p), ("value", v)], "orElse(int)", [d] => pure (if p then v else d)
    | .jobj _ [("present", .bool p), ("value", v)], "orElse(long)", [d] => pure (if p then v else d)
    | _, _, _ =>
      match objectMethod call recv sig args with
      | some r => r
      | none => unsupported s!"OptionalLong.{sig}"
  else if cls == "java.util.Optional" then
    match recv, sig, args with
    | .jobj _ [("value", v)], "isPresent()", [] => pure (.bool !(isNil v))
    | .jobj _ [("value", v)], "isEmpty()", [] => pure (.bool (isNil v))
    | .jobj _ [("value", v)], "get()", [] =>
      if isNil v then throwNew "java.util.NoSuchElementException" (.str "No value present") else pure v
    | .jobj _ [("value", v)], "orElse(java.lang.Object)", [d] => pure (if isNil v then d else v)
    | .jobj _ [("value", v)], "orElseGet(java.util.function.Supplier)", [f] =>
      if isNil v then virt call f "java.util.function.Supplier" "get()" [] else pure v
    | .jobj _ [("value", v)], "orElseThrow(java.util.function.Supplier)", [f] => do
      if isNil v then do
        let e ← virt call f "java.util.function.Supplier" "get()" []
        .error (.thrown e)
      else pure v
    | .jobj _ [("value", v)], "map(java.util.function.Function)", [f] => do
      if isNil v then pure recv
      else pure (.jobj "java.util.Optional" [("value", ← virt call f "java.util.function.Function" "apply(java.lang.Object)" [v])])
    | _, _, _ =>
      match objectMethod call recv sig args with
      | some r => r
      | none => unsupported s!"Optional.{sig}"
  else if cls == "java.util.concurrent.atomic.AtomicLong" then
    match sig, args with
    | "get()", [] => performH (.heapGet recv "value")
    | "getAndIncrement()", [] => do
      let v ← performH (.heapGet recv "value")
      let _ ← performH (.heapSet recv "value" (lng (asInt v + 1)))
      pure v
    | "incrementAndGet()", [] => do
      let v ← performH (.heapGet recv "value")
      let _ ← performH (.heapSet recv "value" (lng (asInt v + 1)))
      pure (lng (asInt v + 1))
    | _, _ => unsupported s!"AtomicLong.{sig}"
  else if owner == "java.lang.Enum" || sig == "ordinal()" || sig == "name()" then
    match sig, args with
    | "ordinal()", [] => performH (.heapGet recv "ordinal@java.lang.Enum")
    | "name()", [] => performH (.heapGet recv "name@java.lang.Enum")
    | "toString()", [] => performH (.heapGet recv "name@java.lang.Enum")
    | "compareTo(java.lang.Enum)", [o] => do
      let a ← performH (.heapGet recv "ordinal@java.lang.Enum")
      let b ← performH (.heapGet o "ordinal@java.lang.Enum")
      pure (lng (asInt a - asInt b))
    | "getDeclaringClass()", [] => pure (.jobj "java.lang.Class" [("name", .str cls)])
    | _, _ =>
      match objectMethod call recv sig args with
      | some r => r
      | none => unsupported s!"Enum.{sig}"
  else if sig == "toString()" && (heapAddr recv).isSome then do
    -- an enum constant's name, else `Object.toString`
    match ← performH (.heapGet recv "name@java.lang.Enum") with
    | .str n => pure (.str n)
    | _ =>
      match objectMethod call recv sig args with
      | some r => r
      | none => unsupported "toString"
  else
  match owner, sig, args with
  -- default methods of JDK interfaces, run on translated objects and lambdas
  | _, "forEach(java.util.function.Consumer)", [f] => do
    let it ← virt call recv "java.lang.Iterable" "iterator()" []
    iterEach call it fun x => do
      let _ ← virt call f "java.util.function.Consumer" "accept(java.lang.Object)" [x]
      pure true
    pure .nil
  | _, "forEachRemaining(java.util.function.Consumer)", [f] => do
    iterEach call recv fun x => do
      let _ ← virt call f "java.util.function.Consumer" "accept(java.lang.Object)" [x]
      pure true
    pure .nil
  | "java.util.PrimitiveIterator$OfInt", "next()", [] => virt call recv owner "nextInt()" []
  | "java.util.Iterator", "remove()", [] => throwNew "java.lang.UnsupportedOperationException" (.str "remove")
  | _, _, _ =>
    match objectMethod call recv sig args with
    | some r => r
    | none => unsupported s!"{owner}.{sig} on {cls}"

/-- A static field of the JDK. -/
def staticField (owner name : String) : Run Value :=
  match owner, name with
  | "java.lang.Integer", "MAX_VALUE" => .ok (.long 2147483647)
  | "java.lang.Integer", "MIN_VALUE" => .ok (.long (-2147483648))
  | "java.lang.Long", "MAX_VALUE" => .ok (.long 9223372036854775807)
  | "java.lang.Long", "MIN_VALUE" => .ok (.long (-9223372036854775808))
  | "java.util.stream.Collector$Characteristics", n =>
    .ok (.jobj "java.util.stream.Collector$Characteristics" [("name", .str n)])
  | _, _ => .error (.unsupported s!"jdk: static field {owner}.{name}")

end Clj.Jdk
