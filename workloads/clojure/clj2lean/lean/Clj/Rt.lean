/-!
# The runtime the translated Clojure runs on (first slice)

This is the hand-modeled part of `clj2lean`: Clojure's values and the kernel functions the
translated code calls. It is deliberately small. The boundary is explicit:

- modeled: nil, booleans, longs, doubles, strings, keywords, symbols, vectors, lists, sets,
  maps, function values and map/set/keyword/vector invocation; checked long arithmetic; `=`,
  `count`, `seq`, `first`, `rest`, `next`, `conj`, `nth`, `reduce`, `map`, `filter`, `every?`,
  `contains?`, `disj`, `set`, `get`, `assoc`, `dissoc`, `keys`, `vals`, `merge`, `select-keys`,
  `apply`, `reduce-kv`, and transients as the same value; dynamic application through
  `applyCore`.
- not modeled yet: ratios, BigInt/BigDecimal, chars, UTF-16 string operations, records/types,
  exceptions/try, vars/namespaces, laziness/chunking, protocols/multimethods, atoms/refs,
  interop, concurrency. A call to one of those is an `external` result, never a guess.

Function values are defunctionalized: `.closure id env`, where ids below 100 are the kernel's and ids
from 100 up are generated (`Gen.lean`). Application goes through `applyCore`, then the generated
table. This mirrors `cpp2lean`'s dispatcher, and keeps every generated body non-recursive except
through the dispatcher.
-/
namespace Clj

inductive Value where
  | nil
  | bool (b : Bool)
  | long (n : Int)
  | double (f : Float)
  | str (s : String)
  | kw (name : String)
  | sym (name : String)
  | vec (xs : List Value)
  | lst (xs : List Value)
  | setv (xs : List Value)
  | mapv (xs : List (Value × Value))
  | closure (id : Nat) (env : List Value)
  /-- A Java object: its runtime class and its fields. This is the bridge the Java translator
  (`java2lean`) uses for Clojure's Java implementation. -/
  | jobj (cls : String) (fields : List (String × Value))
  /-- A Java array (Object[] and primitive arrays both use Value elements). -/
  | jarray (xs : List Value)
  deriving Repr, Inhabited

inductive Err where
  | external (what : String)
  | arity (fn : String) (got : Nat)
  | type (what : String)
  | overflow (what : String)
  | divZero
  | bounds (what : String)
  | unsupported (what : String)
  | fuel
  | recur (args : List Value)
  | thrown (v : Value)
  deriving Repr, Inhabited

/-- Short, bounded rendering for failure buckets and gate logs; some runtime errors carry large
values in their message strings. -/
def Err.brief : Err → String
  | .external s => "external " ++ (s.take 160).toString
  | .arity f n => s!"arity {f} {n}"
  | .type s => "type " ++ (s.take 160).toString
  | .overflow s => "overflow " ++ (s.take 80).toString
  | .divZero => "divZero"
  | .bounds s => "bounds " ++ (s.take 80).toString
  | .unsupported s => "unsupported " ++ (s.take 80).toString
  | .fuel => "fuel"
  | .recur _ => "recur"
  | .thrown v => "thrown " ++ ((repr v).pretty.take 200).toString

abbrev Run α := Except Err α

/-! ## Programs with effects

A translated function is a `Prog`: it finishes with a value, fails with an error, or asks the
world for an effect (`Eff`) and continues with the world's answer. Pure kernel functions stay
`Run` and are lifted. The world (threads, atoms, futures, promises) and its interleavings are in
`Clj/Sched.lean`. -/

/-- An effect a translated program asks the world for. References (an atom, a future, a
promise) are values: `Value.jobj` with the world's index (`Sched.ref?`). -/
inductive Eff where
  /-- `(atom v)` (Atom.java): a new atom; the answer is the atom -/
  | atomNew (v : Value)
  /-- an atom's value and its version, `[v version]`: `Atom.deref` (the version stands for the
  reference `AtomicReference.compareAndSet` compares) -/
  | atomRead (a : Value)
  /-- `state.compareAndSet(v, newv)` where `v` is the value read at `version`: `true` and the new
  value if no write came since, else `false` -/
  | atomCas (a : Value) (version : Nat) (new : Value)
  /-- `compare-and-set!` (Atom.compareAndSet, Atom.java 145-151): by equality of values, standing for Java's
  reference comparison -/
  | atomCasValue (a : Value) (old new : Value)
  /-- `reset!` (Atom.reset, Atom.java 153-160): the new value -/
  | atomSet (a : Value) (v : Value)
  /-- `future-call`: a new thread runs `(f)`; the answer is the future -/
  | spawn (f : Value)
  /-- `deref` of a future or a promise: waits until it is done or delivered -/
  | await (x : Value)
  /-- `(promise)`: a new promise -/
  | promiseNew
  /-- `(deliver p v)`: the promise if this delivered it, `nil` if it was delivered already -/
  | deliver (p : Value) (v : Value)
  /-- `(ref v)`: a new ref (Ref.java 86-92) -/
  | refNew (v : Value)
  /-- `deref` of a ref: in a transaction `doGet` (LockingTransaction.java 397-422), outside one
  the newest committed value (`Ref.currentVal`) -/
  | refDeref (r : Value)
  /-- `(dosync ...)`: `LockingTransaction.runInTransaction` with the body `f`; the answer is the
  body's value once committed -/
  | txRun (f : Value)
  /-- `doSet` (424-436): `ref-set`, and the end of `alter` -/
  | txSet (r : Value) (v : Value)
  /-- `doEnsure` (438-465) -/
  | txEnsure (r : Value)
  /-- the start of `doCommute` (467-483): the ref's in-transaction value, taking one first if
  it has none -/
  | txCommuteInit (r : Value)
  /-- the end of `doCommute` (484-491): `(f v args)` was `v'`; recorded for the commit -/
  | txCommuteRecord (r : Value) (f : Value) (args : List Value) (v' : Value)
  /-- core.async 1.9.865 `chan` (channels.clj 289-306): a new `ManyToManyChannel` with the buffer
  `buf` (`nil`, a fixed buffer's size, or a buffer value) -/
  | chanNew (buf : Value)
  /-- `impl/put!` (channels.clj 74-170) with a `fn-handler` (async.clj 73-86): `>!!` (blockable,
  waits for the answer) or `offer!` (not blockable) -/
  | chanPut (c : Value) (v : Value) (blockable : Bool)
  /-- `impl/take!` (channels.clj 173-251) with a `fn-handler`: `<!!` or `poll!` -/
  | chanTake (c : Value) (blockable : Bool)
  /-- `close!` (channels.clj 255-281) -/
  | chanClose (c : Value)
  /-- `alts!!` (async.clj 345-356, `do-alts` 306-343): the ports and the options' key-value list -/
  | alts (ports : Value) (opts : List Value)
  /-- `thread-call` (async.clj 509-529): a new thread runs `(f)`; the answer is a channel of one
  that gets its value and closes -/
  | threadCall (f : Value)
  /-- `<!` in a go block (ioc_macros.clj `take!`): a take whose callback resumes the block -/
  | parkTake (c : Value)
  /-- `>!` in a go block (`put!`) -/
  | parkPut (c : Value) (v : Value)
  /-- `alts!` in a go block (`ioc-alts!`) -/
  | parkAlts (ports : Value) (opts : List Value)
  /-- a new heap object of class `cls`: its fields, and its elements for an array; the answer
  is its reference -/
  | heapNew (cls : String) (fields : List (String × Value)) (elems : List Value)
  /-- a field of a heap object -/
  | heapGet (r : Value) (f : String)
  /-- a field written; the answer is `nil` -/
  | heapSet (r : Value) (f : String) (v : Value)
  /-- compare-and-set of a field (`==`: a reference by identity); the answer whether it was set -/
  | heapCas (r : Value) (f : String) (expected new : Value)
  /-- an array's element, an element written, an array's length -/
  | arrGet (r : Value) (i : Int)
  | arrSet (r : Value) (i : Int) (v : Value)
  | arrLen (r : Value)
  /-- a heap object's monitor taken (waits while another thread holds it; re-entrant), and
  released -/
  | monitorEnter (r : Value)
  | monitorExit (r : Value)
  /-- a class's statics object, initialized on first use (JLS 12.4): the answer is
  `[ref, fresh]`, `fresh` when this thread is to run the class's initializer; while another
  thread initializes it, this one waits -/
  | classStatics (cls : String)
  /-- the class's initializer finished -/
  | classInitDone (cls : String)
  /-- `Thread.start` (Thread.java, JDK 21) of a `java.lang.Thread` heap object (fields `group`,
  `target`, `name`): a new thread runs `target`; `IllegalThreadStateException` if started
  already -/
  | threadStart (thr : Value)
  /-- `Thread.join()`: returns at once if the thread is not alive; else throws
  `InterruptedException` if this thread is interrupted (clearing it), else waits -/
  | threadJoin (thr : Value)
  /-- `Thread.isAlive()`: started and not finished -/
  | threadAlive (thr : Value)
  /-- `Thread.interrupt()`: the thread's interrupt status set (no effect once it finished) -/
  | threadInterrupt (thr : Value)
  /-- `ThreadGroup.interrupt()`: every live thread of the group interrupted -/
  | groupInterrupt (grp : Value)
  /-- `Thread.interrupted()` (clear: true, the status cleared) or `isInterrupted()` of the
  current thread -/
  | interruptStatus (clear : Bool)
  /-- `Thread.sleep`: untimed here, a step; `InterruptedException` if interrupted -/
  | sleep
  /-- `CountDownLatch.await()` (AQS `acquireSharedInterruptibly`): the interrupt status first,
  then waits while the count is above zero -/
  | latchAwait (l : Value)
  /-- `CountDownLatch.countDown()`: the count, if above zero, one less -/
  | latchCountDown (l : Value)
  /-- `IPending.isRealized` of a promise (delivered) or a future (done) -/
  | pending (x : Value)
  /-- `Future.cancel(mayInterrupt)` of a future (FutureTask.cancel, JDK 21): `false` once it is
  done; else it is cancelled (its deref throws `CancellationException`), its thread interrupted
  if `mayInterrupt`, and `true` -/
  | futureCancel (f : Value) (mayInterrupt : Bool)
  /-- a heap object's monitor released however many times this thread holds it (`Condition.await`
  releasing its `ReentrantLock`); the answer is that count, `IllegalMonitorStateException` if
  another thread holds it -/
  | monitorRelease (r : Value)
  /-- the monitor taken again that many times (waits while another thread holds it) -/
  | monitorAcquire (r : Value) (holds : Nat)
  /-- a timed wait's time may pass: answers `true` if it does (while the world's budget of
  timeouts lasts, `W.timeouts`), and `false`, the wait going on to a signal -/
  | mayTimeOut
  /-- waits until a heap object's field is truthy (a condition's waiter signalled) -/
  | awaitFlag (r : Value) (f : String)

inductive Prog (α : Type) where
  | ok (a : α)
  | error (e : Err)
  | eff (e : Eff) (k : Value → Prog α)

namespace Prog

def bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .ok a, f => f a
  | .error e, _ => .error e
  | .eff e k, f => .eff e (fun v => bind (k v) f)

instance : Monad Prog where
  pure := .ok
  bind := bind

instance {α : Type} : Inhabited (Prog α) := ⟨.error (.external "no value")⟩

/-- A pure kernel's result, as a program. -/
def ofRun {α : Type} : Except Err α → Prog α
  | .ok a => .ok a
  | .error e => .error e

instance : MonadLift (Except Err) Prog := ⟨ofRun⟩

/-- The result of a program that asks for no effect; an effect is an error here (run it in the
world: `Clj/Sched.lean`). -/
def toExcept {α : Type} : Prog α → Except Err α
  | .ok a => .ok a
  | .error e => .error e
  | .eff _ _ => .error (.unsupported "an effect outside the world")

/-- An error handled: `h e` in its place where it gives one. -/
def handle : Prog Value → (Err → Option (Prog Value)) → Prog Value
  | .ok a, _ => .ok a
  | .error e, h => (h e).getD (.error e)
  | .eff e k, h => .eff e (fun v => handle (k v) h)

/-- `p`, then `fin` whether `p` finished or failed; then `p`'s value or error, unless `fin`
failed (`try`/`finally`). -/
def andThen : Prog Value → Prog Value → Prog Value
  | .ok a, fin => Prog.bind fin (fun _ => .ok a)
  | .error e, fin => Prog.bind fin (fun _ => .error e)
  | .eff e k, fin => .eff e (fun v => andThen (k v) fin)

end Prog

/-- The monad of translated code. -/
abbrev M := Prog

def liftRun {α : Type} (r : Run α) : M α := Prog.ofRun r

def perform (e : Eff) : M Value := .eff e .ok

/-- A heap effect's failure as the world answers it: the exception, handed to the program
(`performH` throws it) so that a `try` around the access catches it, as on the JVM. -/
def thrownMark (e : Value) : Value := .jobj "clj2lean.Thrown" [("e", e)]

/-- A heap effect: its answer, or the exception it failed with, thrown. -/
def performH (e : Eff) : M Value := do
  match ← perform e with
  | .jobj "clj2lean.Thrown" [("e", x)] => .error (.thrown x)
  | v => pure v

def truthy : Value → Bool
  | .nil => false
  | .bool false => false
  | _ => true

def asBool : Value → Run Bool
  | .bool b => pure b
  | _ => .error (.type "expected a boolean")

def jobj (cls : String) (fields : List (String × Value)) : Value := .jobj cls fields

def jfield (o : Value) (name : String) : Run Value :=
  match o with
  | .jobj _ fs => pure (((fs.find? (fun (n, _) => n == name)).map (fun (_, v) => v)).getD Value.nil)
  | o => .error (.type s!"field access on a non-object: {name} {repr o}")

def jget? (o : Value) (name : String) : Option Value :=
  match o with
  | .jobj _ fs => (fs.find? (fun (n, _) => n == name)).map (fun (_, v) => v)
  | _ => none

def jarrayLength (a : Value) : Run Value :=
  match a with
  | .jarray xs => pure (.long xs.length)
  | _ => .error (.type "array length")

def jarrayGet (a i : Value) : Run Value :=
  match a, i with
  | .jarray xs, .long n =>
      if n < 0 || n >= (xs.length : Int) then .error (.bounds "array index") else pure (xs.getD n.toNat Value.nil)
  | o, idx =>
      dbg_trace s!"jarrayGet failed: {repr o} / {repr idx}"
      .error (.type "array get")

def jarraySet (a i v : Value) : Run Value :=
  match a, i with
  | .jarray xs, .long n =>
      if n < 0 || n >= (xs.length : Int) then .error (.bounds "array set") else pure (.jarray (xs.set n.toNat v))
  | _, _ => .error (.type "array set")

def jarrayNew (n : Nat) : Value := .jarray (List.replicate n Value.nil)

def jarrayFrom (xs : List Value) : Value := .jarray xs

def jarrayClone (a : Value) : Run Value :=
  match a with
  | .jarray _ => pure a
  | _ => .error (.type "array clone")

def i32U (n : Int) : UInt32 := UInt32.ofNat (n % 4294967296).toNat

def u32I (u : UInt32) : Int :=
  let n := u.toNat
  if n ≥ 2147483648 then (n : Int) - 4294967296 else (n : Int)

def i32 (n : Int) : Int := u32I (i32U n)

def stringIndexOf (s sub : String) : Int :=
  if sub.isEmpty then 0
  else
    match s.splitOn sub with
    | [] => -1
    | h :: t => if t.isEmpty then -1 else (h.length : Int)

def strSubstring (s : String) (start stop : Option Int) : String :=
  let lo := match start with | some n => n.toNat | none => 0
  let len := s.length
  let hi := match stop with
    | some n => if n < 0 then len else min n.toNat len
    | none => len
  ((s.drop lo).take (hi - lo)).toString

def rotl32 (x : UInt32) (n : Nat) : UInt32 :=
  (x <<< UInt32.ofNat n) ||| (x >>> UInt32.ofNat (32 - n))

def m3MixK1 (k : UInt32) : UInt32 :=
  let k := k * (0xcc9e2d51 : UInt32)
  let k := rotl32 k 15
  k * (0x1b873593 : UInt32)

def m3MixH1 (h k : UInt32) : UInt32 :=
  let h := h ^^^ k
  let h := rotl32 h 13
  h * 5 + (0xe6546b64 : UInt32)

def m3Fmix (h : UInt32) (len : Nat) : UInt32 :=
  let h := h ^^^ UInt32.ofNat len
  let h := h ^^^ (h >>> 16)
  let h := h * (0x85ebca6b : UInt32)
  let h := h ^^^ (h >>> 13)
  let h := h * (0xc2b2ae35 : UInt32)
  h ^^^ (h >>> 16)

def utf16Char (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x10000 then [n]
  else
    let n' := n - 0x10000
    [0xD800 + n' / 0x400, 0xDC00 + n' % 0x400]

def utf16Units (s : String) : List Nat :=
  s.toList.foldr (fun c acc => utf16Char c ++ acc) []

def murmurHashInt (input : Int) : Int :=
  if input == 0 then 0
  else
    let k := m3MixK1 (i32U input)
    let h := m3MixH1 0 k
    u32I (m3Fmix h 4)

def murmurHashUnencodedChars (s : String) : Int :=
  let units := utf16Units s
  let rec pairs (h : UInt32) : List Nat → UInt32
    | a :: b :: rest =>
        pairs (m3MixH1 h (m3MixK1 (UInt32.ofNat a ||| (UInt32.ofNat b <<< 16)))) rest
    | [a] => h ^^^ m3MixK1 (UInt32.ofNat a)
    | [] => h
  u32I (m3Fmix (pairs 0 units) (2 * units.length))

def murmurHashIntV : Value → Run Value
  | .long n => pure (.long (murmurHashInt n))
  | _ => .error (.type "Murmur3.hashInt")

def murmurHashUnencodedCharsV : Value → Run Value
  | .str s => pure (.long (murmurHashUnencodedChars s))
  | _ => .error (.type "Murmur3.hashUnencodedChars")

def stringHash (s : String) : Int :=
  s.toList.foldl (fun h c => i32 (31 * h + c.toNat)) 0

def i64U (n : Int) : UInt64 := UInt64.ofNat (n % 18446744073709551616).toNat

def longHash (n : Int) : Int :=
  let u := i64U n
  let lo := UInt32.ofNat (u.toNat % 4294967296)
  let hi := UInt32.ofNat (u.toNat / 4294967296)
  u32I (lo ^^^ hi)

def isInstance (v : Value) (ty : String) : Run Bool :=
  match ty with
  | "java.lang.Object" => pure true
  | "java.lang.Number" =>
      pure (match v with | .long _ => true | .double _ => true | _ => false)
  | "java.lang.Long" | "java.lang.Integer" | "java.lang.Short" | "java.lang.Byte" =>
      pure (match v with | .long _ => true | _ => false)
  | "java.lang.Double" | "java.lang.Float" => pure (match v with | .double _ => true | _ => false)
  | "java.lang.String" => pure (match v with | .str _ => true | _ => false)
  | "java.lang.Boolean" => pure (match v with | .bool _ => true | _ => false)
  | "clojure.lang.Symbol" =>
      pure (match v with | .sym _ | .jobj "clojure.lang.Symbol" _ => true | _ => false)
  | "clojure.lang.Keyword" =>
      pure (match v with | .kw _ | .jobj "clojure.lang.Keyword" _ => true | _ => false)
  | "clojure.lang.IPersistentCollection" | "clojure.lang.Seqable"
  | "java.lang.Iterable" | "java.util.Collection" | "clojure.lang.Counted" =>
      pure (match v with | .vec _ | .lst _ | .setv _ | .mapv _ => true | _ => false)
  | "clojure.lang.ASeq" => pure (match v with | .lst _ => true | _ => false)
  | "java.lang.CharSequence" => pure (match v with | .str _ => true | _ => false)
  | "java.util.Map" => pure (match v with | .mapv _ => true | _ => false)
  | "clojure.lang.ISeq" | "clojure.lang.IPersistentList" =>
      pure (match v with | .lst _ => true | _ => false)
  | "clojure.lang.IPersistentVector" =>
      pure (match v with | .vec _ => true | .jobj "clojure.lang.PersistentVector" _ => true | _ => false)
  | "clojure.lang.IPersistentMap" =>
      pure (match v with | .mapv _ => true | _ => false)
  | "clojure.lang.IPersistentSet" =>
      pure (match v with | .setv _ => true | _ => false)
  | "clojure.lang.Compiler.LiteralExpr" =>
      pure (match v with
        | .jobj cls _ => cls.endsWith "NumberExpr" || cls.endsWith "StringExpr"
            || cls.endsWith "BooleanExpr" || cls.endsWith "NilExpr"
            || cls.endsWith "KeywordExpr" || cls.endsWith "ConstantExpr"
        | _ => false)
  | "clojure.lang.BigInt" | "java.math.BigInteger" => pure false
  | _ =>
      match v with
      | .jobj cls _ => pure (cls == ty)
      | .jarray _ => pure (ty.endsWith "[]" || ty == "java.lang.Object")
      | _ => pure false

/-- Split a compact `.sym` string into a name and optional namespace. `foo/bar` becomes
`("bar", some "foo")`; `clojure.core//` becomes `("/", some "clojure.core")`; a name without a
slash stays unqualified. -/
def symbolComponents (s : String) : String × Option String :=
  if s.endsWith "//" then
    ( "/", some (String.ofList (s.toList.reverse.drop 2).reverse))
  else
    match s.splitOn "/" with
    | [ns, name] => if ns.isEmpty || name.isEmpty then (s, none) else (name, some ns)
    | _ => (s, none)

def symbolField (v : Value) (name : String) : Value :=
  match v with
  | .sym s =>
      let (n, ns) := symbolComponents s
      if name == "name" then .str n
      else if name == "ns" then match ns with | some x => .str x | none => .nil
      else .nil
  | .jobj "clojure.lang.Symbol" fs =>
      match (fs.find? (fun (n, _) => n == name)).map (fun (_, v) => v) with
      | some x => x
      | none => .nil
  | _ => .nil

def classNameV : Value → Value
  | .jobj "java.lang.Class" fs =>
      match (fs.find? (fun (n, _) => n == "name")).map (fun (_, v) => v) with
      | some (Value.str s) => .str s
      | _ => .str "java.lang.Class"
  | .str s => .str s
  | _ => .str ""

def classOfV : Value → Value
  | .nil => .str "nil"
  | .bool _ => .str "java.lang.Boolean"
  | .long _ => .str "java.lang.Long"
  | .double _ => .str "java.lang.Double"
  | .str _ => .str "java.lang.String"
  | .kw _ => .str "clojure.lang.Keyword"
  | .sym _ => .str "clojure.lang.Symbol"
  | .vec _ => .str "clojure.lang.PersistentVector"
  | .lst _ => .str "clojure.lang.PersistentList"
  | .setv _ => .str "clojure.lang.PersistentHashSet"
  | .mapv _ => .str "clojure.lang.PersistentArrayMap"
  | .jobj cls _ => .str cls
  | .jarray _ => .str "java.lang.Object[]"
  | .closure _ _ => .str "clojure.lang.AFunction"

def jset (o : Value) (name : String) (v : Value) : Run Value :=
  match o with
  | .jobj cls fs =>
      match fs.findIdx? (fun (n, _) => n == name) with
      | some i => pure (.jobj cls (fs.set i (name, v)))
      | none => pure (.jobj cls (fs ++ [(name, v)]))
  | _ => .error (.type "field assignment on a non-object")

def external (what : String) : Run α := .error (.external what)

def externalV (what : String) : Run Value := .error (.external what)

/-! ## Numbers -/

def longMin : Int := -9223372036854775808
def longMax : Int := 9223372036854775807

def asLong : Value → Run Int
  | .long n => pure n
  | v => .error (.type s!"expected a long, got {repr v}")

def asLongAt (what : String) : Value → Run Int
  | .long n => pure n
  | v => .error (.type s!"{what}: expected long, got {repr v}")

def checked (what : String) (n : Int) : Run Value :=
  if n < longMin || n > longMax then .error (.overflow what) else pure (.long n)

def intAdd (a b : Value) : Run Value := do
  let x ← asLongAt s!"intAdd({repr a},{repr b})" a
  let y ← asLongAt s!"intAdd({repr a},{repr b})" b
  pure (.long (i32 (x + y)))
def intSub (a b : Value) : Run Value := do
  let x ← asLongAt "intSub" a
  let y ← asLongAt "intSub" b
  pure (.long (i32 (x - y)))
def intMul (a b : Value) : Run Value := do
  let x ← asLongAt "intMul" a
  let y ← asLongAt "intMul" b
  pure (.long (i32 (x * y)))
def intXor (a b : Value) : Run Value := do
  let x ← asLong a
  let y ← asLong b
  pure (.long (u32I (i32U x ^^^ i32U y)))
def intAnd (a b : Value) : Run Value := do
  let x ← asLong a
  let y ← asLong b
  pure (.long (u32I (i32U x &&& i32U y)))
def intOr (a b : Value) : Run Value := do
  let x ← asLong a
  let y ← asLong b
  pure (.long (u32I (i32U x ||| i32U y)))
def intShl (a b : Value) : Run Value := do
  let x ← asLong a
  let y ← asLong b
  pure (.long (i32 (Int.shiftLeft x (y.toNat % 32))))
def intShr (a b : Value) : Run Value := do
  let x ← asLong a
  let y ← asLong b
  pure (.long (i32 (Int.shiftRight x (y.toNat % 32))))
def intUshr (a b : Value) : Run Value := do
  let x ← asLong a
  let y ← asLong b
  pure (.long (u32I (UInt32.shiftRight (i32U x) (UInt32.ofNat (y.toNat % 32)))))
/-- `(< x y z ...)` (core.clj's variadic comparisons): each adjacent pair, false at the first
that fails; one argument is true. -/
def cmpChain (f : Value → Value → Run Value) : List Value → Run Value
  | x :: y :: rest => do
    match ← f x y with
    | .bool true => cmpChain f (y :: rest)
    | r => pure r
  | _ => pure (.bool true)

def minV (a b : Value) : Run Value := do
  let x ← asLongAt "minV" a
  let y ← asLongAt "minV" b
  pure (.long (min x y))

def maxV (a b : Value) : Run Value := do
  let x ← asLongAt "maxV" a
  let y ← asLongAt "maxV" b
  pure (.long (max x y))

/-- Java's `%` and `/` truncate (Lean's `%` and `/` on `Int` are Euclidean): `Int.tmod`,
`Int.tdiv`. -/
def intRem (a b : Value) : Run Value := do
  let x ← match a with | .long n => pure n | v => .error (.type s!"intRem arg {repr v}")
  let y ← match b with | .long n => pure n | v => .error (.type s!"intRem arg {repr v}")
  if y == 0 then .error .divZero else pure (.long (Int.tmod x y))

def intDiv (a b : Value) : Run Value := do
  let x ← match a with | .long n => pure n | v => .error (.type s!"intDiv arg {repr v}")
  let y ← match b with | .long n => pure n | v => .error (.type s!"intDiv arg {repr v}")
  if y == 0 then .error .divZero else pure (.long (i32 (Int.tdiv x y)))

def strConcat (a b : Value) : Run Value :=
  match a, b with
  | .str x, .str y => pure (.str (x ++ y))
  | .str x, y => pure (.str (x ++ (renderValue y)))
  | x, .str y => pure (.str ((renderValue x) ++ y))
  | _, _ => .error (.type "string concatenation")
where
  renderValue : Value → String
    | .nil => "null"
    | .bool b => if b then "true" else "false"
    | .long n => toString n
    | .str s => s
    | .kw k => ":" ++ k
    | _ => "#object"


def add (a b : Value) : Run Value := do
  let x ← asLong a
  let y ← asLong b
  checked "long add" (x + y)

def minus (a b : Value) : Run Value := do
  let x ← asLong a
  let y ← asLong b
  checked "long subtract" (x - y)

def multiply (a b : Value) : Run Value := do
  let x ← asLong a
  let y ← asLong b
  checked "long multiply" (x * y)

def inc (a : Value) : Run Value := add a (.long 1)
def dec (a : Value) : Run Value := minus a (.long 1)

def lt (a b : Value) : Run Value := do
  let x ← asLongAt "lt" a
  let y ← asLongAt "lt" b
  pure (.bool (x < y))
def gt (a b : Value) : Run Value := do
  let x ← asLongAt "gt" a
  let y ← asLongAt "gt" b
  pure (.bool (x > y))
def lte (a b : Value) : Run Value := do
  let x ← asLongAt "lte" a
  let y ← asLongAt "lte" b
  pure (.bool (x ≤ y))
def gte (a b : Value) : Run Value := do
  let x ← asLongAt "gte" a
  let y ← asLongAt "gte" b
  pure (.bool (x ≥ y))

/-- A real Clojure `MapEntry` (translated fields `_key`/`_val`) behaves as a two-element
vector. `mapEntryPair?` accepts both representations. -/
def mapEntryPair? : Value → Option (Value × Value)
  | .vec [k, v] => some (k, v)
  | .lst [k, v] => some (k, v)
  | .jobj "clojure.lang.MapEntry" fs =>
      match fs.find? (fun (n, _) => n == "_key"),
            fs.find? (fun (n, _) => n == "_val") with
      | some (_, k), some (_, v) => some (k, v)
      | _, _ => none
  | _ => none

def mapEntryValue (k v : Value) : Value :=
  .jobj "clojure.lang.MapEntry" [("_key", k), ("_val", v)]

def pairUp : List Value → List (Value × Value)
  | k :: v :: rest => (k, v) :: pairUp rest
  | _ => []

def flattenPairs (xs : List (Value × Value)) : List Value :=
  xs.foldr (fun (k, v) acc => k :: v :: acc) []

def pamPairsFs (fs : List (String × Value)) : Option (List (Value × Value)) :=
  match fs.find? (fun (n, _) => n == "array") with
  | some (_, .jarray xs) => some (pairUp xs)
  | _ => none

def pamPairs? : Value → Option (List (Value × Value))
  | .jobj "clojure.lang.PersistentArrayMap" fs => pamPairsFs fs
  | _ => none

/-- Rebuild a map after an update, preserving whether it is a native map or a translated
`PersistentArrayMap` object. -/
def withMapPairs (orig : Value) (xs : List (Value × Value)) : Value :=
  match orig with
  | .mapv _ => .mapv xs
  | .jobj cls fs =>
      match fs.findIdx? (fun (n, _) => n == "array") with
      | some i => .jobj cls (fs.set i ("array", .jarray (flattenPairs xs)))
      | none => .jobj cls (fs ++ [("array", .jarray (flattenPairs xs))])
  | _ => .mapv xs

def murmurHashLong (input : Int) : Int :=
  if input == 0 then 0
  else
    let u := i64U input
    let low := UInt32.ofNat (u.toNat % 4294967296)
    let high := UInt32.ofNat (u.toNat / 4294967296)
    let h := m3MixH1 0 (m3MixK1 low)
    let h := m3MixH1 h (m3MixK1 high)
    u32I (m3Fmix h 8)

def doubleHash (f : Float) : Int :=
  if f == 0.0 then 0
  else
    let bits := f.toBits
    let lo := UInt32.ofNat (bits.toNat % 4294967296)
    let hi := UInt32.ofNat (bits.toNat / 4294967296)
    u32I (lo ^^^ hi)

def hashCombine (seed hash : Int) : Int :=
  let s := i32U seed
  let h := i32U hash
  u32I (s ^^^ (h + (0x9e3779b9 : UInt32) + (s <<< 6) + i32U (i32 seed >>> 2)))

/-- Split `ns/name` using `List` operations so the function reduces in the kernel. -/
def symbolParts (s : String) : Option String × String :=
  let cs := s.toList
  match cs.findIdx? (fun c => c == '/') with
  | some i => (some (String.ofList (cs.take i)), String.ofList (cs.drop (i + 1)))
  | none => (none, s)

/-- `Symbol.hasheq`: combine the Murmur hash of the name with the Java hash of the namespace. -/
def symbolHash (s : String) : Int :=
  let p := symbolParts s
  let nsHash := match p.1 with | some ns => stringHash ns | none => 0
  hashCombine (murmurHashUnencodedChars p.2) nsHash

def keywordHash (k : String) : Int := i32 (symbolHash k + 0x9e3779b9)

def mixCollHash (hash : Int) (count : Nat) : Int :=
  let h := m3MixH1 0 (m3MixK1 (i32U hash))
  u32I (m3Fmix h count)

def hashOrdered (hs : List Int) : Int :=
  let h := hs.foldl (fun h x => i32 (31 * h + x)) 1
  mixCollHash h hs.length

def hashUnordered (hs : List Int) : Int :=
  let h := hs.foldl (fun h x => i32 (h + x)) 0
  mixCollHash h hs.length

def hasheqFuel : Nat → Value → Int
  | 0, _ => 0
  | n + 1, v =>
      match v with
      | .nil => 0
      | .long x => murmurHashLong x
      | .double f => doubleHash f
      | .str s => murmurHashInt (stringHash s)
      | .bool b => if b then 1231 else 1237
      | .kw k => keywordHash k
      | .sym s => symbolHash s
      | .vec xs => hashOrdered (xs.map (hasheqFuel n))
      | .lst xs => hashOrdered (xs.map (hasheqFuel n))
      | .setv xs => hashUnordered (xs.map (hasheqFuel n))
      | .mapv xs =>
          hashUnordered (xs.map (fun (k, v) => hashOrdered [hasheqFuel n k, hasheqFuel n v]))
      | .jobj "clojure.lang.MapEntry" fs =>
          match mapEntryPair? (.jobj "clojure.lang.MapEntry" fs) with
          | some (k, v) => hashOrdered [hasheqFuel n k, hasheqFuel n v]
          | none => 0
      | .jobj "clojure.lang.PersistentArrayMap" fs =>
          match pamPairsFs fs with
          | some xs =>
              hashUnordered (xs.map (fun (k, v) => hashOrdered [hasheqFuel n k, hasheqFuel n v]))
          | none => 0
      | _ => 0

/-- Clojure `hash` (`clojure.lang.Util.hasheq`). -/
def hashV (v : Value) : Value := .long (hasheqFuel 1000000 v)

/-! ## Equality

Clojure's `=`: numbers of different kinds are not equal (`(= 1 1.0)` is false), sequential
collections compare elementwise across vector/list, sets and maps compare by membership. This
is the subset the first slice observes. -/

def fieldStr? (fs : List (String × Value)) (name : String) : Option String :=
  match fs.find? (fun (k, _) => k == name) with
  | some (_, .str v) => some v
  | _ => none

def symbolNameOf : Value → Option String
  | .jobj "clojure.lang.Symbol" fs => fieldStr? fs "name"
  | .sym s => some s
  | _ => none

def namespaceNameOf : Value → Option String
  | .jobj "clojure.lang.Namespace" fs =>
      match fs.find? (fun (k, _) => k == "name") with
      | some (_, v) => symbolNameOf v
      | none => none
  | _ => none

/-- Clojure `Var` equality is reference equality. Interned Vars are uniquely identified by
their namespace and symbol, so compare that shallow key instead of descending into the Var's
root. Structural comparison of roots can reach analyzed function expressions and cycle. -/
def varIdKey? : Value → Option String
  | .jobj "clojure.lang.Var" fs =>
      match fs.find? (fun (k, _) => k == "ns"), fs.find? (fun (k, _) => k == "sym") with
      | some (_, ns), some (_, sym) =>
          match namespaceNameOf ns, symbolNameOf sym with
          | some a, some b => some (a ++ "/" ++ b)
          | _, _ => none
      | _, _ => none
  | _ => none

/-- Fueled equality. Clojure equality can compare nested collections, so a small fuel counter
keeps the definition total and computable in the kernel (and therefore usable by proofs). -/
def equivFuel : Nat → Value → Value → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
      match a, b with
      | .nil, .nil => true
      | .bool x, .bool y => x == y
      | .long x, .long y => x == y
      | .double x, .double y => x == y
      | .str x, .str y => x == y
      | .kw x, .kw y => x == y
      | .sym x, .sym y => x == y
      | .vec xs, .vec ys => xs.length == ys.length && (xs.zip ys).all (fun (x, y) => equivFuel n x y)
      | .vec xs, .lst ys => xs.length == ys.length && (xs.zip ys).all (fun (x, y) => equivFuel n x y)
      | .lst xs, .vec ys => xs.length == ys.length && (xs.zip ys).all (fun (x, y) => equivFuel n x y)
      | .lst xs, .lst ys => xs.length == ys.length && (xs.zip ys).all (fun (x, y) => equivFuel n x y)
      | .setv xs, .setv ys =>
          xs.length == ys.length &&
            xs.all (fun x => ys.any (fun y => equivFuel n x y))
      | .mapv xs, .mapv ys =>
          xs.length == ys.length && xs.all (fun (k, v) =>
            match ys.find? (fun (k', _) => equivFuel n k k') with
            | some (_, v') => equivFuel n v v'
            | none => false)
      | .closure x ex, .closure y ey =>
          x == y && ex.length == ey.length && (ex.zip ey).all (fun (a, b) => equivFuel n a b)
      | .jobj "clojure.lang.Var" _, .jobj "clojure.lang.Var" _ =>
          match varIdKey? a, varIdKey? b with
          | some x, some y => x == y
          | _, _ => false
      | .sym x, .jobj "clojure.lang.Symbol" fs =>
          match fs.find? (fun (n, _) => n == "ns"),
                fs.find? (fun (n, _) => n == "name") with
          | some (_, .nil), some (_, .str y) => x == y
          | _, _ => false
      | .jobj "clojure.lang.Symbol" fs, .jobj "clojure.lang.Symbol" gs =>
          let nameOf (xs : List (String × Value)) : Option String :=
            match xs.find? (fun (n, _) => n == "name") with
            | some (_, .str s) => some s
            | some (_, .sym s) => some s
            | _ => none
          let nsOf (xs : List (String × Value)) : Option (Option String) :=
            match xs.find? (fun (n, _) => n == "ns") with
            | some (_, .nil) => some none
            | some (_, .str s) => some (some s)
            | some (_, .sym s) => some (some s)
            | some (_, .jobj "clojure.lang.Symbol" nfs) => (nameOf nfs).map some
            | _ => none
          match nsOf fs, nameOf fs, nsOf gs, nameOf gs with
          | some a, some b, some c, some d => a == c && b == d
          | _, _, _, _ => false
      | .jobj "clojure.lang.Symbol" fs, .sym x =>
          match fs.find? (fun (n, _) => n == "ns"),
                fs.find? (fun (n, _) => n == "name") with
          | some (_, .nil), some (_, .str y) => x == y
          | _, _ => false
      | .jobj "clojure.lang.MapEntry" fs, .vec ys =>
          match mapEntryPair? (.jobj "clojure.lang.MapEntry" fs) with
          | some (k, v) =>
              match ys with
              | [a, b] => equivFuel n k a && equivFuel n v b
              | _ => false
          | none => false
      | .vec xs, .jobj "clojure.lang.MapEntry" fs =>
          match mapEntryPair? (.jobj "clojure.lang.MapEntry" fs) with
          | some (k, v) =>
              match xs with
              | [a, b] => equivFuel n a k && equivFuel n b v
              | _ => false
          | none => false
      | .jobj "clojure.lang.MapEntry" fs, .lst ys =>
          match mapEntryPair? (.jobj "clojure.lang.MapEntry" fs) with
          | some (k, v) =>
              match ys with
              | [a, b] => equivFuel n k a && equivFuel n v b
              | _ => false
          | none => false
      | .lst xs, .jobj "clojure.lang.MapEntry" fs =>
          match mapEntryPair? (.jobj "clojure.lang.MapEntry" fs) with
          | some (k, v) =>
              match xs with
              | [a, b] => equivFuel n a k && equivFuel n b v
              | _ => false
          | none => false
      | .jobj "clojure.lang.PersistentArrayMap" fs, .jobj "clojure.lang.PersistentArrayMap" gs =>
          match pamPairsFs fs, pamPairsFs gs with
          | some xs, some ys =>
              xs.length == ys.length && xs.all (fun (k, v) =>
                match ys.find? (fun (k', _) => equivFuel n k k') with
                | some (_, v') => equivFuel n v v'
                | none => false)
          | _, _ => false
      | .mapv xs, .jobj "clojure.lang.PersistentArrayMap" fs =>
          match pamPairsFs fs with
          | some ys =>
              xs.length == ys.length && xs.all (fun (k, v) =>
                match ys.find? (fun (k', _) => equivFuel n k k') with
                | some (_, v') => equivFuel n v v'
                | none => false)
          | none => false
      | .jobj "clojure.lang.PersistentArrayMap" fs, .mapv ys =>
          match pamPairsFs fs with
          | some xs =>
              xs.length == ys.length && xs.all (fun (k, v) =>
                match ys.find? (fun (k', _) => equivFuel n k k') with
                | some (_, v') => equivFuel n v v'
                | none => false)
          | none => false
      | .jobj c xs, .jobj d ys =>
          c == d && xs.length == ys.length &&
          (xs.zip ys).all (fun ((n1, v1), (n2, v2)) => n1 == n2 && equivFuel n v1 v2)
      | _, _ => false

/-- Clojure `=`. -/
def equiv (a b : Value) : Bool := equivFuel 1000000 a b

def equivV (a b : Value) : Run Value := pure (.bool (equiv a b))

def vectorIndex (v i : Value) (default : Option Value) : Run Value :=
  match v, i with
  | .jobj "clojure.lang.MapEntry" fs, .long n =>
      match mapEntryPair? (.jobj "clojure.lang.MapEntry" fs) with
      | some (k, v) =>
          if n == 0 then pure k
          else if n == 1 then pure v
          else
            match default with
            | some d => pure d
            | none => .error (.bounds "vector nth")
      | none => .error (.type "MapEntry without key/val")
  | .jobj _ _, .long n =>
      match jget? v "cnt", jget? v "tail" with
      | some (.long cnt), some (.jarray xs) =>
          if n < 0 || n >= cnt then
            match default with | some d => pure d | none => .error (.bounds "vector nth")
          else if cnt <= 32 then
            pure (xs.getD n.toNat Value.nil)
          else
            .error (.external "vector nth beyond the tail (trie path not modelled yet)")
      | _, _ => .error (.type "vector without cnt/tail")
  | .vec xs, .long n =>
      if n < 0 || n >= (xs.length : Int) then
        match default with | some d => pure d | none => .error (.bounds "vector nth")
      else pure (xs.getD n.toNat Value.nil)
  | .lst xs, .long n =>
      if n < 0 || n >= (xs.length : Int) then
        match default with | some d => pure d | none => .error (.bounds "vector nth")
      else pure (xs.getD n.toNat Value.nil)
  | .jarray xs, .long n =>
      if n < 0 || n >= (xs.length : Int) then
        match default with | some d => pure d | none => .error (.bounds "vector nth")
      else pure (xs.getD n.toNat Value.nil)
  | _, i => .error (.type s!"vector nth index {repr i}")

def vectorNthV (v i : Value) : Run Value := vectorIndex v i none
def vectorNthD (v i default : Value) : Run Value := vectorIndex v i (some default)

def pamIndexOf (m key : Value) : Run Value :=
  match m with
  | .jobj _ fs =>
      match fs.find? (fun (n, _) => n == "array") with
      | some (_, .jarray xs) =>
          let rec go : Nat → List Value → Run Value
            | i, k :: _v :: rest =>
                if equiv k key then pure (.long i) else go (i + 2) rest
            | _, _ => pure (.long (-1))
          go 0 xs
      | _ => .error (.type "PersistentArrayMap without array")
  | _ => .error (.type "PersistentArrayMap indexOf")

def arraycopy (src : Value) (sp : Int) (dst : Value) (dp : Int) (len : Int) : Run Value :=
  match src, dst with
  | .jarray xs, .jarray ys =>
      let n := len.toNat
      let srcPart := (xs.drop sp.toNat).take n
      let before := ys.take dp.toNat
      let after := ys.drop (dp.toNat + n)
      pure (.jarray (before ++ srcPart ++ after))
  | _, _ => .error (.type "System.arraycopy")


def identicalV (a b : Value) : Bool :=
  match a, b with
  | .nil, .nil => true
  | .str x, .str y => x == y
  | .long x, .long y => x == y
  | .bool x, .bool y => x == y
  | .double x, .double y => x == y
  | .kw x, .kw y => x == y
  | .jobj c xs, .jobj d ys => c == d && xs.length == ys.length && (xs.zip ys).all (fun ((n1, v1), (n2, v2)) => n1 == n2 && equiv v1 v2)
  | .sym x, .sym y => x == y
  | .vec _, .vec _ => equiv a b
  | .lst _, .lst _ => equiv a b
  | .setv _, .setv _ => equiv a b
  | .mapv _, .mapv _ => equiv a b
  | .closure x _, .closure y _ => x == y
  | _, _ => false


/-! ## Sequences and collections -/

def charValue' (n : Nat) : Value :=
  .jobj "java.lang.Character" [("value", .long (n : Int))]

def seqList : Value → Run (List Value)
  | .nil => pure []
  | .vec xs => pure xs
  | .lst xs => pure xs
  | .setv xs => pure xs
  | .mapv xs => pure (xs.map (fun (k, v) => mapEntryValue k v))
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs => pure (xs.map (fun (k, v) => mapEntryValue k v))
      | none => .error (.type "PersistentArrayMap seq")
  | .jobj "clojure.lang.MapEntry" fs =>
      match mapEntryPair? (.jobj "clojure.lang.MapEntry" fs) with
      | some (k, v) => pure [k, v]
      | none => .error (.type "MapEntry seq")
  | .jarray xs => pure xs
  | .str s => pure ((utf16Units s).map (fun u => charValue' u))
  | _ => .error (.type "expected a sequential collection")

def countV : Value → Run Value
  | .nil => pure (.long 0)
  | .vec xs => pure (.long xs.length)
  | .lst xs => pure (.long xs.length)
  | .setv xs => pure (.long xs.length)
  | .mapv xs => pure (.long xs.length)
  | .jarray xs => pure (.long xs.length)
  | .str s => pure (.long (utf16Units s).length)
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs => pure (.long xs.length)
      | none => .error (.type "PersistentArrayMap count")
  | .jobj "clojure.lang.MapEntry" _ => pure (.long 2)
  | _ => .error (.type "count")

/-- Fuel-indexed count for Java collection objects.  The bound is a fixed large constant so
the function is a total, kernel-reducible definition; persistent lists are counted without
trusting an opaque partial recursion. -/
def javaCountVFuel : Nat → Value → Run Value
  | 0, _ => .error (.type "RT.count fuel")
  | n + 1, .jobj cls fs =>
      if cls == "clojure.lang.PersistentList" then
        match fs.find? (fun (p, _) => p == "_count") with
        | some (_, v) => pure v
        | none => .error (.type "PersistentList without _count")
      else if cls == "clojure.lang.Cons" then do
        let more := ((fs.find? (fun (p, _) => p == "_more")).map (fun (_, v) => v)).getD Value.nil
        let n' ← javaCountVFuel n more
        let i ← asLong n'
        pure (.long (i + 1))
      else if cls == "clojure.lang.PersistentList.EmptyList" then
        pure (.long 0)
      else .error (.type s!"RT.count on {cls}")
  | _n + 1, v => countV v

def javaCountV (v : Value) : Run Value := javaCountVFuel 1000000 v

def firstV : Value → Run Value
  | .nil => pure .nil
  | .vec [] => pure .nil
  | .vec (x :: _) => pure x
  | .lst [] => pure .nil
  | .lst (x :: _) => pure x
  | .setv [] => pure .nil
  | .setv (x :: _) => pure x
  | .mapv [] => pure .nil
  | .mapv ((k, v) :: _) => pure (mapEntryValue k v)
  | .jarray (x :: _) => pure x
  | .str s =>
      match utf16Units s with
      | [] => pure .nil
      | u :: _ => pure (charValue' u)
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some ((k, v) :: _) => pure (mapEntryValue k v)
      | some [] => pure .nil
      | none => .error (.type "PersistentArrayMap first")
  | .jobj "clojure.lang.MapEntry" fs =>
      match mapEntryPair? (.jobj "clojure.lang.MapEntry" fs) with
      | some (k, _) => pure k
      | none => .error (.type "MapEntry first")
  | .jobj "clojure.lang.PersistentList" fs =>
      pure ((fs.find? (fun (n, _) => n == "_first")).map (fun (_, v) => v) |>.getD Value.nil)
  | .jobj "clojure.lang.Cons" fs =>
      pure ((fs.find? (fun (n, _) => n == "_first")).map (fun (_, v) => v) |>.getD Value.nil)
  | .jobj "clojure.lang.PersistentList.EmptyList" _ => pure .nil
  | _ => .error (.type "first")

def restV : Value → Run Value
  | .nil => pure (.lst [])
  | .vec [] => pure (.lst [])
  | .vec (_ :: xs) => pure (.lst xs)
  | .lst [] => pure (.lst [])
  | .lst (_ :: xs) => pure (.lst xs)
  | .setv [] => pure (.lst [])
  | .setv (_ :: xs) => pure (.lst xs)
  | .mapv xs => pure (.lst ((xs.drop 1).map (fun (k, v) => mapEntryValue k v)))
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs => pure (.lst ((xs.drop 1).map (fun (k, v) => mapEntryValue k v)))
      | none => .error (.type "PersistentArrayMap rest")
  | .jobj "clojure.lang.MapEntry" fs =>
      match mapEntryPair? (.jobj "clojure.lang.MapEntry" fs) with
      | some (_, v) => pure (.lst [v])
      | none => .error (.type "MapEntry rest")
  | .jarray [] => pure (.lst [])
  | .jarray (_ :: xs) => pure (.lst xs)
  | .str s =>
      match utf16Units s with
      | [] => pure (.lst [])
      | _ :: xs => pure (.lst (xs.map (fun u => charValue' u)))
  | _ => .error (.type "rest")

def nextV : Value → Run Value
  | .nil => pure .nil
  | .jobj "clojure.lang.PersistentList" fs =>
      match fs.find? (fun (n, _) => n == "_count"), fs.find? (fun (n, _) => n == "_rest") with
      | some (_, .long 1), _ => pure .nil
      | _, some (_, rest) => pure rest
      | _, _ => .error (.type "PersistentList without _rest")
  | .jobj "clojure.lang.Cons" fs =>
      match fs.find? (fun (n, _) => n == "_more") with
      | some (_, .nil) => pure .nil
      | some (_, more) => pure more
      | none => pure .nil
  | .jobj "clojure.lang.PersistentList.EmptyList" _ => pure .nil
  | .vec [] => pure .nil
  | .vec (_ :: xs) => if xs.isEmpty then pure .nil else pure (.lst xs)
  | .lst [] => pure .nil
  | .lst (_ :: xs) => if xs.isEmpty then pure .nil else pure (.lst xs)
  | .setv [] => pure .nil
  | .setv (_ :: xs) => if xs.isEmpty then pure .nil else pure (.lst xs)
  | .jarray [] => pure .nil
  | .jarray (_ :: xs) => if xs.isEmpty then pure .nil else pure (.lst xs)
  | .str s =>
      match utf16Units s with
      | [] => pure .nil
      | _ :: [] => pure .nil
      | _ :: x :: xs => pure (.lst ((x :: xs).map (fun u => charValue' u)))
  | .mapv [] => pure .nil
  | .mapv (_ :: xs) =>
      if xs.isEmpty then pure .nil else pure (.lst (xs.map (fun (k, v) => mapEntryValue k v)))
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some [] => pure .nil
      | some (_ :: xs) =>
          if xs.isEmpty then pure .nil
          else pure (.lst (xs.map (fun (k, v) => mapEntryValue k v)))
      | none => .error (.type "PersistentArrayMap next")
  | .jobj "clojure.lang.MapEntry" fs =>
      match mapEntryPair? (.jobj "clojure.lang.MapEntry" fs) with
      | some (_, v) => pure (.lst [v])
      | none => .error (.type "MapEntry next")
  | _ => .error (.type "next")

def secondV (v : Value) : Run Value := do
  let r ← restV v
  firstV r

def thirdV (v : Value) : Run Value := do
  let r ← nextV v
  secondV r

def fourthV (v : Value) : Run Value := do
  let r ← nextV v
  thirdV r

def seqV (v : Value) : Run Value := do
  let xs ← seqList v
  if xs.isEmpty then pure .nil else pure (.lst xs)

def consV (x coll : Value) : Run Value := do
  let xs ← seqList coll
  pure (.lst (x :: xs))

def conjV (coll x : Value) : Run Value :=
  match coll with
  | .nil => pure (.lst [x])
  | .vec xs => pure (.vec (xs ++ [x]))
  | .lst xs => pure (.lst (x :: xs))
  | .jarray xs => pure (.jarray (xs ++ [x]))
  | .setv xs => if xs.any (fun y => equiv x y) then pure (.setv xs) else pure (.setv (xs ++ [x]))
  | .mapv xs =>
      match mapEntryPair? x with
      | some (k, v) =>
          match xs.findIdx? (fun (k', _) => equiv k k') with
          | some i => pure (.mapv (xs.set i (k, v)))
          | none => pure (.mapv (xs ++ [(k, v)]))
      | none => .error (.type "conj on a map expects an entry")
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs, mapEntryPair? x with
      | some xs, some (k, v) =>
          match xs.findIdx? (fun (k', _) => equiv k k') with
          | some i => pure (withMapPairs coll (xs.set i (k, v)))
          | none => pure (withMapPairs coll (xs ++ [(k, v)]))
      | some _, none => .error (.type "conj on a map expects an entry")
      | none, _ => .error (.type "PersistentArrayMap conj")
  | _ => .error (.type "conj")

def countPairString (a b : Value) : Value :=
  match a, b with
  | .long x, .long y => .str (toString x ++ "/" ++ toString y)
  | _, _ => .str "?"

def instanceMethodForms : Value → List Value
  | .lst xs =>
      xs.filter (fun x => match x with
        | .lst (_ :: .vec _ :: _) => true
        | _ => false)
  | _ => []

def mapValuesV : Value → Run Value
  | .mapv xs => pure (.lst (xs.map (fun (_, v) => v)))
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs => pure (.lst (xs.map (fun (_, v) => v)))
      | none => pure (.lst [])
  | _ => pure (.lst [])

def subvecV (v start stop : Value) : Run Value := do
  let i ← Clj.asLong start
  let j ← Clj.asLong stop
  let xs := match v with
    | .vec ys => ys
    | .lst ys => ys
    | _ => []
  if i < 0 || j < i || j > (xs.length : Int) then
    .error (.bounds "subvec")
  else
    pure (.vec ((xs.drop i.toNat).take (j - i).toNat))

def mapEntrySetV : Value → Run Value
  | .mapv xs =>
      pure (.lst (xs.map (fun (k, v) =>
        .jobj "clojure.lang.MapEntry" [("_key", k), ("_val", v)])))
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs =>
          pure (.lst (xs.map (fun (k, v) =>
            .jobj "clojure.lang.MapEntry" [("_key", k), ("_val", v)])))
      | none => pure (.lst [])
  | _ => pure (.lst [])

def nthV (coll i : Value) : Run Value :=
  match coll with
  | .nil => pure .nil
  | _ => do
      let n ← asLong i
      let xs ← seqList coll
      if n < 0 || n ≥ (xs.length : Int) then .error (.bounds "nth") else pure (xs.getD n.toNat .nil)

def nthOrV (coll i default : Value) : Run Value :=
  match coll with
  | .nil => pure default
  | _ => do
      let n ← asLong i
      let xs ← seqList coll
      if n < 0 || n ≥ (xs.length : Int) then pure default else pure (xs.getD n.toNat default)

/-! ## Higher-order kernel

`call` is supplied by the generated dispatcher; it applies a function value to arguments.
No kernel body is recursive except through it (the dispatcher recurses on fuel). -/

/-- `reduce`'s loop: a step that returns a reduced value ends it, with that value unwrapped
(PersistentVector.reduce, ArraySeq.reduce, ...). -/
def reduceGo (call : Value → List Value → M Value) (f : Value) : List Value → Value → M Value
  | [], acc => pure acc
  | x :: xs, acc => do
    match ← call f [acc, x] with
    | .jobj "clojure.lang.Reduced" [("val", v)] => pure v
    | r => reduceGo call f xs r

def reduceV (call : Value → List Value → M Value) (f init coll : Value) : M Value := do
  let xs ← seqList coll
  reduceGo call f xs init

def reduce2V (call : Value → List Value → M Value) (f coll : Value) : M Value := do
  let xs ← seqList coll
  match xs with
  | [] => .error (.arity "reduce" 2)
  | x :: rest => reduceV call f x (.lst rest)

/-- `zero?`, `pos?`, `neg?` of longs (Numbers.isZero, isPos, isNeg). -/
def isZeroV : Value → Run Value
  | .long n => .ok (.bool (n == 0))
  | _ => .error (.unsupported "zero? of a number other than a long")

def isPosV : Value → Run Value
  | .long n => .ok (.bool (n > 0))
  | _ => .error (.unsupported "pos? of a number other than a long")

def isNegV : Value → Run Value
  | .long n => .ok (.bool (n < 0))
  | _ => .error (.unsupported "neg? of a number other than a long")

/-- `bit-and`, `bit-or` of longs (Numbers.and, or). -/
def ofU64 (u : UInt64) : Int :=
  let n : Int := u.toNat
  if n ≥ 9223372036854775808 then n - 18446744073709551616 else n

def bitAndV : Value → Value → Run Value
  | .long a, .long b => .ok (.long (ofU64 (i64U a &&& i64U b)))
  | _, _ => .error (.unsupported "bit-and of numbers other than longs")

def bitOrV : Value → Value → Run Value
  | .long a, .long b => .ok (.long (ofU64 (i64U a ||| i64U b)))
  | _, _ => .error (.unsupported "bit-or of numbers other than longs")

/-- `RT.longCast`, `uncheckedLongCast`: a long as it is (other numbers are not modeled). -/
def longCastV : Value → Run Value
  | .long a => .ok (.long a)
  | _ => .error (.unsupported "long cast of a number other than a long")

/-- `RT.intCast`: a long in int range (else `IllegalArgumentException`, "Value out of range"). -/
def intCastV : Value → Run Value
  | .long a => if a < -2147483648 || a > 2147483647 then
      .error (.thrown (.jobj "java.lang.IllegalArgumentException"
        [("message", .str s!"Value out of range for int: {a}"), ("data", .nil), ("cause", .nil)]))
    else .ok (.long a)
  | _ => .error (.unsupported "int cast of a number other than a long")

/-- `RT.booleanCast`: false for `nil` and `false`. -/
def booleanCastV (v : Value) : Run Value := .ok (.bool (truthy v))

/-- `(repeat n x)` (`Repeat/create n x`): `n` copies. -/
def repeatN (n x : Value) : Run Value :=
  match n with
  | .long k => .ok (.lst (List.replicate k.toNat x))
  | _ => .error (.unsupported "repeat with a count other than a long")

/-- A long wrapped to 64 bits, as Java's `long` arithmetic does. -/
def wrap64 (n : Int) : Int :=
  let m := n % 18446744073709551616
  if m ≥ 9223372036854775808 then m - 18446744073709551616 else m

/-- `quot` of longs: `Numbers.quotient` (Numbers.java 194-199; LongOps 553-555), Java's
truncating `/`; `Long.MIN_VALUE` by -1 wraps. -/
def quotV (a b : Value) : Run Value :=
  match a, b with
  | .long x, .long y => if y == 0 then .error .divZero else .ok (.long (wrap64 (Int.tdiv x y)))
  | _, _ => .error (.unsupported "quot of numbers other than longs")

/-- `rem` of longs: `Numbers.remainder` (201-206; 557-559), Java's `%`. -/
def remV (a b : Value) : Run Value :=
  match a, b with
  | .long x, .long y => if y == 0 then .error .divZero else .ok (.long (Int.tmod x y))
  | _, _ => .error (.unsupported "rem of numbers other than longs")

def mapV (call : Value → List Value → M Value) (f coll : Value) : M Value := do
  let xs ← seqList coll
  let ys ← xs.mapM (fun x => call f [x])
  pure (.lst ys)

/-- `mapv`: `map` into a vector (eager here, as `map` is). -/
def mapvV (call : Value → List Value → M Value) (f coll : Value) : M Value := do
  let xs ← seqList coll
  let ys ← xs.mapM (fun x => call f [x])
  pure (.vec ys)

def filterV (call : Value → List Value → M Value) (f coll : Value) : M Value := do
  let xs ← seqList coll
  let ys ← xs.filterM (fun x => do
    let r ← call f [x]
    pure (truthy r))
  pure (.lst ys)

def everyGo (call : Value → List Value → M Value) (f : Value) : List Value → M Bool
  | [] => pure true
  | x :: xs => do
      let r ← call f [x]
      if truthy r then everyGo call f xs else pure false

def everyV (call : Value → List Value → M Value) (f coll : Value) : M Value := do
  let xs ← seqList coll
  let b ← everyGo call f xs
  pure (.bool b)

def containsV (coll k : Value) : Run Value :=
  match coll with
  | .nil => pure (.bool false)
  | .setv xs => pure (.bool (xs.any (fun x => equiv x k)))
  | .vec xs =>
      match k with
      | .long n => pure (.bool (n >= 0 && n < (xs.length : Int)))
      | _ => pure (.bool false)
  | .mapv xs => pure (.bool (xs.any (fun (kk, _) => equiv kk k)))
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs => pure (.bool (xs.any (fun (kk, _) => equiv kk k)))
      | none => .error (.type "PersistentArrayMap contains?")
  | .jarray xs => match k with | .long n => pure (.bool (n >= 0 && n < (xs.length : Int))) | _ => pure (.bool false)
  | _ => .error (.type "contains?")

def disjV (coll k : Value) : Run Value :=
  match coll with
  | .nil => pure .nil
  | .setv xs => pure (.setv (xs.filter (fun x => !equiv x k)))
  | _ => .error (.type "disj")

def setV (coll : Value) : Run Value := do
  let xs ← seqList coll
  let out := xs.foldl (fun acc x => if acc.any (fun y => equiv x y) then acc else acc ++ [x]) []
  pure (.setv out)

def mapFind? (xs : List (Value × Value)) (k : Value) : Option Value :=
  match xs.find? (fun (k', _) => equiv k k') with
  | some (_, v) => some v
  | none => none

/-- A record's fields: its own, then `__meta` and `__extmap`. -/
def isRecordFields (fs : List (String × Value)) : Bool := fs.any (·.1 == "__extmap")

def getV (coll k : Value) : Run Value :=
  match coll with
  | .nil => pure Value.nil
  | .mapv xs => pure ((mapFind? xs k).getD Value.nil)
  | .setv xs => pure (if xs.any (fun x => equiv x k) then k else Value.nil)
  | .vec xs =>
      match k with
      | .long n => if n >= 0 && n < (xs.length : Int) then pure (xs.getD n.toNat Value.nil) else pure Value.nil
      | _ => pure Value.nil
  | .lst _ => pure Value.nil
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs => pure ((mapFind? xs k).getD Value.nil)
      | none => .error (.type "PersistentArrayMap get")
  | .jobj "clojure.lang.MapEntry" fs =>
      match mapEntryPair? (.jobj "clojure.lang.MapEntry" fs), k with
      | some (a, _), .long 0 => pure a
      | some (_, b), .long 1 => pure b
      | some _, _ => pure Value.nil
      | none, _ => .error (.type "MapEntry get")
  | .str s =>
      match k with
      | .long n =>
          let xs := utf16Units s
          if n >= 0 && n < (xs.length : Int) then pure (charValue' (xs.getD n.toNat 0)) else pure Value.nil
      | _ => pure Value.nil
  | .jarray xs =>
      match k with
      | .long n => if n >= 0 && n < (xs.length : Int) then pure (xs.getD n.toNat Value.nil) else pure Value.nil
      | _ => pure Value.nil
  | .jobj c fs =>
      -- a record (`valAt`, defrecord's ILookup): a field by its keyword, else the extmap
      if isRecordFields fs then
        match k with
        | .kw name =>
          if !name.startsWith "__" && fs.any (·.1 == name) then pure ((fs.lookup name).getD .nil)
          else match fs.lookup "__extmap" with
            | some (.mapv xs) => pure ((mapFind? xs k).getD Value.nil)
            | _ => pure Value.nil
        | _ => match fs.lookup "__extmap" with
          | some (.mapv xs) => pure ((mapFind? xs k).getD Value.nil)
          | _ => pure Value.nil
      else
        -- RT.getFrom: anything else that is not a map, set, vector, string or array
        let _ := c
        pure Value.nil
  -- RT.getFrom: a number, a keyword, a symbol, a fn: not a lookup, nil
  | _ => pure Value.nil

def getOrV (coll k default : Value) : Run Value :=
  match coll with
  | .mapv xs => pure ((mapFind? xs k).getD default)
  | .jarray xs => match k with | .long n => if n >= 0 && n < (xs.length : Int) then pure (xs.getD n.toNat default) else pure default | _ => pure default
  | .nil => pure default
  | .setv xs => pure (if xs.any (fun x => equiv x k) then k else default)
  | .vec xs =>
      match k with
      | .long n => if n >= 0 && n < (xs.length : Int) then pure (xs.getD n.toNat default) else pure default
      | _ => pure default
  | .lst _ => pure default
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs => pure ((mapFind? xs k).getD default)
      | none => .error (.type "PersistentArrayMap get")
  | .str s =>
      match k with
      | .long n =>
          let xs := utf16Units s
          if n >= 0 && n < (xs.length : Int) then pure (charValue' (xs.getD n.toNat 0)) else pure default
      | _ => pure default
  | _ => .error (.type "get")

def assocV (coll k v : Value) : Run Value :=
  match coll with
  | .nil => pure (.mapv [(k, v)])
  | .mapv xs =>
      match xs.findIdx? (fun (k', _) => equiv k k') with
      | some i => pure (.mapv (xs.set i (k, v)))
      | none => pure (.mapv (xs ++ [(k, v)]))
  | .vec xs =>
      match k with
      | .long n =>
          if n < 0 then .error (.bounds "assoc")
          else if n < (xs.length : Int) then pure (.vec (xs.set n.toNat v))
          else if n == (xs.length : Int) then pure (.vec (xs ++ [v]))
          else .error (.bounds "assoc")
      | _ => .error (.type "assoc")
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs =>
          match xs.findIdx? (fun (k', _) => equiv k k') with
          | some i => pure (withMapPairs coll (xs.set i (k, v)))
          | none => pure (withMapPairs coll (xs ++ [(k, v)]))
      | none => .error (.type "PersistentArrayMap assoc")
  | .jobj c fs =>
      -- a record (defrecord's assoc): its own field by keyword, else the extmap
      if isRecordFields fs then
        match k with
        | .kw name =>
          if name != "__meta" && name != "__extmap" && fs.any (·.1 == name) then
            pure (.jobj c (fs.map fun (f, x) => if f == name then (f, v) else (f, x)))
          else extAssoc c fs
        | _ => extAssoc c fs
      else .error (.type "assoc")
  | _ => .error (.type "assoc")
where
  extAssoc (c : String) (fs : List (String × Value)) : Run Value :=
    let ext := match fs.lookup "__extmap" with
      | some (.mapv xs) => xs
      | _ => []
    let ext' := match ext.findIdx? (fun (k', _) => equiv k k') with
      | some i => ext.set i (k, v)
      | none => ext ++ [(k, v)]
    pure (.jobj c (fs.map fun (f, x) => if f == "__extmap" then (f, .mapv ext') else (f, x)))

def dissocV (coll k : Value) : Run Value :=
  match coll with
  | .nil => pure .nil
  | .mapv xs => pure (.mapv (xs.filter (fun (k', _) => !equiv k k')))
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs => pure (withMapPairs coll (xs.filter (fun (k', _) => !equiv k k')))
      | none => .error (.type "PersistentArrayMap dissoc")
  | _ => .error (.type "dissoc")

def keysV : Value → Run Value
  | .nil => pure .nil
  | .mapv xs => pure (if xs.isEmpty then .nil else .lst (xs.map (fun (k, _) => k)))
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs => pure (if xs.isEmpty then .nil else .lst (xs.map (fun (k, _) => k)))
      | none => .error (.type "PersistentArrayMap keys")
  | _ => .error (.type "keys")

def valsV : Value → Run Value
  | .nil => pure .nil
  | .mapv xs => pure (if xs.isEmpty then .nil else .lst (xs.map (fun (_, v) => v)))
  | .jobj "clojure.lang.PersistentArrayMap" fs =>
      match pamPairsFs fs with
      | some xs => pure (if xs.isEmpty then .nil else .lst (xs.map (fun (_, v) => v)))
      | none => .error (.type "PersistentArrayMap vals")
  | _ => .error (.type "vals")

def selectKeysV (m ks : Value) : Run Value :=
  match m with
  | .nil => pure .nil
  | .mapv xs => do
      let keys ← seqList ks
      pure (.mapv (keys.filterMap (fun k => (mapFind? xs k).map (fun v => (k, v)))))
  | _ => .error (.type "select-keys")

def merge2V (a b : Value) : Run Value :=
  match a, b with
  | .nil, x => pure x
  | x, .nil => pure x
  | .mapv xs, .mapv ys =>
      pure (.mapv (ys.foldl (fun acc (k, v) =>
        match acc.findIdx? (fun (k', _) => equiv k k') with
        | some i => acc.set i (k, v)
        | none => acc ++ [(k, v)]) xs))
  | _, _ => .error (.type "merge")

def applyV (call : Value → List Value → M Value) (f : Value) (fixed : List Value) (last : Value) : M Value := do
  let xs ← seqList last
  call f (fixed ++ xs)

def reduceKvV (call : Value → List Value → M Value) (f init coll : Value) : M Value :=
  match coll with
  | .nil => pure init
  | .mapv xs => xs.foldlM (fun acc (k, v) => call f [acc, k, v]) init
  | _ => .error (.type "reduce-kv")

/-! Transients are the same value here: the slice is single-threaded, and the observable map is
what a transient builds and `persistent!` returns. -/
def transientV (v : Value) : Run Value := pure v
def persistentV (v : Value) : Run Value := pure v

def dissocAllV (coll : Value) (ks : List Value) : Run Value :=
  ks.foldlM (fun c k => dissocV c k) coll

def applyValue (f : Value) (args : List Value) : Option (Run Value) :=
  match f, args with
  | .mapv _, [k] => some (getV f k)
  | .setv _, [k] => some (getV f k)
  | .kw _, [m] => some (getV m f)
  | .vec _, [k] => some (getV f k)
  | _, _ => none

/-! ## Atoms, futures and promises

Their state is the world's (`Clj/Sched.lean`); these ask for it. -/

def atomV (v : Value) : M Value := perform (.atomNew v)

def isAtom : Value → Bool
  | .jobj "clojure.lang.Atom" _ => true
  | _ => false

/-- `deref`: an atom's value (Atom.deref); a future's or promise's, once done or delivered. -/
def derefV (x : Value) : M Value :=
  if (match x with | .jobj "clojure.lang.Ref" _ => true | _ => false) then perform (.refDeref x)
  -- a reduced value (Reduced.deref)
  else if (match x with | .jobj "clojure.lang.Reduced" _ => true | _ => false) then
    match x with
    | .jobj _ [("val", v)] => pure v
    | _ => pure .nil
  -- a volatile (Volatile.deref): its field
  else if (match x with | .jobj "clojure.lang.Volatile" [("@", _)] => true | _ => false) then
    performH (.heapGet x "val")
  else if isAtom x then do
    let r ← perform (.atomRead x)
    match r with
    | .vec [v, _] => pure v
    | _ => .error (.type "atom read")
  else performH (.await x)

/-- `swap!` (Atom.swap, Atom.java 33-46): read, apply `f`, compare-and-set against what was read,
and again until it succeeds; `fuel` bounds the retries. -/
def swapV (call : Value → List Value → M Value) (a f : Value) (args : List Value) : Nat → M Value
  | 0 => .error .fuel
  | n + 1 => do
    let r ← perform (.atomRead a)
    match r with
    | .vec [v, .long ver] =>
      let nv ← call f (v :: args)
      let ok ← perform (.atomCas a ver.toNat nv)
      if truthy ok then pure nv else swapV call a f args n
    | _ => .error (.type "atom read")

def resetV (a v : Value) : M Value := perform (.atomSet a v)

def casV (a old new : Value) : M Value := perform (.atomCasValue a old new)

def futureCallV (f : Value) : M Value := perform (.spawn f)

def promiseV : M Value := perform .promiseNew

/-! ## Java threads, interrupts, latches (world effects) -/

def threadStartV (thr : Value) : M Value := performH (.threadStart thr)
def threadJoinV (thr : Value) : M Value := performH (.threadJoin thr)
def threadAliveV (thr : Value) : M Value := performH (.threadAlive thr)
def threadInterruptV (thr : Value) : M Value := performH (.threadInterrupt thr)
def groupInterruptV (g : Value) : M Value := performH (.groupInterrupt g)
def threadInterruptedV : M Value := performH (.interruptStatus true)
def sleepV (_ms : Value) : M Value := performH .sleep
def latchAwaitV (l : Value) : M Value := performH (.latchAwait l)
def latchCountDownV (l : Value) : M Value := performH (.latchCountDown l)
def realizedV (x : Value) : M Value := performH (.pending x)
def futureCancelV (f mayInterrupt : Value) : M Value :=
  performH (.futureCancel f (match mayInterrupt with | .bool b => b | .nil => false | _ => true))

/-! ## Monitors, reduced values, iterators over collections -/

/-- `monitor-enter`, `monitor-exit` (`locking`): a heap object's monitor, or the world's for an
object off the heap -/
def monitorEnterV (x : Value) : M Value := performH (.monitorEnter x)
def monitorExitV (x : Value) : M Value := performH (.monitorExit x)

/-- `(reduced x)` (Reduced.java) and `reduced?` (RT.isReduced). -/
def reducedV (x : Value) : Run Value := .ok (.jobj "clojure.lang.Reduced" [("val", x)])
def isReducedV : Value → Run Value
  | .jobj "clojure.lang.Reduced" _ => .ok (.bool true)
  | _ => .ok (.bool false)

/-- `Runtime.availableProcessors()`: the world runs with two (a library sizing its pool by it gets
two workers). -/
def availableProcessorsV (_rt : Value) : M Value := pure (.long 2)

/-- `Runtime.getRuntime()`. -/
def runtimeV : Run Value := .ok (.jobj "java.lang.Runtime" [])

/-- `System.nanoTime()`: time is not modeled; 0. -/
def nanoTimeV : Run Value := .ok (.long 0)

/-- `Numbers.unchecked_inc(long)`: `x + 1`, wrapping at 64 bits. -/
def uncheckedIncV : Value → Run Value
  | .long n => .ok (.long (wrap64 (n + 1)))
  | v => inc v

/-- `Numbers.unchecked_int_add(int, int)`: the sum wrapped at 32 bits. -/
def uncheckedIntAddV : Value → Value → Run Value
  | .long a, .long b =>
    let m := (a + b) % 4294967296
    .ok (.long (if m ≥ 2147483648 then m - 4294967296 else m))
  | _, _ => .error (.unsupported "unchecked-add-int of numbers other than longs")

/-- `Numbers.unchecked_minus(long)` (`unchecked-negate`): `-x`, wrapping at 64 bits. -/
def uncheckedNegV : Value → Run Value
  | .long n => .ok (.long (wrap64 (-n)))
  | _ => .error (.unsupported "unchecked-negate of a number other than a long")

/-- `(list x ...)`. -/
def listOfV (xs : List Value) : Run Value := .ok (.lst xs)

/-- `with-meta`: metadata is not modeled; the value as it is. -/
def withMetaV (x _m : Value) : Run Value := .ok x

/-- `bound-fn*`: the world has no dynamic bindings, so conveying them leaves `f` as it is. -/
def boundFnV (f : Value) : Run Value := .ok f

def deliverV (p v : Value) : M Value := perform (.deliver p v)

/-! ## Refs and transactions

The transaction's state and its steps are the world's (`Clj/Sched.lean`), written from
`LockingTransaction.java`; these are `Ref`'s methods (Ref.java) and core.clj's functions. -/

def refV (v : Value) : M Value := perform (.refNew v)

def isRef : Value → Bool
  | .jobj "clojure.lang.Ref" _ => true
  | _ => false

/-- `(dosync ...)`, expanded to `LockingTransaction.runInTransaction(fn)`. -/
def txRunV (f : Value) : M Value := perform (.txRun f)

/-- `(alter r f & args)` (Ref.alter, Ref.java 169-172): `doGet`, apply, `doSet`. -/
def alterV (call : Value → List Value → M Value) (r f : Value) (args : List Value) : M Value := do
  let v ← perform (.refDeref r)
  let nv ← call f (v :: args)
  perform (.txSet r nv)

def refSetV (r v : Value) : M Value := perform (.txSet r v)

/-- `(commute r f & args)` (Ref.commute, Ref.java 165-167; `doCommute`). -/
def commuteV (call : Value → List Value → M Value) (r f : Value) (args : List Value) : M Value := do
  let v ← perform (.txCommuteInit r)
  let nv ← call f (v :: args)
  perform (.txCommuteRecord r f args nv)

/-- `(ensure r)` (core.clj 2505-2513): `touch` (`doEnsure`), then `deref`. -/
def ensureV (r : Value) : M Value := do
  let _ ← perform (.txEnsure r)
  perform (.refDeref r)

/-! ## `str` -/

def escapeStr (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\t' => "\\t"
    | '\r' => "\\r"
    | c => c.toString) ""

mutual
/-- The printed form (`pr-str`) of values the kernel can print: no doubles, functions or Java
objects. -/
def Value.prStr : Value → Option String
  | .nil => some "nil"
  | .bool b => some (if b then "true" else "false")
  | .long n => some (toString n)
  | .double _ => none
  | .str s => some ("\"" ++ escapeStr s ++ "\"")
  | .kw k => some (":" ++ k)
  | .sym s => some s
  | .vec xs => (Value.prList xs).map (fun s => "[" ++ s ++ "]")
  | .lst xs => (Value.prList xs).map (fun s => "(" ++ s ++ ")")
  | .setv xs => (Value.prList xs).map (fun s => "#{" ++ s ++ "}")
  | .mapv kvs => (Value.prPairs kvs).map (fun s => "{" ++ s ++ "}")
  | .closure _ _ => none
  | .jobj _ _ => none
  | .jarray _ => none
def Value.prList : List Value → Option String
  | [] => some ""
  | [x] => Value.prStr x
  | x :: xs => do
    let a ← Value.prStr x
    let b ← Value.prList xs
    pure (a ++ " " ++ b)
def Value.prPairs : List (Value × Value) → Option String
  | [] => some ""
  | [(k, v)] => do
    let a ← Value.prStr k
    let b ← Value.prStr v
    pure (a ++ " " ++ b)
  | (k, v) :: kvs => do
    let a ← Value.prStr k
    let b ← Value.prStr v
    let c ← Value.prPairs kvs
    pure (a ++ " " ++ b ++ ", " ++ c)
end

/-- `x.toString()` as `str` uses it (core.clj 546-560): `nil` is empty, a string itself,
collections their printed form. -/
def strOne : Value → Run String
  | .nil => .ok ""
  | .str s => .ok s
  | v => match v.prStr with
    | some s => .ok s
    | none => .error (.unsupported "str of a double, a function or a Java object")

/-- `(str x ...)`. -/
def strV (args : List Value) : Run Value := do
  let parts ← args.mapM strOne
  pure (.str (String.join parts))

/-! ## Exceptions

A thrown exception is a value: `Value.jobj` with the exception's class and its `message`,
`data` (`ExceptionInfo`) and `cause`. The runtime's own errors are thrown as the classes Java
throws them as; `Err.type` covers several (ClassCastException, IllegalArgumentException, ...),
so a `catch` of a class narrower than `RuntimeException` cannot tell whether it catches one and
says so (`unsupported`). The model's limits (`fuel`, `unsupported`, `external`) are never
caught. -/

/-- Each modeled exception class and its superclass. -/
def exceptionParents : List (String × String) :=
  [("java.lang.Exception", "java.lang.Throwable"),
   ("java.lang.Error", "java.lang.Throwable"),
   ("java.lang.AssertionError", "java.lang.Error"),
   ("java.lang.RuntimeException", "java.lang.Exception"),
   ("java.io.IOException", "java.lang.Exception"),
   ("java.lang.InterruptedException", "java.lang.Exception"),
   ("java.util.concurrent.ExecutionException", "java.lang.Exception"),
   ("java.util.concurrent.TimeoutException", "java.lang.Exception"),
   ("clojure.lang.ExceptionInfo", "java.lang.RuntimeException"),
   ("java.lang.IllegalArgumentException", "java.lang.RuntimeException"),
   ("java.lang.NumberFormatException", "java.lang.IllegalArgumentException"),
   ("clojure.lang.ArityException", "java.lang.IllegalArgumentException"),
   ("java.lang.IllegalStateException", "java.lang.RuntimeException"),
   ("java.lang.ArithmeticException", "java.lang.RuntimeException"),
   ("java.lang.ClassCastException", "java.lang.RuntimeException"),
   ("java.lang.NullPointerException", "java.lang.RuntimeException"),
   ("java.lang.UnsupportedOperationException", "java.lang.RuntimeException"),
   ("java.lang.IndexOutOfBoundsException", "java.lang.RuntimeException"),
   ("java.lang.ArrayIndexOutOfBoundsException", "java.lang.IndexOutOfBoundsException"),
   ("java.lang.StringIndexOutOfBoundsException", "java.lang.IndexOutOfBoundsException"),
   ("java.util.NoSuchElementException", "java.lang.RuntimeException"),
   ("java.util.ConcurrentModificationException", "java.lang.RuntimeException")]

/-- Class `c` is `d` or below it (at most 16 steps up). -/
def isSubclass (c d : String) : Bool :=
  go 16 c
where
  go : Nat → String → Bool
    | 0, _ => false
    | n + 1, x => x == d || match exceptionParents.lookup x with
      | some p => go n p
      | none => false

def isThrowableClass (c : String) : Bool := isSubclass c "java.lang.Throwable"

def exceptionV (cls : String) (msg : Value) : Value :=
  .jobj cls [("message", msg), ("data", .nil), ("cause", .nil)]

/-- The exception an error is thrown as: `some (cls, value, typed)`; `typed` is false for
`Err.type`, whose Java class is not known here. `none`: a limit of the model, never caught. -/
def Err.exception : Err → Option (String × Value × Bool)
  | .thrown (.jobj c fs) => some (c, .jobj c fs, true)
  | .thrown v => some ("java.lang.RuntimeException", v, true)
  | .arity f n => some ("clojure.lang.ArityException",
      exceptionV "clojure.lang.ArityException" (.str s!"Wrong number of args ({n}) passed to: {f}"), true)
  | .divZero => some ("java.lang.ArithmeticException",
      exceptionV "java.lang.ArithmeticException" (.str "Divide by zero"), true)
  | .overflow _ => some ("java.lang.ArithmeticException",
      exceptionV "java.lang.ArithmeticException" (.str "integer overflow"), true)
  | .bounds _ => some ("java.lang.IndexOutOfBoundsException",
      exceptionV "java.lang.IndexOutOfBoundsException" .nil, true)
  | .type s => some ("java.lang.RuntimeException", exceptionV "java.lang.RuntimeException" (.str s), false)
  | _ => none

/-- An error as the JVM side prints a thrown exception: `ERROR` and its class; the model's
limits and untyped errors by their own description. -/
def Err.shown (e : Err) : String :=
  match e.exception with
  | some (c, _, true) => s!"ERROR {c}"
  | _ => s!"ERROR {e.brief}"

/-- Whether `(catch cls e ...)` catches `err`: the exception, or no, or that it cannot tell. -/
def catchMatch (cls : String) (err : Err) : Option (Except Err Value) :=
  match err.exception with
  | none => none
  | some (c, v, typed) =>
    if isSubclass c cls then some (.ok v)
    else if !typed && isSubclass cls "java.lang.RuntimeException" then
      some (.error (.unsupported s!"catch {cls} of an untyped runtime error: {err.brief}"))
    else none

/-- `(try body (catch cls e handler)* (finally fin)?)`: the first catch whose class matches, then
the finally. -/
def tryV (body : M Value) (catches : List (String × (Value → M Value))) (fin : Option (M Value)) :
    M Value :=
  let handled := Prog.handle body (firstCatch catches)
  match fin with
  | some f => Prog.andThen handled f
  | none => handled
where
  firstCatch : List (String × (Value → M Value)) → Err → Option (M Value)
    | [], _ => none
    | (c, h) :: rest, e =>
      match catchMatch c e with
      | some (.ok x) => some (h x)
      | some (.error err) => some (.error err)
      | none => firstCatch rest e

/-- `p`'s value or error, as a value: the error is not raised. -/
def catchAll : Prog Value → Prog (Except Err Value)
  | .ok a => .ok (.ok a)
  | .error e => .ok (.error e)
  | .eff e k => .eff e (fun v => catchAll (k v))

/-- `(throw x)`: `x` must be a `Throwable`. -/
def throwV (x : Value) : M Value :=
  match x with
  | .jobj c _ => if isThrowableClass c then .error (.thrown x)
    else .error (.type s!"class {c} cannot be cast to class java.lang.Throwable")
  | _ => .error (.type "cannot be cast to class java.lang.Throwable")

/-- `ex-info` (core.clj 4810-4820): an `ExceptionInfo`; `data` must be a map. -/
def exInfoV (args : List Value) : Run Value :=
  let mk (msg data cause : Value) : Run Value :=
    match data with
    | .mapv _ => .ok (.jobj "clojure.lang.ExceptionInfo" [("message", msg), ("data", data), ("cause", cause)])
    | .nil => .error (.thrown (exceptionV "java.lang.IllegalArgumentException"
        (.str "Additional data must be non-nil.")))
    | _ => .error (.type "ex-info: data is not a map")
  match args with
  | [msg, data] => mk msg data .nil
  | [msg, data, cause] => mk msg data cause
  | _ => .error (.arity "clojure.core/ex-info" args.length)

def exField (f : String) (onlyInfo : Bool) (x : Value) : Run Value :=
  match x with
  | .jobj c fs =>
    if (onlyInfo && c == "clojure.lang.ExceptionInfo") || (!onlyInfo && isThrowableClass c) then
      .ok ((fs.lookup f).getD .nil)
    else .ok .nil
  | _ => .ok .nil

/-- `ex-data`, `ex-message`, `ex-cause` (core.clj 4822-4852). -/
def exDataV (x : Value) : Run Value := exField "data" true x
def exMessageV (x : Value) : Run Value := exField "message" false x
def exCauseV (x : Value) : Run Value := exField "cause" false x

/-! ## Types and protocols

A deftype's instance is `Value.jobj` of its class with its fields in order; a record's adds
`__meta` and `__extmap` (its other keys), and the runtime's map functions treat it as a map. A
reify's instance holds its methods' closures under `__reify`, keyed by interface and method. -/

/-- The classes `find-protocol-impl` (core_deftype.clj 529-544) tries for `x`, in order: its
class, superclasses, interfaces, `Object`; `nil` for nil. -/
def classChain : Value → List String
  | .nil => ["nil"]
  | .bool _ => ["java.lang.Boolean", "java.io.Serializable", "java.lang.Comparable", "java.lang.Object"]
  | .long _ => ["java.lang.Long", "java.lang.Number", "java.io.Serializable", "java.lang.Comparable", "java.lang.Object"]
  | .double _ => ["java.lang.Double", "java.lang.Number", "java.io.Serializable", "java.lang.Comparable", "java.lang.Object"]
  | .str _ => ["java.lang.String", "java.io.Serializable", "java.lang.Comparable", "java.lang.CharSequence", "java.lang.Object"]
  | .kw _ => ["clojure.lang.Keyword", "clojure.lang.IFn", "java.lang.Comparable", "clojure.lang.Named", "java.io.Serializable", "clojure.lang.IHashEq", "java.lang.Object"]
  | .sym _ => ["clojure.lang.Symbol", "clojure.lang.AFn", "clojure.lang.IObj", "java.lang.Comparable", "clojure.lang.Named", "clojure.lang.IHashEq", "clojure.lang.IFn", "java.lang.Object"]
  | .vec _ => ["clojure.lang.PersistentVector", "clojure.lang.APersistentVector", "clojure.lang.AFn",
      "clojure.lang.IObj", "clojure.lang.IEditableCollection", "clojure.lang.IReduce",
      "clojure.lang.IKVReduce", "clojure.lang.IPersistentVector", "clojure.lang.Associative",
      "clojure.lang.Sequential", "clojure.lang.IPersistentStack", "clojure.lang.Reversible",
      "clojure.lang.Indexed", "clojure.lang.IPersistentCollection", "clojure.lang.ILookup",
      "clojure.lang.Seqable", "clojure.lang.Counted", "clojure.lang.IFn", "java.util.List",
      "java.util.Collection", "java.lang.Iterable", "java.util.RandomAccess", "java.lang.Comparable",
      "java.io.Serializable", "clojure.lang.IHashEq", "java.lang.Object"]
  | .lst _ => ["clojure.lang.PersistentList", "clojure.lang.ASeq", "clojure.lang.Obj",
      "clojure.lang.IPersistentList", "clojure.lang.IReduce", "java.util.List", "clojure.lang.Counted",
      "clojure.lang.ISeq", "clojure.lang.Sequential", "clojure.lang.IPersistentCollection",
      "clojure.lang.Seqable", "java.util.Collection", "java.lang.Iterable", "java.io.Serializable",
      "clojure.lang.IHashEq", "clojure.lang.IObj", "java.lang.Object"]
  | .mapv _ => ["clojure.lang.PersistentArrayMap", "clojure.lang.APersistentMap", "clojure.lang.AFn",
      "clojure.lang.IObj", "clojure.lang.IEditableCollection", "clojure.lang.IMapIterable",
      "clojure.lang.IKVReduce", "clojure.lang.IPersistentMap", "clojure.lang.Associative",
      "clojure.lang.IPersistentCollection", "clojure.lang.ILookup", "clojure.lang.Seqable",
      "clojure.lang.Counted", "clojure.lang.IFn", "java.util.Map", "java.lang.Iterable",
      "java.io.Serializable", "clojure.lang.IHashEq", "clojure.lang.MapEquivalence", "java.lang.Object"]
  | .setv _ => ["clojure.lang.PersistentHashSet", "clojure.lang.APersistentSet", "clojure.lang.AFn",
      "clojure.lang.IObj", "clojure.lang.IEditableCollection", "clojure.lang.IPersistentSet",
      "clojure.lang.IPersistentCollection", "clojure.lang.Seqable", "clojure.lang.Counted",
      "clojure.lang.IFn", "java.util.Set", "java.util.Collection", "java.lang.Iterable",
      "java.io.Serializable", "clojure.lang.IHashEq", "java.lang.Object"]
  | .closure _ _ => ["clojure.lang.AFunction", "clojure.lang.AFn", "clojure.lang.Fn", "clojure.lang.IObj",
      "clojure.lang.IFn", "java.util.Comparator", "java.io.Serializable", "java.lang.Runnable",
      "java.util.concurrent.Callable", "java.lang.Object"]
  | .jobj c fs =>
    if isRecordFields fs then
      [c, "clojure.lang.IRecord", "clojure.lang.IHashEq", "clojure.lang.IObj", "clojure.lang.ILookup",
       "clojure.lang.IKeywordLookup", "clojure.lang.IPersistentMap", "java.util.Map",
       "java.io.Serializable", "clojure.lang.Associative", "clojure.lang.IPersistentCollection",
       "clojure.lang.Seqable", "clojure.lang.Counted", "java.lang.Iterable", "clojure.lang.IMeta",
       "java.lang.Object"]
    else [c, "java.lang.Object"]
  | .jarray _ => ["[Ljava.lang.Object;", "java.lang.Object"]

/-- `(instance? C x)`: `C` in `x`'s class chain, or above an exception's class. -/
def instanceOf (cls : String) (x : Value) : Bool :=
  match x with
  | .nil => false
  | .jobj c _ => (classChain x).contains cls || isSubclass c cls
  | _ => (classChain x).contains cls

/-- A reify's own method `key` (`interface/method`). -/
def reifyMethod (x : Value) (key : String) : Option Value :=
  match x with
  | .jobj _ fs =>
    match fs.lookup "__reify" with
    | some (.mapv ms) => (ms.find? (fun (k, _) => match k with | .str k' => k' == key | _ => false)).map (·.2)
    | _ => none
  | _ => none

/-- The class name the JVM prints for `x`. -/
def className (x : Value) : String := (classChain x).headD "java.lang.Object"

/-- A protocol method called on `args` (`-cache-protocol-fn`, core_deftype.clj 567-585): `x`'s
own method if it is a reify of the protocol's interface, else the first class in `x`'s chain
with an implementation (inline in a deftype, or by `extend`); else the error Java throws. -/
def protoDispatchWith (chain : Value → List String) (call : Value → List Value → M Value) (proto on meth : String)
    (impls : List (String × Value)) (args : List Value) : M Value :=
  match args with
  | [] => .error (.arity proto 0)
  | x :: _ =>
    match reifyMethod x (on ++ "/" ++ meth) with
    | some f => call f args
    | none =>
      match (chain x).findSome? (fun c => impls.lookup c) with
      | some f => call f args
      | none =>
        .error (.thrown (.jobj "java.lang.IllegalArgumentException"
          [("message", .str s!"No implementation of method: :{meth} of protocol: #'{proto} found for class: {if x matches .nil then "nil" else className x}"),
           ("data", .nil), ("cause", .nil)]))

def protoDispatch (call : Value → List Value → M Value) (proto on meth : String)
    (impls : List (String × Value)) (args : List Value) : M Value :=
  protoDispatchWith classChain call proto on meth impls args

/-- `(.f x)`, `(.-f x)` on a deftype or record: the field. -/
def fieldV (x : Value) (f : String) : Run Value :=
  match x with
  | .jobj _ fs =>
    match fs.lookup f with
    | some v => .ok v
    | none => .error (.unsupported s!"field or method .{f}")
  | _ => .error (.unsupported s!"field or method .{f} of a non-object")

/-- `map->R`: `R/create` (defrecord's factory): its fields from the map, the rest in
`__extmap` (nil when empty). -/
def recordCreate (cls : String) (fields : List String) (m : Value) : Run Value :=
  match m with
  | .mapv kvs =>
    let own := fields.map (fun f => (f, (mapFind? kvs (.kw f)).getD .nil))
    let rest := kvs.filter (fun (k, _) => match k with | .kw n => !fields.contains n | _ => true)
    .ok (.jobj cls (own ++ [("__meta", .nil), ("__extmap", if rest.isEmpty then .nil else .mapv rest)]))
  | .nil => .ok (.jobj cls (fields.map (fun f => (f, .nil)) ++ [("__meta", .nil), ("__extmap", .nil)]))
  | _ => .error (.type "map->record of a non-map")

/-! ## core.async (1.9.865): channels as effects -/

def chanRef (n : Nat) : Value := .jobj "clojure.core.async.impl.channels.ManyToManyChannel" [("id", .long n)]

def bufferV (kind : String) (n : Value) : Run Value :=
  match n with
  | .long k =>
    if kind == "clojure.core.async.impl.buffers.FixedBuffer" && k ≤ 0 then
      .error (.thrown (exceptionV "java.lang.AssertionError" (.str "Assert failed: fixed buffers must have size > 0")))
    else .ok (.jobj kind [("n", .long k)])
  | _ => .error (.type s!"{kind}: size is not a long")

/-- `(chan)`, `(chan buf-or-n)`, `(chan buf-or-n xform)`, `(chan buf-or-n xform ex-handler)`
(async.clj 116-131). Transducers on channels are not here yet. -/
def chanV (args : List Value) : M Value :=
  match args with
  | [] => perform (.chanNew .nil)
  | [b] => perform (.chanNew b)
  | [b, .nil] | [b, .nil, .nil] => perform (.chanNew b)
  | _ => liftRun (.error (.unsupported "chan with a transducer"))

/-- `(promise-chan)` (async.clj 133-144): a channel on a promise buffer. -/
def promiseChanV (args : List Value) : M Value :=
  match args with
  | [] | [.nil] | [.nil, .nil] =>
    perform (.chanNew (.jobj "clojure.core.async.impl.buffers.PromiseBuffer" []))
  | _ => liftRun (.error (.unsupported "promise-chan with a transducer"))

/-- `>!!` (async.clj 185-196); `nil` is refused (channels.clj 76-77). -/
def putBlockingV (c v : Value) : M Value :=
  match v with
  | .nil => liftRun (.error (.thrown (exceptionV "java.lang.IllegalArgumentException" (.str "Can't put nil on channel"))))
  | _ => perform (.chanPut c v true)

def takeBlockingV (c : Value) : M Value := perform (.chanTake c true)

/-- `offer!` (async.clj 471-476): a put that never waits; `true` or `nil`. -/
def offerV (c v : Value) : M Value :=
  match v with
  | .nil => liftRun (.error (.thrown (exceptionV "java.lang.IllegalArgumentException" (.str "Can't put nil on channel"))))
  | _ => perform (.chanPut c v false)

/-- `poll!` (async.clj 478-483). -/
def pollV (c : Value) : M Value := perform (.chanTake c false)

def closeChanV (c : Value) : M Value := perform (.chanClose c)

/-- `(alts!! ports & opts)`. -/
def altsV (ports : Value) (opts : List Value) : M Value := perform (.alts ports opts)

/-- `(thread-call f)`, `(thread-call f workload)`: the workload picks a thread pool, not modeled. -/
def threadCallV (args : List Value) : M Value :=
  match args with
  | [f] | [f, _] => perform (.threadCall f)
  | _ => liftRun (.error (.arity "clojure.core.async/thread-call" args.length))

/-! ## The heap

A heap object is referred to by `.jobj cls [("@", .long addr)]`: two references are equal
exactly when they are the same object (`identical?`). Its fields, elements and monitor live in
the world (`Clj/Sched.lean`); every access is one step. Persistent Clojure values stay values. -/

def heapRef (cls : String) (addr : Nat) : Value := .jobj cls [("@", .long addr)]

def npeV : Value := exceptionV "java.lang.NullPointerException" .nil

def heapAddr : Value → Option Nat
  | .jobj _ [("@", .long n)] => if n ≥ 0 then some n.toNat else none
  | .jobj _ [("@", .long n), ("type", _)] => if n ≥ 0 then some n.toNat else none
  | _ => none

def newObj (cls : String) (fields : List (String × Value)) : M Value := perform (.heapNew cls fields [])

/-- A deftype's instance: a heap object whose reference says it is a deftype's (`("type", nil)`
after the address), so that the runtime tells one from its own heap objects by shape. -/
def newTypeObj (cls : String) (fields : List (String × Value)) : M Value := do
  match ← perform (.heapNew cls fields []) with
  | .jobj c [("@", a)] => pure (.jobj c [("@", a), ("type", .nil)])
  | r => pure r
def getF (r : Value) (f : String) : M Value := performH (.heapGet r f)
def setF (r : Value) (f : String) (v : Value) : M Value := performH (.heapSet r f v)

/-- `(.f x)` on a deftype's instance (a heap object: its field) or a record (a value). -/
def fieldM (x : Value) (f : String) : M Value :=
  match heapAddr x with
  | some _ => getF x f
  | none => liftRun (fieldV x f)

/-- `r`'s monitor held around `p`, released whether `p` finishes or throws. -/
def locked (r : Value) (p : M Value) : M Value := do
  let _ ← performH (.monitorEnter r)
  Prog.andThen p (performH (.monitorExit r))

/-- `Volatile.reset` (Volatile.java): the new value written and returned. -/
def volatileReset (r v : Value) : M Value := do
  let _ ← setF r "val" v
  pure v

/-- `<!`, `>!`, `alts!` in a go block: the block parks; the op's callback resumes it. -/
def parkTakeV (c : Value) : M Value := perform (.parkTake c)

def parkPutV (c v : Value) : M Value :=
  match v with
  | .nil => liftRun (.error (.thrown (exceptionV "java.lang.IllegalArgumentException" (.str "Can't put nil on channel"))))
  | _ => perform (.parkPut c v)

def parkAltsV (ports : Value) (opts : List Value) : M Value := perform (.parkAlts ports opts)

/-! ## The kernel's function ids

Ids 0-52 are the kernel's; `Gen` starts at 100. A var in value position becomes `.closure id [],
which is what lets `(reduce + 0 xs)` pass `+` as a value. -/

def valueString : Value → String
  | .str s => s
  | .long n => (Char.ofNat n.toNat).toString
  | .kw k => k
  | .sym s => s
  | .bool b => if b then "true" else "false"
  | .nil => "nil"
  | _ => ""

def isPosDigitV (v : Value) : Value :=
  let s := valueString v
  .bool (match s.toList with
    | [c] => c >= '1' && c <= '9'
    | _ => false)

def stringCharAt (s : String) (i : Int) : Int :=
  let xs := utf16Units s
  if i < 0 || i >= (xs.length : Int) then -1
  else (xs.getD i.toNat 0)

def stringIndexOfChar (s : String) (ch : Int) : Int :=
  match (utf16Units s).findIdx? (fun c => c == ch.toNat) with
  | some i => (i : Int)
  | none => -1

def stringLastIndexOf (s : String) (ch : Int) : Int :=
  let xs := utf16Units s
  match xs.reverse.findIdx? (fun c => c == ch.toNat) with
  | some i => (xs.length - 1 - i : Int)
  | none => -1

def strReplaceV (s old new : Value) : Run Value :=
  pure (.str (String.intercalate (valueString new) ((valueString s).splitOn (valueString old))))

def invokeValue (f : Value) (args : Value) : Run Value := do
  let xs ← seqList args
  match applyValue f xs with
  | some r => r
  | none => .error (.external "apply on unmodeled function")

def coreAdd : Nat := 0
def coreMinus : Nat := 1
def coreMultiply : Nat := 2
def coreInc : Nat := 3
def coreDec : Nat := 4
def coreLt : Nat := 5
def coreGt : Nat := 6
def coreLte : Nat := 7
def coreGte : Nat := 8
def coreEquiv : Nat := 9
def coreCount : Nat := 10
def coreFirst : Nat := 11
def coreRest : Nat := 12
def coreNext : Nat := 13
def coreSecond : Nat := 14
def coreConj : Nat := 15
def coreNth : Nat := 16
def coreReduce : Nat := 17
def coreMap : Nat := 18
def coreFilter : Nat := 19
def coreSeq : Nat := 20
def coreCons : Nat := 21
def coreVector : Nat := 22
def coreList : Nat := 23
def coreEvery : Nat := 24
def coreContains : Nat := 25
def coreDisj : Nat := 26
def coreSet : Nat := 27
def coreGet : Nat := 28
def coreAssoc : Nat := 29
def coreDissoc : Nat := 30
def coreKeys : Nat := 31
def coreVals : Nat := 32
def coreMerge : Nat := 33
def coreSelectKeys : Nat := 34
def coreApply : Nat := 35
def coreReduceKv : Nat := 36
def coreTransient : Nat := 37
def corePersistent : Nat := 38
def coreAssocBang : Nat := 39
def coreAtom : Nat := 40
def coreDeref : Nat := 41
def coreSwap : Nat := 42
def coreReset : Nat := 43
def coreCompareAndSet : Nat := 44
def coreFutureCall : Nat := 45
def corePromise : Nat := 46
def coreDeliver : Nat := 47
def coreRef : Nat := 48
def coreAlter : Nat := 49
def coreCommute : Nat := 50
def coreEnsure : Nat := 51
def coreRefSet : Nat := 52

/-! ## Lazy seqs (LazySeq.java, Cons.java, RT.seq/first/next/more/cons)

A `LazySeq` is a heap object (LazySeq.java at the pinned commit): its `fn`, `sv`, `s`, and
`lock` while unrealized. It is realized once, under its lock (its private `ReentrantLock` is the
object's own monitor here, which nothing else can take): `fn` called, its value unwrapped and
seq'd into `s`, the lock dropped. A `Cons` is a value, `.jobj "clojure.lang.Cons" [("first", x),
("more", s)]`, `s` possibly lazy. Seqs of other collections are realized lists (`.lst`), never
chunked: `chunked-seq?` is false. -/

def isLazy : Value → Bool
  | .jobj "clojure.lang.LazySeq" _ => true
  | .jobj "clojure.lang.Cons" _ => true
  | _ => false

/-- `new LazySeq(f)` (30-33). -/
def lazySeq (f : Value) : M Value :=
  newObj "clojure.lang.LazySeq" [("fn", f), ("sv", .nil), ("s", .nil), ("lock", .bool true)]

def consCell (x s : Value) : Value := .jobj "clojure.lang.Cons" [("first", x), ("more", s)]

def isLazySeqRef : Value → Bool
  | .jobj "clojure.lang.LazySeq" _ => true
  | _ => false

/-- `force` (48-53), the lock held: `fn` called, its value kept in `sv`, `fn` dropped. If `fn`
throws, the lock is released by the caller's `finally` and `fn` stays. -/
def lazyForce (call : Value → List Value → M Value) (r : Value) : M Value := do
  let f ← getF r "fn"
  match f with
  | .nil => pure .nil
  | _ => do
    let v ← call f []
    let _ ← setF r "sv" v
    setF r "fn" .nil

/-- `sval` (55-71): unrealized, `force` under the lock and `sv`; realized, `s`. -/
def lazySval (call : Value → List Value → M Value) (r : Value) : M Value := do
  if truthy (← getF r "lock") then
    locked r (do
      if truthy (← getF r "lock") then do
        let _ ← lazyForce call r
        getF r "sv"
      else getF r "s")
  else getF r "s"

/-- `unwrap` (73-78). -/
def lazyUnwrap (call : Value → List Value → M Value) : Nat → Value → M Value
  | 0, _ => .error .fuel
  | n + 1, ls => if isLazySeqRef ls then do lazyUnwrap call n (← lazySval call ls) else pure ls

/-- A call of a Java method `owner.sig` on `recv`: through the linked Java translation's
dispatcher (id 99; `java2lean`'s `Java.virt`). -/
def jvirt (call : Value → List Value → M Value) (recv : Value) (owner sig : String) (args : List Value) : M Value :=
  call (.closure 99 []) (recv :: .str owner :: .str sig :: args)

/-- The rest of a Java iterator's elements. -/
def javaIterGo (call : Value → List Value → M Value) (it : Value) : Nat → List Value → M (List Value)
  | 0, _ => .error .fuel
  | n + 1, acc => do
    if truthy (← jvirt call it "java.util.Iterator" "hasNext()" []) then do
      let x ← jvirt call it "java.util.Iterator" "next()" []
      javaIterGo call it n (x :: acc)
    else pure acc.reverse

/-- A heap object the runtime itself did not make (a translated Java object). -/
def isJavaObject : Value → Bool
  | .jobj c [("@", _)] => !(c == "clojure.lang.LazySeq" || c == "clojure.lang.Volatile" || c.startsWith "clj2lean.")
  -- a translated lambda (an `Iterable` that `() -> iterator` made, say)
  | .jobj "java.lang.invoke.Lambda" [("iface", _), ("sam", _), ("fn", _)] => true
  | _ => false

/-- `RT.seq` of a Java `Iterable` (IteratorSeq.create): its elements, nil if there are none. -/
def javaIterSeq (call : Value → List Value → M Value) (x : Value) : M Value := do
  let it ← jvirt call x "java.lang.Iterable" "iterator()" []
  let xs ← javaIterGo call it 1000000 []
  pure (if xs.isEmpty then .nil else .lst xs)

/-- A primitive or Object array on the heap (`object-array`, `long-array`, a translated
`new long[n]`): its class among these (equality, which the kernel reduces). -/
def isArrayRef : Value → Bool
  | .jobj c [("@", _)] =>
    c == "java.lang.Object[]" || c == "long[]" || c == "int[]" || c == "double[]" ||
    c == "boolean[]" || c == "byte[]" || c == "char[]" || c == "short[]" || c == "float[]"
  | _ => false

/-- An array's elements, in order. -/
def arrayElemsM (r : Value) : M (List Value) := do
  match ← performH (.arrLen r) with
  | .long n => (List.range n.toNat).mapM (fun (i : Nat) => performH (.arrGet r (Int.ofNat i)))
  | _ => pure []

/-! ## Deftype instances

A deftype's instance is a heap object of its class: it has identity, mutable fields and a monitor,
as on the JVM. What the runtime asks of one goes through the generated code's tables, by two
reserved fn ids: 95 answers its class's supertypes (a vector of names, `nil` for a class that is
not a deftype's), 96 its method by name and arity after `this` (a fn, `nil` if it has none). -/

/-- A deftype's instance, by its reference's shape (`newTypeObj`): no class name compared, so the
runtime's own heap objects (lazy seqs, threads) cost the kernel nothing here. -/
def maybeType : Value → Bool
  | .jobj _ [("@", _), ("type", _)] => true
  | _ => false

/-- A deftype instance's supertypes (its class's interfaces, transitively, and `Object`), or none:
not a deftype's instance. -/
def typeSupersM (call : Value → List Value → M Value) (x : Value) : M (Option (List String)) :=
  if maybeType x then do
    match ← call (.closure 95 []) [x] with
    | .vec ss => pure (some (ss.filterMap fun | .str s => some s | _ => none))
    | _ => pure none
  else pure none

/-- A deftype instance's method `name` of `arity` (after `this`), as a fn of `this` and the
arguments. -/
def typeMethodM (call : Value → List Value → M Value) (x : Value) (name : String) (arity : Nat) :
    M (Option Value) := do
  match ← call (.closure 96 [.str name, .long arity]) [x] with
  | .nil => pure none
  | f => pure (some f)

/-- `x.name(args)`, the method `iface` declares, on a deftype's instance: its own method; when it
has none but its class implements `iface`, the JVM's `AbstractMethodError` (a deftype compiles no
body for a method it does not define); none when `x` is not a deftype's instance or its class
does not implement `iface` (the caller's other cases). -/
def typeCallM (call : Value → List Value → M Value) (x : Value) (iface name : String)
    (args : List Value) : M (Option Value) := do
  match ← typeSupersM call x with
  | none => pure none
  | some ss =>
    match ← typeMethodM call x name args.length with
    | some f => pure (some (← call f (x :: args)))
    | none =>
      if ss.contains iface then
        .error (.thrown (exceptionV "java.lang.AbstractMethodError"
          (.str s!"{className x}.{name} is abstract")))
      else pure none

/-- `x` is a deftype's instance whose class implements `iface`. -/
def typeIsM (call : Value → List Value → M Value) (x : Value) (iface : String) : M Bool := do
  match ← typeSupersM call x with
  | some ss => pure (ss.contains iface)
  | none => pure false

/-- `RT.seq` of what is not a lazy seq: a `Cons` itself, else the collection's seq. -/
def rtSeqNonLazy : Value → M Value
  | v@(.jobj "clojure.lang.Cons" _) => pure v
  | v => liftRun (seqV v)

/-- `realize` (80-100) and `seq` (102-106): under the lock, re-examined, `force`, `sv` unwrapped
and seq'd into `s`, `sv` and the lock dropped; then `s`. -/
def lazyRealizeSeq (call : Value → List Value → M Value) (r : Value) : M Value := do
  if truthy (← getF r "lock") then
    let _ ← locked r (do
      if truthy (← getF r "lock") then do
        let _ ← lazyForce call r
        let ls ← getF r "sv"
        let _ ← setF r "sv" .nil
        let ls ← lazyUnwrap call 100000 ls
        let s ← rtSeqNonLazy ls
        let _ ← setF r "s" s
        setF r "lock" .nil
      else pure .nil)
    getF r "s"
  else getF r "s"

/-- `RT.seq`: `nil`, a non-empty realized list, or a `Cons`; a lazy seq realized. -/
def seqStep (call : Value → List Value → M Value) : Nat → Value → M Value
  | 0, _ => .error .fuel
  | _ + 1, r@(.jobj "clojure.lang.LazySeq" _) => lazyRealizeSeq call r
  | _, v@(.jobj "clojure.lang.Cons" _) => pure v
  | n + 1, v => do
    if maybeType v then
      -- RT.seqFrom: a Seqable's seq(), else an Iterable's iterator; a lazy result realized
      match ← typeCallM call v "clojure.lang.Seqable" "seq" [] with
      | some s => seqStep call n s
      | none =>
        match ← typeCallM call v "java.lang.Iterable" "iterator" [] with
        | some it => do
          let xs ← javaIterGo call it 1000000 []
          pure (if xs.isEmpty then .nil else .lst xs)
        | none => if isJavaObject v then javaIterSeq call v else liftRun (seqV v)
    else if isArrayRef v then do
      let xs ← arrayElemsM v
      pure (if xs.isEmpty then .nil else .lst xs)
    else if isJavaObject v then javaIterSeq call v else liftRun (seqV v)

def seqM (call : Value → List Value → M Value) (v : Value) : M Value := seqStep call 100000 v

/-- `RT.first`. -/
def firstM (call : Value → List Value → M Value) (v : Value) : M Value := do
  match ← seqM call v with
  | .lst (x :: _) => pure x
  | .jobj "clojure.lang.Cons" fs => pure ((fs.lookup "first").getD .nil)
  | _ => pure .nil

/-- `RT.more` (`rest`): `()` when there is nothing after the first. -/
def moreM (call : Value → List Value → M Value) (v : Value) : M Value := do
  match ← seqM call v with
  | .lst (_ :: xs) => pure (.lst xs)
  | .jobj "clojure.lang.Cons" fs => pure ((fs.lookup "more").getD (.lst []))
  | _ => pure (.lst [])

/-- `RT.next`: the rest's seq. -/
def nextM (call : Value → List Value → M Value) (v : Value) : M Value := do
  seqM call (← moreM call v)

/-- `RT.cons` (RT.java 680-687): a list of one onto `nil`, else a `Cons` onto the seq (an ISeq
as it is: a lazy seq is not forced). -/
def consM (x coll : Value) : M Value :=
  match coll with
  | .nil => pure (.lst [x])
  | .lst _ | .jobj "clojure.lang.LazySeq" _ | .jobj "clojure.lang.Cons" _ => pure (consCell x coll)
  | _ => do
    let s ← liftRun (seqV coll)
    pure (match s with | .nil => .lst [x] | _ => consCell x s)

/-- `second`: the first of the next. -/
def secondM (call : Value → List Value → M Value) (v : Value) : M Value := do
  firstM call (← nextM call v)

def realizeGo (call : Value → List Value → M Value) : Nat → Value → List Value → M (List Value)
  | 0, _, _ => .error .fuel
  | n + 1, v, acc => do
    match ← seqM call v with
    | .jobj "clojure.lang.Cons" fs =>
      realizeGo call n ((fs.lookup "more").getD .nil) ((fs.lookup "first").getD .nil :: acc)
    | .lst xs => pure (acc.reverse ++ xs)
    | _ => pure acc.reverse

/-- A lazy seq's spine realized, as a list (others as they are): what the kernels that take a
whole collection see. -/
def realize (call : Value → List Value → M Value) (v : Value) : M Value :=
  if isLazy v then do
    let xs ← realizeGo call 1000000 v []
    pure (.lst xs)
  else pure v

/-- A collection an eager kernel (`reduce`, `mapv`, `sort`) walks: a lazy seq realized, a
translated Java `Iterable` as the list of its elements (`RT.seq` of it). -/
def realizeColl (call : Value → List Value → M Value) (v : Value) : M Value := do
  if maybeType v then
    -- what `vec`, `into` and `reduce` see: an IReduceInit's reduce with `conj` from `[]`,
    -- else its seq
    match ← typeCallM call v "clojure.lang.IReduceInit" "reduce" [.closure 15 [], .vec []] with
    | some r => pure r
    | none => do
      match ← seqM call v with
      | .nil => pure (.lst [])
      | s => realize call s
  else if isArrayRef v then do pure (.lst (← arrayElemsM v))
  else if isJavaObject v then do
    match ← javaIterSeq call v with
    | .nil => pure (.lst [])
    | s => pure s
  else realize call v

/-- `vec` (`LazilyPersistentVector.create`): a vector of the collection's elements (a map's
as `[k v]` entries), a lazy seq realized first. -/
def vecM (call : Value → List Value → M Value) (x : Value) : M Value := do
  match ← realizeColl call x with
  | .vec xs | .lst xs | .setv xs | .jarray xs => pure (.vec xs)
  | .nil => pure (.vec [])
  | .mapv kvs => pure (.vec (kvs.map fun (k, v) => .vec [k, v]))
  | _ => .error (.unsupported "vec of this collection")

/-- `Iterable.iterator()` of a collection: a heap object over its elements (realized). -/
def iterV (call : Value → List Value → M Value) (coll : Value) : M Value := do
  if isJavaObject coll then jvirt call coll "java.lang.Iterable" "iterator()" [] else
  match ← typeCallM call coll "java.lang.Iterable" "iterator" [] with
  | some it => pure it
  | none =>
  let xs := match ← realize call coll with
    | .vec xs | .lst xs | .setv xs | .jarray xs => xs
    | .mapv kvs => kvs.map fun (k, v) => .vec [k, v]
    | _ => []
  newObj "clj2lean.SeqIterator" [("items", .lst xs)]

def iterHasNextV (call : Value → List Value → M Value) (it : Value) : M Value := do
  if isJavaObject it then jvirt call it "java.util.Iterator" "hasNext()" [] else
  match ← getF it "items" with
  | .lst (_ :: _) => pure (.bool true)
  | _ => pure (.bool false)

def iterNextV (call : Value → List Value → M Value) (it : Value) : M Value := do
  if isJavaObject it then jvirt call it "java.util.Iterator" "next()" [] else
  match ← getF it "items" with
  | .lst (x :: xs) => do let _ ← setF it "items" (.lst xs); pure x
  | _ => .error (.thrown (exceptionV "java.util.NoSuchElementException" .nil))

/-- `nth` of a lazy seq walks `i` steps (RT.nthFrom over an ISeq); other collections as `nth`
does. -/
def nthWalk (call : Value → List Value → M Value) : Nat → Value → M Value
  | 0, s => do
    match ← seqM call s with
    | .nil => liftRun (.error (.bounds "nth"))
    | s' => firstM call s'
  | n + 1, s => do
    match ← seqM call s with
    | .nil => liftRun (.error (.bounds "nth"))
    | s' => nthWalk call n (← moreM call s')

def nthM (call : Value → List Value → M Value) (coll i : Value) : M Value := do
  match ← typeCallM call coll "clojure.lang.Indexed" "nth" [i] with
  | some r => pure r
  | none =>
  if isLazy coll then
    match i with
    | .long n => if n < 0 then liftRun (.error (.bounds "nth")) else nthWalk call n.toNat coll
    | _ => liftRun (.error (.type "nth index"))
  else liftRun (nthV coll i)

/-- `deref` (clojure.core/deref): an IDeref deftype's `deref()`, else the runtime's (an atom, a
future, a promise, a ref, a volatile, a reduced value). -/
def derefM (call : Value → List Value → M Value) (x : Value) : M Value := do
  match ← typeCallM call x "clojure.lang.IDeref" "deref" [] with
  | some r => pure r
  | none => derefV x

/-- `hash` (Util.hasheq): an IHashEq deftype's `hasheq()`, another deftype's `hashCode()` if
it defines one, else the runtime's. -/
def hashM (call : Value → List Value → M Value) (x : Value) : M Value := do
  match ← typeCallM call x "clojure.lang.IHashEq" "hasheq" [] with
  | some r => pure r
  | none =>
    if maybeType x then do
      match ← typeMethodM call x "hashCode" 0 with
      | some f => call f [x]
      | none => pure (hashV x)
    else pure (hashV x)

/-- `realized?` (`IPending.isRealized`): a deftype's, else the runtime's. -/
def realizedM (call : Value → List Value → M Value) (x : Value) : M Value := do
  match ← typeCallM call x "clojure.lang.IPending" "isRealized" [] with
  | some r => pure r
  | none => realizedV x

/-- `(nth coll i not-found)` (RT.nth): an Indexed's `nth(i, notFound)`, else the default past the
end. -/
def nthOrM (call : Value → List Value → M Value) (coll i d : Value) : M Value := do
  match ← typeCallM call coll "clojure.lang.Indexed" "nth" [i, d] with
  | some r => pure r
  | none => liftRun (nthOrV (← realize call coll) i d)

/-- `count` (RT.count): a Counted's `count()`, else the collection's. -/
def countM (call : Value → List Value → M Value) (x : Value) : M Value := do
  match ← typeCallM call x "clojure.lang.Counted" "count" [] with
  | some r => pure r
  | none => liftRun (countV (← realize call x))

/-- `get` (RT.get): an ILookup's `valAt`, else the lookup on the runtime's values. -/
def getM (call : Value → List Value → M Value) (coll k : Value) : M Value := do
  match ← typeCallM call coll "clojure.lang.ILookup" "valAt" [k] with
  | some r => pure r
  | none => liftRun (getV (← realize call coll) k)

def getOrM (call : Value → List Value → M Value) (coll k d : Value) : M Value := do
  match ← typeCallM call coll "clojure.lang.ILookup" "valAt" [k, d] with
  | some r => pure r
  | none => liftRun (getOrV (← realize call coll) k d)

/-- `conj` (RT.conj): `cons(x)` of an IPersistentCollection deftype, else the runtime's. -/
def conjM (call : Value → List Value → M Value) (coll x : Value) : M Value := do
  match ← typeCallM call coll "clojure.lang.IPersistentCollection" "cons" [x] with
  | some r => pure r
  | none => liftRun (conjV (← realize call coll) x)

/-- `peek` (RT.peek): an IPersistentStack's `peek()`; a vector's last, a list's first. -/
def peekM (call : Value → List Value → M Value) (x : Value) : M Value := do
  match ← typeCallM call x "clojure.lang.IPersistentStack" "peek" [] with
  | some r => pure r
  | none =>
    match ← realize call x with
    | .nil => pure .nil
    | .vec xs => pure (xs.getLastD .nil)
    | .lst xs => pure (xs.headD .nil)
    | _ => .error (.thrown (exceptionV "java.lang.ClassCastException" (.str "peek")))

/-- `(instance? c x)` (and the predicates core.clj builds on it): a deftype's instance by its
class's supertypes, else by the runtime's class chain. -/
def instanceOfM (call : Value → List Value → M Value) (cls : String) (x : Value) : M Value := do
  match ← typeSupersM call x with
  | some ss => pure (.bool (ss.contains cls || cls == className x))
  | none => pure (.bool (instanceOf cls x))

/-- clojure.core/reduce with an init: an IReduceInit's `reduce(f, init)`, else the elements in
turn (stopping at a reduced value). -/
def reduceM (call : Value → List Value → M Value) (f init coll : Value) : M Value := do
  match ← typeCallM call coll "clojure.lang.IReduceInit" "reduce" [f, init] with
  | some r => pure r
  | none => reduceV call f init (← realizeColl call coll)

/-- clojure.core/reduce without one: an IReduce's `reduce(f)`, else the first element as the
init (`(f)` for none). -/
def reduce2M (call : Value → List Value → M Value) (f coll : Value) : M Value := do
  match ← typeCallM call coll "clojure.lang.IReduce" "reduce" [f] with
  | some r => pure r
  | none => do
    let c ← realizeColl call coll
    match ← liftRun (seqList c) with
    | [] => call f []
    | x :: rest => reduceV call f x (.lst rest)

/-! ### Arrays from Clojure (`object-array`, `int-array`, `aget`, `aset`, `alength`)

Heap arrays, as `java2lean`'s: one object of class `T[]` holding its elements. -/

def newArrayM (cls : String) (xs : List Value) : M Value := perform (.heapNew cls [] xs)

/-- `(object-array size-or-seq)`, `(int-array size-or-seq)`, `(long-array ...)`: `nil`s or zeros,
or the elements (numbers as the element type). -/
def arrayOfM (call : Value → List Value → M Value) (elem : String) (zero : Value) (x : Value) :
    M Value := do
  match x with
  | .long n =>
    if n < 0 then .error (.thrown (exceptionV "java.lang.NegativeArraySizeException" (.str (toString n))))
    else newArrayM (elem ++ "[]") (List.replicate n.toNat zero)
  | _ => do
    let xs ← liftRun (seqList (← realizeColl call x))
    newArrayM (elem ++ "[]") xs

def agetM (a i : Value) : M Value :=
  match a, i with
  | .jarray xs, .long n =>
    if n < 0 || n ≥ (xs.length : Int) then
      .error (.thrown (exceptionV "java.lang.ArrayIndexOutOfBoundsException"
        (.str s!"Index {n} out of bounds for length {xs.length}")))
    else pure (xs.getD n.toNat .nil)
  | _, .long n => performH (.arrGet a n)
  | _, _ => .error (.type "aget index")

def asetM (a i v : Value) : M Value := do
  match i with
  | .long n => do let _ ← performH (.arrSet a n v); pure v
  | _ => .error (.type "aset index")

def alengthM (a : Value) : M Value :=
  match a with
  | .jarray xs => pure (.long xs.length)
  | _ => performH (.arrLen a)

/-- `java.util.Arrays.binarySearch(int[] a, int key)` (its Javadoc): the key's index, else
`-(insertion point) - 1`; the array sorted ascending. -/
def binarySearchM (a key : Value) : M Value := do
  let n ← match ← performH (.arrLen a) with | .long n => pure n | _ => pure 0
  let k := match key with | .long k => k | _ => 0
  go a k 0 (n - 1) 64
where
  go (a : Value) (k lo hi : Int) : Nat → M Value
    | 0 => .error .fuel
    | fuel + 1 =>
      if lo > hi then pure (.long (-(lo + 1)))
      else do
        let mid := (lo + hi) / 2
        let v ← match ← performH (.arrGet a mid) with | .long v => pure v | _ => pure 0
        if v < k then go a k (mid + 1) hi fuel
        else if v > k then go a k lo (mid - 1) fuel
        else pure (.long mid)

/-- `identical?` (Util.identical) where it is decidable without object identity: `nil`,
booleans, keywords (interned), and the same small long (the JVM's `Long` cache, -128..127).
Anything else needs identity, which values do not have. -/
def identicalRun (a b : Value) : Run Value :=
  match heapAddr a, heapAddr b with
  | some x, some y => .ok (.bool (x == y))
  | some _, none | none, some _ => .ok (.bool false)
  | none, none =>
  match a, b with
  | .nil, x | x, .nil => .ok (.bool (x matches .nil))
  | .bool x, .bool y => .ok (.bool (x == y))
  | .kw x, .kw y => .ok (.bool (x == y))
  | .kw _, _ | _, .kw _ | .bool _, _ | _, .bool _ => .ok (.bool false)
  | .long x, .long y =>
    if x == y && -128 ≤ x && x ≤ 127 then .ok (.bool true)
    else if x != y then .ok (.bool false)
    else .error (.unsupported "identical? of a long outside the cache")
  | _, _ => .error (.unsupported "identical?: object identity is not modeled")

/-- Realized all the way down, for `=` and printing. -/
def realizeDeep (call : Value → List Value → M Value) : Nat → Value → M Value
  | 0, _ => .error .fuel
  | n + 1, v => do
    match ← realize call v with
    | .lst xs => pure (.lst (← xs.mapM (realizeDeep call n)))
    | .vec xs => pure (.vec (← xs.mapM (realizeDeep call n)))
    | .setv xs => pure (.setv (← xs.mapM (realizeDeep call n)))
    | .mapv kvs => pure (.mapv (← kvs.mapM (fun (k, x) => do
        pure (← realizeDeep call n k, ← realizeDeep call n x))))
    | w => pure w

/-- APersistentVector.doEquiv's loop against an IPersistentVector deftype: `xs` and `b`'s
`nth`s pairwise by `eq`. -/
def vecEquivGo (call : Value → List Value → M Value) (eq : Value → Value → M Value) (b : Value) :
    List Value → Nat → M Value
  | [], _ => pure (.bool true)
  | x :: rest, i => do
    let y ← nthM call b (.long i)
    if truthy (← eq x y) then vecEquivGo call eq b rest (i + 1) else pure (.bool false)

/-- Util.equiv, `fuel` bounding the nesting of deftype collections compared element by element
(structural on it, so that the kernel evaluates it). -/
def equivGo (call : Value → List Value → M Value) : Nat → Value → Value → M Value
  | 0, _, _ => .error .fuel
  | fuel + 1, a, b => do
    let same := match heapAddr a, heapAddr b with
      | some x, some y => x == y
      | _, _ => false
    if same then pure (.bool true) else
    match ← typeSupersM call a, ← typeSupersM call b with
    | some sa, _ =>
      -- Util.equiv: an IPersistentCollection's equiv(b), else equals(b) (Object's: identity)
      if sa.contains "clojure.lang.IPersistentCollection" then do
        match ← typeCallM call a "clojure.lang.IPersistentCollection" "equiv" [b] with
        | some r => pure (.bool (truthy r))
        | none => pure (.bool false)
      else do
        match ← typeMethodM call a "equals" 1 with
        | some f => pure (.bool (truthy (← call f [a, b])))
        | none => pure (.bool false)
    | none, some sb =>
      if sb.contains "clojure.lang.IPersistentCollection" then do
        -- the other side's equiv: APersistentVector.doEquiv (another IPersistentVector by count
        -- and nth, else a Sequential's seq), ASeq.equiv (a Sequential's seq)
        let seqSide : Value → M Value := fun a' => do
          if !(sb.contains "clojure.lang.Sequential" || sb.contains "java.util.List") then
            pure (.bool false)
          else do
            let ys ← liftRun (seqList (← realizeColl call b))
            equivGo call fuel a' (.lst ys)
        match ← realizeDeep call 100000 a with
        | .vec xs =>
          if sb.contains "clojure.lang.IPersistentVector" then do
            let n ← countM call b
            if !(equiv n (.long xs.length)) then pure (.bool false)
            else vecEquivGo call (equivGo call fuel) b xs 0
          else seqSide (.vec xs)
        | .lst xs => seqSide (.lst xs)
        | _ => do
          match ← typeCallM call b "clojure.lang.IPersistentCollection" "equiv" [a] with
          | some r => pure (.bool (truthy r))
          | none => pure (.bool false)
      else pure (.bool false)
    | none, none => do
      let a ← realizeDeep call 100000 a
      let b ← realizeDeep call 100000 b
      pure (.bool (equiv a b))

/-- `=` (Util.equiv): lazy seqs realized; a deftype collection compared through its methods. -/
def equivM (call : Value → List Value → M Value) (a b : Value) : M Value := equivGo call 64 a b

/-- Java's call of a method Clojure's own values implement (a map entry's `getKey`, a fn's
`invoke`, a collection's `count`, `nth`, `valAt`, `iterator`, `equals`): what that method does
in clojure.lang, or none for a method the runtime does not model here. -/
def cljInterop (call : Value → List Value → M Value) (recv : Value) (name : String) (args : List Value) :
    Option (M Value) :=
  match name, args with
  | "getKey", [] | "key", [] =>
    match mapEntryPair? recv with
    | some (k, _) => some (pure k)
    | none => match recv with
      | .vec [k, _] => some (pure k)
      | _ => none
  | "getValue", [] | "val", [] =>
    match mapEntryPair? recv with
    | some (_, v) => some (pure v)
    | none => match recv with
      | .vec [_, v] => some (pure v)
      | _ => none
  | "invoke", _ | "invokePrim", _ | "call", [] | "run", [] =>
    match recv with
    | .closure _ _ | .kw _ | .mapv _ | .vec _ | .setv _ => some (call recv args)
    | _ => none
  | "applyTo", [xs] => some (do call recv (← seqList' xs))
  | "count", [] | "size", [] | "length", [] => some (liftRun (countV recv))
  | "cons", [x] => some (liftRun (conjV recv x))
  | "assocN", [i, x] => some (liftRun (assocV recv i x))
  | "containsKey", [k] => some (liftRun (containsV recv k))
  | "seq", [] => some (seqM call recv)
  | "nth", [i] => some (nthM call recv i)
  | "valAt", [k] => some (liftRun (getV recv k))
  | "iterator", [] => some (iterV call recv)
  | "equals", [o] | "equiv", [o] => some (equivM call recv o)
  | _, _ => none
where
  seqList' (xs : Value) : M (List Value) := do
    match ← realize call xs with
    | .vec ys | .lst ys | .setv ys | .jarray ys => pure ys
    | .nil => pure []
    | _ => .error (.unsupported "applyTo of this collection")

/-- Java's `String.compareTo`: the first differing UTF-16 unit's difference, else the lengths'. -/
def stringCompare (a b : String) : Int :=
  go (utf16Units a) (utf16Units b)
where
  go : List Nat → List Nat → Int
    | [], ys => -(ys.length : Int)
    | xs, [] => xs.length
    | x :: xs, y :: ys => if x == y then go xs ys else (x : Int) - y

/-- `Util.compare` (Util.java) on the values the runtime has: nil first, numbers by value,
strings, keywords and symbols (`Symbol.compareTo`: namespace, nil first, then name), booleans,
vectors (`APersistentVector.compareTo`: by length, then element by element). -/
def compareV : Value → Value → Run Int
  | .nil, .nil => .ok 0
  | .nil, _ => .ok (-1)
  | _, .nil => .ok 1
  | .long x, .long y => .ok (if x < y then -1 else if x == y then 0 else 1)
  | .double x, .double y => .ok (if x < y then -1 else if x > y then 1 else 0)
  | .long x, .double y => .ok (if Float.ofInt x < y then -1 else if Float.ofInt x > y then 1 else 0)
  | .double x, .long y => .ok (if x < Float.ofInt y then -1 else if x > Float.ofInt y then 1 else 0)
  | .str a, .str b => .ok (stringCompare a b)
  | .kw a, .kw b | .sym a, .sym b =>
    let split (k : String) : Option String × String :=
      match k.splitOn "/" with
      | n :: rest@(_ :: _) => if n.isEmpty then (none, k) else (some n, "/".intercalate rest)
      | _ => (none, k)
    match split a, split b with
    | (na, xa), (nb, xb) =>
      match na, nb with
      | none, some _ => .ok (-1)
      | some _, none => .ok 1
      | some p, some q => if p == q then .ok (stringCompare xa xb) else .ok (stringCompare p q)
      | none, none => .ok (stringCompare xa xb)
  | .bool a, .bool b => .ok (if a == b then 0 else if b then -1 else 1)
  | .vec xs, .vec ys =>
    if xs.length != ys.length then .ok (if xs.length < ys.length then -1 else 1)
    else go xs ys
  | _, _ => .error (.thrown (exceptionV "java.lang.ClassCastException" (.str "compare")))
where
  go : List Value → List Value → Run Int
    | x :: xs, y :: ys => do
      let c ← compareV x y
      if c != 0 then pure c else go xs ys
    | _, _ => pure 0

/-- A stable merge sort by a comparison in `M`. -/
def mergeSortM (cmp : Value → Value → M Int) : Nat → List Value → M (List Value)
  | 0, xs => pure xs
  | fuel + 1, xs =>
    if xs.length ≤ 1 then pure xs
    else do
      let n := xs.length / 2
      let l ← mergeSortM cmp fuel (xs.take n)
      let r ← mergeSortM cmp fuel (xs.drop n)
      merge l r (l.length + r.length + 1)
where
  merge : List Value → List Value → Nat → M (List Value)
    | [], ys, _ => pure ys
    | xs, [], _ => pure xs
    | _, _, 0 => .error .fuel
    | x :: xs, y :: ys, k + 1 => do
      if (← cmp y x) < 0 then do pure (y :: (← merge (x :: xs) ys k))
      else do pure (x :: (← merge xs (y :: ys) k))

/-- `(sort coll)`: by `compare`, stable; `()` when empty. -/
def sort1M (call : Value → List Value → M Value) (coll : Value) : M Value := do
  let xs ← liftRun (seqList (← realizeColl call coll))
  let ys ← mergeSortM (fun a b => liftRun (compareV a b)) 64 xs
  pure (.lst ys)

/-- `(sort comp coll)`: by a fn as a `Comparator` (AFunction.compare: a boolean answer is "less
than"). -/
def sort2M (call : Value → List Value → M Value) (cmp coll : Value) : M Value := do
  let xs ← liftRun (seqList (← realizeColl call coll))
  let c (a b : Value) : M Int := do
    match ← call cmp [a, b] with
    | .bool true => pure (-1)
    | .bool false => do
      match ← call cmp [b, a] with
      | .bool true => pure 1
      | _ => pure 0
    | .long n => pure n
    | _ => .error (.type "comparator")
  let ys ← mergeSortM c 64 xs
  pure (.lst ys)

/-- `RT.toArray`: the collection's elements as an array. -/
def toArrayM (call : Value → List Value → M Value) (x : Value) : M Value := do
  match ← realize call x with
  | .vec ys | .lst ys | .setv ys | .jarray ys => pure (.jarray ys)
  | .nil => pure (.jarray [])
  | .mapv kvs => pure (.jarray (kvs.map fun (k, v) => .vec [k, v]))
  | _ => .error (.unsupported "toArray of this collection")

/-- `Iterate` (Iterate.java): `x`, then `(f x)` when asked, and so on. -/
def iterateSeq (f x : Value) : M Value := do
  pure (consCell x (← lazySeq (.closure 53 [f, x])))

/-- `Repeat` (Repeat.java) without a count: `x` forever. -/
def repeatSeq (x : Value) : M Value := do
  pure (consCell x (← lazySeq (.closure 54 [x])))

/-- `(range)`: `iterate inc' 0` (core.clj `range`). -/
def rangeFrom (n : Int) : M Value := do
  pure (consCell (.long n) (← lazySeq (.closure 55 [.long n])))

/-- `LongRange/create` and `Range/create` with an end (finite): the longs, realized. -/
def rangeV (args : List Value) : Run Value :=
  let mk (start stop step : Int) : Run Value :=
    if step == 0 then .error (.unsupported "range with step 0")
    else
      let n := if step > 0 then (if stop > start then ((stop - start + step - 1) / step).toNat else 0)
               else (if start > stop then ((start - stop + (-step) - 1) / (-step)).toNat else 0)
      .ok (.lst ((List.range n).map (fun (i : Nat) => .long (start + step * (i : Int)))))
  match args with
  | [.long e] => mk 0 e 1
  | [.long s, .long e] => mk s e 1
  | [.long s, .long e, .long st] => mk s e st
  | _ => .error (.unsupported "range of numbers other than longs")

/-! ## java.util.concurrent: locks, conditions, time units, the thread pool

By hand from JDK 21's source. A `ReentrantLock` is a heap object whose monitor is the lock
(re-entrant; the world chooses who takes it next, which covers both fairness policies). A
`Condition` keeps its waiters (a promise each) in a field, under its lock. Time is not modeled:
a timed wait may end without a signal at any point (the world chooses, within its budget of
timeouts, `W.timeouts`), which covers every timing. Atomic integers are heap objects whose field accesses are synchronization actions
(`isLocalHeap`). -/

def reentrantLockNewV (fair : Value) : M Value :=
  newObj "java.util.concurrent.locks.ReentrantLock" [("fair", fair)]

def lockV (l : Value) : M Value := monitorEnterV l
def unlockV (l : Value) : M Value := monitorExitV l

def newConditionV (l : Value) : M Value :=
  newObj "java.util.concurrent.locks.AbstractQueuedSynchronizer$ConditionObject"
    [("lock", l), ("waiters", .vec [])]

/-- Above this many nanoseconds a timed wait does not time out (`take`'s `Long.MAX_VALUE`). -/
def untimedNanos : Int := 4611686018427387904

/-- `ConditionObject.awaitNanos(n)` (AQS, JDK 21): `InterruptedException` if this thread is
interrupted; else this thread joins the waiters (`addConditionWaiter`, the lock held), the lock is
released however many times it is held (`fullyRelease`; `IllegalMonitorStateException` if not
held), it waits for a signal or for the time to pass, takes the lock again as many times, and
answers what is left of `n`: above zero if signalled, zero if the time passed. A signal may
come and the wait still time out, as in `transferAfterCancelledWait`. -/
def condAwaitNanosV (c n : Value) : M Value := do
  if truthy (← perform (.interruptStatus true)) then
    .error (.thrown (exceptionV "java.lang.InterruptedException" .nil))
  let l ← getF c "lock"
  let p ← newObj "clj2lean.Waiter" [("signalled", .bool false)]
  let ws ← getF c "waiters"
  let _ ← setF c "waiters" (match ws with | .vec xs => .vec (xs ++ [p]) | _ => .vec [p])
  let holds ← performH (.monitorRelease l)
  let nanos := match n with | .long k => k | _ => 0
  let signalled ←
    if nanos ≥ untimedNanos then do let _ ← performH (.awaitFlag p "signalled"); pure true
    else if nanos ≤ 0 then pure false
    else do
      match ← perform .mayTimeOut with
      | .bool true => pure false
      | _ => do let _ ← performH (.awaitFlag p "signalled"); pure true
  let _ ← performH (.monitorAcquire l (match holds with | .long h => h.toNat | _ => 1))
  if !signalled then do
    -- the time passed: this thread leaves the waiters, if a signal has not taken it
    let ws ← getF c "waiters"
    let _ ← setF c "waiters" (match ws with
      | .vec xs => .vec (xs.filter (fun x => !(heapAddr x == heapAddr p && SEqV x p)))
      | w => w)
    pure (.long 0)
  else pure (.long nanos)
where
  SEqV (a b : Value) : Bool := equiv a b

/-- `Condition.await()`: `awaitNanos` that does not time out. -/
def condAwaitV (c : Value) : M Value := do
  let _ ← condAwaitNanosV c (.long untimedNanos)
  pure .nil

/-- `ConditionObject.signal()`: the first waiter, if any, woken (the lock held). -/
def condSignalV (c : Value) : M Value := do
  match ← getF c "waiters" with
  | .vec (p :: rest) => do
    let _ ← setF c "waiters" (.vec rest)
    let _ ← setF p "signalled" (.bool true)
    pure .nil
  | _ => pure .nil

/-- `ConditionObject.signalAll()`: every waiter woken. -/
def condSignalAllV (c : Value) : M Value := do
  match ← getF c "waiters" with
  | .vec ps => do
    let _ ← setF c "waiters" (.vec [])
    for p in ps do
      let _ ← setF p "signalled" (.bool true)
    pure .nil
  | _ => pure .nil

/-- A `TimeUnit` constant. -/
def timeUnitV (name : String) : Value := .jobj "java.util.concurrent.TimeUnit" [("name", .str name)]

/-- `TimeUnit.toNanos(d)`: saturating at `Long.MAX_VALUE` and `MIN_VALUE`. -/
def timeUnitToNanosV (u d : Value) : M Value :=
  let scale : Int := match u with
    | .jobj _ [("name", .str "NANOSECONDS")] => 1
    | .jobj _ [("name", .str "MICROSECONDS")] => 1000
    | .jobj _ [("name", .str "MILLISECONDS")] => 1000000
    | .jobj _ [("name", .str "SECONDS")] => 1000000000
    | .jobj _ [("name", .str "MINUTES")] => 60000000000
    | .jobj _ [("name", .str "HOURS")] => 3600000000000
    | _ => 86400000000000
  match d with
  | .long k =>
    let r := k * scale
    pure (.long (if r > 9223372036854775807 then 9223372036854775807
                 else if r < -9223372036854775808 then -9223372036854775808 else r))
  | _ => .error (.type "toNanos of a number other than a long")

/-! ### ThreadPoolExecutor (JDK 21), without shutdown

Its fields: `core`, `max` and `keepAlive` (nanoseconds), the `queue`, `allowCoreThreadTimeOut`,
and `ctl`, an atomic integer holding the worker count (the run state is always RUNNING: shutdown
is not modeled). A worker is a world thread running `runWorker` (fn id 63). Steps follow the
source: `execute`, `addWorker`, `runWorker`, `getTask`, `processWorkerExit`. -/

def intOf (v : Value) : Int := match v with | .long n => n | _ => 0

def tpeNewV (core max keepAlive unit queue : Value) : M Value := do
  let ctl ← newObj "java.util.concurrent.atomic.AtomicInteger" [("value", .long 0)]
  let ka ← timeUnitToNanosV unit keepAlive
  newObj "java.util.concurrent.ThreadPoolExecutor"
    [("core", core), ("max", max), ("keepAlive", ka), ("queue", queue),
     ("allowCoreThreadTimeOut", .bool false), ("ctl", ctl)]

def tpeAllowCoreTimeOutV (tpe b : Value) : M Value := do
  let _ ← setF tpe "allowCoreThreadTimeOut" (.bool (truthy b))
  pure .nil

def wcGet (ctl : Value) : M Int := do pure (intOf (← getF ctl "value"))

def wcCas (ctl : Value) (old new : Int) : M Bool := do
  pure (truthy (← performH (.heapCas ctl "value" (.long old) (.long new))))

/-- `addWorker(firstTask, core)` (1033-1093): the count raised by compare-and-set while under the
bound, then a new thread started on the worker. -/
def tpeAddWorker (tpe first : Value) (core : Bool) : Nat → M Bool
  | 0 => .error .fuel
  | n + 1 => do
    let ctl ← getF tpe "ctl"
    let c ← wcGet ctl
    let bound := intOf (← getF tpe (if core then "core" else "max"))
    if c ≥ bound then pure false
    else if ← wcCas ctl c (c + 1) then do
      let thr ← newObj "java.lang.Thread"
        [("group", .nil), ("target", .closure 63 [tpe, first]), ("name", .str "pool-worker")]
      let _ ← threadStartV thr
      pure true
    else tpeAddWorker tpe first core n

def queueEmpty (call : Value → List Value → M Value) (q : Value) : M Bool := do
  pure (truthy (← jvirt call q "java.util.Collection" "isEmpty()" []))

/-- `execute(command)` (1348-1379). -/
def tpeExecuteV (call : Value → List Value → M Value) (tpe cmd : Value) : M Value := do
  let ctl ← getF tpe "ctl"
  let c ← wcGet ctl
  let added ←
    if c < intOf (← getF tpe "core") then tpeAddWorker tpe cmd true 1000 else pure false
  if added then pure .nil else do
  let q ← getF tpe "queue"
  if truthy (← jvirt call q "java.util.concurrent.BlockingQueue" "offer(java.lang.Object)" [cmd]) then do
    let recheck ← wcGet ctl
    if recheck == 0 then do let _ ← tpeAddWorker tpe .nil false 1000; pure .nil
    else pure .nil
  else if ← tpeAddWorker tpe cmd false 1000 then pure .nil
  else .error (.thrown (exceptionV "java.util.concurrent.RejectedExecutionException" .nil))

/-- `getTask()` (1180-1214): `nil` when this worker is to exit (the count already lowered). -/
def tpeGetTask (call : Value → List Value → M Value) (tpe : Value) : Nat → Bool → M Value
  | 0, _ => .error .fuel
  | n + 1, timedOut => do
    let ctl ← getF tpe "ctl"
    let wc ← wcGet ctl
    let core := intOf (← getF tpe "core")
    let max := intOf (← getF tpe "max")
    let allow := truthy (← getF tpe "allowCoreThreadTimeOut")
    let timed := allow || wc > core
    let q ← getF tpe "queue"
    let exit ←
      if wc > max || (timed && timedOut) then
        if wc > 1 then pure true else queueEmpty call q
      else pure false
    if exit then
      if ← wcCas ctl wc (wc - 1) then pure .nil else tpeGetTask call tpe n timedOut
    else do
      let r ←
        if timed then do
          let ka ← getF tpe "keepAlive"
          jvirt call q "java.util.concurrent.BlockingQueue"
            "poll(long,java.util.concurrent.TimeUnit)" [ka, timeUnitV "NANOSECONDS"]
        else jvirt call q "java.util.concurrent.BlockingQueue" "take()" []
      match r with
      | .nil => tpeGetTask call tpe n true
      | r => pure r

/-- `processWorkerExit(w, completedAbruptly)` (1103-1144), without termination. -/
def tpeWorkerExit (call : Value → List Value → M Value) (tpe : Value) (abrupt : Bool) : M Value := do
  let ctl ← getF tpe "ctl"
  if abrupt then do
    -- decrementWorkerCount: a compare-and-set loop
    let rec dec : Nat → M Unit
      | 0 => pure ()
      | k + 1 => do
        let c ← wcGet ctl
        if ← wcCas ctl c (c - 1) then pure () else dec k
    dec 1000
  let c ← wcGet ctl
  let need ←
    if abrupt then pure true
    else do
      let allow := truthy (← getF tpe "allowCoreThreadTimeOut")
      let core := intOf (← getF tpe "core")
      let min ←
        if allow then do
          if ← queueEmpty call (← getF tpe "queue") then pure 0 else pure 1
        else pure core
      pure (c < min)
  if need then do let _ ← tpeAddWorker tpe .nil false 1000; pure .nil
  else pure .nil

/-- `runWorker(w)` (1136-1170): its first task, then each `getTask` gives, run; a task that
throws ends the worker abruptly (the exception is the thread's). -/
def tpeRunWorker (call : Value → List Value → M Value) (tpe first : Value) : Nat → M Value
  | 0 => .error .fuel
  | n + 1 => do
    let task ← match first with
      | .nil => tpeGetTask call tpe 1000 false
      | t => pure t
    match task with
    | .nil => tpeWorkerExit call tpe false
    | t => do
      match ← catchAll (jvirt call t "java.lang.Runnable" "run()" []) with
      | .ok _ => tpeRunWorker call tpe .nil n
      | .error e => do
        let _ ← tpeWorkerExit call tpe true
        .error e

def applyCore (call : Value → List Value → M Value) (id : Nat) (args : List Value) : Option (M Value) :=
  match id, args with
  | 0, [a, b] => some (liftRun (add a b))
  | 1, [a, b] => some (liftRun (minus a b))
  | 2, [a, b] => some (liftRun (multiply a b))
  -- `+` and `*` of any arity (core.clj: `(+)` is 0, `(+ x)` is x), `(- x)` negates
  | 0, args => some (liftRun (args.foldlM add (.long 0)))
  | 2, args => some (liftRun (args.foldlM multiply (.long 1)))
  | 1, [a] => some (liftRun (minus (.long 0) a))
  | 1, a :: b :: rest => some (liftRun ((b :: rest).foldlM minus a))
  | 3, [a] => some (liftRun (inc a))
  | 4, [a] => some (liftRun (dec a))
  | 5, [a, b] => some (liftRun (lt a b))
  | 6, [a, b] => some (liftRun (gt a b))
  | 7, [a, b] => some (liftRun (lte a b))
  | 8, [a, b] => some (liftRun (gte a b))
  | 9, [a, b] => some (equivM call a b)
  | 10, [a] => some (countM call a)
  | 11, [a] => some (firstM call a)
  | 12, [a] => some (moreM call a)
  | 13, [a] => some (nextM call a)
  | 14, [a] => some (secondM call a)
  | 15, [a, b] => some (conjM call a b)
  | 16, [a, b] => some (nthM call a b)
  | 16, [a, b, d] => some (nthOrM call a b d)
  | 17, [f, init, coll] => some (reduceM call f init coll)
  | 17, [f, coll] => some (reduce2M call f coll)
  | 18, [f, coll] => some (do mapV call f (← realize call coll))
  | 19, [f, coll] => some (do filterV call f (← realize call coll))
  | 20, [a] => some (seqM call a)
  | 21, [a, b] => some (consM a b)
  | 22, [a] => some (do
      let xs ← liftRun (seqList (← realizeColl call a))
      pure (.vec xs))
  | 23, [a] => some (do
      let xs ← liftRun (seqList (← realize call a))
      pure (.lst xs))
  | 24, [f, coll] => some (do everyV call f (← realize call coll))
  | 25, [coll, k] => some (liftRun (containsV coll k))
  | 26, [coll, k] => some (liftRun (disjV coll k))
  | 27, [coll] => some (liftRun (setV coll))
  | 28, [coll, k] => some (getM call coll k)
  | 28, [coll, k, default] => some (getOrM call coll k default)
  | 29, [coll, k, v] => some (liftRun (assocV coll k v))
  | 30, [coll] => some (liftRun (pure coll))
  | 30, [coll, k] => some (liftRun (dissocV coll k))
  | 30, coll :: k1 :: k2 :: ks => some (liftRun (dissocAllV coll (k1 :: k2 :: ks)))
  | 31, [coll] => some (liftRun (keysV coll))
  | 32, [coll] => some (liftRun (valsV coll))
  | 33, [a, b] => some (liftRun (merge2V a b))
  | 34, [m, ks] => some (liftRun (selectKeysV m ks))
  | 35, [f, coll] => some (do applyV call f [] (← realize call coll))
  | 35, [f, a, coll] => some (do applyV call f [a] (← realize call coll))
  | 35, [f, a, b, coll] => some (do applyV call f [a, b] (← realize call coll))
  | 36, [f, init, coll] => some (reduceKvV call f init coll)
  | 37, [a] => some (liftRun (transientV a))
  | 38, [a] => some (liftRun (persistentV a))
  | 39, [a, k, v] => some (liftRun (assocV a k v))
  | 40, [v] => some (atomV v)
  | 41, [x] => some (derefM call x)
  | 42, a :: f :: rest => some (swapV call a f rest 1000)
  | 43, [a, v] => some (resetV a v)
  | 44, [a, old, new] => some (casV a old new)
  | 45, [f] => some (futureCallV f)
  | 46, [] => some promiseV
  | 47, [p, v] => some (deliverV p v)
  | 48, [v] => some (refV v)
  | 49, r :: f :: rest => some (alterV call r f rest)
  | 50, r :: f :: rest => some (commuteV call r f rest)
  | 51, [r] => some (ensureV r)
  | 52, [r, v] => some (refSetV r v)
  -- the lazy seqs' own steps, their state in the closure's env (passed first)
  | 53, [f, x] => some (do
      let y ← call f [x]
      iterateSeq f y)
  | 54, [x] => some (repeatSeq x)
  | 55, [.long n] => some (rangeFrom (n + 1))
  | 56, [a] => some (seqM call a)
  | 57, [a] => some (firstM call a)
  | 58, [a] => some (moreM call a)
  | 59, [a] => some (nextM call a)
  | 60, [x, c] => some (consM x c)
  | 61, [a, b] => some (equivM call a b)
  | 62, args => some (liftRun (strV args))
  -- a ThreadPoolExecutor's worker thread
  | 63, [tpe, first] => some (tpeRunWorker call tpe first 100000)
  | _, _ => none

end Clj
