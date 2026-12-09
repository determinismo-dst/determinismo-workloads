import Clj.Rt
import Std.Data.HashMap

/-!
# The world translated programs run in: threads, atoms, futures, promises, refs

A translated program (`Prog`) runs until it asks for an effect; the world answers it, and that
thread goes on. Threads take turns at effects in any order: between two effects a thread's pure
computation happens at once, and every effect is one atomic step, as an atom's
`AtomicReference` operation, a future's completion, a promise's delivery and each lock and
status change of a transaction are on the JVM. A thread waiting for a future that has not
finished, a promise not yet delivered, or a ref's lock, cannot step.

The world is data: a thread is a stack of calls (`Frame`), each the function, its arguments and
the answers its effects got so far, and its program now is the call replayed with those answers
(`Frame.prog`). So two schedules that reach the same world can be told apart from two that do
not (`SEq`), and every world a program can reach is a finite set the kernel can list and check
closed (`W.space`, `W.checkAll_sound`), where listing every interleaving would not end.

References are values (`Value.jobj`) carrying the world's index:

- an atom: `clojure.lang.Atom` with `id`; the world keeps its value and a version, bumped by every
  write (the version stands for the object `AtomicReference.compareAndSet` compares, so `swap!`'s
  compare-and-set succeeds exactly when no write came since its read);
- a future: `clojure.core$future_call` with `thread`, the thread running it;
- a promise: `clojure.core$promise` with `id`;
- a ref: `clojure.lang.Ref` with `id`; its history, locks and the transactions on it follow
  `LockingTransaction.java` and `Ref.java` (Clojure 1.12.3; line numbers in comments), as the STM
  model in `workloads/clojure/stm` does.

Not modeled yet: validators and watches, `future-cancel`, timeouts on `deref`, the executor's
thread limit, agents (and sends from transactions), `io!`, vars' thread bindings.
-/

namespace Clj

/-! ## Equality the kernel can decide

`SEq.beq a b = true` only when `a = b`. Floats have no such test, so values holding a double are
never equal here: worlds holding them are told apart even when equal, which costs only search. -/

class SEq (α : Type) where
  beq : α → α → Bool
  sound : ∀ {a b : α}, beq a b = true → a = b

def SEq.ofDecEq (α : Type) [DecidableEq α] : SEq α :=
  ⟨fun a b => decide (a = b), fun h => of_decide_eq_true h⟩

def SEq.ofInj {α β : Type} [SEq β] (f : α → β) (inj : ∀ {a b : α}, f a = f b → a = b) : SEq α :=
  ⟨fun a b => SEq.beq (f a) (f b), fun h => inj (SEq.sound h)⟩

instance : SEq Nat := SEq.ofDecEq Nat
instance : SEq Bool := SEq.ofDecEq Bool
instance : SEq Int := SEq.ofDecEq Int
instance : SEq String := SEq.ofDecEq String

def SEq.list {α : Type} [SEq α] : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => SEq.beq a b && SEq.list as bs
  | _, _ => false

theorem SEq.list_sound {α : Type} [SEq α] : ∀ {as bs : List α}, SEq.list as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [SEq.list, Bool.and_eq_true] at h
    rw [SEq.sound h.1, SEq.list_sound h.2]
  | [], _ :: _, h => by simp [SEq.list] at h
  | _ :: _, [], h => by simp [SEq.list] at h

instance {α : Type} [SEq α] : SEq (List α) := ⟨SEq.list, SEq.list_sound⟩

instance {α : Type} [SEq α] : SEq (Array α) :=
  ⟨fun a b => SEq.list a.toList b.toList, by
    intro ⟨a⟩ ⟨b⟩ h
    exact congrArg Array.mk (SEq.list_sound h)⟩

instance {α β : Type} [SEq α] [SEq β] : SEq (α × β) :=
  ⟨fun a b => SEq.beq a.1 b.1 && SEq.beq a.2 b.2, by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [Bool.and_eq_true] at h
    rw [SEq.sound h.1, SEq.sound h.2]⟩

def SEq.opt {α : Type} [SEq α] : Option α → Option α → Bool
  | none, none => true
  | some a, some b => SEq.beq a b
  | _, _ => false

instance {α : Type} [SEq α] : SEq (Option α) :=
  ⟨SEq.opt, by
    intro a b h
    cases a <;> cases b <;> simp [SEq.opt] at h ⊢
    exact SEq.sound h⟩

def SEq.exc {ε α : Type} [SEq ε] [SEq α] : Except ε α → Except ε α → Bool
  | .error a, .error b => SEq.beq a b
  | .ok a, .ok b => SEq.beq a b
  | _, _ => false

instance {ε α : Type} [SEq ε] [SEq α] : SEq (Except ε α) :=
  ⟨SEq.exc, by
    intro a b h
    cases a <;> cases b <;> simp [SEq.exc] at h ⊢ <;> exact SEq.sound h⟩

mutual
def Value.beqS : Value → Value → Bool
  | .nil, b => match b with | .nil => true | _ => false
  | .bool x, b => match b with | .bool y => x == y | _ => false
  | .long x, b => match b with | .long y => x == y | _ => false
  | .double _, _ => false
  | .str x, b => match b with | .str y => x == y | _ => false
  | .kw x, b => match b with | .kw y => x == y | _ => false
  | .sym x, b => match b with | .sym y => x == y | _ => false
  | .vec xs, b => match b with | .vec ys => Value.beqL xs ys | _ => false
  | .lst xs, b => match b with | .lst ys => Value.beqL xs ys | _ => false
  | .setv xs, b => match b with | .setv ys => Value.beqL xs ys | _ => false
  | .mapv xs, b => match b with | .mapv ys => Value.beqP xs ys | _ => false
  | .closure i xs, b => match b with | .closure j ys => i == j && Value.beqL xs ys | _ => false
  | .jobj c xs, b => match b with | .jobj d ys => c == d && Value.beqF xs ys | _ => false
  | .jarray xs, b => match b with | .jarray ys => Value.beqL xs ys | _ => false
def Value.beqL : List Value → List Value → Bool
  | [], b => match b with | [] => true | _ => false
  | x :: xs, b => match b with | y :: ys => Value.beqS x y && Value.beqL xs ys | _ => false
def Value.beqP : List (Value × Value) → List (Value × Value) → Bool
  | [], b => match b with | [] => true | _ => false
  | (x, x') :: xs, b => match b with
    | (y, y') :: ys => Value.beqS x y && Value.beqS x' y' && Value.beqP xs ys
    | _ => false
def Value.beqF : List (String × Value) → List (String × Value) → Bool
  | [], b => match b with | [] => true | _ => false
  | (s, x) :: xs, b => match b with
    | (t, y) :: ys => s == t && Value.beqS x y && Value.beqF xs ys
    | _ => false
end

mutual
theorem Value.beqS_sound : (a b : Value) → Value.beqS a b = true → a = b
  | .nil, b, h => by cases b <;> simp_all [Value.beqS]
  | .bool x, b, h => by cases b <;> simp_all [Value.beqS]
  | .long x, b, h => by cases b <;> simp_all [Value.beqS]
  | .double x, b, h => by simp [Value.beqS] at h
  | .str x, b, h => by cases b <;> simp_all [Value.beqS]
  | .kw x, b, h => by cases b <;> simp_all [Value.beqS]
  | .sym x, b, h => by cases b <;> simp_all [Value.beqS]
  | .vec xs, b, h => by
    cases b <;> simp only [Value.beqS, Bool.false_eq_true] at h
    rw [Value.beqL_sound _ _ h]
  | .lst xs, b, h => by
    cases b <;> simp only [Value.beqS, Bool.false_eq_true] at h
    rw [Value.beqL_sound _ _ h]
  | .setv xs, b, h => by
    cases b <;> simp only [Value.beqS, Bool.false_eq_true] at h
    rw [Value.beqL_sound _ _ h]
  | .mapv xs, b, h => by
    cases b <;> simp only [Value.beqS, Bool.false_eq_true] at h
    rw [Value.beqP_sound _ _ h]
  | .closure i xs, b, h => by
    cases b <;> simp only [Value.beqS, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Value.beqL_sound _ _ h.2]
  | .jobj c xs, b, h => by
    cases b <;> simp only [Value.beqS, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Value.beqF_sound _ _ h.2]
  | .jarray xs, b, h => by
    cases b <;> simp only [Value.beqS, Bool.false_eq_true] at h
    rw [Value.beqL_sound _ _ h]
theorem Value.beqL_sound : (a b : List Value) → Value.beqL a b = true → a = b
  | [], b, h => by cases b <;> simp_all [Value.beqL]
  | x :: xs, b, h => by
    cases b with
    | nil => simp [Value.beqL] at h
    | cons y ys =>
      simp only [Value.beqL, Bool.and_eq_true] at h
      rw [Value.beqS_sound _ _ h.1, Value.beqL_sound _ _ h.2]
theorem Value.beqP_sound : (a b : List (Value × Value)) → Value.beqP a b = true → a = b
  | [], b, h => by cases b <;> simp_all [Value.beqP]
  | (x, x') :: xs, b, h => by
    cases b with
    | nil => simp [Value.beqP] at h
    | cons y ys =>
      obtain ⟨y, y'⟩ := y
      simp only [Value.beqP, Bool.and_eq_true] at h
      rw [Value.beqS_sound _ _ h.1.1, Value.beqS_sound _ _ h.1.2, Value.beqP_sound _ _ h.2]
theorem Value.beqF_sound : (a b : List (String × Value)) → Value.beqF a b = true → a = b
  | [], b, h => by cases b <;> simp_all [Value.beqF]
  | (s, x) :: xs, b, h => by
    cases b with
    | nil => simp [Value.beqF] at h
    | cons y ys =>
      obtain ⟨t, y⟩ := y
      simp only [Value.beqF, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, Value.beqS_sound _ _ h.1.2, Value.beqF_sound _ _ h.2]
end

instance : SEq Value := ⟨Value.beqS, fun h => Value.beqS_sound _ _ h⟩

/-- An error as a tuple, to compare. -/
def Err.code : Err → Nat × String × Nat × List Value × Value
  | .external s => (0, s, 0, [], .nil)
  | .arity f n => (1, f, n, [], .nil)
  | .type s => (2, s, 0, [], .nil)
  | .overflow s => (3, s, 0, [], .nil)
  | .divZero => (4, "", 0, [], .nil)
  | .bounds s => (5, s, 0, [], .nil)
  | .unsupported s => (6, s, 0, [], .nil)
  | .fuel => (7, "", 0, [], .nil)
  | .recur args => (8, "", 0, args, .nil)
  | .thrown v => (9, "", 0, [], v)

instance : SEq Err :=
  SEq.ofInj Err.code (by intro a b h; cases a <;> cases b <;> simp_all [Err.code])

/-- A thread: what is left of its program. -/
abbrev Thread := Prog Value

/-! ## The STM's state (LockingTransaction.java, Ref.java, Clojure 1.12.3)

As in `workloads/clojure/stm` (whose replica these steps follow, with Clojure values and
functions in place of its vectors and `conj`): an `Info` per attempt, a ref's history ring,
read-write lock and `tinfo`, and a thread's running transaction. -/

inductive Status where
  | running | committing | retry | killed | committed
  deriving Repr, DecidableEq, BEq

instance : SEq Status := SEq.ofDecEq Status

/-- `Info` (45-61). -/
structure Info where
  status : Status
  startPoint : Nat
  deriving Repr

instance : SEq Info :=
  SEq.ofInj (fun i : Info => (i.status, i.startPoint))
    (by intro a b h; cases a; cases b; simp only [Prod.mk.injEq] at h; rw [h.1, h.2])

def Info.running (i : Info) : Bool := i.status == .running || i.status == .committing

/-- A ref (Ref.java): its history newest first (a ring, 47-71), read faults, the threads holding
its read lock (one entry per hold), the one holding its write lock, and `tinfo`. -/
structure RefS where
  hist : List (Value × Nat)
  faults : Nat := 0
  readers : List Nat := []
  writer : Option Nat := none
  tinfo : Option Nat := none
  minHistory : Nat := 0
  maxHistory : Nat := 10

instance : SEq RefS :=
  SEq.ofInj (fun r : RefS => (r.hist, r.faults, r.readers, r.writer, r.tinfo, r.minHistory, r.maxHistory))
    (by
      intro a b h; cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      subst h1 h2 h3 h4 h5 h6 h7; rfl)

/-- Where a transaction is: a new attempt to start, its body running, or a step of its commit
(275, 277-302, 303-307, 318-366). -/
inductive Phase where
  | begin | body | cas | commuteLock (rs : List Nat) (k : Nat) | setLock (rs : List Nat) | write
  deriving DecidableEq

instance : SEq Phase := SEq.ofDecEq Phase

/-- A thread's running transaction (`LockingTransaction`, 101-111): its body (rerun on a retry),
how many of the thread's frames are below it, and the attempt's state. -/
structure Tx where
  depth : Nat
  body : Value
  readPoint : Nat := 0
  startPoint : Nat := 0
  info : Option Nat := none
  vals : List (Nat × Value) := []
  sets : List Nat := []
  commutes : List (Nat × List (Value × List Value)) := []
  ensures : List Nat := []
  locked : List Nat := []
  attempt : Nat := 0
  phase : Phase := .begin
  /-- the body's value, committed -/
  result : Value := .nil
  /-- `doSet`'s `lock`: its read lock released, waiting for the write lock (114-124) -/
  setWaiting : Bool := false
  wasEnsured : Bool := false

instance : SEq Tx :=
  SEq.ofInj (fun x : Tx => (x.depth, x.body, x.readPoint, x.startPoint, x.info, x.vals, x.sets,
      x.commutes, x.ensures, x.locked, x.attempt, x.phase, x.result, x.setWaiting, x.wasEnsured))
    (by
      intro a b h; cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
      subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15; rfl)

/-- A call in progress: the function, its arguments, and the answers its effects got so far,
newest first. -/
structure Frame where
  fn : Value
  args : List Value
  answers : List Value := []

instance : SEq Frame :=
  SEq.ofInj (fun f : Frame => (f.fn, f.args, f.answers))
    (by intro a b h; cases a; cases b; simp only [Prod.mk.injEq] at h; obtain ⟨h1, h2, h3⟩ := h; subst h1 h2 h3; rfl)

/-- A program fed answers, in order. -/
def feed : Prog Value → List Value → Prog Value
  | p, [] => p
  | .eff _ k, v :: vs => feed (k v) vs
  | p, _ :: _ => p

/-! ## core.async's channels (1.9.865: impl/channels.clj, impl/buffers.clj, async.clj) -/

/-- A `ManyToManyChannel`: its buffer (kind 0 none, 1 fixed, 2 dropping, 3 sliding, 4 promise;
`cap` its size), the buffered values oldest first (a promise buffer holds its value once
delivered), the pending puts (handler, port, value) and takes (handler, port), in order, and
`closed`. -/
structure ChanS where
  kind : Nat
  cap : Nat := 0
  items : List Value := []
  puts : List (Nat × Value × Value) := []
  takes : List (Nat × Value) := []
  closed : Bool := false

instance : SEq ChanS :=
  SEq.ofInj (fun c : ChanS => (c.kind, c.cap, c.items, c.puts, c.takes, c.closed))
    (by
      intro a b h; cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      subst h1 h2 h3 h4 h5 h6; rfl)

/-- A handler: a blocking op's `fn-handler` (always active, async.clj 73-86) or an alts flag
(`alt-flag`, 275-290: committing it makes it inactive). Its callback either delivers the promise
a waiting thread derefs (`result`: the value, `[v port]` for alts) or, for a go block's op,
resumes the block (`cont`: its frames when it asked, run again on a new thread with the value,
as `run-state-machine-wrapped` runs on a dispatch thread). -/
structure Hd where
  alt : Bool
  blockable : Bool := true
  active : Bool := true
  result : Option Value := none
  cont : Option (List Frame) := none

instance : SEq Hd :=
  SEq.ofInj (fun h : Hd => (h.alt, h.blockable, h.active, h.result, h.cont))
    (by
      intro a b h; cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      subst h1 h2 h3 h4 h5; rfl)

/-- An `alts!!` under way (`do-alts`, async.clj 306-343): its flag, the ops still to try in the
order picked, and the `:default` option. -/
structure AltSt where
  flag : Nat
  ops : List Value
  hasDefault : Bool := false
  dflt : Value := .nil
  /-- `alts!` in a go block: with no op done at once, the block parks -/
  park : Bool := false

instance : SEq AltSt :=
  SEq.ofInj (fun a : AltSt => (a.flag, a.ops, a.hasDefault, a.dflt, a.park))
    (by
      intro a b h; cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      subst h1 h2 h3 h4 h5; rfl)

/-- `thread-call`'s body (async.clj 523-527): `(try (when-some [ret (f)] (>!! c ret)) (finally
(close! c)))`. -/
def threadBody (call : Value → List Value → M Value) (f c : Value) : Prog Value :=
  Prog.andThen
    (Prog.bind (call f []) fun v =>
      match v with
      | .nil => .ok .nil
      | _ => Prog.bind (perform (.chanPut c v true)) fun _ => .ok .nil)
    (perform (.chanClose c))

/-- The frame a `thread-call` thread starts with. -/
def threadFrame (f c : Value) : Frame :=
  { fn := .jobj "clojure.core.async$thread_call" [("f", f), ("chan", c)], args := [] }

/-- A call whose value is realized all the way down before it returns, in the world (its lazy
seqs are on the heap): how a case's result is read. -/
def realizedFn (f : Value) : Value := .jobj "clj2lean.Realized" [("f", f)]

/-- A call's program before any answer. -/
def Frame.start (call : Value → List Value → M Value) (f : Frame) : Prog Value :=
  match f.fn with
  | .jobj "clojure.core.async$thread_call" [("f", g), ("chan", c)] => threadBody call g c
  | .jobj "clj2lean.Realized" [("f", g)] => Prog.bind (call g f.args) (realizeDeep call 100000)
  | _ => call f.fn f.args

/-! The compiled explorer does not replay a frame from its start at each step: `Frame.prog`'s
implementation keeps each frame's program, keyed by its answers list (the very object), and
extends the one before by the newest answer, which `feed` gives the same. The kernel reduces the
definition. -/

structure ProgEntry where
  answers : List Value
  call : Value → List Value → M Value
  prog : Prog Value

initialize progCache : IO.Ref (Std.HashMap USize ProgEntry) ← IO.mkRef {}

@[noinline] unsafe def progCacheGet (key : USize) : Option ProgEntry :=
  unsafeBaseIO do return (← progCache.get).get? key

/-- Stores `e` and answers its program (used, so that the store is not dropped as dead code). -/
@[noinline] unsafe def progCachePut (key : USize) (e : ProgEntry) : Prog Value :=
  unsafeBaseIO do
    progCache.modify (·.insert key e)
    return e.prog

/-- The program after answers `as`: the stored one; else the longest stored prefix (or the
start) fed the answers after it, and stored for `as` alone. -/
unsafe def progAfter (call : Value → List Value → M Value) (f : Frame) (as : List Value) : Prog Value :=
  let cached (l : List Value) : Option (Prog Value) :=
    match l with
    | [] => none
    | _ :: _ =>
      match progCacheGet (ptrAddrUnsafe l) with
      | some e => if ptrEq e.answers l && ptrEq e.call call then some e.prog else none
      | none => none
  match cached as with
  | some p => p
  | none =>
    -- the answers since the newest stored prefix, oldest first
    let rec back (l : List Value) (acc : List Value) : Prog Value × List Value :=
      match l with
      | [] => (Frame.start call f, acc)
      | v :: rest =>
        match cached l with
        | some p => (p, acc)
        | none => back rest (v :: acc)
    let (base, todo) := back as []
    progCachePut (ptrAddrUnsafe as) { answers := as, call, prog := feed base todo }

unsafe def Frame.progImpl (call : Value → List Value → M Value) (f : Frame) : Prog Value :=
  progAfter call f f.answers

/-- What is left of a call's program. -/
@[implemented_by Frame.progImpl]
def Frame.prog (call : Value → List Value → M Value) (f : Frame) : Prog Value :=
  feed (Frame.start call f) f.answers.reverse

/-- A thread: its calls, innermost first (none once it finished), how it finished, and its
running transaction. -/
structure Th where
  frames : List Frame
  result : Except Err Value := .ok .nil
  tx : Option Tx := none
  /-- the handler whose promise it waits on -/
  wait : Option Nat := none
  /-- its `alts!!` under way -/
  alts : Option AltSt := none
  /-- its interrupt status (`Thread.interrupt`) -/
  interrupted : Bool := false
  /-- the `ThreadGroup` of a started `java.lang.Thread` (a heap reference), else `nil` -/
  group : Value := .nil
  /-- a future's: cancelled before it finished (`Future.cancel`) -/
  cancelled : Bool := false
  /-- how many heap objects it has made (`W.atomicHeap`: its addresses are its own) -/
  allocs : Nat := 0

instance : SEq Th :=
  SEq.ofInj (fun t : Th => (t.frames, t.result, t.tx, t.wait, t.alts, t.interrupted, t.group, t.cancelled,
      t.allocs))
    (by
      intro a b h; cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl)

/-- A heap object: its class, fields, elements (an array's), and its monitor: the thread
holding it and how many times (re-entrant). -/
structure HObj where
  cls : String
  fields : List (String × Value) := []
  elems : List Value := []
  owner : Option Nat := none
  holds : Nat := 0

instance : SEq HObj :=
  SEq.ofInj (fun o : HObj => (o.cls, o.fields, o.elems, o.owner, o.holds))
    (by
      intro a b h; cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      subst h1 h2 h3 h4 h5; rfl)

/-- The heap's objects by address, in a tree indexed like a binary heap (the root holds address
0; address `a`'s children are `2a + 1` and `2a + 2`): reading, writing and allocating touch
O(log n) nodes, in compiled code and in the kernel alike (a list would copy itself on every
allocation). Its shape depends only on the addresses used, so equal heaps are equal trees. -/
inductive HTree where
  | nil
  | node (o : Option HObj) (l r : HTree)

def HTree.get : HTree → Nat → Option HObj
  | .nil, _ => none
  | .node o l r, a =>
    if a == 0 then o
    else if a % 2 == 1 then l.get ((a - 1) / 2) else r.get ((a - 2) / 2)

/-- Address `a` set to `x` (`fuel` bounds the depth: 64 levels, far beyond any heap). -/
def HTree.set (t : HTree) (a : Nat) (x : HObj) : (fuel : Nat := 64) → HTree
  | 0 => t
  | fuel + 1 =>
    let (o, l, r) := match t with
      | .nil => ((none : Option HObj), HTree.nil, HTree.nil)
      | .node o l r => (o, l, r)
    if a == 0 then .node (some x) l r
    else if a % 2 == 1 then .node o (l.set ((a - 1) / 2) x fuel) r
    else .node o l (r.set ((a - 2) / 2) x fuel)

/-- The objects, in some fixed order (for a world's fingerprint). -/
def HTree.toList : HTree → List HObj
  | .nil => []
  | .node o l r => o.toList ++ l.toList ++ r.toList

def HTree.beq : HTree → HTree → Bool
  | .nil, .nil => true
  | .node o l r, .node o' l' r' => SEq.beq o o' && HTree.beq l l' && HTree.beq r r'
  | _, _ => false

theorem HTree.beq_sound : ∀ {a b : HTree}, HTree.beq a b = true → a = b
  | .nil, .nil, _ => rfl
  | .node o l r, .node o' l' r', h => by
    simp only [HTree.beq, Bool.and_eq_true] at h
    rw [SEq.sound h.1.1, HTree.beq_sound h.1.2, HTree.beq_sound h.2]
  | .nil, .node _ _ _, h => by simp [HTree.beq] at h
  | .node _ _ _, .nil, h => by simp [HTree.beq] at h

instance : SEq HTree := ⟨HTree.beq, HTree.beq_sound⟩

/-- The heap: its objects, and the next address. -/
structure Heap where
  tree : HTree := .nil
  size : Nat := 0

instance : SEq Heap :=
  SEq.ofInj (fun h : Heap => (h.tree, h.size))
    (by
      intro a b h; cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2; rfl)

def Heap.get (h : Heap) (a : Nat) : Option HObj := h.tree.get a
def Heap.set (h : Heap) (a : Nat) (o : HObj) : Heap :=
  if a < h.size || (h.tree.get a).isSome then { h with tree := h.tree.set a o } else h
def Heap.push (h : Heap) (o : HObj) : Heap := { tree := h.tree.set h.size o, size := h.size + 1 }

structure W where
  /-- each atom's value and version -/
  atoms : List (Value × Nat) := []
  promises : List (Option Value) := []
  threads : List Th
  /-- `lastPoint` (74) -/
  lastPoint : Nat := 0
  refs : List RefS := []
  infos : List Info := []
  /-- attempts per transaction before it fails (Java's limit is 10,000) -/
  maxAttempts : Nat := 3
  /-- `doCommute` with S1's fix: the in-transaction value from the read point -/
  fixCommute : Bool := false
  chans : List ChanS := []
  hds : List Hd := []
  /-- `put!` on a closed channel with A1's fix (core.async/tests/fix.patch): `false` only if this
  put committed its handler -/
  fixAlts : Bool := false
  /-- the heap: objects with identity and mutable fields (`Clj.heapRef`) -/
  heap : Heap := {}
  /-- each Java class used: its statics object, and the thread initializing it while it does -/
  classes : List (String × Nat × Option Nat) := []
  /-- monitors of objects that are not on the heap (an atom, a promise): the object, the thread
  holding it, how many times -/
  locks : List (Value × Nat × Nat) := []
  /-- threads switch only at synchronization actions: a thread's plain heap accesses (fields
  other than a volatile's, arrays, new objects) run on with it to its next other effect
  (`W.runLocal`). Every execution of a data-race-free program is one of these; a data race is
  not explored. -/
  atomicHeap : Bool := false
  /-- how many more timed waits may time out (`Eff.mayTimeOut`): a bound on what is explored -/
  timeouts : Nat := 0

instance : SEq W :=
  SEq.ofInj (fun w : W => (w.atoms, w.promises, w.threads, w.lastPoint, w.refs, w.infos,
      w.maxAttempts, w.fixCommute, w.chans, w.hds, w.fixAlts, w.heap, w.classes, w.locks,
      w.atomicHeap, w.timeouts))
    (by
      intro a b h; cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
      subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16; rfl)

def W.atomRef (n : Nat) : Value := .jobj "clojure.lang.Atom" [("id", .long n)]
def W.futureRef (t : Nat) : Value := .jobj "clojure.core$future_call" [("thread", .long t)]
def W.promiseRef (n : Nat) : Value := .jobj "clojure.core$promise" [("id", .long n)]
def W.refRef (n : Nat) : Value := .jobj "clojure.lang.Ref" [("id", .long n)]

/-- The index a reference of class `cls` carries in field `f`. -/
def refIndex (cls f : String) : Value → Option Nat
  | .jobj c fs =>
    if c == cls then
      match ((fs.find? (·.1 == f)).map (·.2) : Option Value) with
      | some (Value.long n) => if n ≥ 0 then some n.toNat else none
      | _ => none
    else none
  | _ => none

def W.th (w : W) (t : Nat) : Th := w.threads.getD t { frames := [] }
def W.setTh (w : W) (t : Nat) (x : Th) : W := { w with threads := w.threads.set t x }
def W.tx (w : W) (t : Nat) : Option Tx := (w.th t).tx
def W.setTx (w : W) (t : Nat) (x : Option Tx) : W := w.setTh t { w.th t with tx := x }
def W.ref (w : W) (r : Nat) : RefS := w.refs.getD r { hist := [] }
def W.setRef (w : W) (r : Nat) (x : RefS) : W := { w with refs := w.refs.set r x }
def W.info (w : W) (i : Nat) : Info := w.infos.getD i { status := .retry, startPoint := 0 }
def W.setInfo (w : W) (i : Nat) (x : Info) : W := { w with infos := w.infos.set i x }

/-- Thread `t` has finished: no call left and no transaction running. -/
def W.done (w : W) (t : Nat) : Bool := (w.th t).frames.isEmpty && (w.th t).tx.isNone

/-- Thread `t` fails with `e`: no `try` is modeled, so it leaves every call. -/
def W.fail (w : W) (t : Nat) (e : Err) : W := w.setTh t { frames := [], result := .error e }

/-- A call pushed on thread `t`. -/
def W.push (w : W) (t : Nat) (f : Frame) : W :=
  w.setTh t { w.th t with frames := f :: (w.th t).frames }

/-- The innermost call of thread `t` gets answer `v`. -/
def W.answer (w : W) (t : Nat) (v : Value) : W :=
  match (w.th t).frames with
  | f :: fs => w.setTh t { w.th t with frames := { f with answers := v :: f.answers } :: fs }
  | [] => w

/-- Calls that returned, left: each one's value is the answer to the call below it, or the
thread's result. A transaction's body is left only by its commit. -/
def W.settleN (call : Value → List Value → M Value) (t : Nat) : Nat → W → W
  | 0, w => w
  | n + 1, w =>
    let th := w.th t
    match th.frames with
    | [] => w
    | f :: fs =>
      if th.tx.any (fun x => x.phase == .body && th.frames.length == x.depth + 1) then w else
      match f.prog call with
      | .ok v =>
        match fs with
        | [] => w.setTh t { th with frames := [], result := .ok v }
        | _ :: _ => W.settleN call t n ((w.setTh t { th with frames := fs }).answer t v)
      | _ => w

def W.settle (w : W) (call : Value → List Value → M Value) (t : Nat) : W :=
  W.settleN call t (w.th t).frames.length w

/-- Thread `t`'s effect answered with `v`. -/
def W.reply (w : W) (call : Value → List Value → M Value) (t : Nat) (v : Value) : W :=
  (w.answer t v).settle call t

/-- The innermost call of thread `t` returned `v` (a transaction's body, at the commit). -/
def W.finishFrame (w : W) (call : Value → List Value → M Value) (t : Nat) (v : Value) : W :=
  let th := w.th t
  match th.frames with
  | [] => w
  | [_] => w.setTh t { th with frames := [], result := .ok v }
  | _ :: fs => (w.setTh t { th with frames := fs }).reply call t v

/-! ## The STM's steps -/

def versionAt (h : List (Value × Nat)) (p : Nat) : Option Value := (h.find? (·.2 ≤ p)).map (·.1)

def setv (l : List (Nat × Value)) (r : Nat) (v : Value) : List (Nat × Value) :=
  (r, v) :: l.filter (·.1 != r)

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

def W.canRead (w : W) (r t : Nat) : Bool := (w.ref r).writer.all (· == t)
def W.canWrite (w : W) (r : Nat) : Bool := (w.ref r).writer.isNone && (w.ref r).readers.isEmpty

/-- The `finally` (354-366): the refs locked unlocked, the ensures' read locks released, the
attempt `stop`ped with `status` (84-98). -/
def W.release (w : W) (t : Nat) (x : Tx) (status : Status) : W :=
  let w := x.locked.foldl (fun w r => w.setRef r { w.ref r with writer := none }) w
  let w := x.ensures.foldl (fun w r => w.setRef r { w.ref r with readers := (w.ref r).readers.erase t }) w
  match x.info with
  | some i => w.setInfo i { w.info i with status }
  | none => w

/-- A retry (`RetryEx`, caught at 350): the `finally`, then a new attempt of the same body (the
frames it pushed dropped), or past `maxAttempts` the error Java throws past its `RETRY_LIMIT`
(10,000, 259-263). -/
def W.retry (w : W) (t : Nat) (x : Tx) : W :=
  let w := w.release t x .retry
  let n := x.attempt + 1
  if n < w.maxAttempts then
    let th := w.th t
    w.setTh t { th with frames := th.frames.drop (th.frames.length - x.depth),
                        tx := some { depth := x.depth, body := x.body, startPoint := x.startPoint,
                                     attempt := n } }
  else w.fail t (.thrown (exceptionV "java.lang.RuntimeException" (.str "Transaction failed after reaching retry limit")))

/-- An exception out of the body or the commit: the `finally`, and the exception goes on. -/
def W.abort (w : W) (t : Nat) (x : Tx) (e : Err) : W :=
  (w.release t x .retry).fail t e

def W.running (w : W) (x : Tx) : Bool :=
  match x.info with
  | some i => (w.info i).running
  | none => false

/-- `barge` (192-203): if ten milliseconds have passed (either way) and this transaction is
older, kill the other attempt. Each outcome, with whether it barged. -/
def W.barge (w : W) (x : Tx) (other : Nat) : List (W × Bool) :=
  let o := w.info other
  if x.startPoint < o.startPoint && o.status == .running then
    [(w.setInfo other { o with status := .killed }, true), (w, false)]
  else [(w, false)]

/-- A history ring after a commit writes `v` at `cp` (322-341). -/
def RefS.install (ref : RefS) (v : Value) (cp : Nat) : RefS :=
  let hc := ref.hist.length - 1
  if (ref.faults > 0 && hc < ref.maxHistory) || hc < ref.minHistory then
    { ref with hist := (v, cp) :: ref.hist, faults := 0 }
  else { ref with hist := (v, cp) :: ref.hist.dropLast }

/-- The commit's steps, thread `t`'s transaction `x` past its body. -/
def W.commitStep (call : Value → List Value → M Value) (w : W) (t : Nat) (x : Tx) : List W :=
  match x.phase with
  | .cas =>
    -- 275
    match x.info with
    | some i =>
      if (w.info i).status == .running then
        let w := w.setInfo i { w.info i with status := .committing }
        let rs := sortNat ((x.commutes.map (·.1)).filter (!x.sets.contains ·))
        [w.setTx t (some { x with phase := .commuteLock rs 0 })]
      else [w.retry t x]
    | none => [w.retry t x]
  | .commuteLock [] _ => [w.setTx t (some { x with phase := .setLock x.sets })]
  | .commuteLock (r :: rs) 0 =>
    -- 282-284
    let was := x.ensures.contains r
    let w := if was then w.setRef r { w.ref r with readers := (w.ref r).readers.erase t } else w
    [w.setTx t (some { x with ensures := x.ensures.erase r, wasEnsured := was,
                               phase := .commuteLock (r :: rs) 1 })]
  | .commuteLock (r :: rs) _ =>
    if !w.canWrite r then [w.retry t x]
    else
      -- 285-301, holding the write lock: the functions again, on the newest value
      let w := w.setRef r { w.ref r with writer := some t }
      let x := { x with locked := x.locked ++ [r] }
      let ref := w.ref r
      if x.wasEnsured && (ref.hist.head?.map (·.2) |>.getD 0) > x.readPoint then [w.retry t x]
      else
        let apply := fun (w : W) =>
          let fs := (x.commutes.lookup r).getD []
          let res := fs.foldlM (fun v (f, args) => (call f (v :: args)).toExcept)
            ((ref.hist.head?.map (·.1)).getD .nil)
          match res with
          | .ok v => w.setTx t (some { x with vals := setv x.vals r v, phase := .commuteLock rs 0 })
          | .error e => w.abort t x e
        match ref.tinfo with
        | some o =>
          if some o != x.info && (w.info o).running then
            (w.barge x o).map fun (w', barged) => if barged then apply w' else w'.retry t x
          else [apply w]
        | none => [apply w]
  | .setLock [] => [w.setTx t (some { x with phase := .write })]
  | .setLock (r :: rs) =>
    -- 303-307
    if w.canWrite r then
      [(w.setRef r { w.ref r with writer := some t }).setTx t
        (some { x with locked := x.locked ++ [r], phase := .setLock rs })]
    else [w.retry t x]
  | .write =>
    -- 318-347: the commit point, every value written, COMMITTED; the `finally`; what
    -- follows the `dosync`, with the body's value
    let cp := w.lastPoint + 1
    let w := { w with lastPoint := cp }
    let w := x.vals.foldl (fun w (r, v) => w.setRef r ((w.ref r).install v cp)) w
    let w := w.release t x .committed
    [(w.setTx t none).finishFrame call t x.result]
  | _ => []

/-- A step of thread `t`'s transaction body at effect `e`. -/
def W.txStep (call : Value → List Value → M Value) (w : W) (t : Nat) (x : Tx) (e : Eff) : List W :=
  let go (w : W) (x : Tx) (v : Value) : W := (w.setTx t (some x)).reply call t v
  match e with
  | .refDeref r =>
    match refIndex "clojure.lang.Ref" "id" r with
    | none => [w.abort t x (.type "deref: not a ref")]
    | some ri =>
      -- `doGet` (397-422)
      if !w.running x then [w.retry t x]
      else match x.vals.lookup ri with
        | some v => [go w x v]
        | none =>
          if !w.canRead ri t then []
          else match versionAt (w.ref ri).hist x.readPoint with
            | some v => [go w x v]
            | none => [(w.setRef ri { w.ref ri with faults := (w.ref ri).faults + 1 }).retry t x]
  | .txRun f =>
    -- a nested `dosync` joins the running transaction (runInTransaction 89-95)
    [(w.push t { fn := f, args := [] }).settle call t]
  | .txSet r v =>
    match refIndex "clojure.lang.Ref" "id" r with
    | none => [w.abort t x (.type "ref-set: not a ref")]
    | some ri =>
      -- `doSet` (424-436) and `lock` (127-159)
      if !w.running x then [w.retry t x]
      else if x.commutes.any (·.1 == ri) then [w.abort t x (.type "Can't set after commute")]
      else if x.sets.contains ri && !x.setWaiting then [go w { x with vals := setv x.vals ri v } v]
      else if !x.setWaiting then
        let was := x.ensures.contains ri
        let w := if was then w.setRef ri { w.ref ri with readers := (w.ref ri).readers.erase t } else w
        [w.setTx t (some { x with sets := x.sets ++ [ri], ensures := x.ensures.erase ri,
                                   setWaiting := true })]
      else if !w.canWrite ri then [w.retry t x]
      else
        let ref := w.ref ri
        let unlock := fun (w : W) => w.setRef ri { w.ref ri with writer := none }
        if (ref.hist.head?.map (·.2) |>.getD 0) > x.readPoint then [w.retry t x]
        else
          let x' := { x with setWaiting := false, vals := setv x.vals ri v }
          let proceed := fun (w : W) => go (unlock (w.setRef ri { w.ref ri with tinfo := x.info })) x' v
          match ref.tinfo with
          | some o =>
            if some o != x.info && (w.info o).running then
              (w.barge x o).map fun (w', barged) => if barged then proceed w' else w'.retry t x
            else [proceed w]
          | none => [proceed w]
  | .txEnsure r =>
    match refIndex "clojure.lang.Ref" "id" r with
    | none => [w.abort t x (.type "ensure: not a ref")]
    | some ri =>
      -- `doEnsure` (438-465)
      if !w.running x then [w.retry t x]
      else if x.ensures.contains ri then [go w x .nil]
      else if !w.canRead ri t then []
      else
        let ref := w.ref ri
        if (ref.hist.head?.map (·.2) |>.getD 0) > x.readPoint then [w.retry t x]
        else
          let hold := fun (_ : Unit) =>
            go (w.setRef ri { ref with readers := ref.readers ++ [t] }) { x with ensures := x.ensures ++ [ri] } .nil
          match ref.tinfo with
          | some o =>
            if (w.info o).running then
              if some o != x.info then [w.retry t x] else [go w x .nil]
            else [hold ()]
          | none => [hold ()]
  | .txCommuteInit r =>
    match refIndex "clojure.lang.Ref" "id" r with
    | none => [w.abort t x (.type "commute: not a ref")]
    | some ri =>
      -- `doCommute` (467-483)
      if !w.running x then [w.retry t x]
      else match x.vals.lookup ri with
        | some v => [go w x v]
        | none =>
          if !w.canRead ri t then []
          else if w.fixCommute then
            match versionAt (w.ref ri).hist x.readPoint with
            | some v => [go w { x with vals := setv x.vals ri v } v]
            | none => [(w.setRef ri { w.ref ri with faults := (w.ref ri).faults + 1 }).retry t x]
          else
            let v := ((w.ref ri).hist.head?.map (·.1)).getD .nil
            [go w { x with vals := setv x.vals ri v } v]
  | .txCommuteRecord r f args v' =>
    match refIndex "clojure.lang.Ref" "id" r with
    | none => [w.abort t x (.type "commute: not a ref")]
    | some ri =>
      -- 484-491
      let cs := match x.commutes.lookup ri with
        | some fs => x.commutes.map fun (r', gs) => if r' == ri then (ri, fs ++ [(f, args)]) else (r', gs)
        | none => x.commutes ++ [(ri, [(f, args)])]
      [go w { x with vals := setv x.vals ri v', commutes := cs } v']
  | _ => []

/-! ## Channel operations, each one step under the channel's mutex -/

def W.chan (w : W) (i : Nat) : ChanS := w.chans.getD i { kind := 0 }
def W.setChan (w : W) (i : Nat) (c : ChanS) : W := { w with chans := w.chans.set i c }
def W.hd (w : W) (h : Nat) : Hd := w.hds.getD h { alt := false, active := false }
def W.setHd (w : W) (h : Nat) (x : Hd) : W := { w with hds := w.hds.set h x }
def W.setWait (w : W) (t : Nat) (h : Option Nat) : W := w.setTh t { w.th t with wait := h }
def W.setAlts (w : W) (t : Nat) (a : Option AltSt) : W := w.setTh t { w.th t with alts := a }

def W.active (w : W) (h : Nat) : Bool := (w.hd h).active

/-- `commit`: an alts flag goes inactive (`(reset! flag nil)`); a `fn-handler` stays active. -/
def W.commitH (w : W) (h : Nat) : W :=
  if (w.hd h).alt then w.setHd h { w.hd h with active := false } else w

/-- Frames with the innermost call answered `v`. -/
def answerFrames (fs : List Frame) (v : Value) : List Frame :=
  match fs with
  | f :: rest => { f with answers := v :: f.answers } :: rest
  | [] => []

/-- The callback run with `v` (`dispatch/run`), `[v port]` for alts: the promise delivered, or
the go block resumed on a new thread. -/
def W.deliverH (w : W) (h : Nat) (port v : Value) : W :=
  let x := w.hd h
  let r := if x.alt then Value.vec [v, port] else v
  match x.cont with
  | some fs => { w with threads := w.threads ++ [{ frames := answerFrames fs r }] }
  | none => w.setHd h { x with result := some r }

def ChanS.hasBuf (c : ChanS) : Bool := c.kind != 0

/-- `full?`: only a fixed buffer fills (buffers.clj 20-21, 41-42, 63-64, 90-91). -/
def ChanS.full (c : ChanS) : Bool := c.kind == 1 && c.items.length ≥ c.cap

/-- `add!*` (fixed: always; dropping: unless full; sliding: drops the oldest when full; promise:
the first value only). -/
def ChanS.add (c : ChanS) (v : Value) : ChanS :=
  match c.kind with
  | 2 => if c.items.length ≥ c.cap then c else { c with items := c.items ++ [v] }
  | 3 => { c with items := (if c.items.length == c.cap then c.items.drop 1 else c.items) ++ [v] }
  | 4 => if c.items.isEmpty then { c with items := [v] } else c
  | _ => { c with items := c.items ++ [v] }

/-- `remove!`: the oldest value (a promise buffer keeps its value). -/
def ChanS.remove (c : ChanS) : ChanS × Value :=
  match c.items with
  | [] => (c, .nil)
  | v :: vs => if c.kind == 4 then (c, v) else ({ c with items := vs }, v)

/-- `close-buf!`: a promise buffer never delivered holds `nil` (buffers.clj 108-110). -/
def ChanS.closeBuf (c : ChanS) : ChanS :=
  if c.kind == 4 && c.items.isEmpty then { c with items := [.nil] } else c

/-- `cleanup` (channels.clj 40-56): inactive handlers leave the queues. -/
def W.cleanup (w : W) (ci : Nat) : W :=
  let c := w.chan ci
  w.setChan ci { c with takes := c.takes.filter (fun (h, _) => w.active h),
                        puts := c.puts.filter (fun (h, _, _) => w.active h) }

/-- 95-108: buffered values to the waiting takers, in order, while any are left; inactive takers
stay. -/
def W.feedTakers (w : W) (ci : Nat) : List (Nat × Value) → List (Nat × Value) → W
  | kept, [] => w.setChan ci { w.chan ci with takes := kept.reverse }
  | kept, (h, port) :: rest =>
    if (w.chan ci).items.isEmpty then w.setChan ci { w.chan ci with takes := kept.reverse ++ (h, port) :: rest }
    else if w.active h then
      let (c, v) := (w.chan ci).remove
      W.feedTakers ((w.setChan ci c).commitH h |>.deliverH h port v) ci kept rest
    else W.feedTakers w ci ((h, port) :: kept) rest

/-- 127-142: the first waiting taker that, with the putter's handler `h`, is active. -/
def firstBoth (w : W) (h : Nat) : List (Nat × Value) → Option ((Nat × Value) × List (Nat × Value))
  | [] => none
  | (t, port) :: rest =>
    if w.active h && w.active t then some ((t, port), rest)
    else (firstBoth w h rest).map fun (x, r) => (x, (t, port) :: r)

/-- `put!` (channels.clj 74-170) of `v` on channel `ci` with handler `h` for port value `port`:
the world after, and the box (`some` answer) if it completed at once. -/
def W.putOp (w : W) (ci h : Nat) (port v : Value) : W × Option Value :=
  let w := w.cleanup ci
  let c := w.chan ci
  if c.closed then
    -- 80-86: the handler committed if active, and `false` either way (A1); with the fix, `false`
    -- only if this put committed it
    if w.active h then (w.commitH h, some (.bool false))
    else (w, if w.fixAlts then none else some (.bool false))
  else if c.hasBuf && !c.full && !c.takes.isEmpty then
    -- 88-126
    if w.active h then
      let w := (w.commitH h).setChan ci (c.add v)
      (w.feedTakers ci [] (w.chan ci).takes, some (.bool true))
    else (w, none)
  else
    match firstBoth w h c.takes with
    | some ((t, tport), rest) =>
      -- 143-147: handed to the taker
      let w := ((w.commitH h).commitH t).setChan ci { c with takes := rest }
      (w.deliverH t tport v, some (.bool true))
    | none =>
      if c.hasBuf && !c.full then
        -- 148-160
        if w.active h then ((w.commitH h).setChan ci (c.add v), some (.bool true)) else (w, none)
      else
        -- 161-170
        if w.active h && (w.hd h).blockable then
          (w.setChan ci { c with puts := c.puts ++ [(h, port, v)] }, none)
        else (w, none)

/-- 186-199: after a take from the buffer, waiting puts into it while it is not full; each
putter, active or not, leaves the queue. -/
def W.refill (w : W) (ci : Nat) : List (Nat × Value × Value) → W
  | [] => w.setChan ci { w.chan ci with puts := [] }
  | (h, port, v) :: rest =>
    if (w.chan ci).full then w.setChan ci { w.chan ci with puts := (h, port, v) :: rest }
    else if w.active h then
      let w := (w.commitH h).setChan ci ((w.chan ci).add v)
      W.refill (w.deliverH h port (.bool true)) ci rest
    else W.refill w ci rest

/-- 208-226: the first waiting put that, with the taker's handler `h`, is active; inactive
putters before it leave the queue; it stops at an active putter if `h` is inactive. -/
def firstPut (w : W) (h : Nat) :
    List (Nat × Value × Value) → Option (Nat × Value × Value) × List (Nat × Value × Value)
  | [] => (none, [])
  | (p, port, v) :: rest =>
    if w.active h && w.active p then (some (p, port, v), rest)
    else if !w.active p then firstPut w h rest
    else (none, (p, port, v) :: rest)

/-- `take!` (channels.clj 173-251) from channel `ci` with handler `h` for port value `port`. -/
def W.takeOp (w : W) (ci h : Nat) (port : Value) : W × Option Value :=
  let w := w.cleanup ci
  let c := w.chan ci
  if c.hasBuf && !c.items.isEmpty then
    -- 183-207
    if w.active h then
      let (c', v) := c.remove
      let w := (w.commitH h).setChan ci c'
      let w := if !c'.full && !c'.puts.isEmpty then w.refill ci c'.puts else w
      (w, some v)
    else (w, none)
  else
    match firstPut w h c.puts with
    | (some (p, pport, v), rest) =>
      -- 227-231
      let w := ((w.commitH h).commitH p).setChan ci { c with puts := rest }
      (w.deliverH p pport (.bool true), some v)
    | (none, rest) =>
      let c := { c with puts := rest }
      let w := w.setChan ci c
      if c.closed then
        -- 232-242
        if w.active h then
          let (c', v) := if c.hasBuf && !c.items.isEmpty then c.remove else (c, .nil)
          ((w.commitH h).setChan ci c', some v)
        else (w, none)
      else
        -- 243-251
        if (w.hd h).blockable then (w.setChan ci { c with takes := c.takes ++ [(h, port)] }, none)
        else (w, none)

/-- `close!` (channels.clj 255-281): closed; each waiting taker gets a buffered value or `nil`;
the waiting puts stay. -/
def W.closeOp (w : W) (ci : Nat) : W :=
  let w := w.cleanup ci
  let c := w.chan ci
  if c.closed then w else
  let w := w.setChan ci { c with closed := true, takes := [] }
  let w := c.takes.foldl (fun w (h, port) =>
    if w.active h then
      let (c', v) := if (w.chan ci).hasBuf && !(w.chan ci).items.isEmpty then (w.chan ci).remove
        else (w.chan ci, .nil)
      ((w.setChan ci c').commitH h).deliverH h port v
    else w) w
  w.setChan ci (w.chan ci).closeBuf

def chanIndex (v : Value) : Option Nat :=
  refIndex "clojure.core.async.impl.channels.ManyToManyChannel" "id" v

/-- A buffer argument of `chan`. -/
def bufSpec : Value → Option (Nat × Nat)
  | .nil => some (0, 0)
  | .long n => if n > 0 then some (1, n.toNat) else none
  | .jobj "clojure.core.async.impl.buffers.FixedBuffer" [("n", .long n)] =>
    if n > 0 then some (1, n.toNat) else none
  | .jobj "clojure.core.async.impl.buffers.DroppingBuffer" [("n", .long n)] => some (2, n.toNat)
  | .jobj "clojure.core.async.impl.buffers.SlidingBuffer" [("n", .long n)] => some (3, n.toNat)
  | .jobj "clojure.core.async.impl.buffers.PromiseBuffer" [] => some (4, 1)
  | _ => none

/-- Every order of a list (`random-array` gives each). -/
def inserts {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (inserts x ys).map (y :: ·)

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (inserts x)

/-- The options' key-value list as a lookup. -/
def optLookup (k : String) : List Value → Option Value
  | .kw k' :: v :: rest => if k == k' then some v else optLookup k rest
  | _ => none

/-! ## The heap's steps -/

def W.obj (w : W) (a : Nat) : Option HObj := w.heap.get a
def W.setObj (w : W) (a : Nat) (o : HObj) : W := { w with heap := w.heap.set a o }

/-- A new heap object by thread `t`: the next address; with `atomicHeap`, the thread's own next
(`k * 1024 + t` for its `k`-th), so that where an object lives does not depend on how threads
interleave. -/
def W.alloc (w : W) (t : Nat) (o : HObj) : W × Nat :=
  if w.atomicHeap then
    let th := w.th t
    let a := th.allocs * 1024 + t
    ({ w with heap := { tree := w.heap.tree.set a o, size := w.heap.size + 1 },
               threads := w.threads.set t { th with allocs := th.allocs + 1 } }, a)
  else ({ w with heap := w.heap.push o }, w.heap.size)

def npe : Err := .thrown (exceptionV "java.lang.NullPointerException" .nil)

/-- Java's `==` on what a field holds: references by identity; other values by equality (a
boxed number's identity is not modeled). -/
def sameRef (a b : Value) : Bool :=
  match heapAddr a, heapAddr b with
  | some x, some y => x == y
  | none, none => SEq.beq a b
  | _, _ => false

/-- Effects other than the STM's: atoms, futures, promises, a new ref. -/
def isPlain : Eff → Bool
  | .refDeref _ | .txRun _ | .txSet _ _ | .txEnsure _ | .txCommuteInit _ | .txCommuteRecord _ _ _ _ => false
  | _ => true

/-- A `java.lang.Thread` heap object's world thread: `some none` before it is started, `none`
for a null or unknown reference. -/
def W.javaThread (w : W) (thr : Value) : Option (Option Nat) :=
  match heapAddr thr >>= w.obj with
  | some o =>
    match o.fields.lookup "tid" with
    | some (.long u) => some (some u.toNat)
    | _ => some none
  | none => none

/-- The heap's steps (objects, fields, arrays, monitors, class statics): the worlds after the
effect, each with the answer (none when it must wait: a monitor or a class another thread holds).
A failure (null, bounds, monitor) is answered with `thrownMark`, which `performH` throws. -/
def W.heapStep (w : W) (t : Nat) (e : Eff) : List (W × Value) :=
  match e with
  | .heapNew cls fs es =>
    let (w', a) := w.alloc t { cls, fields := fs, elems := es }
    [(w', (heapRef cls a))]
  | .heapGet r f =>
    match heapAddr r >>= w.obj with
    | some o => [(w, ((o.fields.lookup f).getD .nil))]
    | none => [(w, (thrownMark npeV))]
  | .heapSet r f v =>
    match heapAddr r with
    | some a =>
      match w.obj a with
      | some o =>
        let fs := if o.fields.any (·.1 == f) then o.fields.map (fun (n, x) => if n == f then (n, v) else (n, x))
                  else o.fields ++ [(f, v)]
        [((w.setObj a { o with fields := fs }), .nil)]
      | none => [(w, (thrownMark npeV))]
    | none => [(w, (thrownMark npeV))]
  | .heapCas r f exp new =>
    match heapAddr r with
    | some a =>
      match w.obj a with
      | some o =>
        if sameRef ((o.fields.lookup f).getD .nil) exp then
          let fs := o.fields.map (fun (n, x) => if n == f then (n, new) else (n, x))
          [((w.setObj a { o with fields := fs }), (.bool true))]
        else [(w, (.bool false))]
      | none => [(w, (thrownMark npeV))]
    | none => [(w, (thrownMark npeV))]
  | .arrGet r i =>
    match heapAddr r >>= w.obj with
    | some o =>
      if i < 0 || i ≥ o.elems.length then
        [(w, (thrownMark (exceptionV "java.lang.ArrayIndexOutOfBoundsException" (.str s!"Index {i} out of bounds for length {o.elems.length}"))))]
      else [(w, (o.elems.getD i.toNat .nil))]
    | none => [(w, (thrownMark npeV))]
  | .arrSet r i v =>
    match heapAddr r with
    | some a =>
      match w.obj a with
      | some o =>
        if i < 0 || i ≥ o.elems.length then
          [(w, (thrownMark (exceptionV "java.lang.ArrayIndexOutOfBoundsException" (.str s!"Index {i} out of bounds for length {o.elems.length}"))))]
        else [((w.setObj a { o with elems := o.elems.set i.toNat v }), .nil)]
      | none => [(w, (thrownMark npeV))]
    | none => [(w, (thrownMark npeV))]
  | .arrLen r =>
    match heapAddr r >>= w.obj with
    | some o => [(w, (.long o.elems.length))]
    | none => [(w, (thrownMark npeV))]
  | .monitorEnter r =>
    match heapAddr r with
    | none =>
      -- an object off the heap (an atom, a promise): its monitor in `w.locks`
      match r with
      | .nil => [(w, (thrownMark npeV))]
      | _ =>
        match w.locks.find? (fun (x, _, _) => SEq.beq x r) with
        | none => [({ w with locks := w.locks ++ [(r, t, 1)] }, .nil)]
        | some (_, u, n) =>
          if u == t then
            [({ w with locks := w.locks.map (fun (x, v, m) => if SEq.beq x r then (x, v, n + 1) else (x, v, m)) }, .nil)]
          else []
    | some a =>
      match w.obj a with
      | some o =>
        match o.owner with
        | none => [((w.setObj a { o with owner := some t, holds := 1 }), .nil)]
        | some u =>
          if u == t then [((w.setObj a { o with holds := o.holds + 1 }), .nil)]
          else []  -- another thread holds it: wait
      | none => [(w, (thrownMark npeV))]
  | .monitorExit r =>
    match heapAddr r with
    | none =>
      match w.locks.find? (fun (x, _, _) => SEq.beq x r) with
      | some (_, u, n) =>
        if u == t then
          let ls := if n ≤ 1 then w.locks.filter (fun (x, _, _) => !SEq.beq x r)
                    else w.locks.map (fun (x, v, m) => if SEq.beq x r then (x, v, n - 1) else (x, v, m))
          [({ w with locks := ls }, .nil)]
        else [(w, (thrownMark (exceptionV "java.lang.IllegalMonitorStateException" .nil)))]
      | none => [(w, (thrownMark (exceptionV "java.lang.IllegalMonitorStateException" .nil)))]
    | some a =>
      match w.obj a with
      | some o =>
        if o.owner == some t then
          let o' := if o.holds ≤ 1 then { o with owner := none, holds := 0 } else { o with holds := o.holds - 1 }
          [((w.setObj a o'), .nil)]
        else [(w, (thrownMark (exceptionV "java.lang.IllegalMonitorStateException" .nil)))]
      | none => [(w, (thrownMark npeV))]
  | .awaitFlag r f =>
    match heapAddr r >>= w.obj with
    | some o => if truthy ((o.fields.lookup f).getD .nil) then [(w, .bool true)] else []
    | none => [(w, (thrownMark npeV))]
  | .monitorRelease r =>
    match heapAddr r >>= w.obj with
    | some o =>
      if o.owner == some t then
        [((w.setObj ((heapAddr r).getD 0) { o with owner := none, holds := 0 }), .long o.holds)]
      else [(w, (thrownMark (exceptionV "java.lang.IllegalMonitorStateException" .nil)))]
    | none => [(w, (thrownMark npeV))]
  | .monitorAcquire r holds =>
    match heapAddr r >>= w.obj with
    | some o =>
      match o.owner with
      | none => [((w.setObj ((heapAddr r).getD 0) { o with owner := some t, holds := holds }), .nil)]
      | some _ => []
    | none => [(w, (thrownMark npeV))]
  | .classStatics cls =>
    match w.classes.lookup cls with
    | none =>
      let (w', a) := w.alloc t { cls := "static " ++ cls }
      [(({ w' with classes := w.classes ++ [(cls, a, some t)] } : W),
        .vec [heapRef ("static " ++ cls) a, .bool true])]
    | some (a, none) => [(w, (.vec [heapRef ("static " ++ cls) a, .bool false]))]
    | some (a, some u) =>
      if u == t then [(w, (.vec [heapRef ("static " ++ cls) a, .bool false]))]
      else []  -- another thread is initializing it: wait
  | .classInitDone cls =>
    let cs := w.classes.map (fun (c, a, u) => if c == cls then (c, a, none) else (c, a, u))
    [(({ w with classes := cs } : W), .nil)]
  | _ => []

/-- The answer to an atom's, a future's or a promise's effect, at thread `t`. -/
def W.plainStep (call : Value → List Value → M Value) (w : W) (t : Nat) (e : Eff) : List W :=
  let fail (msg : String) : List W := [w.fail t (.type msg)]
  match e with
  | .atomNew v =>
    let n := w.atoms.length
    [{ w with atoms := w.atoms ++ [(v, 0)] }.reply call t (W.atomRef n)]
  | .atomRead a =>
    match refIndex "clojure.lang.Atom" "id" a >>= (w.atoms[·]?) with
    | some (v, ver) => [w.reply call t (.vec [v, .long ver])]
    | none => fail "deref: not an atom"
  | .atomCas a ver nv =>
    match refIndex "clojure.lang.Atom" "id" a with
    | some i =>
      match w.atoms[i]? with
      | some (_, ver') =>
        if ver' == ver then
          [{ w with atoms := w.atoms.set i (nv, ver + 1) }.reply call t (.bool true)]
        else [w.reply call t (.bool false)]
      | none => fail "swap!: not an atom"
    | none => fail "swap!: not an atom"
  | .atomCasValue a old nv =>
    match refIndex "clojure.lang.Atom" "id" a with
    | some i =>
      match w.atoms[i]? with
      | some (v, ver) =>
        if equiv v old then
          [{ w with atoms := w.atoms.set i (nv, ver + 1) }.reply call t (.bool true)]
        else [w.reply call t (.bool false)]
      | none => fail "compare-and-set!: not an atom"
    | none => fail "compare-and-set!: not an atom"
  | .atomSet a v =>
    match refIndex "clojure.lang.Atom" "id" a with
    | some i =>
      match w.atoms[i]? with
      | some (_, ver) => [{ w with atoms := w.atoms.set i (v, ver + 1) }.reply call t v]
      | none => fail "reset!: not an atom"
    | none => fail "reset!: not an atom"
  | .spawn f =>
    let n := w.threads.length
    let w' : W := { w with threads := w.threads ++ [{ frames := [{ fn := f, args := [] }] }] }
    [w'.reply call t (W.futureRef n)]
  | .await x =>
    let interrupted := (w.th t).interrupted
    let ie : W × Value :=
      (w.setTh t { w.th t with interrupted := false },
       thrownMark (exceptionV "java.lang.InterruptedException" .nil))
    match refIndex "clojure.core$future_call" "thread" x with
    | some u =>
      if u < w.threads.length then
        -- `FutureTask.get` (JDK 21): done, its outcome; else interrupted, InterruptedException;
        -- else it waits
        if (w.th u).cancelled then
          [w.reply call t (thrownMark (exceptionV "java.util.concurrent.CancellationException" .nil))]
        else if w.done u then
          match (w.th u).result with
          | .ok v => [w.reply call t v]
          | .error e =>
            -- the thread's exception as the cause of an ExecutionException
            match e.exception with
            | some (_, x, _) =>
              [w.reply call t (thrownMark (.jobj "java.util.concurrent.ExecutionException"
                [("message", .str "exception in the future"), ("data", .nil), ("cause", x)]))]
            | none => [w.fail t e]
        else if interrupted then [ie.1.reply call t ie.2]
        else []
      else fail "deref: no such future"
    | none =>
      match refIndex "clojure.core$promise" "id" x with
      | some i =>
        -- a promise's deref is `CountDownLatch.await` (core.clj `promise`): the interrupt
        -- status first (AQS `acquireSharedInterruptibly`), then the latch
        if interrupted then [ie.1.reply call t ie.2]
        else
          match w.promises[i]? with
          | some (some v) => [w.reply call t v]
          | some none => []
          | none => fail "deref: no such promise"
      | none => fail "deref: not a reference"
  | .promiseNew =>
    let n := w.promises.length
    [{ w with promises := w.promises ++ [none] }.reply call t (W.promiseRef n)]
  | .deliver p v =>
    match refIndex "clojure.core$promise" "id" p with
    | some i =>
      match w.promises[i]? with
      | some none => [{ w with promises := w.promises.set i (some v) }.reply call t p]
      | some (some _) => [w.reply call t .nil]
      | none => fail "deliver: no such promise"
    | none => fail "deliver: not a promise"
  | .refNew v =>
    let n := w.refs.length
    let r0 : RefS := { hist := [(v, 0)] }
    [({ w with refs := w.refs ++ [r0] } : W).reply call t (W.refRef n)]
  | .chanNew b =>
    match bufSpec b with
    | some (kind, cap) =>
      let n := w.chans.length
      let c0 : ChanS := { kind, cap }
      [({ w with chans := w.chans ++ [c0] } : W).reply call t (chanRef n)]
    | none => [w.fail t (.thrown (exceptionV "java.lang.AssertionError" (.str "Assert failed: fixed buffers must have size > 0")))]
  | .chanPut c v blockable =>
    match chanIndex c with
    | some ci =>
      -- a new `fn-handler`; dropped again unless it waits in the queue
      let h := w.hds.length
      let w1 : W := { w with hds := w.hds ++ [{ alt := false, blockable }] }
      match w1.putOp ci h c v with
      | (w2, some r) => [({ w2 with hds := w2.hds.take h } : W).reply call t r]
      | (w2, none) =>
        if blockable then [w2.setWait t (some h)]
        else [({ w2 with hds := w2.hds.take h } : W).reply call t .nil]
    | none => fail ">!!: not a channel"
  | .chanTake c blockable =>
    match chanIndex c with
    | some ci =>
      let h := w.hds.length
      let w1 : W := { w with hds := w.hds ++ [{ alt := false, blockable }] }
      match w1.takeOp ci h c with
      | (w2, some r) => [({ w2 with hds := w2.hds.take h } : W).reply call t r]
      | (w2, none) =>
        if blockable then [w2.setWait t (some h)]
        else [({ w2 with hds := w2.hds.take h } : W).reply call t .nil]
    | none => fail "<!!: not a channel"
  | .chanClose c =>
    match chanIndex c with
    | some ci => [(w.closeOp ci).reply call t .nil]
    | none => fail "close!: not a channel"
  | .alts ports opts =>
    -- `do-alts` 306-322: a flag, the put ops checked, an order (`:priority` keeps the given one)
    let ops := match ports with | .vec xs | .lst xs => xs | _ => []
    if ops.isEmpty then [w.fail t (.thrown (exceptionV "java.lang.AssertionError" (.str "Assert failed: alts must have at least one channel operation")))]
    else if ops.any (fun o => match o with | .vec [_, .nil] => true | _ => false) then
      [w.fail t (.thrown (exceptionV "java.lang.AssertionError" (.str "Assert failed: can't put nil on channel")))]
    else
      let h := w.hds.length
      let w1 : W := { w with hds := w.hds ++ [{ alt := true }] }
      let priority := match optLookup "priority" opts with
        | some .nil | some (.bool false) | none => false
        | _ => true
      let (hasDefault, dflt) := match optLookup "default" opts with
        | some v => (true, v)
        | none => (false, .nil)
      let orders := if priority then [ops] else perms ops
      orders.map fun o => w1.setAlts t (some { flag := h, ops := o, hasDefault, dflt })
  | .parkTake c =>
    match chanIndex c with
    | some ci =>
      let h := w.hds.length
      let w1 : W := { w with hds := w.hds ++ [{ alt := false, cont := some (w.th t).frames }] }
      match w1.takeOp ci h c with
      | (w2, some r) => [({ w2 with hds := w2.hds.take h } : W).reply call t r]
      | (w2, none) => [w2.setTh t { frames := [] }]
    | none => fail "<!: not a channel"
  | .parkPut c v =>
    match chanIndex c with
    | some ci =>
      let h := w.hds.length
      let w1 : W := { w with hds := w.hds ++ [{ alt := false, cont := some (w.th t).frames }] }
      match w1.putOp ci h c v with
      | (w2, some r) => [({ w2 with hds := w2.hds.take h } : W).reply call t r]
      | (w2, none) => [w2.setTh t { frames := [] }]
    | none => fail ">!: not a channel"
  | .parkAlts ports opts =>
    let ops := match ports with | .vec xs | .lst xs => xs | _ => []
    if ops.isEmpty then [w.fail t (.thrown (exceptionV "java.lang.AssertionError" (.str "Assert failed: alts must have at least one channel operation")))]
    else if ops.any (fun o => match o with | .vec [_, .nil] => true | _ => false) then
      [w.fail t (.thrown (exceptionV "java.lang.AssertionError" (.str "Assert failed: can't put nil on channel")))]
    else
      let h := w.hds.length
      let w1 : W := { w with hds := w.hds ++ [{ alt := true, cont := some (w.th t).frames }] }
      let priority := match optLookup "priority" opts with
        | some .nil | some (.bool false) | none => false
        | _ => true
      let (hasDefault, dflt) := match optLookup "default" opts with
        | some v => (true, v)
        | none => (false, .nil)
      let orders := if priority then [ops] else perms ops
      orders.map fun o => w1.setAlts t (some { flag := h, ops := o, hasDefault, dflt, park := true })
  | .heapNew _ _ _ | .heapGet _ _ | .heapSet _ _ _ | .heapCas _ _ _ _ | .arrGet _ _ | .arrSet _ _ _
  | .arrLen _ | .monitorEnter _ | .monitorExit _ | .classStatics _ | .classInitDone _
  | .monitorRelease _ | .monitorAcquire _ _ | .awaitFlag _ _ =>
    (w.heapStep t e).map fun (w', v) => w'.reply call t v
  | .mayTimeOut =>
    match w.timeouts with
    | 0 => [w.reply call t (.bool false)]
    | k + 1 => [w.reply call t (.bool false), ({ w with timeouts := k } : W).reply call t (.bool true)]
  | .threadStart thr =>
    match heapAddr thr with
    | some a =>
      match w.obj a with
      | some o =>
        match o.fields.lookup "tid" with
        | some _ => [w.reply call t (thrownMark (exceptionV "java.lang.IllegalThreadStateException" .nil))]
        | none =>
          let n := w.threads.length
          let target := (o.fields.lookup "target").getD .nil
          let grp := (o.fields.lookup "group").getD .nil
          let w1 : W := { w with threads := w.threads ++ [{ frames := [{ fn := target, args := [] }], group := grp }] }
          [(w1.setObj a { o with fields := o.fields ++ [("tid", .long n)] }).reply call t .nil]
      | none => [w.reply call t (thrownMark npeV)]
    | none => [w.reply call t (thrownMark npeV)]
  | .threadJoin thr =>
    -- `Thread.join` (JDK 21): `while (isAlive()) wait(0)`; `wait` throws InterruptedException
    -- if this thread is interrupted
    match w.javaThread thr with
    | some (some u) =>
      if w.done u then [w.reply call t .nil]
      else if (w.th t).interrupted then
        [(w.setTh t { w.th t with interrupted := false }).reply call t
          (thrownMark (exceptionV "java.lang.InterruptedException" .nil))]
      else []
    | some none => [w.reply call t .nil]
    | none => [w.reply call t (thrownMark npeV)]
  | .threadAlive thr =>
    match w.javaThread thr with
    | some (some u) => [w.reply call t (.bool !(w.done u))]
    | some none => [w.reply call t (.bool false)]
    | none => [w.reply call t (thrownMark npeV)]
  | .threadInterrupt thr =>
    match w.javaThread thr with
    | some (some u) =>
      let w1 := if w.done u then w else w.setTh u { w.th u with interrupted := true }
      [w1.reply call t .nil]
    | some none => [w.reply call t .nil]
    | none => [w.reply call t (thrownMark npeV)]
  | .groupInterrupt g =>
    match heapAddr g with
    | some _ =>
      let w1 := (List.range w.threads.length).foldl (fun (w' : W) u =>
        if !(w'.done u) && SEq.beq (w'.th u).group g then w'.setTh u { w'.th u with interrupted := true }
        else w') w
      [w1.reply call t .nil]
    | none => [w.reply call t (thrownMark npeV)]
  | .interruptStatus clear =>
    let st := (w.th t).interrupted
    let w1 := if clear then w.setTh t { w.th t with interrupted := false } else w
    [w1.reply call t (.bool st)]
  | .sleep =>
    if (w.th t).interrupted then
      [(w.setTh t { w.th t with interrupted := false }).reply call t
        (thrownMark (exceptionV "java.lang.InterruptedException" (.str "sleep interrupted")))]
    else [w.reply call t .nil]
  | .latchAwait l =>
    if (w.th t).interrupted then
      [(w.setTh t { w.th t with interrupted := false }).reply call t
        (thrownMark (exceptionV "java.lang.InterruptedException" .nil))]
    else
      match heapAddr l >>= w.obj with
      | some o =>
        match o.fields.lookup "count" with
        | some (.long c) => if c ≤ 0 then [w.reply call t .nil] else []
        | _ => [w.reply call t .nil]
      | none => [w.reply call t (thrownMark npeV)]
  | .futureCancel f mayInterrupt =>
    match refIndex "clojure.core$future_call" "thread" f with
    | some u =>
      if w.done u || (w.th u).cancelled then [w.reply call t (.bool false)]
      else
        let th := w.th u
        let w1 := w.setTh u { th with cancelled := true, interrupted := th.interrupted || mayInterrupt }
        [w1.reply call t (.bool true)]
    | none => fail "future-cancel: not a future"
  | .pending x =>
    match refIndex "clojure.core$future_call" "thread" x with
    | some u => [w.reply call t (.bool (w.done u))]
    | none =>
      match refIndex "clojure.core$promise" "id" x with
      | some i => [w.reply call t (.bool (match w.promises[i]? with | some (some _) => true | _ => false))]
      | none => fail "realized?: not a future or a promise"
  | .latchCountDown l =>
    match heapAddr l with
    | some a =>
      match w.obj a with
      | some o =>
        match o.fields.lookup "count" with
        | some (.long c) =>
          if c > 0 then
            let fs := o.fields.map (fun (n, x) => if n == "count" then (n, .long (c - 1)) else (n, x))
            [(w.setObj a { o with fields := fs }).reply call t .nil]
          else [w.reply call t .nil]
        | _ => [w.reply call t .nil]
      | none => [w.reply call t (thrownMark npeV)]
    | none => [w.reply call t (thrownMark npeV)]
  | .threadCall f =>
    -- a channel of one, and a new thread running `thread-call`'s body
    let n := w.chans.length
    let c0 : ChanS := { kind := 1, cap := 1 }
    let w' : W := { w with chans := w.chans ++ [c0],
                           threads := w.threads ++ [{ frames := [threadFrame f (chanRef n)] }] }
    [w'.reply call t (chanRef n)]
  | _ => []

/-- The steps thread `t` can take (none if it has finished or waits): an effect answered, a call
returned, or a step of its transaction. `call` runs a function value (the generated dispatcher):
a frame's call, and `commute`'s functions at the commit. -/
def W.step0 (call : Value → List Value → M Value) (w : W) (t : Nat) : List W :=
  if t ≥ w.threads.length then [] else
  let th := w.th t
  match th.wait, th.alts with
  | some h, _ =>
    -- waiting on a promise: the callback's value, once delivered
    match (w.hd h).result with
    | some v => [(w.setWait t none).reply call t v]
    | none => []
  | none, some st =>
    -- `do-alts` 324-343: one port op a step, under that channel's mutex
    match st.ops with
    | op :: rest =>
      let (port, put, v) := match op with
        | .vec [p, v] => (p, true, v)
        | p => (p, false, Value.nil)
      match chanIndex port with
      | none => [w.fail t (.type "alts!!: not a channel")]
      | some ci =>
        match (if put then w.putOp ci st.flag port v else w.takeOp ci st.flag port) with
        | (w', some r) => [(w'.setAlts t none).reply call t (.vec [r, port])]
        | (w', none) => [w'.setAlts t (some { st with ops := rest })]
    | [] =>
      if st.hasDefault && w.active st.flag then
        [((w.commitH st.flag).setAlts t none).reply call t (.vec [st.dflt, .kw "default"])]
      else if st.park then [w.setTh t { frames := [] }]
      else [(w.setAlts t none).setWait t (some st.flag)]
  | none, none =>
  match th.tx with
  | some x =>
    match x.phase with
    | .begin =>
      -- 266-272: a read point; the first attempt's is the start point; a new `Info`; the body
      let p := w.lastPoint + 1
      let sp := if x.attempt == 0 then p else x.startPoint
      let inf : Info := { status := .running, startPoint := sp }
      let w : W := { w with lastPoint := p, infos := w.infos ++ [inf] }
      let w := w.setTx t (some { x with readPoint := p, startPoint := sp,
                                        info := some (w.infos.length - 1), phase := .body })
      [(w.push t { fn := x.body, args := [] }).settle call t]
    | .body =>
      match th.frames with
      | [] => []
      | f :: _ =>
        match f.prog call with
        | .ok v =>
          -- the body returned: the commit starts
          w.commitStep call t { x with result := v, phase := .cas }
        | .error e => [w.abort t x e]
        | .eff e _ => if isPlain e then w.plainStep call t e else w.txStep call t x e
    | _ => w.commitStep call t x
  | none =>
    match th.frames with
    | [] => []
    | f :: _ =>
      match f.prog call with
      | .ok _ => [w.settle call t]
      | .error e => [w.fail t e]
      | .eff e _ =>
        match e with
        | .txRun f => [w.setTx t (some { depth := th.frames.length, body := f })]
        | .refDeref r =>
          -- outside a transaction: the newest committed value (Ref.currentVal, read lock held)
          match refIndex "clojure.lang.Ref" "id" r with
          | some ri =>
            if w.canRead ri t then
              match (w.ref ri).hist.head? with
              | some (v, _) => [w.reply call t v]
              | none => [w.fail t (.type "deref: no such ref")]
            else []
          | none => [w.fail t (.type "deref: not a ref")]
        | .txSet _ _ | .txEnsure _ | .txCommuteInit _ | .txCommuteRecord _ _ _ _ =>
          [w.fail t (.thrown (exceptionV "java.lang.IllegalStateException" (.str "No transaction running")))]
        | _ => w.plainStep call t e

/-- A plain heap access (`W.atomicHeap`): a new object, an array's element or length, a field of
an object that is not a volatile. -/
def isLocalHeap : Eff → Bool
  | .heapNew _ _ _ | .arrGet _ _ | .arrSet _ _ _ | .arrLen _ => true
  | .heapGet r _ | .heapSet r _ _ =>
    !(r matches .jobj "clojure.lang.Volatile" _ || r matches .jobj "java.util.concurrent.atomic.AtomicInteger" _)
  | _ => false

/-- A plain heap access, or a class's statics once it is initialized (JLS 12.4.2 step 4: no
lock taken then). -/
def W.isLocal (w : W) (e : Eff) : Bool :=
  isLocalHeap e ||
  (match e with
   | .classStatics cls => (w.classes.lookup cls).any (·.2.isNone)
   | _ => false)

/-- Thread `t`'s program `p` run on through its plain heap accesses, each answer recorded in its
frame (the continuation followed, not the frame replayed). -/
def W.runLocalK (t : Nat) : Nat → W → Prog Value → W
  | 0, w, _ => w
  | n + 1, w, .eff e k =>
    if w.isLocal e then
      match w.heapStep t e with
      | [(w', v)] => W.runLocalK t n (w'.answer t v) (k v)
      | _ => w
    else w
  | _, w, _ => w

/-- With `atomicHeap`, thread `t` runs on through its plain heap accesses and the statics of
initialized classes (outside a transaction), to its next other effect. -/
def W.runLocal (call : Value → List Value → M Value) (t : Nat) (fuel : Nat) (w : W) : W :=
  let th := w.th t
  if th.wait.isSome || th.alts.isSome || th.tx.isSome then w else
  match th.frames with
  | [] => w
  | f :: _ => (W.runLocalK t fuel w (f.prog call)).settle call t

/-- The steps thread `t` can take (`W.step0`), each run on through its plain heap accesses when
the world is `atomicHeap`. -/
def W.step (call : Value → List Value → M Value) (w : W) (t : Nat) : List W :=
  (w.step0 call t).map fun w' => if w'.atomicHeap then w'.runLocal call t 1000000 else w'

/-- Every step any thread can take. -/
def W.next (call : Value → List Value → M Value) (w : W) : List W :=
  (List.range w.threads.length).flatMap (w.step call)

/-- `w'` is reachable from `w`. -/
inductive Reach (call : Value → List Value → M Value) : W → W → Prop
  | refl (w : W) : Reach call w w
  | step {w w₁ w₂ : W} : Reach call w w₁ → w₂ ∈ w₁.next call → Reach call w w₂

theorem Reach.trans {call : Value → List Value → M Value} {a b c : W}
    (h₁ : Reach call a b) (h₂ : Reach call b c) : Reach call a c := by
  induction h₂ with
  | refl => exact h₁
  | step _ hn ih => exact Reach.step ih hn

/-- No thread can step: every thread finished, or the rest wait. -/
def W.final (call : Value → List Value → M Value) (w : W) : Prop := w.next call = []

/-- A world whose only thread runs `(f args)`. -/
def W.start (f : Value) (args : List Value) (fixCommute : Bool := false) (maxAttempts : Nat := 3)
    (fixAlts : Bool := false) (atomicHeap : Bool := false) (timeouts : Nat := 0) : W :=
  { threads := [{ frames := [{ fn := f, args }] }], fixCommute, maxAttempts, fixAlts, atomicHeap,
    timeouts }

/-- How the main thread ended: its value, its error, or `waiting` (it never finished: a
deadlock). -/
def W.mainResult (w : W) : Except Err Value :=
  if w.done 0 then (w.th 0).result else .error (.unsupported "waiting")

theorem mem_next {call : Value → List Value → M Value} {w w₁ : W} {t : Nat}
    (h : w₁ ∈ w.step call t) : w₁ ∈ w.next call := by
  have ht : t < w.threads.length := by
    by_cases hlt : t < w.threads.length
    · exact hlt
    · unfold W.step W.step0 at h
      rw [if_pos (by omega)] at h
      simp at h
  simp only [W.next, List.mem_flatMap, List.mem_range]
  exact ⟨t, ht, h⟩

/-! ## Every reachable world, listed

A set of worlds kept as a search tree on a cheap fingerprint (`W.key`), each bucket a list. A
set that holds the start and every successor of every member holds every reachable world
(`reach_closed`), so a property checked on its members holds for every schedule. -/

def mixKey (h n : Nat) : Nat := (h * 1000003 + n) % 4294967291

def Frame.key (f : Frame) : Nat := mixKey f.args.length f.answers.length

def Phase.code : Phase → Nat
  | .begin => 1 | .body => 2 | .cas => 3 | .commuteLock rs k => 4 + 7 * rs.length + k
  | .setLock rs => 5 + 7 * rs.length | .write => 6

def Th.key (t : Th) : Nat :=
  let h := t.frames.foldl (fun h f => mixKey h f.key) t.frames.length
  let h := mixKey h (match t.result with | .ok _ => 1 | .error _ => 2)
  let h := mixKey h ((t.wait.getD 997) + 31 * (t.alts.map (·.ops.length + 1)).getD 0)
  match t.tx with
  | none => h
  | some x => mixKey (mixKey (mixKey (mixKey h x.phase.code) x.attempt) x.readPoint)
      (x.vals.length + 13 * x.locked.length + 101 * x.ensures.length)

def RefS.key (r : RefS) : Nat :=
  mixKey (mixKey (mixKey r.hist.length r.readers.length) (r.writer.getD 7)) (r.tinfo.getD 11)

def W.key (w : W) : Nat :=
  let h := w.atoms.foldl (fun h a => mixKey h a.2) w.lastPoint
  let h := w.promises.foldl (fun h p => mixKey h (if p.isSome then 1 else 2)) h
  let h := w.threads.foldl (fun h t => mixKey h t.key) h
  let h := w.refs.foldl (fun h r => mixKey h r.key) h
  let h := w.infos.foldl (fun h i => mixKey h (match i.status with
    | .running => 1 | .committing => 2 | .retry => 3 | .killed => 4 | .committed => 5)) h
  let h := w.chans.foldl (fun h c => mixKey h (c.items.length + 7 * c.puts.length +
    49 * c.takes.length + (if c.closed then 343 else 0))) h
  let h := w.hds.foldl (fun h x => mixKey h ((if x.active then 1 else 2) + (if x.result.isSome then 4 else 0) +
    (if x.cont.isSome then 8 else 0))) h
  let h := w.heap.tree.toList.foldl (fun h o => mixKey h (o.fields.length + 3 * o.elems.length + (o.owner.getD 5) + 7 * o.holds)) h
  mixKey h w.classes.length

inductive WSet where
  | leaf
  | node (l : WSet) (k : Nat) (ws : List W) (r : WSet)

def WSet.find : WSet → Nat → List W
  | .leaf, _ => []
  | .node l k ws r, k' => if k' < k then l.find k' else if k < k' then r.find k' else ws

def WSet.mem (s : WSet) (w : W) : Bool := (s.find w.key).any (SEq.beq w)

def WSet.add : WSet → Nat → W → WSet
  | .leaf, k', w => .node .leaf k' [w] .leaf
  | .node l k ws r, k', w =>
    if k' < k then .node (l.add k' w) k ws r
    else if k < k' then .node l k ws (r.add k' w)
    else .node l k (w :: ws) r

def WSet.insert (s : WSet) (w : W) : WSet := s.add w.key w

def WSet.toList : WSet → List W
  | .leaf => []
  | .node l _ ws r => l.toList ++ ws ++ r.toList

def WSet.size (s : WSet) : Nat := s.toList.length

theorem WSet.find_sub : ∀ (s : WSet) (k : Nat) (w : W), w ∈ s.find k → w ∈ s.toList
  | .leaf, _, _, h => by simp [WSet.find] at h
  | .node l k ws r, k', w, h => by
    simp only [WSet.find] at h
    simp only [WSet.toList, List.mem_append]
    split at h
    · exact Or.inl (Or.inl (WSet.find_sub l k' w h))
    · split at h
      · exact Or.inr (WSet.find_sub r k' w h)
      · exact Or.inl (Or.inr h)

theorem WSet.mem_sound {s : WSet} {w : W} (h : s.mem w = true) : w ∈ s.toList := by
  simp only [WSet.mem, List.any_eq_true] at h
  obtain ⟨x, hx, he⟩ := h
  rw [SEq.sound he]
  exact WSet.find_sub s _ x hx

/-- New successors of `w` added to `s`, and the list of them. -/
def W.addNew (s : WSet) (ws : List W) : WSet × List W :=
  ws.foldl (fun acc w' => if acc.1.mem w' then acc else (acc.1.insert w', w' :: acc.2)) (s, [])

/-- Every world reachable from the worklist, at most `n` of them expanded; `none` if the bound
cut it. -/
def W.explore (call : Value → List Value → M Value) : Nat → WSet → List W → Option WSet
  | 0, _, _ => none
  | _ + 1, s, [] => some s
  | n + 1, s, w :: ws =>
    let (s', new) := W.addNew s (w.next call)
    W.explore call n s' (new ++ ws)

/-- Every world reachable from `w` (at most `n` expanded). -/
def W.space (call : Value → List Value → M Value) (w : W) (n : Nat) : WSet :=
  (W.explore call n (WSet.leaf.insert w) [w]).getD .leaf

/-- `s` holds `w0` and every successor of each member, and `p` holds at each member no thread
can step from. -/
def W.checkAll (call : Value → List Value → M Value) (w0 : W) (s : WSet) (p : W → Bool) : Bool :=
  s.mem w0 && s.toList.all (fun w =>
    let ns := w.next call
    ns.all s.mem && (!ns.isEmpty || p w))

theorem reach_closed (call : Value → List Value → M Value) (S : List W)
    (hS : ∀ w ∈ S, ∀ w' ∈ w.next call, w' ∈ S) {w0 w : W} (h0 : w0 ∈ S)
    (hr : Reach call w0 w) : w ∈ S := by
  induction hr with
  | refl => exact h0
  | step _ hn ih => exact hS _ ih _ hn

/-- A property of every world a run can end in, for every schedule: checked on a closed set. -/
theorem W.checkAll_sound (call : Value → List Value → M Value) (w0 : W) (s : WSet)
    (p : W → Bool) (h : W.checkAll call w0 s p = true) :
    ∀ w, Reach call w0 w → w.final call → p w = true := by
  intro w hr hf
  simp only [W.checkAll, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h0, hall⟩ := h
  have hclosed : ∀ w ∈ s.toList, ∀ w' ∈ w.next call, w' ∈ s.toList := by
    intro w hw w' hw'
    have := (hall w hw).1
    exact WSet.mem_sound (this w' hw')
  have hw := reach_closed call s.toList hclosed (WSet.mem_sound h0) hr
  have := (hall w hw).2
  unfold W.final at hf
  simpa [hf] using this

/-! ## One run, for theorems that some schedule does something -/

/-- A run: at each step, which thread and which of its steps. -/
def W.runPath (call : Value → List Value → M Value) : W → List (Nat × Nat) → Option W
  | w, [] => some w
  | w, (t, i) :: rest =>
    match (w.step call t)[i]? with
    | some w' => W.runPath call w' rest
    | none => none

theorem W.runPath_reach (call : Value → List Value → M Value) :
    ∀ (w : W) (path : List (Nat × Nat)) (w' : W), W.runPath call w path = some w' → Reach call w w'
  | w, [], w', h => by simp [W.runPath] at h; subst h; exact Reach.refl w
  | w, (t, i) :: rest, w', h => by
    simp only [W.runPath] at h
    split at h
    · next w₁ hw₁ =>
      have hm : w₁ ∈ w.next call := mem_next (List.mem_of_getElem? hw₁)
      exact Reach.trans (Reach.step (Reach.refl w) hm) (W.runPath_reach call w₁ rest w' h)
    · simp at h

def withIndex {α : Type} : List α → Nat → List (α × Nat)
  | [], _ => []
  | x :: xs, i => (x, i) :: withIndex xs (i + 1)

/-- A run from `w` to a world where `goal` holds, searched depth first (at most `n` worlds
expanded). -/
def W.search (call : Value → List Value → M Value) (goal : W → Bool) :
    Nat → WSet → List (W × List (Nat × Nat)) → Option (List (Nat × Nat))
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | n + 1, s, (w, path) :: ws =>
    if goal w then some path.reverse else
    let succs := (List.range w.threads.length).flatMap fun t =>
      (withIndex (w.step call t) 0).map fun (w', i) => (w', (t, i) :: path)
    let (s', new) := succs.foldl (fun (acc : WSet × List (W × List (Nat × Nat))) (w', p) =>
      if acc.1.mem w' then acc else (acc.1.insert w', (w', p) :: acc.2)) (s, [])
    W.search call goal n s' (new.reverse ++ ws)

/-- A run that ends where `p` holds and no thread can step. -/
def W.endsWith (call : Value → List Value → M Value) (w0 : W) (path : List (Nat × Nat))
    (p : W → Bool) : Bool :=
  match W.runPath call w0 path with
  | some w => (w.next call).isEmpty && p w
  | none => false

theorem W.endsWith_sound (call : Value → List Value → M Value) (w0 : W)
    (path : List (Nat × Nat)) (p : W → Bool) (h : W.endsWith call w0 path p = true) :
    ∃ w, Reach call w0 w ∧ w.final call ∧ p w = true := by
  unfold W.endsWith at h
  split at h
  · next w hw =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨w, W.runPath_reach call w0 path w hw, h.1, h.2⟩
  · simp at h

/-- A run from `w0` that ends where `p` holds and no thread can step, searched. -/
def W.findEnd (call : Value → List Value → M Value) (w0 : W) (p : W → Bool) (n : Nat) :
    List (Nat × Nat) :=
  (W.search call (fun w => (w.next call).isEmpty && p w) n (WSet.leaf.insert w0) [(w0, [])]).getD []

end Clj
