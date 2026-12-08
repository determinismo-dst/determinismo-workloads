/-!
# core.async's channel, written from its source

The replica of `clojure.core.async.impl.channels/ManyToManyChannel` and the handlers and buffers
it uses, at core.async v1.9.865 (`f281893`). Line numbers are those of that commit:
`channels.clj` (`impl/channels.clj`), `buffers.clj` (`impl/buffers.clj`), `async.clj`
(`clojure/core/async.clj`).

Each of `put!`, `take!` and `close!` runs under the channel's mutex, and the callbacks it
dispatches run after it unlocks; the model takes one call as one step. The handlers' own locks
(an alt flag's) make "active? then commit" one step too, which is what the code relies on.

Transducers are a few concrete ones (`Xf`), enough to reach every use of `add!` and `reduced`.
Not modeled yet: the exception handler, go blocks (the dispatch pool), `timeout`. Values are
naturals; `nil` is `none`.
-/

namespace Async

abbrev V := Nat

inductive BufKind where
  | fixed
  | dropping
  | sliding
  /-- `promise-buffer` (buffers.clj 87-109) -/
  | promise
  deriving Repr, DecidableEq, BEq, Hashable

/-- A buffer (buffers.clj). The `LinkedList` gets `addFirst` and gives `removeLast`, so values
leave in the order they came: `items` is oldest first. A promise buffer holds its value in
`items` (`[v]`) or, closed undelivered, `nil` (`pnil`). -/
structure Buf where
  kind : BufKind
  n : Nat
  items : List V
  pnil : Bool := false
  deriving Repr, DecidableEq, BEq, Hashable

namespace Buf

/-- `full?`: a fixed buffer at `n` (buffers.clj 18-19); dropping and sliding never (38-39, 57-58). -/
def full (b : Buf) : Bool :=
  match b.kind with
  | .fixed => decide (b.n ≤ b.items.length)
  | _ => false

/-- `count`: a promise buffer counts 1 once delivered, by a value or by `close-buf!` (101-103). -/
def count (b : Buf) : Nat :=
  match b.kind with
  | .promise => if b.items.isEmpty && !b.pnil then 0 else 1
  | _ => b.items.length

/-- `add!*`: fixed adds (21-23); dropping drops the new value when at `n` (42-45); sliding
removes the oldest first when at `n` (61-65). The second component is the value dropped. -/
def add (b : Buf) (v : V) : Buf × Option V :=
  match b.kind with
  | .fixed => ({ b with items := b.items ++ [v] }, none)
  | .dropping => if b.n ≤ b.items.length then (b, some v) else ({ b with items := b.items ++ [v] }, none)
  | .sliding =>
    if b.items.length = b.n then
      match b.items with
      | [] => ({ b with items := [v] }, none)
      | x :: xs => ({ b with items := xs ++ [v] }, some x)
    else ({ b with items := b.items ++ [v] }, none)
  | .promise =>
    -- 94-97: only the first value is kept; later puts complete and their value is dropped
    if b.items.isEmpty && !b.pnil then ({ b with items := [v] }, none) else (b, some v)

/-- `remove!`: the oldest value (20, 40, 59); a promise buffer's value, which stays (92-93).
Called only when `count` is positive. -/
def remove (b : Buf) : Option V × Buf :=
  match b.kind with
  | .promise => (b.items.head?, b)
  | _ =>
    match b.items with
    | [] => (none, b)
    | x :: xs => (some x, { b with items := xs })

/-- `close-buf!`: a promise buffer not yet delivered delivers `nil` (98-100); the others do
nothing. -/
def closeBuf (b : Buf) : Buf :=
  match b.kind with
  | .promise => if b.items.isEmpty then { b with pnil := true } else b
  | _ => b

end Buf

/-- A channel's transducer: a few concrete ones, each standing for a way `add!` can behave. -/
inductive Xf where
  /-- `(map inc)`: one value out per value in -/
  | inc
  /-- `(filter odd?)`: none or one -/
  | odd
  /-- `(take n)`: `reduced` on the `n`-th value -/
  | take (n : Nat)
  /-- `(mapcat (fn [v] [v v]))`: two values out, which may overfill a fixed buffer -/
  | dup
  /-- a running sum given on completion, `([r] (rf (unreduced (rf r @sum))))`: a valid
  stateful transducer whose completion emits -/
  | sum
  deriving Repr, DecidableEq, BEq, Hashable

namespace Xf

/-- The state a fresh channel starts with (`take`'s counter). -/
def init : Xf → Nat
  | .take n => n
  | _ => 0

/-- The step arity, `((xform impl/add!) buf v)`: the values passed to `impl/add!`, the new state,
and whether the result is `reduced`. `take` is clojure.core's (core.clj 2878-2898, Clojure 1.12.3): a value
passes while the counter was positive, and the result is `reduced` once it reaches zero. -/
def step : Xf → Nat → V → List V × Nat × Bool
  | .inc, st, v => ([v + 1], st, false)
  | .odd, st, v => (if v % 2 = 1 then [v] else [], st, false)
  | .take _, st, v => (if st > 0 then [v] else [], st - 1, decide (st ≤ 1))
  | .dup, st, v => ([v, v], st, false)
  | .sum, st, v => ([], st + v, false)

/-- The completion arity, `((xform impl/add!) buf)`: the values passed to `impl/add!`. -/
def complete : Xf → Nat → List V
  | .sum, st => [st]
  | _, _ => []

end Xf

/-- A callback: the operation it completes. Blocking operations (`>!!`, `<!!`, `alts!!`)
deliver to a promise that operation waits on (async.clj 168-172, 207-211, 352-356); `port`
is the alts port (`fret-with`, 321-322). -/
structure Cb where
  thread : Nat
  op : Nat
  port : Option Nat := none
  deriving Repr, DecidableEq, BEq, Hashable

/-- A handler. `fn-handler` (async.clj 73-86) is always active and commits to its callback (none
for `put!`'s `fhnop` and for `offer!`/`poll!`'s `nop`); `alt-handler` (292-304) is active while
its alt flag is (275-290), and committing it commits the flag. -/
inductive Handler where
  | fn (cb : Option Cb) (blockable : Bool)
  | alt (flag : Nat) (cb : Cb)
  deriving Repr, DecidableEq, BEq, Hashable

/-- What a callback is called with: the value taken (`appm take-cb val`) or the put's result
(`appm put-cb true`). -/
inductive Payload where
  | val (v : Option V)
  | ok (b : Bool)
  deriving Repr, DecidableEq, BEq, Hashable

/-- What a channel operation returns: `(box x)` (done now) or `nil` (enqueued, or the handler
was not active). -/
abbrev Ret := Option Payload

structure Chan where
  buf : Option Buf
  takes : List Handler
  puts : List (Handler × V)
  closed : Bool
  /-- the transducer (`chan` requires a buffer with one, async.clj 130) -/
  xf : Option Xf := none
  /-- its state -/
  xst : Nat := 0
  /-- its completion was called (read only with `St.fixComplete`) -/
  completed : Bool := false
  deriving Repr, DecidableEq, BEq, Hashable

/-- A value's movement through a channel, for the properties. -/
inductive Ev where
  /-- a put took effect: the value went into the buffer or to a taker -/
  | accept (c : Nat) (v : V)
  /-- a dropping or sliding buffer dropped a value -/
  | drop (c : Nat) (v : V)
  /-- a value left the channel to a taker -/
  | out (c : Nat) (v : V)
  /-- a value went from a putter straight to a taker, without the buffer or the transducer -/
  | pass (c : Nat) (v : V)
  /-- a value was put into the buffer by `impl/add!` (after the transducer) -/
  | add (c : Nat) (v : V)
  /-- the transducer's completion arity was called -/
  | complete (c : Nat)
  /-- an alt flag was committed, by the handler of this port (none: `:default`) -/
  | commitFlag (flag : Nat) (cb : Option Cb)
  deriving Repr, DecidableEq, BEq, Hashable

structure St where
  chans : List Chan
  /-- alt flags: `true` while active (275-290) -/
  flags : List Bool
  /-- every callback dispatched, with what it was called with, in order -/
  calls : List (Cb × Payload)
  evs : List Ev
  /-- run `put!` with the fix below (`St.put`, closed channel) instead of v1.9.865's code -/
  fix : Bool := false
  /-- call a transducer's completion once (`St.complete`), not on every take that finds the
  channel closed and drained (ASYNC-183) -/
  fixComplete : Bool := false
  deriving Repr, DecidableEq, BEq, Hashable

def St.chan (s : St) (c : Nat) : Chan := s.chans.getD c { buf := none, takes := [], puts := [], closed := false }
def St.setChan (s : St) (c : Nat) (ch : Chan) : St := { s with chans := s.chans.set c ch }
def St.ev (s : St) (e : Ev) : St := { s with evs := s.evs ++ [e] }

/-- `active?` (async.clj 83, 285, 299). -/
def St.active (s : St) : Handler → Bool
  | .fn _ _ => true
  | .alt f _ => s.flags.getD f false

def blockable : Handler → Bool
  | .fn _ b => b
  | .alt _ _ => true

/-- `commit`: a fn-handler returns its fn (86); an alt handler resets its flag and returns its
callback (288-290, 302-304). The result is truthy in both cases (`some`); the callback is `none` for
a no-op fn. Called without checking `active?`, as the code does on lines 134 and 216. -/
def St.commit (s : St) : Handler → St × Option Cb
  | .fn cb _ => (s, cb)
  | .alt f cb => ({ s with flags := s.flags.set f false }.ev (.commitFlag f (some cb)), some cb)

/-- `(and (impl/active? h) (impl/commit h))`: `none` when not active, else `some` callback. -/
def St.tryCommit (s : St) (h : Handler) : St × Option (Option Cb) :=
  if s.active h then let (s', cb) := s.commit h; (s', some cb) else (s, none)

/-- Run a callback (`dispatch/run`): every callback here is on-caller or delivers to a promise,
so running it is recording the call. -/
def St.call (s : St) (cb : Option Cb) (p : Payload) : St :=
  match cb with
  | some cb => { s with calls := s.calls ++ [(cb, p)] }
  | none => s

/-- `cleanup` (channels.clj 41-56): remove takers and putters that are not active. -/
def St.cleanup (s : St) (c : Nat) : St :=
  let ch := s.chan c
  s.setChan c { ch with takes := ch.takes.filter s.active, puts := ch.puts.filter (fun p => s.active p.1) }

/-! ## `put!` (channels.clj 74-170) -/

/-- Lines 96-108: hand buffered values to the takers in order while the buffer has some; a
taker that is not active is skipped and stays in the list. Returns the takers left and the
callbacks to run with their values. -/
def handToTakers (c : Nat) : List Handler → St → List Handler × St × List (Option Cb × V)
  | [], s => ([], s, [])
  | t :: ts, s =>
    match (s.chan c).buf with
    | none => (t :: ts, s, [])
    | some b =>
      if b.count = 0 then (t :: ts, s, [])
      else
        let (s1, r) := s.tryCommit t
        match r with
        | some cb =>
          let (v, b') := b.remove
          let s2 := s1.setChan c { s1.chan c with buf := some b' }
          let s2 := match v with | some v => s2.ev (.out c v) | none => s2
          let (rest, s3, cbs) := handToTakers c ts s2
          (rest, s3, (cb, v.getD 0) :: cbs)
        | none =>
          let (rest, s3, cbs) := handToTakers c ts s1
          (t :: rest, s3, cbs)

/-- Lines 127-142: find the first taker that commits together with the putter's handler; both
must be active; the taker is removed only when they commit. -/
def matchTaker (h : Handler) : List Handler → St → St × Option (Option Cb × Option Cb) × List Handler
  | [], s => (s, none, [])
  | t :: ts, s =>
    if s.active h && s.active t then
      let (s1, pcb) := s.commit h
      let (s2, tcb) := s1.commit t
      (s2, some (pcb, tcb), ts)
    else
      let (s', r, rest) := matchTaker h ts s
      (s', r, t :: rest)

/-- `impl/add!` for each value (protocols.clj 40-44), with the events. -/
def St.store (s : St) (c : Nat) (vs : List V) : St :=
  vs.foldl (fun s v =>
    match (s.chan c).buf with
    | none => s
    | some b =>
      let (b', dropped) := b.add v
      let s := (s.setChan c { s.chan c with buf := some b' }).ev (.add c v)
      match dropped with
      | some d => s.ev (.drop c d)
      | none => s) s

/-- The channel's `add!` with a value (channels.clj 289-305: `(xform impl/add!)`, or `impl/add!`):
the put is accepted and the transducer's outputs go into the buffer. Returns whether the result
was `reduced` (`done?` on lines 94, 154, 196). -/
def St.addBuf (s : St) (c : Nat) (v : V) : St × Bool :=
  let s := s.ev (.accept c v)
  match (s.chan c).xf with
  | none => (s.store c [v], false)
  | some x =>
    let (out, st', red) := x.step (s.chan c).xst v
    let s := s.setChan c { s.chan c with xst := st' }
    (s.store c out, red)

/-- The channel's `add!` with no value: the transducer's completion (channels.clj 234, 265-266). -/
def St.complete (s : St) (c : Nat) : St :=
  match (s.chan c).xf with
  | none => s
  | some x =>
    if s.fixComplete && (s.chan c).completed then s
    else
      let s := s.setChan c { s.chan c with completed := true }
      (s.ev (.complete c)).store c (x.complete (s.chan c).xst)

/-! ## `close!` (channels.clj 255-281) -/

/-- Lines 267-278: every active taker gets a buffered value or `nil`; every taker is removed. -/
def closeTakers (c : Nat) : List Handler → St → St
  | [], s => s
  | t :: ts, s =>
    let (s1, r) := s.tryCommit t
    match r with
    | some cb =>
      let (v, s2) := match (s1.chan c).buf with
        | some b =>
          if b.count > 0 then
            let (v, b') := b.remove
            let s2 := s1.setChan c { s1.chan c with buf := some b' }
            (v, match v with | some v => s2.ev (.out c v) | none => s2)
          else (none, s1)
        | none => (none, s1)
      closeTakers c ts (s2.call cb (.val v))
    | none => closeTakers c ts s1

def St.close (s0 : St) (c : Nat) : St :=
  let s := s0.cleanup c
  if (s.chan c).closed then s
  else
    let s := s.setChan c { s.chan c with closed := true }
    -- 265-266: the completion, when there is a buffer and no putter waits
    let s := if (s.chan c).buf.isSome && (s.chan c).puts.isEmpty then s.complete c else s
    let ts := (s.chan c).takes
    let s := s.setChan c { s.chan c with takes := [] }
    let s := closeTakers c ts s
    -- 279: `close-buf!`
    s.setChan c { s.chan c with buf := (s.chan c).buf.map Buf.closeBuf }

/-- `abort` (channels.clj 58-72), when `add!` returned `reduced`: every waiting putter that is
active is committed and told `true`, its value dropped; the puts are cleared and the channel
closed. -/
def St.abort (s : St) (c : Nat) : St :=
  let s := (s.chan c).puts.foldl (fun s (p, v) =>
    let (s1, r) := s.tryCommit p
    match r with
    | some cb => ((s1.ev (.accept c v)).ev (.drop c v)).call cb (.ok true)
    | none => s1) s
  (s.setChan c { s.chan c with puts := [] }).close c

def St.abortIf (s : St) (c : Nat) (done : Bool) : St := if done then s.abort c else s

/-- `put!` (channels.clj 74-170). -/
def St.put (s0 : St) (c : Nat) (v : V) (h : Handler) : St × Ret :=
  let s := s0.cleanup c
  let ch := s.chan c
  if ch.closed then
    if s.fix then
      -- the fix: answer `false` only when the handler was active and committed, as `take!`'s
      -- closed path does (236-242); otherwise `nil`, as for any operation that did not happen
      if s.active h then ((s.commit h).1, some (.ok false)) else (s, none)
    else
      -- 80-86: commit the handler if it is active, and answer `false` either way
      let s := if s.active h then (s.commit h).1 else s
      (s, some (.ok false))
  else
    match ch.buf with
    | some b =>
      if !b.full && !ch.takes.isEmpty then
        -- 88-126
        let (s1, r) := s.tryCommit h
        match r with
        | some _ =>
          let (s2, done) := s1.addBuf c v
          let (rest, s3, cbs) := handToTakers c (s2.chan c).takes s2
          let s4 := (s3.setChan c { s3.chan c with takes := rest }).abortIf c done
          let s5 := cbs.foldl (fun s (cb, v) => s.call cb (.val (some v))) s4
          (s5, some (.ok true))
        | none => (s1, none)
      else putNoBuf s c v h
    | none => putNoBuf s c v h
where
  /-- 127-170: a taker waiting, else room in the buffer, else enqueue. -/
  putNoBuf (s : St) (c : Nat) (v : V) (h : Handler) : St × Ret :=
    let (s1, r, rest) := matchTaker h (s.chan c).takes s
    match r with
    | some (_, tcb) =>
      let s2 := (s1.setChan c { s1.chan c with takes := rest }).ev (.accept c v) |>.ev (.pass c v) |>.ev (.out c v)
      (s2.call tcb (.val (some v)), some (.ok true))
    | none =>
      match (s1.chan c).buf with
      | some b =>
        if !b.full then
          let (s2, r2) := s1.tryCommit h
          match r2 with
          | some _ =>
            let (s3, done) := s2.addBuf c v
            (s3.abortIf c done, some (.ok true))
          | none => (s2, none)
        else enqueue s1 c v h
      | none => enqueue s1 c v h
  /-- 161-170: an active, blockable handler waits in `puts` (the 1024 limit is not modeled). -/
  enqueue (s : St) (c : Nat) (v : V) (h : Handler) : St × Ret :=
    if s.active h && blockable h then
      (s.setChan c { s.chan c with puts := (s.chan c).puts ++ [(h, v)] }, none)
    else (s, none)

/-! ## `take!` (channels.clj 173-251) -/

/-- Lines 186-199: after a take from the buffer, move waiting puts into it while it has room and
`add!` is not `reduced`; each putter is removed, committed or not. Returns the putters left,
their callbacks and `done?`. -/
def refill (c : Nat) : List (Handler × V) → St → List (Handler × V) × St × List (Option Cb) × Bool
  | [], s => ([], s, [], false)
  | (p, v) :: ps, s =>
    let (s1, r) := s.tryCommit p
    match r with
    | some cb =>
      let (s2, done) := s1.addBuf c v
      let full := match (s2.chan c).buf with | some b => b.full | none => true
      if done || full then (ps, s2, [cb], done)
      else
        let (rest, s3, cbs, d) := refill c ps s2
        (rest, s3, cb :: cbs, d)
    | none => refill c ps s1

/-- Lines 208-226: find the first putter that commits together with the taker's handler. A putter
that is not active is removed and the search goes on; an active putter with an inactive handler
ends it. -/
def matchPutter (h : Handler) : List (Handler × V) → St → St × Option (Option Cb × V) × List (Handler × V)
  | [], s => (s, none, [])
  | (p, v) :: ps, s =>
    if s.active h && s.active p then
      let (s1, _) := s.commit h
      let (s2, pcb) := s1.commit p
      (s2, some (pcb, v), ps)
    else if !s.active p then matchPutter h ps s
    else (s, none, (p, v) :: ps)

/-- `take!` (channels.clj 173-251). -/
def St.take (s0 : St) (c : Nat) (h : Handler) : St × Ret :=
  let s := s0.cleanup c
  let ch := s.chan c
  match ch.buf with
  | some b =>
    if b.count > 0 then
      -- 183-207
      let (s1, r) := s.tryCommit h
      match r with
      | some _ =>
        let (v, b') := b.remove
        let s2 := s1.setChan c { s1.chan c with buf := some b' }
        let s2 := match v with | some v => s2.ev (.out c v) | none => s2
        let (rest, s3, cbs, done) :=
          if !b'.full then refill c (s2.chan c).puts s2 else ((s2.chan c).puts, s2, [], false)
        let s4 := (s3.setChan c { s3.chan c with puts := rest }).abortIf c done
        let s5 := cbs.foldl (fun s cb => s.call cb (.ok true)) s4
        (s5, some (.val v))
      | none => (s1, none)
    else takeNoBuf s c h
  | none => takeNoBuf s c h
where
  /-- 208-251: a putter waiting, else closed, else enqueue. -/
  takeNoBuf (s : St) (c : Nat) (h : Handler) : St × Ret :=
    let (s1, r, rest) := matchPutter h (s.chan c).puts s
    let s1 := s1.setChan c { s1.chan c with puts := rest }
    match r with
    | some (pcb, v) =>
      let s2 := (s1.ev (.accept c v)).ev (.pass c v) |>.ev (.out c v)
      (s2.call pcb (.ok true), some (.val (some v)))
    | none =>
      if (s1.chan c).closed then
        -- 233-242: the completion, on every take that gets here (234), then commit
        let s1 := if (s1.chan c).buf.isSome then s1.complete c else s1
        let (s2, r2) := s1.tryCommit h
        match r2 with
        | some _ =>
          match (s2.chan c).buf with
          | some b =>
            if b.count > 0 then
              let (v, b') := b.remove
              let s3 := s2.setChan c { s2.chan c with buf := some b' }
              let s3 := match v with | some v => s3.ev (.out c v) | none => s3
              (s3, some (.val v))
            else (s2, some (.val none))
          | none => (s2, some (.val none))
        | none => (s2, none)
      else
        -- 243-251: a blockable handler waits in `takes`, active or not
        if blockable h then (s1.setChan c { s1.chan c with takes := (s1.chan c).takes ++ [h] }, none)
        else (s1, none)

end Async
