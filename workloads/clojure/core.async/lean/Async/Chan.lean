/-!
# core.async's channel, written from its source

The replica of `clojure.core.async.impl.channels/ManyToManyChannel` and the handlers and buffers
it uses, at core.async v1.9.865 (`f281893`). Line numbers are those of that commit:
`channels.clj` (`impl/channels.clj`), `buffers.clj` (`impl/buffers.clj`), `async.clj`
(`clojure/core/async.clj`).

Each of `put!`, `take!` and `close!` runs under the channel's mutex, and the callbacks it
dispatches run after it unlocks; the model takes one call as one step. The handlers' own locks
(an alt flag's) make "active? then commit" one step too, which is what the code relies on.

Not modeled yet: transducers (a channel's `add!` is `impl/add!`: never `reduced`), the promise
buffer, the exception handler, go blocks (the dispatch pool), `timeout`. Values are naturals;
`nil` is `none`.
-/

namespace Async

abbrev V := Nat

inductive BufKind where
  | fixed
  | dropping
  | sliding
  deriving Repr, DecidableEq, BEq, Hashable

/-- A buffer (buffers.clj). The `LinkedList` gets `addFirst` and gives `removeLast`, so values
leave in the order they came: `items` is oldest first. -/
structure Buf where
  kind : BufKind
  n : Nat
  items : List V
  deriving Repr, DecidableEq, BEq, Hashable

namespace Buf

/-- `full?`: a fixed buffer at `n` (buffers.clj 18-19); dropping and sliding never (38-39, 57-58). -/
def full (b : Buf) : Bool :=
  match b.kind with
  | .fixed => decide (b.n ≤ b.items.length)
  | _ => false

def count (b : Buf) : Nat := b.items.length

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

/-- `remove!`: the oldest value (20, 40, 59). Called only when `count` is positive. -/
def remove (b : Buf) : Option V × Buf :=
  match b.items with
  | [] => (none, b)
  | x :: xs => (some x, { b with items := xs })

end Buf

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
  deriving Repr, DecidableEq, BEq, Hashable

/-- A value's movement through a channel, for the properties. -/
inductive Ev where
  /-- a put took effect: the value went into the buffer or to a taker -/
  | accept (c : Nat) (v : V)
  /-- a dropping or sliding buffer dropped a value -/
  | drop (c : Nat) (v : V)
  /-- a value left the channel to a taker -/
  | out (c : Nat) (v : V)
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

/-- Add a value to the buffer, with its events (`add!`, no transducer: never reduced). -/
def St.addBuf (s : St) (c : Nat) (v : V) : St :=
  match (s.chan c).buf with
  | none => s
  | some b =>
    let (b', dropped) := b.add v
    let s := (s.setChan c { s.chan c with buf := some b' }).ev (.accept c v)
    match dropped with
    | some d => s.ev (.drop c d)
    | none => s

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
          let s2 := s1.addBuf c v
          let (rest, s3, cbs) := handToTakers c (s2.chan c).takes s2
          let s4 := s3.setChan c { s3.chan c with takes := rest }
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
      let s2 := (s1.setChan c { s1.chan c with takes := rest }).ev (.accept c v) |>.ev (.out c v)
      (s2.call tcb (.val (some v)), some (.ok true))
    | none =>
      match (s1.chan c).buf with
      | some b =>
        if !b.full then
          let (s2, r2) := s1.tryCommit h
          match r2 with
          | some _ => (s2.addBuf c v, some (.ok true))
          | none => (s2, none)
        else enqueue s1 c v h
      | none => enqueue s1 c v h
  /-- 161-170: an active, blockable handler waits in `puts` (the 1024 limit is not modeled). -/
  enqueue (s : St) (c : Nat) (v : V) (h : Handler) : St × Ret :=
    if s.active h && blockable h then
      (s.setChan c { s.chan c with puts := (s.chan c).puts ++ [(h, v)] }, none)
    else (s, none)

/-! ## `take!` (channels.clj 173-251) -/

/-- Lines 186-199: after a take from the buffer, move waiting puts into it while it has room;
each putter is removed, committed or not. Returns the putters left and their callbacks. -/
def refill (c : Nat) : List (Handler × V) → St → List (Handler × V) × St × List (Option Cb)
  | [], s => ([], s, [])
  | (p, v) :: ps, s =>
    let (s1, r) := s.tryCommit p
    match r with
    | some cb =>
      let s2 := s1.addBuf c v
      let full := match (s2.chan c).buf with | some b => b.full | none => true
      if full then (ps, s2, [cb])
      else
        let (rest, s3, cbs) := refill c ps s2
        (rest, s3, cb :: cbs)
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
        let (rest, s3, cbs) :=
          if !b'.full then refill c (s2.chan c).puts s2 else ((s2.chan c).puts, s2, [])
        let s4 := s3.setChan c { s3.chan c with puts := rest }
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
      let s2 := (s1.ev (.accept c v)).ev (.out c v)
      (s2.call pcb (.ok true), some (.val (some v)))
    | none =>
      if (s1.chan c).closed then
        -- 232-242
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
    let ts := (s.chan c).takes
    let s := s.setChan c { s.chan c with takes := [] }
    closeTakers c ts s

end Async
