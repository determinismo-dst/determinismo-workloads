import Async.Chan

/-!
# Threads using channels, and the properties core.async promises

Each thread runs a list of blocking operations (`>!!`, `<!!`, `close!`, `offer!`, `poll!`,
`alts!!` with `:priority`, so its ports are tried in order). A step is one channel call, or a
waiting thread taking its promise's value. `alts!!` (async.clj 306-356) tries one port per
step: other threads run between its ports, as they do on the JVM.
-/

namespace Async

inductive Port where
  | take (c : Nat)
  | put (c : Nat) (v : V)
  deriving Repr, DecidableEq, BEq, Hashable

inductive Op where
  /-- `>!!` (async.clj 200-211) -/
  | put (c : Nat) (v : V)
  /-- `<!!` (161-172) -/
  | take (c : Nat)
  /-- `close!` (248-260) -/
  | close (c : Nat)
  /-- `offer!` (471-476) -/
  | offer (c : Nat) (v : V)
  /-- `poll!` (478-483) -/
  | poll (c : Nat)
  /-- `alts!! ports :priority true` (and `:default`) (345-356) -/
  | alts (ports : List Port) (dflt : Bool)
  deriving Repr, DecidableEq, BEq, Hashable

/-- What an operation returned to its caller. -/
inductive Res where
  | ok (b : Bool)
  | val (v : Option V)
  | unit
  /-- `offer!`/`poll!`: `nil`, or the box's content -/
  | now (r : Option Payload)
  /-- `alts!!`: `[val port]`; `none` is `:default` -/
  | alt (p : Payload) (port : Option Nat)
  deriving Repr, DecidableEq, BEq, Hashable

inductive TSt where
  | run
  | wait
  /-- in `do-alts`, about to try port `i` with alt flag `flag` -/
  | alts (i : Nat) (flag : Nat)
  deriving Repr, DecidableEq, BEq, Hashable

structure Th where
  prog : List Op
  pc : Nat := 0
  st : TSt := .run
  results : List Res := []
  deriving Repr, DecidableEq, BEq, Hashable

structure W where
  s : St
  ths : List Th
  deriving Repr, DecidableEq, BEq, Hashable

/-- A result from a callback's payload, for an operation. -/
def resOf : Op → Payload → Option Nat → Res
  | .put _ _, .ok b, _ => .ok b
  | .take _, .val v, _ => .val v
  | .alts _ _, p, port => .alt p port
  | _, p, _ => .now (some p)

def Th.op (th : Th) : Option Op := th.prog[th.pc]?

def Th.finish (th : Th) (r : Res) : Th := { th with pc := th.pc + 1, st := .run, results := th.results ++ [r] }

def W.setTh (w : W) (t : Nat) (th : Th) : W := { w with ths := w.ths.set t th }

/-- The first callback delivered to operation `op` of thread `t` (a promise keeps the first). -/
def St.callFor (s : St) (t op : Nat) : Option (Cb × Payload) :=
  s.calls.find? (fun (cb, _) => cb.thread == t && cb.op == op)

/-- One step of thread `t`, if it can take one. -/
def W.step (w : W) (t : Nat) : Option W :=
  match w.ths[t]? with
  | none => none
  | some th =>
    match th.op with
    | none => none
    | some op =>
      let cb : Cb := { thread := t, op := th.pc }
      match th.st, op with
      | .run, .put c v =>
        let (s, r) := w.s.put c v (.fn (some cb) true)
        some (match r with
          | some p => { s, ths := w.ths.set t (th.finish (resOf op p none)) }
          | none => { s, ths := w.ths.set t { th with st := .wait } })
      | .run, .take c =>
        let (s, r) := w.s.take c (.fn (some cb) true)
        some (match r with
          | some p => { s, ths := w.ths.set t (th.finish (resOf op p none)) }
          | none => { s, ths := w.ths.set t { th with st := .wait } })
      | .run, .close c => some { s := w.s.close c, ths := w.ths.set t (th.finish .unit) }
      | .run, .offer c v =>
        let (s, r) := w.s.put c v (.fn none false)
        some { s, ths := w.ths.set t (th.finish (.now r)) }
      | .run, .poll c =>
        let (s, r) := w.s.take c (.fn none false)
        some { s, ths := w.ths.set t (th.finish (.now r)) }
      | .run, .alts _ _ =>
        -- `alt-flag` (275-290): a new flag, active
        let f := w.s.flags.length
        some { s := { w.s with flags := w.s.flags ++ [true] }, ths := w.ths.set t { th with st := .alts 0 f } }
      | .alts i f, .alts ports dflt =>
        match ports[i]? with
        | some port =>
          -- 324-333: the port's operation with an alt handler on the flag
          let h : Handler := .alt f { cb with port := some i }
          let (s, r) := match port with
            | .take c => w.s.take c h
            | .put c v => w.s.put c v h
          some (match r with
            | some p => { s, ths := w.ths.set t (th.finish (.alt p (some i))) }
            | none => { s, ths := w.ths.set t { th with st := .alts (i + 1) f } })
        | none =>
          -- 334-343: `:default`, if the flag is still active; else wait on the promise
          if dflt && w.s.flags.getD f false then
            let s := { w.s with flags := w.s.flags.set f false }.ev (.commitFlag f none)
            some { s, ths := w.ths.set t (th.finish (.alt (.ok true) none)) }
          else some (w.setTh t { th with st := .wait })
      | .wait, _ =>
        match w.s.callFor t th.pc with
        | some (cb, p) => some (w.setTh t (th.finish (resOf op p cb.port)))
        | none => none
      | _, _ => none

/-! ## The properties

Values put are distinct, so each can be followed. -/

/-- Every callback core.async ran is what its operation returned: a callback that completes an
operation whose caller saw something else is a transfer nobody sees (a value taken and lost, or
a put done that its caller thinks was not). -/
def W.unseenCalls (w : W) : List (Cb × Payload) :=
  w.s.calls.filter fun (cb, p) =>
    match w.ths[cb.thread]? with
    | some th =>
      match th.prog[cb.op]?, th.results[cb.op]? with
      | some op, some r => r != resOf op p cb.port
      | _, _ => false
    | none => true

/-- An `alts!!` that returned port `i` committed its flag with port `i`'s handler (or with
`:default`): it completed that operation and no other ("Completes at most one of several channel
operations", the docstring of `alts!`, async.clj 358-369). -/
def W.altsMismatch (w : W) : List (Nat × Nat) := Id.run do
  let mut bad := []
  for t in List.range w.ths.length do
    let th := w.ths.getD t { prog := [] }
    for k in List.range th.results.length do
      match th.prog[k]?, th.results[k]? with
      | some (.alts _ _), some (.alt _ port) =>
        -- the flag's commits: those of handlers with this thread and operation, or `:default`
        let commits := w.s.evs.filterMap fun
          | .commitFlag _ (some cb) => if cb.thread == t && cb.op == k then some cb.port else none
          | _ => none
        let ok := if port == none then commits == [] else commits == [port]
        if !ok then bad := bad ++ [(t, k)]
      | _, _ => pure ()
  return bad

/-- Per channel, values leave in the order they were accepted, less those a buffer dropped
(channels with no transducer and no promise buffer; those have the properties below). -/
def W.fifoViolations (w : W) : List Nat :=
  (List.range w.s.chans.length).filter fun c =>
    let ch := w.s.chan c
    ch.xf.isNone && ch.buf.map (·.kind) != some .promise &&
    let acc := w.s.evs.filterMap fun | .accept c' v => if c' == c then some v else none | _ => none
    let drp := w.s.evs.filterMap fun | .drop c' v => if c' == c then some v else none | _ => none
    let out := w.s.evs.filterMap fun | .out c' v => if c' == c then some v else none | _ => none
    let kept := acc.filter (fun v => !drp.contains v)
    !(out.isPrefixOf kept)

/-- A transducer's completion is called once: "A completing process must call the completion
operation on the final accumulated value exactly once" (clojure.org/reference/transducers).
core.async calls it on every take that finds a closed channel drained (channels.clj 234): known
since 2017, ASYNC-183. -/
def W.completeTwice (w : W) : List Nat :=
  (List.range w.s.chans.length).filter fun c =>
    (w.s.evs.filter (· == .complete c)).length ≥ 2

/-- Every value through a channel with a transducer goes through the transducer: none passes from
a putter straight to a taker (ASYNC-140 was this, on unbuffered channels; `chan` now requires a
buffer with a transducer, async.clj 130). -/
def W.bypass (w : W) : List Nat :=
  (List.range w.s.chans.length).filter fun c =>
    (w.s.chan c).xf.isSome && w.s.evs.any fun | .pass c' _ => c' == c | _ => false

/-- A promise channel gives every taker the first value it was given (the docstring of
`promise-chan`, async.clj 133-139). -/
def W.promiseViolations (w : W) : List Nat :=
  (List.range w.s.chans.length).filter fun c =>
    (w.s.chan c).buf.map (·.kind) == some .promise &&
    let first := w.s.evs.findSome? fun | .add c' v => if c' == c then some v else none | _ => none
    w.s.evs.any fun | .out c' v => c' == c && some v != first | _ => false

/-- When no thread can take a step, no operation waits that could complete: a taker waits on a
channel with a value buffered, or closed, or with a putter waiting (not of the same `alts!!`);
a putter waits on a fixed buffer with room. -/
def W.stranded (w : W) : List Nat :=
  (List.range w.s.chans.length).filter fun c =>
    let ch := w.s.chan c
    let ts := ch.takes.filter w.s.active
    let ps := (ch.puts.filter (fun p => w.s.active p.1)).map (·.1)
    let flag : Handler → Option Nat := fun | .alt f _ => some f | .fn _ _ => none
    let cnt := (ch.buf.map Buf.count).getD 0
    let pair := ts.any fun t => ps.any fun p => flag t == none || flag t != flag p
    let room := match ch.buf with | some b => !b.full | none => false
    (!ts.isEmpty && (cnt > 0 || ch.closed)) || pair || (!ps.isEmpty && room)

/-- A put its caller was told succeeded (`true`) was accepted by the channel. -/
def W.unacceptedPuts (w : W) : List V := Id.run do
  let mut bad := []
  for th in w.ths do
    for k in List.range th.results.length do
      match th.prog[k]?, th.results[k]? with
      | some (.put c v), some (.ok true) =>
        if !w.s.evs.contains (.accept c v) then bad := bad ++ [v]
      | some (.alts ports _), some (.alt (.ok true) (some i)) =>
        match ports[i]? with
        | some (.put c v) => if !w.s.evs.contains (.accept c v) then bad := bad ++ [v]
        | _ => pure ()
      | _, _ => pure ()
  return bad

/-- All violations in a final state, as text (empty: none). -/
def W.violations (w : W) : List String :=
  (w.unseenCalls.map fun (cb, p) => s!"thread {cb.thread} op {cb.op}: callback {repr p} (port {repr cb.port}) never seen; it returned {repr ((w.ths.getD cb.thread {prog := []}).results[cb.op]?)}") ++
  (w.altsMismatch.map fun (t, k) => s!"thread {t} op {k}: alts returned a port whose operation did not commit its flag") ++
  (w.fifoViolations.map fun c => s!"channel {c}: values left out of order") ++
  (w.unacceptedPuts.map fun v => s!"put of {v} reported true but not accepted") ++
  (w.completeTwice.map fun c => s!"channel {c}: transducer completion called more than once (known, ASYNC-183)") ++
  (w.bypass.map fun c => s!"channel {c}: a value passed without the transducer") ++
  (w.promiseViolations.map fun c => s!"promise channel {c}: a taker got another value than the first") ++
  (w.stranded.map fun c => s!"channel {c}: an operation waits that could complete")

end Async
