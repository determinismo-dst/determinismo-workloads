import Async.Run

/-!
# The search's counterexamples, checked by the kernel

Each theorem runs a program on the replica in one schedule and states what breaks. `decide
+kernel`: Lean's kernel evaluates the replica; no compiled code is trusted.
-/

namespace Async

/-- Run a schedule (a thread per step); a step that cannot be taken stops the run. -/
def W.runSched (w : W) : List Nat → W
  | [] => w
  | t :: ts => match w.step t with
    | some w' => w'.runSched ts
    | none => w

def unbuffered (closed : Bool) : Chan := { buf := none, takes := [], puts := [], closed }

def start (chans : List Chan) (progs : List (List Op)) : W :=
  { s := { chans, flags := [], calls := [], evs := [] }, ths := progs.map ({ prog := · }) }

/-- `start`, with `put!` fixed. -/
def start' (chans : List Chan) (progs : List (List Op)) : W :=
  { s := { chans, flags := [], calls := [], evs := [], fix := true }, ths := progs.map ({ prog := · }) }

/-- **A value taken by an `alts!!` and lost.** Thread 1 runs `(alts!! [a [b 2]] :priority true)`
with `b` closed; thread 0 runs `(>!! a 1)`. Thread 1 registers its take on `a`; thread 0's put
finds it, commits the alt flag and hands it `1`, and `>!!` returns `true`; then thread 1 tries the
put on `b`, which is closed, and `put!` answers `false` without asking whether the handler is
still active (channels.clj 80-86), so `alts!!` returns `[false b]` and never looks at the value
it was handed. -/
theorem alts_take_lost :
    let w := (start [unbuffered false, unbuffered true] [[.put 0 1], [.alts [.take 0, .put 1 2] false]]).runSched
      [1, 1, 0, 1]
    w.ths.map (·.results) = [[.ok true], [.alt (.ok false) (some 1)]] ∧
    w.unseenCalls = [({ thread := 1, op := 0, port := some 0 }, .val (some 1))] ∧
    w.altsMismatch = [(1, 0)] := by
  decide +kernel

/-- **A put by an `alts!!` done while it reports another port.** The same with thread 1 putting:
`(alts!! [[a 1] [b 2]] :priority true)`, `b` closed, thread 0 running `(<!! a)`: thread 0 takes
`1`, yet `alts!!` returns `[false b]`. -/
theorem alts_put_done_unreported :
    let w := (start [unbuffered false, unbuffered true] [[.take 0], [.alts [.put 0 1, .put 1 2] false]]).runSched
      [1, 1, 0, 1]
    w.ths.map (·.results) = [[.val (some 1)], [.alt (.ok false) (some 1)]] ∧
    w.unseenCalls = [({ thread := 1, op := 0, port := some 0 }, .ok true)] ∧
    w.altsMismatch = [(1, 0)] := by
  decide +kernel

/-- The control: the same program with thread 0's put after `alts!!` returns. The alts reports
the closed port, and the put waits for a taker (it stays pending). Nothing is lost. -/
theorem alts_take_control :
    let w := (start [unbuffered false, unbuffered true] [[.put 0 1], [.alts [.take 0, .put 1 2] false]]).runSched
      [1, 1, 1, 0]
    w.ths.map (·.results) = [[], [.alt (.ok false) (some 1)]] ∧ w.unseenCalls = [] ∧ w.altsMismatch = [] := by
  decide +kernel

/-- **The fix**: the same schedule, with `put!` answering `nil` on a closed channel when the
handler is no longer active. The alts finds no port done, waits on its promise, and takes the
`1` it was handed. -/
theorem alts_take_fixed :
    let w := (start' [unbuffered false, unbuffered true] [[.put 0 1], [.alts [.take 0, .put 1 2] false]]).runSched
      [1, 1, 0, 1, 1, 1]
    w.ths.map (·.results) = [[.ok true], [.alt (.val (some 1)) (some 0)]] ∧ w.unseenCalls = [] ∧
      w.altsMismatch = [] := by
  decide +kernel

/-- The known one (ask.clojure.org 338): `(alts!! [a [a 1]])` on one thread completes both its
take and its put, and returns one of them. -/
theorem alts_same_channel_both :
    let w := (start [unbuffered false] [[.alts [.take 0, .put 0 1] false]]).runSched [0, 0, 0]
    w.ths.map (·.results) = [[.alt (.ok true) (some 1)]] ∧
    w.unseenCalls = [({ thread := 0, op := 0, port := some 0 }, .val (some 1))] := by
  decide +kernel

/-- A channel with a fixed buffer of `n` and transducer `x`. -/
def withXf (n : Nat) (x : Xf) : Chan :=
  { buf := some { kind := .fixed, n, items := [] }, takes := [], puts := [], closed := false, xf := some x, xst := x.init }

/-- **ASYNC-183 (known since 2017): the completion on every take.** `(chan 2 xf)` where `xf` sums
its inputs and gives the sum on completion, a valid stateful transducer (`into` calls its
completion once and gets `[3]`). Put `1` and `2`, close, take three times: `close!` calls the
completion (`3`), and so does every take that finds the channel drained (channels.clj 234), so
every take gets `3`: the channel never reports closed. On v1.9.865 on the JVM, five takes give
`[3 3 3 3 3]`. -/
theorem completion_every_take :
    let w := (start [withXf 2 .sum] [[.put 0 1, .put 0 2, .close 0, .take 0, .take 0, .take 0]]).runSched
      [0, 0, 0, 0, 0, 0]
    w.ths.map (·.results) = [[.ok true, .ok true, .unit, .val (some 3), .val (some 3), .val (some 3)]] ∧
    w.completeTwice = [0] := by
  decide +kernel

/-- The same with the completion called once (`St.fixComplete`): `3`, then `nil`. -/
theorem completion_once_fixed :
    let w := ({ start [withXf 2 .sum] [[.put 0 1, .put 0 2, .close 0, .take 0, .take 0, .take 0]] with
        s.fixComplete := true }).runSched [0, 0, 0, 0, 0, 0]
    w.ths.map (·.results) = [[.ok true, .ok true, .unit, .val (some 3), .val none, .val none]] ∧
    w.violations = [] := by
  decide +kernel

/-- `(chan 1 (take 2))` with two putters waiting: a take gets `1` and moves the first putter's
`2` into the buffer, which makes `(take 2)` return `reduced`; `abort` (channels.clj 58-72) tells
the other putter `true`, drops its `3` and closes the channel. The takes get `1`, `2`, `nil`: by
design (`abort` answers `true`), and as on the JVM (`tests/xf_paths.clj`). -/
theorem take_abort_releases :
    let w := (start [withXf 1 (.take 2)] [[.put 0 1, .put 0 2], [.put 0 3], [.take 0, .take 0, .take 0]]).runSched
      [0, 0, 1, 2, 0, 1, 2, 2]
    w.ths.map (·.results) = [[.ok true, .ok true], [.ok true], [.val (some 1), .val (some 2), .val none]] ∧
    w.unseenCalls = [] ∧ w.s.evs.contains (.drop 0 3) := by
  decide +kernel

end Async
