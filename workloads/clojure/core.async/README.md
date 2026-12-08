# core.async

A Lean replica of core.async's channels, written from its source at v1.9.865 (`f281893`), a
search over the replica's interleavings, and what the search found, raced on the real
core.async ([../PLAN.md](../PLAN.md): models from the source, checked against the real thing).

## The replica

- [`lean/Async/Chan.lean`](lean/Async/Chan.lean): `ManyToManyChannel`'s `put!`, `take!` and
  `close!` (channels.clj 74-281), with `abort` when a transducer returns `reduced` (58-72); the
  fixed, dropping, sliding and promise buffers (buffers.clj); a channel's `add!` with a
  transducer, its step and its completion (289-305); `fn-handler` and `alt-handler` with its alt
  flag (async.clj 73-86, 275-304). Transducers are five concrete ones that between them reach
  every use of `add!`: `(map inc)`, `(filter odd?)`, `(take n)` (`reduced`), a `mapcat` giving two
  values (overfilling a fixed buffer), and a running sum given on completion. Each definition
  cites the lines it follows.
- [`lean/Async/Run.lean`](lean/Async/Run.lean): threads running `>!!`, `<!!`, `close!`, `offer!`,
  `poll!` and `alts!!` (with `:priority`, so ports are tried in order, and `:default`). A step is
  one channel call, which runs under the channel's mutex; `alts!!` takes one step per port, so
  other threads run between its ports as they do on the JVM (async.clj 306-356). The properties:
  - every callback core.async runs is what its operation returned (no value handed to a caller
    that never sees it);
  - an `alts!!` returns the port whose handler committed its flag ("Completes at most one of
    several channel operations");
  - values leave a channel in the order they were accepted, less those a buffer dropped;
  - a put whose caller was told `true` was accepted;
  - a transducer's completion is called once ("exactly once", clojure.org/reference/transducers);
  - on a channel with a transducer, no value passes from a putter to a taker without it;
  - a promise channel gives every taker the first value it got;
  - when no thread can move, nothing waits that could complete: no taker waits on a channel with
    a value buffered, or closed, or with a putter waiting; no putter waits on a fixed buffer
    with room.

Interleavings are sequentially consistent (the channel mutex and the flag locks order every step
the properties look at). Not modeled yet: the exception handler, `timeout`, go blocks and the
dispatch pool; the go-block consequence below is checked on the JVM only.

## The search

`lean/.lake/build/bin/async-search 3 4` ([`results-search.txt`](results-search.txt); the second
argument is the number of threads, which does not change the output): every program of up to
three operations, on up to two threads and two channels (unbuffered or with a buffer of one,
fixed, dropping or sliding; open or closed), in every interleaving. It prints the shortest
program and schedule for each kind of violation: over all programs; with each `alts!!`'s ports
on different channels; the same with the fix below; and with channel 0 a channel with a
transducer (each of the five on each buffer of one) or a promise channel, open or closed, the
other unbuffered or with a fixed buffer of one, with the fix and the completion called once.
Up to three operations:

- over all programs, an `alts!!` with a take and a put on one channel completes both, a known
  report (ask.clojure.org 338, "alts!! completes more than one operation when reading and writing
  to the same channel"), and the variants of A1;
- with ports on different channels, A1 alone, in its three variants;
- with the fix, nothing;
- with transducers and promise channels, nothing beyond the known completion below.

No FIFO, acceptance, bypass, promise or stranded-operation violation up to three operations.

## A1: `alts` reports a put to a closed channel after another of its operations completed

An `alts` registers its operations port by port. When a port is a put to a closed channel,
`put!` answers `[false port]` and commits the alts' handler if it is still active, but answers
`false` whether or not it was (channels.clj 80-86):

```clojure
(if @closed
  (let [^Lock handler handler]
    (.lock handler)
    (when (impl/active? handler) (impl/commit handler))
    (.unlock handler)
    (.unlock mutex)
    (box false))
```

If another thread completed an operation the alts registered on an earlier port in between,
the handler is no longer active: that operation happened, its callback ran, and the alts still
returns `[false closed-port]` (`do-alts` returns the first box it gets, async.clj 324-335).
`take!`'s closed path answers only when the commit happened (236-242). The docstring of
`alts!`: "Completes at most one of several channel operations ... Returns [val port] of the
completed operation".

Three consequences, raced on the real core.async 1.9.865 (`tests/alts_race.clj`, 300 trials
each; extra empty channels between the two ports widen the window):

| | Program | Seen |
|---|---|---|
| a value lost | thread 1: `(alts!! [a [b :x]] :priority true)`, `b` closed; thread 0: `(>!! a 42)` | `>!!` returns `true`, `alts!!` returns `[false b]`; `42` is gone |
| a put done, reported not done | thread 1: `(alts!! [[a 42] [b :x]] :priority true)`, `b` closed; thread 0: `(<!! a)` | thread 0 takes `42`, `alts!!` returns `[false b]` |
| a go block resumed twice | `(go (let [r (alts! [a [b :x]] :priority true)] ...))`, `b` closed; another thread: `(>!! a 42)` | the code after `alts!` runs twice: once from the callback, once from the immediate answer (`ioc-alts!`, async.clj 460-469) |

In two CI runs (Linux x86-64, Temurin 21, the release jars), out of 300 trials with 50 and with
500 extra channels: a value lost 19-52 and 17-20 times; a put done and reported not done 4-19 and
206-247 times; a go block resumed twice 1-11 and 1-2 times. With no extra channel the window is
too narrow to hit in 300 trials. With the fix applied to the release's `channels.clj`, none of
the three is seen in 2,700 trials.

- **Replica:** [`Async/Counterexamples.lean`](lean/Async/Counterexamples.lean),
  `alts_take_lost` and `alts_put_done_unreported` (schedule `[1, 1, 0, 1]`), checked by the
  kernel; the control `alts_take_control` (the put after the alts returns: nothing lost).
- **Search:** both at two operations.
- **Fix** ([`tests/fix.patch`](tests/fix.patch)): answer `false` only when the handler was active
  and committed, as `take!` does; otherwise `nil`, so `do-alts` goes on, finds no port done,
  and waits on the callback that already ran. In the replica (`St.fix`), the search finds
  nothing up to three operations and `alts_take_fixed` returns the `42`; on the JVM, none of
  the three in CI.
- **Tracker:** ask.clojure.org and the JIRA archive searched: ASYNC-204 (1.5.648) made
  `put!` commit the handler on a closed channel, so pending alts operations get cleaned up;
  answering `false` without the check predates it. The same-channel case (338) is a different
  cause. This race was not found reported.

## Transducers and promise channels: nothing new, one known issue

A channel's transducer runs under the channel's mutex, in every path that adds to the buffer:
`put!` with takers waiting, `put!` with room, `take!` refilling from waiting putters, and the
completion in `close!` and in `take!` on a closed channel. Up to three operations the search
finds no violation there but one already known:

- **The completion is called on every take that finds the channel closed and drained**
  (channels.clj 234), not once. A stateful transducer whose completion gives a value (a running
  sum, `partition-all`'s last group) makes a closed channel give that value forever: `(chan 2
  xf)` with a summing `xf`, put `1` and `2`, close, and every take returns `3`. Known since 2017
  (ASYNC-183, "completion arity of transducer is called twice", ask.clojure.org 605; again in
  ask.clojure.org 9529). Kernel-checked as `completion_every_take`, and with the completion
  called once (`St.fixComplete`) as `completion_once_fixed`: `3`, then `nil`. The search runs
  with it on, so it does not hide the rest.
- **By design, checked:** when `(take n)` returns `reduced` while putters wait, `abort` tells
  them `true` and drops their values (`take_abort_releases`).

Both run on the JVM in CI (`tests/xf_paths.clj`, exits 1 on a difference): five takes give
`[3 3 3 3 3]` where `into` gives `[3]`; `(chan 1 (take 2))` with two putters waiting gives `1`,
`2`, `nil`, and both putters get `true`.

## Running it

```sh
cd lean && lake build                     # the replica, the counterexamples (kernel)
lake env lean Axioms.lean                 # their axioms
./.lake/build/bin/async-search 3 4        # the search, on 4 threads (a few minutes)

# the races on the JVM: Clojure 1.12.3 and core.async 1.9.865 from Maven
mvn -q -f tests/pom.xml dependency:build-classpath -Dmdep.outputFile=/tmp/cp.txt
java -cp "$(cat /tmp/cp.txt)" clojure.main tests/alts_race.clj 300
java -cp "$(cat /tmp/cp.txt)" clojure.main tests/xf_paths.clj
```
