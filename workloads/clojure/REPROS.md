# Clojure repros

From the Lean replicas in this workload, written by hand from the source: core.async v1.9.865's
channels ([core.async/](core.async/README.md)) and Clojure 1.12.3's STM ([stm/](stm/README.md)).
Every entry was reproduced on the real release, on Linux with JDK 21, in the `clojure-lean`
workflow (jobs `core-async` and `stm`) on every push; the output shown is the release's. A box is
ticked once an upstream issue describes that finding itself. ask.clojure.org and the Clojure
JIRA archive were searched on 2026-12-08, by mechanism and by symptom; related reports are named.

Each block runs from this directory with the release on the classpath:

```sh
mvn -q -f core.async/tests/pom.xml dependency:build-classpath -Dmdep.outputFile=/tmp/cp-async.txt  # Clojure 1.12.3, core.async 1.9.865
mvn -q -f stm/tests/pom.xml dependency:build-classpath -Dmdep.outputFile=/tmp/cp-stm.txt           # Clojure 1.12.3
```

## Lost and misreported values

- [ ] **A1: an `alts!!` that reaches a put on a closed channel answers `[false port]` after another
  thread completed the operation it had registered** (core.async v1.9.865, channels.clj 80-86:
  the closed path commits the handler and answers `false` without checking it was still active;
  `take!` checks, 233-242). An `alts!!` registers its operations one port at a time, so a take
  (or put) it registered can complete on another thread before it reaches the closed port. Three
  consequences: the value a taker took is lost; a put that was taken is reported not done; a go
  block's code after `alts!` runs twice. The replica's search finds each at two operations
  (`async-search`); the kernel checks the runs (`alts_take_lost`, `alts_put_done_unreported`).
  Tracker: not found. Related: ASYNC-204 (fixed in 1.5.648) made this path commit the handler
  (ask.clojure.org 354, "Writing on a closed channel doesn't commit the handler"), and the check
  was not added; ask.clojure.org 338 (`alts!!` putting to and
  taking from one channel completes both) is a different cause; ask.clojure.org 8610 (`alt!!`
  and a channel closed while waiting) is different.
  Proposed fix ([core.async/tests/fix.patch](core.async/tests/fix.patch)): answer `false` only if
  this put committed the handler, as `take!` does. Verified: in the replica, nothing up to three
  operations; on the release with the patched `channels.clj` first on the classpath, none of the
  three in 2,700 races in CI.

```sh
java -cp "$(cat /tmp/cp-async.txt)" clojure.main core.async/tests/alts_race.clj 300
```
```clojure
;; the first race, in short: b is closed
(future (a/>!! a 42))                          ; thread 0: returns true
(a/alts!! [a [b :x]] :priority true)           ; thread 1: returns [false b]; 42 is nowhere
```
Seen, per 300 races with 50 / 500 empty channels between the two ports (CI runs vary):
take lost 19-52 / 11-20; put done but reported not done 4-106 / 206-247; go block ran twice 1-11
/ 1-2. Expected: none (`alts!!`: "Returns [val port] of the completed operation"; `>!!`:
"Returns true unless port is already closed").

## Reads outside the snapshot

- [ ] **S1: a read after `commute` sees commits made after the transaction's read point**
  (Clojure 1.12.3, LockingTransaction.java 470-483: for a ref with no in-transaction value,
  `doCommute` starts from `ref.tvals.val`, the newest commit, not the version at the read point
  that `doGet` finds, 397-422). clojure.org/reference/refs: "All reads of Refs will see a
  consistent snapshot of the 'Ref world' as of the starting point of the transaction (its 'read
  point'). The transaction will see any changes it has made." The transaction commits on its
  first attempt with what it saw, so a view of a state that never existed can be written into
  other refs. The replica's search finds it at three operations, the only violation up to five
  (`stm-search`); the kernel checks the run (`commute_read_not_snapshot`).
  Versions: `doCommute` takes the newest value in every release from 1.0 (2009) to
  1.13.0-alpha12 and on master (fa861c4, 2026-12-04); CI runs `stm/tests/commute_read.clj` on
  1.8.0, 1.9.0, 1.10.3, 1.11.4, 1.12.3 and 1.13.0-alpha12, and all five of its cases show it on
  each.
  Tracker: not found. Related: a 2009 clojure mailing-list thread ("commute documentation
  detail") describes the code taking the most recently committed value as the in-transaction
  value, without the snapshot; documented and different, a commute's in-transaction value need
  not be the value it commits.
  Proposed fix ([stm/tests/fix.patch](stm/tests/fix.patch)): `vals.put(ref, doGet(ref))`; the
  commit still applies the functions to the newest value. Verified: in the replica, proved for
  every run of every program (`snapshot_reads`; on 1.12.3 the same statement is false,
  `snapshot_reads_fails`), and nothing up to five operations in the search; on the release with the
  patched class first on the classpath, every case of `stm/tests/commute_read.clj` sees its
  snapshot. The cost: with no history kept (`:min-history 0`, the default) such a commute faults
  and retries, as a read does.

```clojure
(def x (ref []))
(def started (promise))
(def t2-done (promise))
(def tries (atom 0))
(def t1 (future (dosync (swap! tries inc)
                        (deliver started true) @t2-done   ; T1 has its read point
                        (commute x conj 2)
                        @x)))
@started
(dosync (alter x conj 1))                                 ; T2 commits
(deliver t2-done true)
(println "T1 read" @t1 "on attempt" @tries "; x is" @x)
```
Seen: `T1 read [1 2] on attempt 1 ; x is [1 2]`. Expected: `[2]` on the first attempt (its
snapshot `[]` and its own `conj 2`), or, if it retries after T2, `[1 2]` on the second (with the
fix: `[1 2]` on attempt 2; with `:min-history 2`, `[2]` on attempt 1).

```sh
java -cp "$(cat /tmp/cp-stm.txt)" clojure.main stm/tests/commute_read.clj release
```
Seen (four of the five cases): `a` and `b` kept equal by T2, T1 reads `@a`, `(commute b inc)`,
`@b` and gets `[0 2 2]` (snapshot plus own change: `[0 1 1]`); T1 writes what it saw into a
third ref and commits `{:a 0, :b 1}`, a state no commit ever made; `r` and `s` appended together
by T2, T1 sees T2's `r` (`[2 1]`) and not its `s` (`[]`).

## Known, confirmed here

- [x] **The transducer's completion runs on every take from a drained closed channel**
  (core.async v1.9.865, channels.clj 234; ASYNC-183, 2017, ask.clojure.org 605 and 9529). A
  summing transducer's channel gives its sum forever.
  `java -cp "$(cat /tmp/cp-async.txt)" clojure.main core.async/tests/xf_paths.clj`. Seen: five
  takes after close give `[3 3 3 3 3]`; `into` with the same transducer gives `[3]`.
- [x] **An `alts!!` that puts to and takes from one channel completes both** (ask.clojure.org 338,
  2017). Found again by the replica's search over all programs; the report's own example:
  `(let [c (a/chan)] (a/alts!! [c [c 42]]))`.

## Promises checked, nothing found

- Clojure's STM, judged by the Lean replica of Elle on JVM histories (4 threads, 300 random
  transactions each, 3 refs, three seeds): snapshot isolation holds; serializability fails with
  plain reads (G2-item, write skew, which snapshot isolation allows) and holds when every read is
  an `ensure`. The replica: the same up to five operations, and no other transaction commits to a
  ref a transaction altered or ensured between its read point and its commit.
- core.async transducer and promise channels: nothing beyond the completion above up to three
  operations.

## Libraries: deadlocks

Translated from the library's source by clj2lean (`clj2lean/`), run in the world
(`clj2lean/lean/Clj/Sched.lean`) and on the JVM in the `clojure` job. The aphyr/dom-top issues
and pull requests were searched on 2026-12-09.

- [ ] **D1: `real-pmap` deadlocks when a task fails before a later task's thread is started**
  (dom-top 1.0.11, core.clj 186 and 191). A failing task's thread calls `(.interrupt
  thread-group)`, which interrupts the group's live threads only (JDK 21 `ThreadGroup.interrupt`
  walks `Thread.getAllThreads()`; before JDK 19 a thread joined its group in `start`), and the
  calling thread starts the tasks' threads one by one (191). A task that fails while later threads
  are not started yet leaves them uninterrupted; one that then waits for what the failed task
  would have provided waits forever, and `real-pmap`, joining every thread, with it. Its
  docstring: "If any thread throws an exception, all mapping threads are interrupted ... This
  prevents deadlock issues where mapping threads synchronize on some resource ... but one
  crashes, causing other threads to block indefinitely". The world finds it
  (`DomTopTheorems.pmap_waiter_deadlocks`); the control, where the failing task waits until the
  other's thread has started, never deadlocks (`pmap_started_waiter`). Tracker: not found.
  Related: 65b20b7 (2018, "real-pmap: reliable early abort") brought in the thread group to end
  stalls of this kind. Proposed fix
  ([clj2lean/tests/domtop_fix.patch](clj2lean/tests/domtop_fix.patch)): once every thread is
  started, if a task has failed, interrupt the group again (a failure after that point reaches
  every thread itself). Verified: in the world, every schedule rethrows the first exception with
  every thread finished (`pmap_waiter_fixed`); on the JVM with the patched source, every run
  throws (CI fails if one does not return).

```sh
# dom-top 1.0.11 (tag v1.0.11) and riddley 0.2.2 on CLOJURE_CP, from clj2lean/
java -cp "$CLOJURE_CP" clojure.main tests/real_pmap_race.clj 50
```
```clojure
(let [p (promise)]
  (dt/real-pmap (fn [x] (if (= x 0) (throw (ex-info "first" {})) @p)) (range 16)))
```
Seen, in 50 runs with a 2 s timeout each: 48 never returned, 2 threw "first" (with two tasks,
`[1 2]`: 23 of 100 never returned). Expected: every run throws "first".

## Libraries: errors

Translated from the library's source by clj2lean (`clj2lean/`) and compared with the JVM in the
`clojure` job. The jepsen-io/history issues and pull requests were searched on 2026-12-09 (no
issues; one documentation pull request).

- [ ] **H1: `soft-vector` throws `AbstractMethodError` from `reduce`, `into`, `vec`, `conj`, `=`
  and `hash`** (jepsen.history 0.1.9, tag v0.1.9, and `1a00dec`; core.clj 170-237). `SoftVector`
  takes its vector methods from potemkin's `def-abstract-type AbstractVector` (core.clj 21-108),
  which implements `clojure.lang.IReduce` (`(reduce [this f] (.reduce this f (f)))`) but not the
  `reduce(f, init)` of `IReduceInit`, which `IReduce` extends; `SoftVector` defines no such method
  either, so the JVM finds none. `reduce` with or without an init, `into`, `vec` (and through it
  `AbstractVector`'s `cons`, `pop`, `equiv` and `hasheq`) call it. Its docstring: "Returns a
  counted, indexed, seqable, sequential, chunkable collection". The translation finds it: a
  deftype's method a declared interface needs and the type does not define is the JVM's
  `AbstractMethodError` in the model too (`clj2lean/examples/hcore.clj`, `sv-reduce`,
  `sv-reduce-init`, `sv-into`, `sv-conj`, `sv-eq-left`). The control, `soft-chunked-vector`, defines
  `IReduceInit` and answers. Tracker: not found. Proposed fix
  ([clj2lean/tests/history_fix.patch](clj2lean/tests/history_fix.patch)): `IReduceInit`'s `reduce`
  on `SoftVector`, over its indices, stopping at a reduced value. Verified: the translation of the
  patched source agrees with the JVM on every case, the five above answering; on the JVM with the
  patched source every line below answers (CI fails if one throws).

```sh
# jepsen.history at 1a00dec (or v0.1.9), potemkin 0.4.9, dom-top 1.0.11, tesser 1.0.10 on
# CLOJURE_CP, from clj2lean/
java -cp "$CLOJURE_CP" clojure.main tests/history_h1.clj
```
```clojure
(def sv (jepsen.history.core/soft-vector 3 (fn [i] (* 10 i))))
(reduce + 0 sv)    ; also (reduce + sv), (into [] sv), (conj sv 30), (= sv [0 10 20])
```
Seen: `AbstractMethodError` for each (`(nth sv 1)` is 10; `(= [0 10 20] sv)` is true, the
vector's own `equiv`). Expected: 30, 30, `[0 10 20]`, `[0 10 20 30]`, true.
