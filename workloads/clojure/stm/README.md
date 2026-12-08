# Clojure's STM: a replica, Elle, and S1

A replica of refs and the STM of Clojure 1.12.3, written by hand from
`src/jvm/clojure/lang/LockingTransaction.java`, `Ref.java` and `src/clj/clojure/core.clj` (each
definition cites the lines it follows). Its histories are judged by the Lean replica of Elle in
[`workloads/elle/lean`](../../elle/lean), and so are histories recorded on the JVM.

## What is here

- [`lean/Stm/Txn.lean`](lean/Stm/Txn.lean): the replica. A ref's history ring (`tvals`, grown on
  a read fault up to `maxHistory`, or under `minHistory`), its read-write lock and `tinfo`; an
  attempt's `Info` and its status; `doGet`, `doSet` and `lock`, `doEnsure`, `doCommute`, `barge`,
  `blockAndBail`; the commit (the status compare-and-set, the commuted refs locked and their
  functions run again on the newest value, the set refs locked, the commit point, the history
  written) and the retry. A step is one section under a ref's lock or one action on shared state.
  A wait for a lock is either taken once the lock is free or given up (`tryLock(100 ms)` throws
  a retry; here it may whenever the lock is held), and whether ten milliseconds have passed for a
  barge can be either, so the replica's schedules include the JVM's. Sequentially consistent.
- [`lean/Stm/Elle.lean`](lean/Stm/Elle.lean): a run's committed transactions as a list-append
  history (refs hold vectors, written with `(alter r conj x)` or `(commute r conj x)`), judged by
  `Elle.ListAppend.check`, compiled from `workloads/elle/lean`.
- [`lean/Main.lean`](lean/Main.lean), `stm-search`: two threads, one transaction each, up to five
  operations in all over two refs (`@r`, `alter`, `commute`, `ensure`), every interleaving of the
  replica's steps, two attempts per transaction. In every end state:
  - every read of a committed transaction is its snapshot plus its own changes, what
    clojure.org/reference/refs promises: "All reads of Refs will see a consistent snapshot of the
    'Ref world' as of the starting point of the transaction (its 'read point'). The transaction
    will see any changes it has made" (proved for every run with the fix: `snapshot_reads`);
  - no other transaction commits to a ref a transaction altered or ensured between its read
    point and its commit point: "No changes will have been made by any other transactions to any
    Refs that have been ref-set / altered / ensured by this transaction" (a mutation of `lock`'s
    newer-commit test makes it fire at two operations);
  - for programs without `commute`, Elle: snapshot isolation ("The Clojure STM uses multiversion
    concurrency control with adaptive history queues for snapshot isolation"), and
    serializability when every read is an `ensure`. A commute's write lands at the commit point
    without a write conflict, documented ("fun should be commutative, or, failing that, you must
    accept last-one-in-wins behavior"); `conj` is not commutative, so Elle would report that
    documented behavior, and commutes are checked by the snapshot property alone.

  [`results-search.txt`](results-search.txt) is its output, regenerated and compared in CI.
- [`lean/Stm/Counterexamples.lean`](lean/Stm/Counterexamples.lean): kernel-checked runs
  (`decide +kernel`; axioms `propext`, `Classical.choice`, `Quot.sound`): S1, its fix, and the
  documented write skew, which `ensure` prevents.
- [`lean/Stm/Promises.lean`](lean/Stm/Promises.lean): the documented promises as named
  statements about every run of every program, each proved, refuted (a kernel-checked
  counterexample) or open; never `sorry`.

  | promise | 1.12.3 | with the fix |
  |---|---|---|
  | `SnapshotReads` (reads are the snapshot plus own changes) | refuted, `snapshot_reads_fails` | proved, `snapshot_reads` |
  | `NoChangeToProtected` (no other commit to a ref altered or ensured) | open (none up to five operations) | open |
- [`lean/Stm/Snapshot.lean`](lean/Stm/Snapshot.lean): **the snapshot promise, proved for every
  run**. `snapshot_reads`: with the fix, in every run of every program (any number of threads,
  refs, transactions and operations, any interleaving, any lock wait given up, any barge, any
  bound on attempts), no committed transaction read anything but its snapshot plus its own
  changes. `snapshot_reads_fails`: on 1.12.3's `doCommute` the same statement is false (S1's run
  is one of its runs). The proof is an invariant every step keeps: a ref's history ring is a
  prefix of every version it ever had, every version's point is at most the last point, and a
  thread in a transaction's body holds, for every ref it wrote, its snapshot plus its own
  appends; a commit adds versions newer than every running transaction's read point, so no
  snapshot moves. Without the fix, the one step that breaks it is `doCommute`'s, which stores
  the newest version. Same axioms.
- [`lean/Judge.lean`](lean/Judge.lean), `stm-judge`: a JVM history judged by the Lean Elle.
- `tests/`: [`commute_read.clj`](tests/commute_read.clj) (S1 on the JVM),
  [`stm_history.clj`](tests/stm_history.clj) (random transactions, their history),
  [`fix.patch`](tests/fix.patch), and `pom.xml` (Clojure 1.12.3).

## S1: a read after `commute` sees commits after the read point

`x` is `(ref [])`. Transaction T1 starts; T2 runs `(dosync (alter x conj 1))` and commits; T1 then
runs `(commute x conj 2)` and `@x`, and reads `[1 2]`. Its snapshot is `[]` and its own change is
`conj 2`, so the refs page promises `[2]`. The commute's docstring says the same: "Sets the
in-transaction-value of ref to: (apply fun in-transaction-value-of-ref args)", and before any
write the in-transaction value is the snapshot.

The cause: for a ref with no in-transaction value yet, `doCommute` (LockingTransaction.java
470-483) starts from `ref.tvals.val`, the newest committed value, instead of the version at the
read point that `doGet` (397-422) would find.

What it does: a transaction sees part of another and still commits, on its first attempt. On the
JVM ([`tests/commute_read.clj`](tests/commute_read.clj), Clojure 1.12.3), with T2 committing
between T1's reads:

| T2 | T1 | T1 sees | its snapshot plus its own changes |
|---|---|---|---|
| `x` conj 1 | `(commute x conj 2)`, `@x` | `[1 2]` | `[2]` |
| `a` and `b` inc, kept equal | `@a`, `(commute b inc)`, `@b` | `[0 2 2]` | `[0 1 1]` |
| `r` and `s` conj 2 | `@s`, `(commute r conj 1)`, `@r` | `s []`, `r [2 1]` | `s []`, `r [1]` |
| `a` and `b` inc, kept equal | `@a`, `(commute b inc)`, writes `{:a @a :b (dec b)}` into `seen` | commits `{:a 0, :b 1}` | `{:a 0, :b 0}` |

In the second row T1 sees `a = 0` and, before its own `inc`, `b = 1`: no committed state ever had
`a ≠ b`. In the third, T1 sees T2's write to `r` but not its write to `s`.

**Versions:** not only 1.12.3. `doCommute` takes the newest value in every release from 1.0
(2009) to 1.13.0-alpha12 and on master (fa861c4, 2026-12-04); CI runs the JVM test on 1.8.0,
1.9.0, 1.10.3, 1.11.4, 1.12.3 and 1.13.0-alpha12, and all five cases show it on each.

**Found** reading `doCommute`, then by the search: it is the only kind of violation up to five
operations, smallest at three (T2 `alter`, T1 `commute` then read). Kernel-checked as
`commute_read_not_snapshot` (and `_kept`, with `:min-history 2`); the promise for every run is
false on 1.12.3 (`snapshot_reads_fails`) and proved with the fix (`snapshot_reads`).

**Fix** ([`tests/fix.patch`](tests/fix.patch)): start the in-transaction value from the read
point, as a read does: `vals.put(ref, doGet(ref))`. With it the promise holds in every run
(`snapshot_reads`). The commit is unchanged: it still runs the
functions again on the newest value. With history kept (`:min-history 2`) T1 then reads `[2]` on
its first attempt (`commute_read_fixed`). With none (the default, `:min-history 0`) the commute
finds no version old enough, faults and retries as a read does, and the second attempt sees a
consistent later snapshot (`commute_read_fixed_retry`). The cost is that retry: today a commute
never faults. Computing the in-transaction value only when the transaction reads it would avoid
most of them. With the fix the search finds nothing up to five operations, and on the JVM (the
patched class compiled against the 1.12.3 jar) every case sees its snapshot.

**Known?** Not that I found. A 2009 mailing-list thread ("commute documentation detail")
describes the code using the most recently committed value as the in-transaction value, without
noting that a later read then leaves the snapshot; no Jira ticket or ask.clojure.org question
about it turned up. Documented and different: a commute's in-transaction value need not be the
value it commits.

## Elle on the replica and on the JVM

- **The replica.** No snapshot-isolation violation up to five operations in programs without
  `commute`, and no serializability violation when every read is an `ensure`. Without `ensure`,
  write skew, as documented: Elle on `write_skew`'s history says snapshot isolation holds and
  serializability does not (G2-item), and `ensure_no_write_skew` shows the `ensure` that
  prevents it (`stm-search` prints the verdicts).
- **The JVM.** [`tests/stm_history.clj`](tests/stm_history.clj): 4 threads, 300 random
  transactions each, over 3 refs, with plain reads or with every read an `ensure`, three seeds.
  The Lean Elle on each history: snapshot isolation holds in all; serializability fails (G2-item)
  with plain reads and holds with `ensure`, as documented. CI runs it on every push.

## Not modeled

Validators, watches, sends to agents, `ref-set`, exceptions out of a transaction, the 10,000
retry limit, `io!`. The search bounds attempts at two per transaction and stops at five
operations and two threads; a schedule that runs out of attempts is not judged. Elle judges
`commute`-free programs only (above), and the JVM histories have no `commute`.

## Running it

```sh
cd lean && lake build            # the replica, Elle's checker, the theorems
lake env lean Axioms.lean        # the theorems' axioms
./.lake/build/bin/stm-search 5 4 # the search, on 4 threads (a few minutes)

# Clojure 1.12.3 on the classpath
mvn -q -f tests/pom.xml dependency:build-classpath -Dmdep.outputFile=/tmp/cp.txt
java -cp "$(cat /tmp/cp.txt)" clojure.main tests/commute_read.clj release
java -cp "$(cat /tmp/cp.txt)" clojure.main tests/stm_history.clj ensure 4 300 3 1 \
  | lean/.lake/build/bin/stm-judge serializable
```

With the fix: apply `tests/fix.patch` to Clojure 1.12.3's `LockingTransaction.java`, compile it
against the jar, put the class first on the classpath and pass `fixed` to `commute_read.clj`
(CI does this).
