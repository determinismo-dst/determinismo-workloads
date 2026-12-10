# lease-client

[marcbrooker/lease-client](https://github.com/marcbrooker/lease-client) at
`91b4325` (Apache-2.0): a lease-based distributed lock client for Amazon DynamoDB and
Aurora DSQL, whose decisions live in a sans-IO core translated to Lean and proved to refine a
Veil protocol model. This workload runs the crate's real async driver and core against a
linearizable lock store over TCP, with determinismo's faults, and adds determinismo assertions
and events inside the crate under test itself (a small opt-in patch, `patches/`), beside the
workload's own checks.

## What runs

One node is the store (`lease-node store`): a linearizable map of lock records over a line
protocol (strongly consistent read, conditional write by version, fenced write by session), plus
two resources the clients write: a fenced list and a timing-guarded one the store does not fence.
The store is never faulted.

Three nodes are clients (`lease-node client`), each a real `LockClient` with its own owner id.
They contend for one key, `the-lock`, in sessions: acquire with a 0.3–3 s wait, hold for 0.2–3 s
checking `is_valid()` every 20 ms, and on each act draw 30% fenced write, 20% read of the
protected list, 50% timing-guarded act. They release 70% of sessions and abandon 30%. The
configuration is the fixed one of the crate's own simulation (`docs/simulation.md`): a 1 s
lease, a 200 ms heartbeat, a 100 ms RPC timeout, a 100 ms pause bound, a 1% clock-rate bound, and
a 20 ms retry backoff. Each client's clock rate error is drawn from `-1%`, 0 and `+1%`, exactly
the configuration's bound (A1), through the crate's test hook.

A client restarted by a fault starts idle and waits for the driver's `start` ping again. The
driver pings every client every second; a client that is paused or partitioned simply misses
some. It returns 20 s before the timeline's length, so its command completes; the clients keep
running until the final command quiesces them. The store applies one write in twenty only after
120–520 ms, past the clients' 100 ms request timeout: the reply is lost while the write lands, or
the write lands after its client has moved on.

## Faults

- Clients: process and whole-process pauses, restarts, graceful stops, isolates and partitions,
  degraded links (delay, loss, duplication, corruption, reordering, congestion), CPU throttling,
  and thread-scheduling interleaving. At most one client is down at a time. `clock_skew` is off:
  the crate reads the raw monotonic clock, which that fault does not touch.
- The fault injector alternates stretches of faults and quiet, each up to 5 s, so sessions can
  finish, leases can be stolen, and recoveries can be seen.
- The store: no faults; it is the timeline's fixed point.

## What is checked

- **P1, by validity interval.** Every lease state change is recorded with the interval during
  which the crate's `is_valid()` is true (the crate's test-hook observer). The final command
  reconstructs each session's intervals and fails if two sessions of the key are both valid at
  once. With clocks within the configured 1%, the hold window's proof says this cannot happen;
  the check is on the real driver and the real clock.
- **P2 and P3 at the store.** Every applied write: the version moves by exactly one, the fence
  never decreases, an acquisition claims the next version as its fence, and a heartbeat or
  release stays in its session. Every fenced write: its fence is not from the future, it names
  one owner, and applied fenced writes keep a non-decreasing fence order. The store asserts each
  as it applies it; the final command reads the store's whole log for the run's counts and checks
  the fence order again.
- **The protected list, by Elle.** Every applied fenced write is an append of a unique value to
  the list; clients read the list while holding a lease. The clients record the appends and reads
  as an Elle list-append history (`elle.jsonl`), and the host check asserts
  `strict-serializable`: no anomaly in the history behind the lock. An `Unknown` fenced write is
  an `info` transaction (it may have applied) and the client takes a new Elle process after it,
  as the crate's simulation does; a rejected one is a `fail`.
- **P5, no spurious loss.** When a client's lease reports `Lost`, it reads the store's record: if
  the record still names its owner and fence and is not released, the loss was spurious.
- **The crate's own assertions, inside the driver.** The patch below enables
  `distributed-lock-client`'s `determinismo` feature, so every write the verified core orders and
  every session it ends is checked where it happens: a write names this client's owner, moves the
  version by one, and has a fence at most its version; an acquisition's fence is its version; a
  session write keeps its fence; a lost, released, expired or unreleased session ends in the idle
  state; a lease start belongs to a holding state; a session's fence never decreases. The store
  outcomes and the paths into them are events and `sometimes` (`the client acquired the lock`,
  `the client released the lock`, `the client's lease was lost`, and the store's read/write
  outcomes), so the explorer can return to those states and branch from them. The sans-IO core is
  `no_std` and stays free of the SDK; the driver checks its decisions as it executes them.
- **Exercised paths, across the run (`sometimes`).** A client acquired the lock; a fenced write
  applied, was rejected, and had an unknown outcome; a client read the protected list; an
  acquisition took over an unreleased record; a conditional or fenced write applied after its
  client's timeout; a lease was released and abandoned; an acquire gave up before its wait ran
  out; a timing-guarded act was taken. A run in which one of these never happens fails that
  property, which is how a vacuous hunt is noticed.

## Build

The test program is a Zig workload, built with the platform pinned in `build.zig.zon`:

```sh
zig build lease-client-test
```

The node image is built from `Dockerfile` by the platform when a run prepares the system (the
first run on a machine pays the Rust build). It fetches the crate at the pinned commit
(checksummed), applies `patches/determinismo-assertions.patch` (a new opt-in `determinismo`
feature with the assertions and events in `crates/lock-client/src/assertions.rs`), and builds the
crate, the driver and `lock-core` with rustc's trace-pc-guard coverage and the crate's test hooks.
The unstripped binary is kept in `/symbols`, so the report's coverage has the crate's and the
core's source lines, not only the workload's.

## Run

On a determinismo host (bare-metal x86-64 Linux with KVM), from the repository root:

```sh
determinismo explore --program zig-out/bin/lease-client-test --scenario lock \
  --memory-mib 2048 --timeline 180s
```

Three hours on AWS, from this repository's `aws-hunt` workflow (the machine is rented for the
run, set up, the image built, and the hunt run for 180 minutes):

```sh
gh workflow run aws-hunt.yml \
  -f workload=lease-client -f scenario=lock -f minutes=180 \
  -f memory_mib=2048 -f timeline=180s
```

The workflow's log has the run's counts; the run's page and the Pages report have its failing
properties and timelines. A 180-minute hunt is about 60 three-minute timelines, plus every
branch the tree explorer returns to.

## Findings

None yet.

## Status

The first 180-minute hunt (`21-aws`, 2026-12-10) ran 24,859 timelines and 2,774 virtual hours with
no failing property. The run itself found two workload gaps, fixed here: the no-overlap branch of
the P1 assertion was unreached (so a passing run did not evaluate P1), and the driver's command
completion was unreached because the driver was killed at the timeline length. The driver now
returns before the length, P1 is evaluated on every timeline, and Elle checks the protected
list's history; the 10-minute smoke `24-aws` passed with 67 properties, 0 failing, 0 unreached.

`25-aws` (a 180-minute hunt) was stopped shortly after it started: its report showed coverage of
the crate but no SDK assertions inside the crate under test, only in the workload's nodes. The
crate now carries its own assertions and events through `patches/determinismo-assertions.patch`
(`--features determinismo`), and a fresh smoke and hunt validate them.

## License

The workload's own files are MIT (this repository's). `lease-client` keeps Apache-2.0, as its
`LICENSE` says. The Dockerfile builds it with determinismo's test-hook cfg, which the crate
provides for its own tests, and applies `patches/determinismo-assertions.patch`: an opt-in
`determinismo` feature that adds the SDK assertions and events, compiled out unless the feature
is enabled. The protocol and the verified core are unchanged; only observations are added.
