# lease-client Lean integration

The lease-client repository already has two Lean models:

- `verification/aeneas/LockCore` — the Aeneas model of the Rust core, with its
  Lean theorems (`step_spec`, `fence_spec`, `hold_window_spec`, ...).
- `verification/refinement` and `verification/veil` — the Veil protocol model
  and the refinement proofs (Lean 4.35.0).

This directory adds the missing joint project: the Aeneas `LockCore` model,
determinismo's Lean SDK (its fault world: `Disk`, `Cluster`, `Threads`, and
`History`), and the Lean Elle replica (the service's checker and the
list-append proofs) in **one Lean project**, all at Lean 4.35.0.

It does not re-prove anything. `LeaseClientIntegration.lean` imports the three
libraries and `#check`s their existing interfaces, so the integration is a
build: the same Lean kernel checks the lease-client model, determinismo's fault
semantics and Elle's consistency checker together.

## Why Lean 4.35.0

The lease-client Aeneas/Veil proofs are pinned to Lean 4.35.0. The current
determinismo SDK Lean and Elle Lean are developed at Lean 4.36.0, but both also
build at 4.35.0 at the commits the Elle project pins:

- determinismo `b8f9cc91cdf838295ae32348e78bcf8c8cc77238`, `sdk/lean`
- Elle: this repository's `workloads/elle/lean`, pinned to that determinismo
  commit

The determinismo git dependency's own `lean-toolchain` is 4.36.0, and Lake
updates the project to match when it materializes it. `setup.sh` therefore
vendors determinismo `b8f9cc9` and the Elle source into the integration
directory and writes `leanprover/lean4:v4.35.0` to both copies; the root, the
vendored SDK, the vendored Elle and the Aeneas project are then all 4.35.0.

## Run

```sh
./setup.sh                       # uses ~/dev/determinismo/determinismo-workloads/workloads/elle/lean
LEASE_CLIENT=/path/to/lease-client ./setup.sh
ELLE_LEAN=/path/to/elle/lean ./setup.sh
```

`setup.sh` copies this project to `$LEASE_CLIENT/verification/integration`
(where `../aeneas` is the LockCore project), symlinks the Elle Lean source as
`elle`, and runs `lake build` there.

## Status

Checked 2026-12-10 with Lean 4.35.0:

- determinismo `b8f9cc9`, `sdk/lean`: `lake build` 29 jobs, success.
- this repository's `workloads/elle/lean`: `lake build Elle` 75 jobs, success.
- the joint project: `lake build` **1,914 jobs**, success; every `#check` below
  resolves:
  `LockCore.step_spec`, `fence_spec`, `hold_window_spec`, `is_valid_spec`,
  `give_up_at_spec`; `Determinismo.runCluster`, `World.checkInvariant`,
  `linearizable`, `explore`; `Elle.Service.check`, `ListAppend.check`,
  `R5.analyze_cycle_clean`, `R5.RR.rr_deployed_judge`.
