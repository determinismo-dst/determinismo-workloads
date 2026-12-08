import Adya.Protocols
import Adya.Monotonic

/-!
# More mechanisms: §5.3.5, §5.4 and Appendix B

`Protocols.lean` proves CLOCC and the multistamp check for committed read-only transactions.
The thesis uses the same ingredients — multistamps, the client's `REQ` and `LATEST` tables,
invalidations, timestamps and watermarks — for several more guarantees. Each is modelled, as
before, by the facts its rules establish, and the guarantee is proved from them.

## One check, many guarantees

`StampedReads R i` is the state behind a read-dependency check for a transaction `Tᵢ`, running or
committed: stamps that cover, along paths of a relation `R`, the invalidations a transaction must
be seen after; `REQ` covering the stamps of the versions `Tᵢ` read; the check `LATEST ≥ REQ`;
and coherence (an invalidation for an object `Tᵢ` read, once processed, aborts `Tᵢ`). What `R`
the stamps are merged along decides the guarantee:

| merged along (`R ⊇ …`) | thesis | guarantee |
|---|---|---|
| nothing (own invalidations only; SSTAMP, B.2) | "no causality" | `Tᵢ` misses nothing of what it read from (`readFromNoMiss`) |
| dependencies (§5.3) | EPL-2+ at each fetch (§5.3.5) | **EPL-2+** for a running transaction (`StampedReads.EPL2plus`) |
| dependencies and same-client order (ALLSTAMP, B.2) | global causality | **global causality** (`StampedReads.globalCausality`) |
| conflicts among update transactions (RPSTAMP, §5.4) | PL-3U / EPL-3U | **EPL-3U** running, **PL-3U** for read-only commits (`StampedReads.EPL3U`, `PL3U_of_stamps`) |
| all conflicts (read-only transactions merged too, §5.4) | EPL-3 | **EPL-3** for a running transaction (`StampedReads.EPL3`) |

With `PREVREQ` (B.2), the check against the client's `REQ` as it was when `Tᵢ` started gives
**local causality** (`StampedReads.localCausality`). Causality is not an isolation property:
`Hcausal` is serializable, yet its last transaction misses the effects of the transaction its
own client committed just before (`causality_not_isolation`).

## EPL-2L and PL-2L (B.1)

The EPL-2+ scheme with invalidations handled as in PL-2: a transaction is aborted only when it
*modified* an invalidated object, so later invalidations of objects it read do not abort it. What
remains is that each fetch passes the check and sees no version older than an invalidation
already processed. `Unfold.StampedRun.lockMonotonic` proves that this makes the transaction
lock-monotonic, hence **EPL-2L** while running (`StampedRun.EPL2L`, through Appendix A's
equivalence) and **PL-2L** once committed with Weak-CLOCC and read-before-write
(`StampedRun.PL2L`); a read-only transaction can then commit at the client
(`StampedRun.PL2L_readOnly`).

## Serializable read-only commits at the client (B.3)

Each fetch reply carries the page's `modts`; `Tr.maxread` is the largest. `Tr` commits at its
client if (1) the client has the invalidations of the transactions with timestamps up to
`Tr.maxread` at the servers it used, and (2) `Tr.maxread` is below those servers' watermarks
(every transaction below a watermark has been decided). The thesis says "less than `Tr.maxread`"
in (1); with that wording the conditions as modelled admit a fractured read across two servers
(`watermark_lt_counterexample`), unless the order of watermarks and invalidations on each
channel, which the model does not keep, excludes it. The model uses "at most". `WatermarkRead.PL3` proves the result
is serializable, with `Tr` serialized just after `Tr.maxread` in timestamp order
(`WatermarkRead.conf_forward`), given that update transactions' edges go forward in timestamp
order (`CLOCCRun.ts_forward`). The variant that keeps a running transaction's `maxread` below
the watermarks gives **EPL-3** (`WatermarkRead.EPL3`).
-/

open Relation

namespace Adya

namespace History

variable {T O S : Type} (srv : O → S)

/-! ## The read-dependency check, generalized -/

section Stamped

variable (H : History T O) (R : T → T → Prop) (i : T)

/-- The state behind a read-dependency check for `Tᵢ` (running or committed). -/
structure StampedReads where
  /-- `its A X`: timestamp of the invalidation `A`'s commit generated at server `X`. -/
  its : T → S → Nat
  /-- `ms t X`: the multistamp of `t`, at server `X`. -/
  ms : T → S → Nat
  req : S → Nat
  latest : S → Nat
  /-- Multistamps cover the invalidations of every transaction with an `R`-path to their owner. -/
  cover : ∀ A w x, Star R A w → H.Installs A x → its A (srv x) ≤ ms w (srv x)
  /-- `REQ` covers the multistamps of the versions read. -/
  req_dom : ∀ x w, H.ReadsInst i x w → ∀ X, ms w X ≤ req X
  /-- The check: `LATEST ≥ REQ` for the servers used. -/
  check : ∀ x w k, H.rd i x w k → req (srv x) ≤ latest (srv x)
  /-- A processed invalidation of an object `Tᵢ` read an older version of would have aborted it. -/
  coherent : ∀ y k A, H.ReadsInst i y k → H.VO y k A → its A (srv y) ≤ latest (srv y) → False
  /-- Fetches return installed versions of committed transactions. -/
  reads_installed : ∀ x w k, H.rd i x w k → w ≠ i → H.Installs w x ∧ k = H.final w x

/-- `Tᵢ` misses `Tₖ`'s effects: it read a version older than one `Tₖ` installed. -/
def MissesEffects (k : T) : Prop := ∃ x m, H.ReadsInst i x m ∧ H.VO x m k

/-- What survives without causality: `Tᵢ` misses nothing of the transactions it read from. -/
def ReadFromNoMiss : Prop := ∀ w, (∃ x, H.ReadsInst i x w) → ¬ H.MissesEffects i w

/-- **Local causality**: `Tᵢ` does not miss the effects of transactions that committed earlier at
its client (`prev p i`), or of the transactions they depend on. -/
def LocalCausality (prev : T → T → Prop) : Prop :=
  ∀ p k, prev p i → Star H.Dep k p → ¬ H.MissesEffects i k

/-- **Global causality**: if `Tᵢ` depends on `Tⱼ` (reads from `w` with `Tⱼ ⇝ w`), it does not miss
the effects of transactions that committed earlier at `Tⱼ`'s client, or of their dependencies. -/
def GlobalCausality (prev : T → T → Prop) : Prop :=
  ∀ w j p k, (∃ x, H.ReadsInst i x w) → Star H.Dep j w → prev p j → Star H.Dep k p →
    ¬ H.MissesEffects i k

variable {srv H R i}

/-- **The core argument**: `Tᵢ` misses nothing from which an `R`-path leads to a transaction it
read from. -/
theorem StampedReads.no_miss (M : StampedReads srv H R i) {k w : T} (hkw : Star R k w)
    (hw : ∃ x, H.ReadsInst i x w) : ¬ H.MissesEffects i k := by
  rintro ⟨y, m, hy, hvo⟩
  obtain ⟨x, hx⟩ := hw
  have h₁ := M.cover k w y hkw hvo.2.1
  have h₂ := M.req_dom x w hx (srv y)
  have h₃ := M.check y m _ hy.2
  exact M.coherent y m k hy hvo (by omega)

theorem StampedReads.noRunP1 (M : StampedReads srv H R i) : ¬ H.RunP1 i := by
  rintro ⟨x, w, k, hr, hw, hc⟩
  obtain ⟨hin, rfl⟩ := M.reads_installed x w k hr hw
  rcases hc with hc | hc
  · exact hc hin.1
  · exact hc rfl

/-- **No causality (SSTAMP)**: with stamps that cover only their own transaction. -/
theorem StampedReads.readFromNoMiss (M : StampedReads srv H R i) : H.ReadFromNoMiss i :=
  fun _ hw => M.no_miss (Star.refl _) hw

/-- **EPL-2+ during execution** (§5.3.5): stamps merged along dependencies, the check passed at
each fetch. (Nothing here needs `Tᵢ` to be running: the same holds at commit.) -/
theorem StampedReads.EPL2plus (M : StampedReads srv H R i) (hR : ∀ a b, H.Dep a b → R a b) :
    H.EPL2plus i := by
  refine ⟨M.noRunP1, ?_⟩
  rintro ⟨k, j, ⟨-, x, w, hr, hn⟩, hkj, -, y, hy⟩
  exact M.no_miss (Star.mono hR hkj) ⟨y, hy⟩ ⟨x, w, hr, hn.1⟩

/-- **EPL-3U** (§5.4): stamps merged along conflicts among update transactions. -/
theorem StampedReads.EPL3U (M : StampedReads srv H R i) (hR : ∀ a b, H.ConfU a b → R a b) :
    H.EPL3U i := by
  refine ⟨M.noRunP1, ?_⟩
  rintro ⟨k, j, ⟨-, x, w, hr, hn⟩, hkj, -, y, hy⟩
  exact M.no_miss (Star.mono hR hkj) ⟨y, hy⟩ ⟨x, w, hr, hn.1⟩

/-- **EPL-3** (§5.4): stamps merged along all conflicts, read-only transactions included. -/
theorem StampedReads.EPL3 (M : StampedReads srv H R i) (hR : ∀ a b, H.Conf a b → R a b) :
    H.EPL3 i := by
  refine ⟨M.noRunP1, ?_⟩
  rintro ⟨k, j, ⟨-, x, w, hr, hn⟩, hkj, -, y, hy⟩
  exact M.no_miss (Star.mono hR hkj) ⟨y, hy⟩ ⟨x, w, hr, hn.1⟩

/-- **Global causality (ALLSTAMP)**: a transaction's multistamp is seeded with those of the
transactions its client committed before. -/
theorem StampedReads.globalCausality (M : StampedReads srv H R i) {prev : T → T → Prop}
    (hDep : ∀ a b, H.Dep a b → R a b) (hprev : ∀ a b, prev a b → R a b) :
    H.GlobalCausality i prev := by
  intro w j p k hw hjw hpj hkp
  exact M.no_miss (Star.trans (Star.mono hDep hkp)
    (Star.trans (Star.single (hprev _ _ hpj)) (Star.mono hDep hjw))) hw

/-- **Local causality (PREVREQ)**: the check is also made against `PREVREQ`, the client's `REQ`
when `Tᵢ` started, which covers the multistamps of the transactions it committed before. -/
theorem StampedReads.localCausality (M : StampedReads srv H R i) {prev : T → T → Prop}
    (hDep : ∀ a b, H.Dep a b → R a b) (prevreq : S → Nat)
    (prev_dom : ∀ p, prev p i → ∀ X, M.ms p X ≤ prevreq X)
    (prev_check : ∀ x w k, H.rd i x w k → prevreq (srv x) ≤ M.latest (srv x)) :
    H.LocalCausality i prev := by
  rintro p k hpi hkp ⟨y, m, hy, hvo⟩
  have h₁ := M.cover k p y (Star.mono hDep hkp) hvo.2.1
  have h₂ := prev_dom p hpi (srv y)
  have h₃ := prev_check y m _ hy.2
  exact M.coherent y m k hy hvo (by omega)

theorem star_dep_confU {a b : T} (h : Star H.Dep a b) (hb : H.Update b) : Star H.ConfU a b := by
  induction h with
  | refl => exact Star.refl _
  | @tail c d _ hcd ih => exact Star.tail (ih hcd.update_src) ⟨Dep.conf hcd, hcd.update_src, hb⟩

/-- **PL-3U for a read-only transaction committed at its client** (§5.4): with multistamps merged
along conflicts among update transactions, it has no update-conflict-misses. -/
theorem StampedReads.noUpdateConflictMisses (M : StampedReads srv H R i)
    (hR : ∀ a b, H.ConfU a b → R a b) (hro : ¬ H.Update i) : H.NoUpdateConflictMisses i := by
  intro j k hji hkj hmiss
  obtain ⟨w, hjw, hwi⟩ := TG.cases_tail hji
  have hx : ∃ x, H.ReadsInst i x w := by
    rcases hwi with ⟨-, x, hn⟩ | ⟨-, -, x, hr⟩
    · exact absurd ⟨x, hn.1.2.1.2⟩ hro
    · exact ⟨x, hr⟩
  have hwu : H.Update w := by obtain ⟨x, hr⟩ := hx; exact ⟨x, hr.1.2⟩
  exact M.no_miss (Star.mono hR (Star.trans hkj (star_dep_confU hjw hwu))) hx hmiss

theorem StampedReads.noGUpdate (M : StampedReads srv H R i) (hR : ∀ a b, H.ConfU a b → R a b)
    (hi : H.Committed i) (hro : ¬ H.Update i) (hU : ∀ a, ¬ TransGen H.ConfU a a) :
    ¬ H.GUpdate i := fun h =>
  (GUpdate_iff_updateConflictMiss hi hro hU).mp h (M.noUpdateConflictMisses hR hro)

/-- **PL-3U from multistamps** (§5.4): if no committed transaction has G1, the update transactions'
conflicts are acyclic (CLOCC validates them), and every committed read-only transaction passed
the check with multistamps merged along conflicts among update transactions, the history is
PL-3U. -/
theorem PL3U_of_stamps (hG1 : ¬ H.G1) (hU : ∀ a, ¬ TransGen H.ConfU a a)
    (hstamps : ∀ q, H.Committed q → ¬ H.Update q →
      ∃ R : T → T → Prop, (∀ a b, H.ConfU a b → R a b) ∧ Nonempty (StampedReads srv H R q)) :
    H.PL3U := by
  refine ⟨hG1, fun q hq hg => ?_⟩
  by_cases hu : H.Update q
  · -- an update transaction: the cycle is among update transactions
    obtain ⟨a, b, hab, ha, hb, hba⟩ := hg
    have hupd : ∀ t, H.InU q t → H.Update t := fun t ht => by
      rcases ht with ht | rfl
      · exact ht
      · exact hu
    have hstar : Star H.ConfU b a :=
      Star.mono (fun _ _ h => ⟨h.1, hupd _ h.2.1, hupd _ h.2.2⟩) hba
    exact hU a (TG.of_head_star ⟨Or.inr hab, hupd a ha, hupd b hb⟩ hstar)
  · obtain ⟨R, hR, ⟨M⟩⟩ := hstamps q hq hu
    exact M.noGUpdate hR hq hu hU hg

end Stamped

/-! ### Causality is not an isolation property -/

/-- `T0` writes `x0`; `T1` writes `x1`; `T2`, at `T1`'s client, then reads `x0`. Serializable
(`T0 T2 T1`), but `T2` misses the effects of the transaction its own client just committed. -/
abbrev Hcausal : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (1, 0)] [(2, 0, 0)] (fun t => if t = 1 then 2 else if t = 2 then 1 else 0)
    (by decide)

/-- `T1` committed before `T2` at the same client. -/
def prevCausal (p t : Nat) : Prop := p = 1 ∧ t = 2

theorem Hcausal_PL3 : Hcausal.PL3 := by
  refine PL3_of_acyclic (simple_noG1a (by decide)) simple_noG1b fun a ha => ?_
  have hin : ∀ a b, Hcausal.Conf a b → a ∈ [0, 1, 2] ∧ b ∈ [0, 1, 2] := fun a b h =>
    ⟨h.committed.1, h.committed.2⟩
  have hf : ∀ a ∈ [0, 1, 2], ∀ b ∈ [0, 1, 2], Hcausal.Conf a b →
      (fun t => if t = 1 then 2 else if t = 2 then 1 else 0) a <
      (fun t => if t = 1 then 2 else if t = 2 then 1 else 0) b := by decide
  exact Nat.lt_irrefl _ (no_cycle_of_rank _ hin hf ha)

theorem Hcausal_not_local : ¬ Hcausal.LocalCausality 2 prevCausal := fun h =>
  h 1 1 ⟨rfl, rfl⟩ (Star.refl _) ⟨0, 0, ⟨simple_installs.mpr ⟨by decide, by decide⟩,
    simple_rd.mpr ⟨by decide, by decide, simple_final_of_writes (by decide)⟩⟩,
    simple_vo.mpr ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩⟩

theorem causality_not_isolation : Hcausal.PL3 ∧ ¬ Hcausal.LocalCausality 2 prevCausal :=
  ⟨Hcausal_PL3, Hcausal_not_local⟩

/-! ## EPL-2L and PL-2L (Appendix B.1) -/

section B1

variable {H : History T O} {i : T} (U : Unfold H i)

/-- A run of the EPL-2L scheme for `Tᵢ`'s reads, event by event. -/
structure Unfold.StampedRun where
  its : T → S → Nat
  ms : T → S → Nat
  /-- `REQ` and `LATEST` when event `m` happened. -/
  req : Nat → S → Nat
  latest : Nat → S → Nat
  cover : ∀ A w x, Star H.Dep A w → H.Installs A x → its A (srv x) ≤ ms w (srv x)
  /-- `REQ` at event `m` covers the multistamps of the versions read before. -/
  req_dom : ∀ n m x j, n < m → U.readNode n x j → ∀ X, ms j X ≤ req m X
  /-- The check at each fetch (a consistency stall until it passes). -/
  check : ∀ m y k, U.readNode m y k → req m (srv y) ≤ latest m (srv y)
  /-- A read sees no version older than one whose invalidation the client had processed (the
  stale copy was dropped from the cache). Later invalidations of what was read do not abort. -/
  current : ∀ m y k A, U.readNode m y k → H.VO y k A → its A (srv y) ≤ latest m (srv y) → False
  reads_installed : ∀ x w k, H.rd i x w k → w ≠ i → H.Installs w x ∧ k = H.final w x

variable {srv U}

/-- **The EPL-2L scheme makes `Tᵢ` lock-monotonic.** -/
theorem Unfold.StampedRun.lockMonotonic (M : U.StampedRun srv) : U.LockMonotonic := by
  intro n m x j y k hnm hn _ hm l hl hvo
  have hlj : Star H.Dep l j := by
    rcases hl with rfl | hl
    · exact Star.refl _
    · exact TG.toStar hl
  have h₁ := M.cover l j y hlj hvo.2.1
  have h₂ := M.req_dom n m x j hnm hn (srv y)
  have h₃ := M.check m y k hm
  exact M.current m y k l hm hvo (by omega)

theorem Unfold.StampedRun.noRunP1 (M : U.StampedRun srv) : ¬ H.RunP1 i := by
  rintro ⟨x, w, k, hr, hw, hc⟩
  obtain ⟨hin, rfl⟩ := M.reads_installed x w k hr hw
  rcases hc with hc | hc
  · exact hc hin.1
  · exact hc rfl

/-- **EPL-2L while running.** -/
theorem Unfold.StampedRun.EPL2L (M : U.StampedRun srv) (hi : ¬ H.Committed i)
    (h1c : ¬ H.G1c) : U.EPL2L :=
  ⟨M.noRunP1, fun hg => (emonotonic_iff_not_lockMonotonic hi h1c).mp hg M.lockMonotonic⟩

/-- **PL-2L once committed**, with Weak-CLOCC (no G1) and read-before-write. -/
theorem Unfold.StampedRun.PL2L (M : U.StampedRun srv) (hic : H.Committed i) (hG1 : ¬ H.G1)
    (hrbw : U.ReadBeforeWrite) : U.PL2L :=
  ⟨hG1, fun hg => (gmonotonic_iff_not_lockMonotonic_of_rbw hic (fun h => hG1 (Or.inr (Or.inr h)))
    hrbw).mp hg M.lockMonotonic⟩

/-- **A read-only transaction can commit at the client** under PL-2L. -/
theorem Unfold.StampedRun.PL2L_readOnly (M : U.StampedRun srv) (hic : H.Committed i)
    (hG1 : ¬ H.G1) (hro : ∀ x, H.nw i x = 0) : U.PL2L := by
  refine M.PL2L hic hG1 fun n x a hw _ _ => ?_
  have := U.writes_ok n x _ hw
  rw [hro x] at this
  exact absurd this (Nat.not_lt_zero _)

end B1

/-! ## Serializable read-only commits at the client (Appendix B.3) -/

section B3

variable (H : History T O) (ts : T → Nat) (r : T)

/-- `Tr`'s reads and the client's checks under the watermark scheme. -/
structure WatermarkRead where
  maxread : Nat
  watermark : S → Nat
  /-- Transactions already committed (decided) at the servers when `Tr`'s checks ran. -/
  decided : T → Prop
  /-- `recv A X`: the client has processed `A`'s invalidation from server `X`. -/
  recv : T → S → Prop
  /-- Reads see installed versions of committed transactions, whose timestamps are at most the
  page's `modts`, hence at most `maxread`. -/
  reads_ok : ∀ x w k, H.rd r x w k → w ≠ r → H.Installs w x ∧ k = H.final w x ∧ ts w ≤ maxread
  /-- Every transaction with a timestamp below a server's watermark has been decided there. -/
  wm_ok : ∀ A x, H.Installs A x → ts A < watermark (srv x) → decided A
  /-- Check 2: `maxread` is below the watermarks of the servers used. -/
  check2 : ∀ x w k, H.rd r x w k → maxread < watermark (srv x)
  /-- Check 1: the invalidations of decided transactions with timestamps up to `maxread`, at the
  servers used, have been processed. -/
  check1 : ∀ A x w k, H.rd r x w k → decided A → H.Installs A x → ts A ≤ maxread → recv A (srv x)
  /-- A processed invalidation of an object `Tr` read an older version of would have aborted it. -/
  coherent : ∀ x w A, H.ReadsInst r x w → H.VO x w A → recv A (srv x) → False

variable {srv H ts r}

/-- **What `Tr` read is current as of `maxread`**: every later version has a larger timestamp. -/
theorem WatermarkRead.no_older (M : WatermarkRead srv H ts r) {x : O} {w A : T}
    (hr : H.ReadsInst r x w) (hvo : H.VO x w A) : M.maxread < ts A := by
  refine Classical.byContradiction fun hlt => ?_
  have hle : ts A ≤ M.maxread := by omega
  have hwm := M.check2 x w _ hr.2
  have hdec := M.wm_ok A x hvo.2.1 (by omega)
  exact M.coherent x w A hr hvo (M.check1 A x w _ hr.2 hdec hvo.2.1 hle)

/-- The serial position: update transactions at `2·ts`, `Tr` at `2·maxread + 1`. -/
noncomputable def WatermarkRead.rank (M : WatermarkRead srv H ts r) (t : T) : Nat :=
  open Classical in if t = r then 2 * M.maxread + 1 else 2 * ts t

theorem WatermarkRead.rank_self (M : WatermarkRead srv H ts r) : M.rank r = 2 * M.maxread + 1 := by
  simp [WatermarkRead.rank]

theorem WatermarkRead.rank_ne (M : WatermarkRead srv H ts r) {t : T} (h : t ≠ r) :
    M.rank t = 2 * ts t := by
  simp [WatermarkRead.rank, h]

/-- **Every DSG edge goes forward in that order**, for a read-only `Tr`, if the edges among the
other transactions go forward in timestamp order. -/
theorem WatermarkRead.conf_forward (M : WatermarkRead srv H ts r) (hro : ∀ x, H.nw r x = 0)
    (hfwd : ∀ a b, H.Conf a b → a ≠ r → b ≠ r → ts a < ts b) {a b : T} (h : H.Conf a b) :
    M.rank a < M.rank b := by
  have hni : ∀ x, ¬ H.Installs r x := fun x hx => by
    have := hx.2; rw [hro x] at this; exact Nat.lt_irrefl 0 this
  have hne := h.ne
  by_cases har : a = r
  · subst har
    rw [M.rank_self, M.rank_ne (Ne.symm hne)]
    rcases h with (⟨-, x, hn⟩ | ⟨-, -, x, hr⟩) | ⟨-, -, x, w, hr, hn⟩
    · exact absurd hn.1.1 (hni x)
    · exact absurd hr.1 (hni x)
    · have := M.no_older hr hn.1; omega
  · by_cases hbr : b = r
    · subst hbr
      rw [M.rank_ne har, M.rank_self]
      rcases h with (⟨-, x, hn⟩ | ⟨-, -, x, hr⟩) | ⟨-, -, x, w, -, hn⟩
      · exact absurd hn.1.2.1 (hni x)
      · have := (M.reads_ok x a _ hr.2 har).2.2; omega
      · exact absurd hn.1.2.1 (hni x)
    · rw [M.rank_ne har, M.rank_ne hbr]
      have := hfwd a b h har hbr; omega

/-- **The watermark scheme is serializable** (B.3): committing `Tr` at its client keeps the
history PL-3, with `Tr` serialized just after `maxread`. -/
theorem WatermarkRead.PL3 (M : WatermarkRead srv H ts r) (hro : ∀ x, H.nw r x = 0)
    (hfwd : ∀ a b, H.Conf a b → a ≠ r → b ≠ r → ts a < ts b)
    (hothers : ∀ t x w k, H.Committed t → t ≠ r → H.rd t x w k → w ≠ t →
      H.Installs w x ∧ k = H.final w x) : H.PL3 := by
  have hreads : ∀ t x w k, H.Committed t → H.rd t x w k → w ≠ t →
      H.Installs w x ∧ k = H.final w x := by
    intro t x w k ht hr hw
    by_cases htr : t = r
    · subst htr
      obtain ⟨h₁, h₂, -⟩ := M.reads_ok x w k hr hw
      exact ⟨h₁, h₂⟩
    · exact hothers t x w k ht htr hr hw
  refine PL3_of_acyclic ?_ ?_ fun a ha =>
    Nat.lt_irrefl _ (TG.irrefl_of_rank M.rank (fun _ _ h => M.conf_forward hro hfwd h) ha)
  · rintro ⟨t, x, w, k, ht, hr, hw⟩
    by_cases hwt : w = t
    · subst hwt; exact hw ht
    · exact hw (hreads t x w k ht hr hwt).1.1
  · rintro ⟨t, x, w, k, ht, hne, hr, hk⟩
    exact hk (hreads t x w k ht hr (Ne.symm hne)).2

/-- **EPL-3 for a running transaction** whose `maxread` is kept below the watermarks. -/
theorem WatermarkRead.EPL3 (M : WatermarkRead srv H ts r) (hi : ¬ H.Committed r)
    (hfwd : ∀ a b, H.Conf a b → a ≠ r → b ≠ r → ts a < ts b) : H.EPL3 r := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, w, k, hr, hw, hc⟩
    obtain ⟨hin, rfl, -⟩ := M.reads_ok x w k hr hw
    rcases hc with hc | hc
    · exact hc hin.1
    · exact hc rfl
  · rintro ⟨k, j, ⟨-, x, w, hr, hn⟩, hkj, hjr, y, hy⟩
    -- the conflicts among committed transactions go forward in timestamp order
    have h₃ : ts k ≤ ts j := by
      have hnr : ∀ {a b}, H.Conf a b → a ≠ r ∧ b ≠ r := fun h =>
        ⟨fun h' => hi (h' ▸ h.committed.1), fun h' => hi (h' ▸ h.committed.2)⟩
      clear hr hn hy hjr
      induction hkj with
      | refl => exact Nat.le_refl _
      | tail _ h ih => have := hfwd _ _ h (hnr h).1 (hnr h).2; omega
    have h₁ := M.no_older hr hn.1
    have h₂ := (M.reads_ok y j _ hy.2 hjr).2.2
    omega

/-! ### Check 1 with "less than" -/

variable (srv) (H) (ts) (r) in
/-- The thesis words check 1 as "the invalidations of all transactions … with a timestamp less
than `Tr.maxread`". This is `WatermarkRead` with that strict comparison. -/
structure WatermarkReadLt where
  maxread : Nat
  watermark : S → Nat
  decided : T → Prop
  recv : T → S → Prop
  reads_ok : ∀ x w k, H.rd r x w k → w ≠ r → H.Installs w x ∧ k = H.final w x ∧ ts w ≤ maxread
  wm_ok : ∀ A x, H.Installs A x → ts A < watermark (srv x) → decided A
  check2 : ∀ x w k, H.rd r x w k → maxread < watermark (srv x)
  check1 : ∀ A x w k, H.rd r x w k → decided A → H.Installs A x → ts A < maxread → recv A (srv x)
  coherent : ∀ x w A, H.ReadsInst r x w → H.VO x w A → recv A (srv x) → False

/-- A fractured read across two servers: `T1` (timestamp 1) writes `y` at server 0 and `z` at
server 1. `Tr = T2` fetched `y0` before `T1` committed and `z1` after, so `maxread = 1`. `T1`'s
invalidation from server 0 has not arrived, and check 1 does not ask for it, since `T1`'s
timestamp is not less than `maxread`. -/
abbrev Hfrac : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (0, 1), (1, 0), (1, 1)] [(2, 0, 0), (2, 1, 1)] id
    (by intro a _ b _ h; exact h)

/-- The client's state when `T2` commits: watermarks at 2, `T0` and `T1` decided, only `T0`'s
invalidations received. -/
def Mfrac : WatermarkReadLt (id : Nat → Nat) Hfrac id 2 where
  maxread := 1
  watermark _ := 2
  decided A := A ≤ 1
  recv A _ := A = 0
  reads_ok := by
    intro x w k ⟨hr, hw, hk⟩ _
    simp at hr
    refine ⟨simple_installs.mpr ⟨by simp; omega, hw⟩, ?_, by show w ≤ 1; omega⟩
    rw [simple_final_of_writes hw]; exact hk
  wm_ok A x hA hlt := by show A ≤ 1; exact Nat.le_of_lt_succ hlt
  check2 _ _ _ _ := by decide
  check1 A _ _ _ _ _ _ hlt := by show A = 0; exact Nat.lt_one_iff.mp hlt
  coherent _ w A _ hvo hrecv := by
    have : id w < id A := (simple_vo.mp hvo).2.2
    change A = 0 at hrecv
    subst hrecv
    exact Nat.not_lt_zero _ this

/-- **With "less than", the conditions as modelled here allow a G-single cycle**: `T2 →rw T1`
(it read `y0`) and `T1 →wr T2` (it read `z1`), although every condition holds and the update
transactions' edges go forward in timestamp order. With "at most" (`WatermarkRead`) the history
is serializable (`WatermarkRead.PL3`). Whether Thor itself allows this case depends on how each
server orders watermark announcements and invalidations on its channel to a client: if a
watermark above `T1`'s timestamp can only arrive after `T1`'s invalidations, check 2 already
covers `T1`. The model does not record that ordering, so it states check 1 with "at most". -/
theorem watermark_lt_counterexample :
    Hfrac.GSingle ∧ (∀ a b, Hfrac.Conf a b → a ≠ 2 → b ≠ 2 → a < b) ∧
      Nonempty (WatermarkReadLt (id : Nat → Nat) Hfrac id 2) :=
  ⟨⟨2, 1, by decide, Star.single (by decide)⟩,
   fun a b h ha hb => by
     have hc := h.committed
     have hitem : ∀ a ∈ [0, 1, 2], ∀ b ∈ [0, 1, 2], a ≠ 2 → b ≠ 2 → Hfrac.Conf a b → a < b := by
       decide
     exact hitem a hc.1 b hc.2 ha hb h,
   ⟨Mfrac⟩⟩

end B3

end History

end Adya
