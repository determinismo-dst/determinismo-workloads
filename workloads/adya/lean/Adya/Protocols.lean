import Adya.Mixing
import Adya.MoreLevels

/-!
# The optimistic mechanisms of Chapter 5: CLOCC and multistamps

Chapter 5 implements the levels in a client–server system (Thor) where clients cache objects,
run transactions locally, and send them to servers for validation at commit. The thesis argues
correctness informally. Here the two mechanisms are modelled by the rules they enforce, and the
correctness arguments are proved. Message passing, two-phase commit across servers, and clock
synchronisation are abstracted away: what remains is the order in which transactions validate,
their timestamps, and the checks.

## CLOCC (§5.1–5.2)

A transaction gets a timestamp from its client's clock when it commits. Servers keep the read
and write sets of validated transactions (the validation queue) and check an arriving
transaction `Tᵢ` against each validated `Tⱼ`:

* **version check** (backward validation): if `Tⱼ` has an earlier timestamp and wrote an object
  `Tᵢ` read, `Tᵢ` must have read `Tⱼ`'s version or a later one (Thor detects this with the
  invalidation sets clients keep);
* **later-conflict check**: if `Tⱼ` has a later timestamp, `Tᵢ` must not have read what `Tⱼ`
  wrote, nor written what `Tⱼ` read.

Storage is single-version: committed writes become the current version in commit (validation)
order, and reads see only committed versions (a fetch waits for a prepared writer).
**Weak-CLOCC**, for PL-2 transactions, treats their read sets as empty.

`CLOCCRun` collects these as hypotheses about a history. Results:

* `CLOCCRun.msg_forward`: every edge of the mixed serialization graph goes forward in
  validation order, so **CLOCC with Weak-CLOCC produces mixing-correct histories**
  (`CLOCCRun.mixingCorrect`); with every transaction at PL-3 that is **PL-3**
  (`CLOCCRun.PL3`), with every transaction at PL-2 it is **PL-2**.
* The thesis states the invariant as "an MSG edge `Tᵢ → Tⱼ` implies `Tᵢ.ts < Tⱼ.ts`", which makes
  the timestamp order the serial order (external consistency). `CLOCCRun.ts_forward` proves it
  for PL-3 transactions **when every transaction reads the objects it writes** (true in Thor,
  where a client fetches an object before modifying it). Without that, a blind write can follow
  a later-timestamped blind write of the same object: `clocc_blind_counterexample` passes every
  check yet has a write-dependency against timestamp order. The history is still serializable,
  in validation order.

## Multistamps (§5.3)

To give PL-2+ to read-only transactions without validating them, each committed transaction
carries a **multistamp**: for each server, the timestamp of the latest invalidation it must be
seen to have been preceded by, covering its own invalidations and, merged in at prepare, those of
every transaction it depends on. A client keeps `REQ` (the largest such timestamps among the
versions its transaction read) and `LATEST` (the timestamp of the latest invalidation it has
processed from each server); before committing, the transaction checks `LATEST ≥ REQ` for the
servers it used, stalling until enough invalidations arrive. An invalidation that hits an object
the transaction already read aborts it.

* `cover_of_merge`: the merge rule makes a multistamp cover every transaction its owner depends
  on (§5.3.4, steps 1–3, by induction on the dependency relation);
* `MultistampRun.noDependMisses`: **a read-only transaction that passes the read-dependency
  check has no depend-misses**, hence is the source of no G-single cycle
  (`MultistampRun.noGSingle`): it gets PL-2+;
* `MultistampRun.truncate`: replacing multistamps by pointwise larger ones (truncation raises
  thresholds, §5.3.6) keeps all of this true.
-/

open Relation

namespace Adya

namespace History

variable {T O : Type}

/-! ## CLOCC -/

/-- A run of CLOCC (for PL-3 transactions) and Weak-CLOCC (for PL-2 ones) that produced `H`. -/
structure CLOCCRun (H : History T O) (lv : T → Level) where
  /-- Position in the order in which transactions validated (and committed). -/
  vpos : T → Nat
  /-- Commit timestamp. -/
  ts : T → Nat
  vpos_inj : ∀ a b, H.Committed a → H.Committed b → vpos a = vpos b → a = b
  /-- Timestamps are unique (the client's identity breaks ties). -/
  ts_inj : ∀ a b, H.Committed a → H.Committed b → ts a = ts b → a = b
  /-- Single-version storage: versions are installed in commit order. -/
  vo_vpos : ∀ x a b, H.VO x a b → vpos a < vpos b
  /-- Reads see only installed versions of transactions committed earlier. -/
  reads_committed : ∀ r x w k, H.Committed r → H.rd r x w k → w ≠ r →
    H.Installs w x ∧ k = H.final w x ∧ vpos w < vpos r
  /-- Version check, for PL-3 transactions. -/
  version_check : ∀ t s x w k, H.Committed t → lv t = .pl3 → H.Installs s x → vpos s < vpos t →
    ts s < ts t → H.rd t x w k → w ≠ t → s = w ∨ H.VO x s w
  /-- Later-conflict check, reads of `t` against writes of `s` (PL-3 `t`). -/
  later_rw : ∀ t s x w k, H.Committed t → lv t = .pl3 → H.Installs s x → vpos s < vpos t →
    ts t < ts s → ¬ H.rd t x w k
  /-- Later-conflict check, writes of `t` against reads of `s` (reads of PL-3 `s`). -/
  later_wr : ∀ t s x w k, H.Committed t → lv s = .pl3 → H.Installs t x → vpos s < vpos t →
    ts t < ts s → ¬ H.rd s x w k

variable {H : History T O} {lv : T → Level}

/-- **Every MSG edge goes forward in validation order.** -/
theorem CLOCCRun.msg_forward (R : CLOCCRun H lv) {a b : T} (h : H.MSG lv a b) :
    R.vpos a < R.vpos b := by
  rcases h with ⟨-, x, hn⟩ | ⟨⟨hne, hb, x, hw, hr⟩, -⟩ | ⟨⟨hne, ha, x, w, ⟨hw, hr⟩, hn⟩, hlv⟩
  · exact R.vo_vpos x a b hn.1
  · exact (R.reads_committed b x a _ hb hr hne).2.2
  · -- `a` (PL-3) read `x_w`; `b` installed the next version. Had `b` validated first, one of
    -- `a`'s checks against `b` would have failed.
    rcases Nat.lt_trichotomy (R.vpos a) (R.vpos b) with h | h | h
    · exact h
    · exact absurd (R.vpos_inj a b ha hn.1.2.1.1 h) hne
    · exfalso
      by_cases hwa : w = a
      · subst hwa; have := R.vo_vpos x _ _ hn.1; omega
      · rcases Nat.lt_trichotomy (R.ts b) (R.ts a) with hts | hts | hts
        · rcases R.version_check a b x w _ ha hlv hn.1.2.1 h hts hr hwa with rfl | hvo
          · exact hn.ne rfl
          · exact VO.asymm hvo hn.1
        · exact hne (R.ts_inj a b ha hn.1.2.1.1 hts.symm)
        · exact R.later_rw a b x w _ ha hlv hn.1.2.1 h hts hr

/-- **CLOCC with Weak-CLOCC produces mixing-correct histories.** -/
theorem CLOCCRun.mixingCorrect (R : CLOCCRun H lv) : H.MixingCorrect lv := by
  refine ⟨?_, ?_, fun a ha => Nat.lt_irrefl _ (TG.irrefl_of_rank R.vpos (fun _ _ h => R.msg_forward h) ha)⟩
  · rintro ⟨r, x, w, k, hr, -, hrd, hw⟩
    by_cases hwr : w = r
    · subst hwr; exact hw hr
    · exact hw (R.reads_committed r x w k hr hrd hwr).1.1
  · rintro ⟨r, x, w, k, hr, -, hne, hrd, hk⟩
    exact hk (R.reads_committed r x w k hr hrd (Ne.symm hne)).2.1

/-- **CLOCC provides PL-3.** -/
theorem CLOCCRun.PL3 (R : CLOCCRun H (fun _ => .pl3)) : H.PL3 :=
  mixingCorrect_all_pl3.mp R.mixingCorrect

/-- **Weak-CLOCC provides PL-2.** -/
theorem CLOCCRun.PL2 (R : CLOCCRun H (fun _ => .pl2)) : H.PL2 :=
  mixingCorrect_all_pl2.mp R.mixingCorrect

/-- **The thesis's invariant: every DSG edge goes forward in timestamp order**, for PL-3
transactions that read every object they write. -/
theorem CLOCCRun.ts_forward (R : CLOCCRun H (fun _ => .pl3))
    (hwr : ∀ t x, H.Installs t x → ∃ w k, H.rd t x w k) {a b : T} (h : H.Conf a b) :
    R.ts a < R.ts b := by
  have hv := R.msg_forward (show H.MSG (fun _ => .pl3) a b by
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, by simp⟩)
    · exact Or.inr (Or.inr ⟨h, rfl⟩))
  rcases Nat.lt_trichotomy (R.ts a) (R.ts b) with hts | hts | hts
  · exact hts
  · exact absurd (R.ts_inj a b h.committed.1 h.committed.2 hts) h.ne
  · exfalso
    rcases h with (⟨-, x, hn⟩ | ⟨-, hb, x, hw, hr⟩) | ⟨-, ha, x, w, ⟨hw, hr⟩, hn⟩
    · obtain ⟨w, k, hrd⟩ := hwr a x hn.1.1
      exact R.later_wr b a x w k hn.1.2.1.1 rfl hn.1.2.1 hv hts hrd
    · exact R.later_rw b a x a _ hb rfl hw hv hts hr
    · exact R.later_wr b a x w _ hn.1.2.1.1 rfl hn.1.2.1 hv hts hr

/-- Without "reads before writes", the timestamp invariant fails: two blind writers of `x`, the
second to validate having the smaller timestamp, pass every check. -/
abbrev HblindTs : History Nat Nat :=
  simple [0, 1] [(0, 0), (1, 0)] [] id (by intro a _ b _ h; exact h)

def RblindTs : CLOCCRun HblindTs (fun _ => .pl3) where
  vpos := id
  ts t := if t = 0 then 10 else 5
  vpos_inj _ _ _ _ h := h
  ts_inj a b ha hb h := by
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at h ⊢
  vo_vpos x a b h := (simple_vo.mp h).2.2
  reads_committed r x w k _ hrd _ := by simp at hrd
  version_check _ _ _ _ _ _ _ _ _ _ hrd _ := by simp at hrd
  later_rw _ _ _ _ _ _ _ _ _ _ hrd := by simp at hrd
  later_wr _ _ _ _ _ _ _ _ _ _ hrd := by simp at hrd

theorem clocc_blind_counterexample :
    ∃ (H : History Nat Nat) (R : CLOCCRun H (fun _ => .pl3)) (a b : Nat),
      H.WW a b ∧ R.ts b < R.ts a :=
  ⟨HblindTs, RblindTs, 0, 1, by decide, by decide⟩

/-! ## Multistamps -/

section Multistamps

variable {S : Type} (H : History T O) (srv : O → S)

/-- A read-only transaction `q` that passed the read-dependency check before committing. -/
structure MultistampRun (q : T) where
  /-- `its A X`: timestamp of the invalidation `A`'s commit generated at server `X`. -/
  its : T → S → Nat
  /-- `ms t X`: the multistamp of `t`, at server `X`. -/
  ms : T → S → Nat
  /-- The client's `REQ` and `LATEST` tables when `q` committed. -/
  req : S → Nat
  latest : S → Nat
  /-- `q` is committed and read-only. -/
  q_committed : H.Committed q
  q_readOnly : ∀ x, H.nw q x = 0
  /-- Multistamps cover the invalidations of their transaction and of everything it depends on. -/
  cover : ∀ A w x, Star H.Dep A w → H.Installs A x → its A (srv x) ≤ ms w (srv x)
  /-- `REQ` dominates the multistamps of the versions read (merged in on each fetch). -/
  req_dom : ∀ x w, H.ReadsInst q x w → ∀ X, ms w X ≤ req X
  /-- **The read-dependency check**: for every server `q` used, `LATEST ≥ REQ`. -/
  check : ∀ x w k, H.rd q x w k → req (srv x) ≤ latest (srv x)
  /-- Invalidation semantics: once the client has processed `A`'s invalidation of `y` (its
  timestamp is at most `LATEST`), `q` cannot have kept an older version of `y` it read — it
  would have been aborted, or would have fetched `A`'s version or a later one. -/
  coherent : ∀ y k A, H.ReadsInst q y k → H.VO y k A → its A (srv y) ≤ latest (srv y) → False

variable {H srv}

/-- **Steps 1–3 of §5.3.4**: a multistamp built by merging, at prepare time, the transaction's own
invalidations and the multistamps of the transactions it depends on covers all of them. -/
theorem cover_of_merge {its ms : T → S → Nat}
    (own : ∀ A x, H.Installs A x → its A (srv x) ≤ ms A (srv x))
    (merge : ∀ j t X, H.Dep j t → ms j X ≤ ms t X) :
    ∀ A w x, Star H.Dep A w → H.Installs A x → its A (srv x) ≤ ms w (srv x) := by
  intro A w x h hA
  induction h with
  | refl => exact own A x hA
  | tail _ h ih => exact Nat.le_trans ih (merge _ _ _ h)

/-- **A read-only transaction that passes the read-dependency check has no depend-misses.** -/
theorem MultistampRun.noDependMisses {q : T} (M : MultistampRun H srv q) :
    ∀ A, TransGen H.Dep A q → ¬ ∃ y k, H.ReadsInst q y k ∧ H.VO y k A := by
  rintro A hAq ⟨y, k, hrd, hvo⟩
  -- the last step into `q` is a read-dependency (`q` wrote nothing)
  obtain ⟨w, hAw, hwq⟩ := TG.cases_tail hAq
  have hwr : ∃ x, H.ReadsInst q x w := by
    rcases hwq with ⟨-, x, hn⟩ | ⟨-, -, x, hr⟩
    · exact absurd hn.1.2.1.2 (by rw [M.q_readOnly x]; exact Nat.lt_irrefl 0)
    · exact ⟨x, hr⟩
  obtain ⟨x, hrx⟩ := hwr
  have h₁ := M.cover A w y hAw hvo.2.1
  have h₂ := M.req_dom x w hrx (srv y)
  have h₃ := M.check y k _ hrd.2
  exact M.coherent y k A hrd hvo (by omega)

/-- **Multistamps give PL-2+ to read-only transactions**: `q` is the source of no G-single
cycle. -/
theorem MultistampRun.noGSingle {q : T} (M : MultistampRun H srv q) :
    ¬ ∃ u, H.RW q u ∧ Star H.Dep u q := by
  rintro ⟨u, ⟨hne, -, y, k, hrd, hn⟩, huq⟩
  rcases Star.cases_head huq with rfl | ⟨c, hc, hcq⟩
  · exact hne rfl
  · exact M.noDependMisses u (TG.of_head_star hc hcq) ⟨y, k, hrd, hn.1⟩

/-- **Truncation is safe**: pointwise larger multistamps (raised thresholds) still cover, and a
check passed with them is a check passed. -/
def MultistampRun.truncate {q : T} (M : MultistampRun H srv q) (ms' : T → S → Nat)
    (hge : ∀ t X, M.ms t X ≤ ms' t X) (req' : S → Nat) (hreq : ∀ x w, H.ReadsInst q x w → ∀ X, ms' w X ≤ req' X)
    (hcheck : ∀ x w k, H.rd q x w k → req' (srv x) ≤ M.latest (srv x)) : MultistampRun H srv q where
  its := M.its
  ms := ms'
  req := req'
  latest := M.latest
  q_committed := M.q_committed
  q_readOnly := M.q_readOnly
  cover A w x h hA := Nat.le_trans (M.cover A w x h hA) (hge w _)
  req_dom := hreq
  check := hcheck
  coherent := M.coherent

end Multistamps

end History

end Adya
