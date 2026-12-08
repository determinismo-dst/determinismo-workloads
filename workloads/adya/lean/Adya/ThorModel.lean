import Adya.Protocols

/-!
# A message-level model of CLOCC with invalidations and multistamps

`Protocols.lean` proves CLOCC and the multistamp check correct from the facts their rules
establish (`CLOCCRun`, `MultistampRun`). This file checks that those facts really follow from an
implementation: a state machine of clients with caches, servers with a validation log, and FIFO
invalidation channels, close to the thesis's description of Thor (§5.1–5.3). Every reachable
state yields a history, and:

* `reachable_clocc`: the history comes with a `CLOCCRun`, so it is **mixing-correct**, with
  server-validated transactions at PL-3 and locally committed read-only ones at PL-2
  (`reachable_mixingCorrect`), and **PL-3** if every transaction was validated
  (`reachable_PL3`);
* `reachable_multistamp`: every read-only transaction committed at its client passed a check
  that yields a `MultistampRun`, so it is the source of no G-single cycle: it gets **PL-2+**
  (`reachable_localPL2plus`).

## The model

Transactions are numbers; `0` created every object. Objects live at servers (`srv`).

* **Clients** run one transaction at a time, read from their cache, and fetch an object's
  current version on demand (`fetch`; the cache may also drop entries, `evict`). Each read merges
  the multistamp of the version read into the client's `REQ`.
* **Validation (CLOCC, `commit`)**: the transaction sends its read set (with the versions read),
  its write set, a timestamp from its client's clock (unique), and the servers check
  (1) the client's *invalid set*: no object it read has an invalidation pending for this client
  — this is how Thor implements the version check; (2) the later-conflict check against
  validated transactions with later timestamps. On success the writes become the current
  versions, the transaction gets a multistamp that covers its own invalidation and is merged
  from `REQ` and from the multistamps of the versions it overwrote, and an invalidation is queued
  to every other client on every server's channel.
* **Read-only local commit (`commitLocal`)**: the check `LATEST ≥ REQ` for the servers used.
* **Invalidations (`deliver`)**: in FIFO order per server and client; delivery drops the
  invalidated objects from the cache, aborts the running transaction if it read one of them, and
  advances `LATEST`.

Simplifications, all on the side of allowing more behaviours: a fetch returns the current
version at once (in Thor fetch replies and invalidations share a FIFO connection); the
multistamp is any value above what the merge rule requires (the servers compute the merge; the
proofs need only the lower bounds); every commit sends an invalidation, possibly empty, to every
other client from every server; invalidation timestamps are a global counter, so the FIFO order
of each channel is the timestamp order (the thesis uses commit timestamps; this sidesteps the
question of how `LATEST` compares stamps from out-of-order clocks); a transaction's reads of its
own writes are not recorded; two-phase commit across servers is atomic. Aborted transactions
leave no trace in the history (the levels constrain committed ones, and nothing here reads an
uncommitted version).
-/

open Relation

namespace Adya

namespace Thor

open History Classical

/-- The state of the system. -/
structure St (C S O : Type) where
  /-- Committed transactions other than `0`, in commit order. -/
  log : List Nat
  /-- Validation (commit) position. -/
  vpos : Nat → Nat
  npos : Nat
  /-- Commit timestamps. -/
  ts : Nat → Nat
  /-- Committed through the servers (CLOCC), as opposed to read-only commits at a client. -/
  validated : Nat → Prop
  /-- Read and write sets of committed transactions (`rset t x w`: `t` read `w`'s version of `x`). -/
  rset : Nat → O → Nat → Prop
  wset : Nat → O → Prop
  /-- The writer of the current version of each object (single-version storage). -/
  cur : O → Nat
  /-- Invalidation counter, the stamp of each transaction's invalidations, and multistamps. -/
  ctr : Nat
  its : Nat → Nat
  ms : Nat → S → Nat
  /-- `LATEST` recorded when a read-only transaction committed at its client. -/
  latq : Nat → S → Nat
  /-- Invalidations in flight from each server to each client (the committing transactions). -/
  chan : C → S → List Nat
  cache : C → O → Option Nat
  latest : C → S → Nat
  req : C → S → Nat
  run : C → Option Nat
  /-- Reads of running transactions. -/
  reads : Nat → O → Nat → Prop
  /-- The next transaction identifier. -/
  fresh : Nat

variable {C S O : Type} (s : St C S O)

def St.Committed (t : Nat) : Prop := t = 0 ∨ t ∈ s.log

/-- The initial state: only `0`, which wrote every object. -/
noncomputable def init : St C S O where
  log := []
  vpos _ := 0
  npos := 1
  ts _ := 0
  validated _ := False
  rset _ _ _ := False
  wset t _ := t = 0
  cur _ := 0
  ctr := 0
  its _ := 0
  ms _ _ := 0
  latq _ _ := 0
  chan _ _ := []
  cache _ _ := none
  latest _ _ := 0
  req _ _ := 0
  run _ := none
  reads _ _ _ := False
  fresh := 1

/-! ## Steps -/

noncomputable def St.begin (c : C) : St C S O :=
  { s with
    run := fun c' => if c' = c then some s.fresh else s.run c'
    req := fun c' X => if c' = c then 0 else s.req c' X
    fresh := s.fresh + 1 }

noncomputable def St.fetch (c : C) (x : O) : St C S O :=
  { s with cache := fun c' y => if c' = c ∧ y = x then some (s.cur x) else s.cache c' y }

noncomputable def St.evict (c : C) (x : O) : St C S O :=
  { s with cache := fun c' y => if c' = c ∧ y = x then none else s.cache c' y }

noncomputable def St.read (c : C) (t : Nat) (x : O) (w : Nat) : St C S O :=
  { s with
    reads := fun t' x' w' => s.reads t' x' w' ∨ (t' = t ∧ x' = x ∧ w' = w)
    req := fun c' X => if c' = c then max (s.req c' X) (s.ms w X) else s.req c' X }

noncomputable def St.abort (c : C) : St C S O :=
  { s with run := fun c' => if c' = c then none else s.run c' }

noncomputable def St.commit (c : C) (t tsv : Nat) (m : S → Nat) (W : O → Prop) : St C S O :=
  { s with
    log := s.log ++ [t]
    vpos := fun u => if u = t then s.npos else s.vpos u
    npos := s.npos + 1
    ts := fun u => if u = t then tsv else s.ts u
    validated := fun u => s.validated u ∨ u = t
    rset := fun u => if u = t then s.reads t else s.rset u
    wset := fun u => if u = t then W else s.wset u
    cur := fun x => if W x then t else s.cur x
    ctr := s.ctr + 1
    its := fun u => if u = t then s.ctr + 1 else s.its u
    ms := fun u => if u = t then m else s.ms u
    chan := fun c' X => if c' = c then s.chan c' X else s.chan c' X ++ [t]
    cache := fun c' x => if c' = c ∧ W x then some t else s.cache c' x
    run := fun c' => if c' = c then none else s.run c' }

noncomputable def St.commitLocal (c : C) (t tsv : Nat) : St C S O :=
  { s with
    log := s.log ++ [t]
    vpos := fun u => if u = t then s.npos else s.vpos u
    npos := s.npos + 1
    ts := fun u => if u = t then tsv else s.ts u
    rset := fun u => if u = t then s.reads t else s.rset u
    ms := fun u => if u = t then s.req c else s.ms u
    latq := fun u => if u = t then s.latest c else s.latq u
    run := fun c' => if c' = c then none else s.run c' }

noncomputable def St.deliver (srv : O → S) (c : C) (X : S) (A : Nat) (rest : List Nat) :
    St C S O :=
  { s with
    chan := fun c' X' => if c' = c ∧ X' = X then rest else s.chan c' X'
    latest := fun c' X' => if c' = c ∧ X' = X then s.its A else s.latest c' X'
    cache := fun c' y => if c' = c ∧ srv y = X ∧ s.wset A y then none else s.cache c' y
    run := fun c' =>
      if c' = c ∧ ∃ t, s.run c = some t ∧ ∃ y w, srv y = X ∧ s.wset A y ∧ s.reads t y w
      then none else s.run c' }

/-- The transitions. -/
inductive Step (srv : O → S) : St C S O → St C S O → Prop
  | begin (s : St C S O) (c : C) : s.run c = none → Step srv s (s.begin c)
  | fetch (s : St C S O) (c : C) (x : O) : Step srv s (s.fetch c x)
  | evict (s : St C S O) (c : C) (x : O) : Step srv s (s.evict c x)
  | read (s : St C S O) (c : C) (t : Nat) (x : O) (w : Nat) :
      s.run c = some t → s.cache c x = some w → Step srv s (s.read c t x w)
  | abort (s : St C S O) (c : C) : Step srv s (s.abort c)
  /-- Validation with CLOCC; `W` is the write set, `m` the multistamp the servers computed. -/
  | commit (s : St C S O) (c : C) (t tsv : Nat) (m : S → Nat) (W : O → Prop) :
      s.run c = some t →
      (∀ u, s.Committed u → s.ts u ≠ tsv) →
      -- the invalid-set check
      (∀ x w, s.reads t x w → ∀ A ∈ s.chan c (srv x), ¬ s.wset A x) →
      -- the later-conflict check
      (∀ u, s.validated u → tsv < s.ts u →
        (∀ x w, s.reads t x w → ¬ s.wset u x) ∧ (∀ x, W x → ∀ w, ¬ s.rset u x w)) →
      -- the merge rule for the multistamp
      (∀ X, s.req c X ≤ m X) →
      (∀ x, W x → ∀ X, s.ms (s.cur x) X ≤ m X) →
      (∀ x, W x → s.ctr + 1 ≤ m (srv x)) →
      Step srv s (s.commit c t tsv m W)
  /-- A read-only commit at the client, after the read-dependency check. -/
  | commitLocal (s : St C S O) (c : C) (t tsv : Nat) :
      s.run c = some t → (∀ u, s.Committed u → s.ts u ≠ tsv) →
      (∀ x w, s.reads t x w → s.req c (srv x) ≤ s.latest c (srv x)) →
      Step srv s (s.commitLocal c t tsv)
  | deliver (s : St C S O) (c : C) (X : S) (A : Nat) (rest : List Nat) :
      s.chan c X = A :: rest → Step srv s (s.deliver srv c X A rest)

inductive Reachable (srv : O → S) : St C S O → Prop
  | init : Reachable srv init
  | step {s s' : St C S O} : Reachable srv s → Step srv s s' → Reachable srv s'

/-! ## The invariant -/

/-- What holds in every reachable state. -/
structure Inv (srv : O → S) (s : St C S O) : Prop where
  vpos_zero : s.vpos 0 = 0
  vpos_lt : ∀ t, s.Committed t → s.vpos t < s.npos
  vpos_inj : ∀ a b, s.Committed a → s.Committed b → s.vpos a = s.vpos b → a = b
  ts_zero : s.ts 0 = 0
  ts_inj : ∀ a b, s.Committed a → s.Committed b → s.ts a = s.ts b → a = b
  lt_fresh : ∀ t, s.Committed t → t < s.fresh
  wset_zero : ∀ x, s.wset 0 x
  wset_committed : ∀ t x, s.wset t x → s.Committed t
  local_ro : ∀ t x, s.wset t x → t = 0 ∨ s.validated t
  validated_ok : ∀ t, s.validated t → s.Committed t ∧ t ≠ 0
  rset_ok : ∀ t x w, s.rset t x w → s.Committed t ∧ t ≠ 0 ∧ s.wset w x ∧ s.vpos w < s.vpos t
  /-- The version check: a validated transaction read the latest version committed before it. -/
  vc : ∀ t x w u, s.validated t → s.rset t x w → s.wset u x → s.vpos u < s.vpos t →
    s.vpos u ≤ s.vpos w
  /-- The later-conflict check, both ways. -/
  lr : ∀ t x w u, s.validated t → s.rset t x w → s.wset u x → s.vpos u < s.vpos t →
    s.ts t < s.ts u → False
  lw : ∀ t x u w, s.wset t x → s.validated u → s.vpos u < s.vpos t → s.ts t < s.ts u →
    ¬ s.rset u x w
  cur_ok : ∀ x, s.wset (s.cur x) x ∧ ∀ u, s.wset u x → s.vpos u ≤ s.vpos (s.cur x)
  run_ok : ∀ c t, s.run c = some t → ¬ s.Committed t ∧ t < s.fresh
  run_inj : ∀ c c' t, s.run c = some t → s.run c' = some t → c = c'
  fresh_empty : ∀ t x w, s.fresh ≤ t → ¬ s.reads t x w
  /-- A cached version is committed, and every newer version has an invalidation in flight. -/
  cache_ok : ∀ c x w, s.cache c x = some w →
    s.wset w x ∧ ∀ A, s.wset A x → s.vpos w < s.vpos A → A ∈ s.chan c (srv x)
  /-- … and so is every version a running transaction read. -/
  reads_ok : ∀ c t x w, s.run c = some t → s.reads t x w →
    s.wset w x ∧ ∀ A, s.wset A x → s.vpos w < s.vpos A → A ∈ s.chan c (srv x)
  chan_ok : ∀ c X A, A ∈ s.chan c X → s.validated A ∧ s.latest c X < s.its A ∧ s.its A ≤ s.ctr
  chan_sorted : ∀ c X, (s.chan c X).Pairwise (fun a b => s.its a < s.its b)
  latest_le : ∀ c X, s.latest c X ≤ s.ctr
  its_zero : s.its 0 = 0
  own : ∀ t x, s.validated t → s.wset t x → s.its t ≤ s.ms t (srv x)
  ms_cur : ∀ j x X, s.wset j x → s.ms j X ≤ s.ms (s.cur x) X
  ww_ms : ∀ t j x X, s.wset t x → s.wset j x → s.vpos j < s.vpos t → s.ms j X ≤ s.ms t X
  wr_ms : ∀ t x j X, s.rset t x j → s.ms j X ≤ s.ms t X
  req_ms : ∀ c t x w X, s.run c = some t → s.reads t x w → s.ms w X ≤ s.req c X
  loc_check : ∀ q x w, ¬ s.validated q → s.rset q x w → s.ms q (srv x) ≤ s.latq q (srv x)
  loc_coh : ∀ q y k A, ¬ s.validated q → s.rset q y k → s.wset A y → s.vpos k < s.vpos A →
    s.latq q (srv y) < s.its A
  latq_le : ∀ q X, s.latq q X ≤ s.ctr

variable {srv : O → S} {s}

theorem pairwise_imp_mem {α : Type} {R R' : α → α → Prop} :
    ∀ {l : List α}, (∀ a b, a ∈ l → b ∈ l → R a b → R' a b) → l.Pairwise R → l.Pairwise R'
  | [], _, _ => List.Pairwise.nil
  | a :: l, H, h => by
    rw [List.pairwise_cons] at h ⊢
    exact ⟨fun b hb => H a b (by simp) (by simp [hb]) (h.1 b hb),
      pairwise_imp_mem (fun x y hx hy => H x y (by simp [hx]) (by simp [hy])) h.2⟩

theorem init_committed {t : Nat} (h : (init : St C S O).Committed t) : t = 0 := by
  rcases h with h | h
  · exact h
  · exact absurd (show t ∈ ([] : List Nat) from h) List.not_mem_nil

theorem inv_init : Inv srv (init : St C S O) where
  vpos_zero := rfl
  vpos_lt t ht := by rw [init_committed ht]; exact Nat.zero_lt_one
  vpos_inj a b ha hb _ := by rw [init_committed ha, init_committed hb]
  ts_zero := rfl
  ts_inj a b ha hb _ := by rw [init_committed ha, init_committed hb]
  lt_fresh t ht := by rw [init_committed ht]; exact Nat.zero_lt_one
  wset_zero _ := rfl
  wset_committed _ _ h := Or.inl h
  local_ro _ _ h := Or.inl h
  validated_ok _ h := h.elim
  rset_ok _ _ _ h := h.elim
  vc _ _ _ _ h := h.elim
  lr _ _ _ _ h := h.elim
  lw _ _ _ _ _ h := h.elim
  cur_ok _ := ⟨rfl, fun u (hu : u = 0) => by subst hu; exact Nat.le_refl _⟩
  run_ok _ _ h := absurd h (by simp [init])
  run_inj _ _ _ h := absurd h (by simp [init])
  fresh_empty _ _ _ _ h := h
  cache_ok _ _ _ h := absurd h (by simp [init])
  reads_ok _ _ _ _ h _ := absurd h (by simp [init])
  chan_ok _ _ _ h := absurd h (List.not_mem_nil)
  chan_sorted _ _ := List.Pairwise.nil
  latest_le _ _ := Nat.le_refl _
  its_zero := rfl
  own _ _ h := h.elim
  ms_cur _ _ _ _ := Nat.le_refl _
  ww_ms _ _ _ _ _ _ _ := Nat.le_refl _
  wr_ms _ _ _ _ h := h.elim
  req_ms _ _ _ _ _ h _ := absurd h (by simp [init])
  loc_check _ _ _ _ h := h.elim
  loc_coh _ _ _ _ _ h := h.elim
  latq_le _ _ := Nat.le_refl _

/-! ### Client steps -/

theorem Inv.begin (h : Inv srv s) {c : C} (_hc : s.run c = none) : Inv srv (s.begin c) := by
  have hrun : ∀ c' t, (s.begin c).run c' = some t →
      (c' = c ∧ t = s.fresh) ∨ (c' ≠ c ∧ s.run c' = some t) := by
    intro c' t ht
    simp only [St.begin] at ht
    by_cases hcc : c' = c
    · simp only [hcc, ite_true, Option.some.injEq] at ht; exact Or.inl ⟨hcc, ht.symm⟩
    · simp only [hcc, ite_false] at ht; exact Or.inr ⟨hcc, ht⟩
  exact { h with
    lt_fresh := fun t ht => Nat.lt_succ_of_lt (h.lt_fresh t ht)
    run_ok := by
      intro c' t ht
      rcases hrun c' t ht with ⟨-, rfl⟩ | ⟨-, ht⟩
      · exact ⟨fun hc' => Nat.lt_irrefl _ (h.lt_fresh _ hc'), Nat.lt_succ_self _⟩
      · have := h.run_ok c' t ht; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
    run_inj := by
      intro c₁ c₂ t h₁ h₂
      rcases hrun c₁ t h₁ with ⟨e₁, f₁⟩ | ⟨-, h₁'⟩
      · rcases hrun c₂ t h₂ with ⟨e₂, -⟩ | ⟨-, h₂'⟩
        · exact e₁.trans e₂.symm
        · exact absurd (h.run_ok c₂ t h₂').2 (by rw [f₁]; exact Nat.lt_irrefl _)
      · rcases hrun c₂ t h₂ with ⟨-, f₂⟩ | ⟨-, h₂'⟩
        · exact absurd (h.run_ok c₁ t h₁').2 (by rw [f₂]; exact Nat.lt_irrefl _)
        · exact h.run_inj c₁ c₂ t h₁' h₂'
    fresh_empty := fun t x w ht => h.fresh_empty t x w (Nat.le_of_succ_le ht)
    reads_ok := by
      intro c' t x w ht hr
      rcases hrun c' t ht with ⟨-, rfl⟩ | ⟨-, ht⟩
      · exact absurd hr (h.fresh_empty _ x w (Nat.le_refl _))
      · exact h.reads_ok c' t x w ht hr
    req_ms := by
      intro c' t x w X ht hr
      rcases hrun c' t ht with ⟨-, rfl⟩ | ⟨hcc, ht⟩
      · exact absurd hr (h.fresh_empty _ x w (Nat.le_refl _))
      · show s.ms w X ≤ (if c' = c then 0 else s.req c' X)
        simp only [hcc, ite_false]
        exact h.req_ms c' t x w X ht hr }

theorem Inv.fetch (h : Inv srv s) (c : C) (x : O) : Inv srv (s.fetch c x) := by
  refine { h with cache_ok := ?_ }
  intro c' y w hw
  simp only [St.fetch] at hw
  by_cases hcy : c' = c ∧ y = x
  · obtain ⟨rfl, rfl⟩ := hcy
    simp only [and_self, ite_true, Option.some.injEq] at hw
    subst hw
    exact ⟨(h.cur_ok y).1, fun A hA hlt => absurd ((h.cur_ok y).2 A hA) (Nat.not_le_of_lt hlt)⟩
  · simp only [hcy, ite_false] at hw
    exact h.cache_ok c' y w hw

theorem Inv.evict (h : Inv srv s) (c : C) (x : O) : Inv srv (s.evict c x) := by
  refine { h with cache_ok := ?_ }
  intro c' y w hw
  simp only [St.evict] at hw
  by_cases hcy : c' = c ∧ y = x
  · simp only [hcy, and_self, ite_true] at hw; exact absurd hw (by simp)
  · simp only [hcy, ite_false] at hw
    exact h.cache_ok c' y w hw

theorem Inv.read (h : Inv srv s) {c : C} {t : Nat} {x : O} {w : Nat} (ht : s.run c = some t)
    (hw : s.cache c x = some w) : Inv srv (s.read c t x w) := by
  have hreads : ∀ t' x' w', (s.read c t x w).reads t' x' w' ↔
      s.reads t' x' w' ∨ (t' = t ∧ x' = x ∧ w' = w) := fun _ _ _ => Iff.rfl
  exact { h with
    fresh_empty := by
      intro t' x' w' hle hr
      rcases (hreads t' x' w').mp hr with hr | ⟨rfl, -, -⟩
      · exact h.fresh_empty t' x' w' hle hr
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h.run_ok c t' ht).2 hle)
    reads_ok := by
      intro c' t' x' w' ht' hr
      rcases (hreads t' x' w').mp hr with hr | ⟨rfl, rfl, rfl⟩
      · exact h.reads_ok c' t' x' w' ht' hr
      · obtain rfl := h.run_inj c' c t' ht' ht
        exact h.cache_ok c' x' w' hw
    req_ms := by
      intro c' t' x' w' X ht' hr
      show s.ms w' X ≤ (if c' = c then max (s.req c' X) (s.ms w X) else s.req c' X)
      rcases (hreads t' x' w').mp hr with hr | ⟨rfl, rfl, rfl⟩
      · have := h.req_ms c' t' x' w' X ht' hr
        by_cases hcc : c' = c
        · simp only [hcc, ite_true]; subst hcc; omega
        · simp only [hcc, ite_false]; exact this
      · obtain rfl := h.run_inj c' c t' ht' ht
        simp only [ite_true]; omega }

theorem Inv.abort (h : Inv srv s) (c : C) : Inv srv (s.abort c) := by
  have hrun : ∀ c' t, (s.abort c).run c' = some t → s.run c' = some t := by
    intro c' t ht
    simp only [St.abort] at ht
    by_cases hcc : c' = c
    · simp only [hcc, ite_true] at ht; exact absurd ht (by simp)
    · simp only [hcc, ite_false] at ht; exact ht
  exact { h with
    run_ok := fun c' t ht => h.run_ok c' t (hrun c' t ht)
    run_inj := fun c₁ c₂ t h₁ h₂ => h.run_inj c₁ c₂ t (hrun c₁ t h₁) (hrun c₂ t h₂)
    reads_ok := fun c' t x w ht => h.reads_ok c' t x w (hrun c' t ht)
    req_ms := fun c' t x w X ht => h.req_ms c' t x w X (hrun c' t ht) }

/-! ### Invalidations -/

theorem Inv.deliver (h : Inv srv s) {c : C} {X : S} {A : Nat} {rest : List Nat}
    (hch : s.chan c X = A :: rest) : Inv srv (s.deliver srv c X A rest) := by
  have hsort := h.chan_sorted c X
  rw [hch, List.pairwise_cons] at hsort
  have hA := h.chan_ok c X A (by rw [hch]; simp)
  have hrest : ∀ B, B ∈ rest → B ∈ s.chan c X := fun B hB => by rw [hch]; simp [hB]
  -- the channel of `c` from `X` lost its head
  have hchan : ∀ c' X', (s.deliver srv c X A rest).chan c' X' =
      if c' = c ∧ X' = X then rest else s.chan c' X' := fun _ _ => rfl
  have hold : ∀ c' X' B, B ∈ s.chan c' X' → B ≠ A ∨ ¬ (c' = c ∧ X' = X) →
      B ∈ (s.deliver srv c X A rest).chan c' X' := by
    intro c' X' B hB hne
    rw [hchan]
    by_cases hcx : c' = c ∧ X' = X
    · obtain ⟨rfl, rfl⟩ := hcx
      simp only [and_self]
      rw [hch] at hB
      rcases List.mem_cons.mp hB with rfl | hB
      · rcases hne with hne | hne
        · exact absurd rfl hne
        · exact absurd ⟨rfl, rfl⟩ hne
      · exact hB
    · simp only [hcx, ite_false]; exact hB
  have hrun : ∀ c' t, (s.deliver srv c X A rest).run c' = some t →
      s.run c' = some t ∧ (c' = c → ∀ y w, srv y = X → s.wset A y → ¬ s.reads t y w) := by
    intro c' t ht
    simp only [St.deliver] at ht
    by_cases hp : c' = c ∧ ∃ t, s.run c = some t ∧ ∃ y w, srv y = X ∧ s.wset A y ∧ s.reads t y w
    · simp only [hp] at ht; exact absurd ht (by simp)
    · simp only [hp, ite_false] at ht
      refine ⟨ht, fun hc y w hy hAy hr => hp ⟨hc, t, hc ▸ ht, y, w, hy, hAy, hr⟩⟩
  exact { h with
    run_ok := fun c' t ht => h.run_ok c' t (hrun c' t ht).1
    run_inj := fun c₁ c₂ t h₁ h₂ => h.run_inj c₁ c₂ t (hrun c₁ t h₁).1 (hrun c₂ t h₂).1
    req_ms := fun c' t x w X ht => h.req_ms c' t x w X (hrun c' t ht).1
    reads_ok := by
      intro c' t x w ht hr
      obtain ⟨ht, hno⟩ := hrun c' t ht
      obtain ⟨hw, hnew⟩ := h.reads_ok c' t x w ht hr
      refine ⟨hw, fun B hB hlt => hold c' (srv x) B (hnew B hB hlt) ?_⟩
      by_cases hBA : B = A
      · subst hBA
        exact Or.inr fun ⟨hc, hx⟩ => hno hc x w hx hB hr
      · exact Or.inl hBA
    cache_ok := by
      intro c' y w hw
      have hev : ¬ (c' = c ∧ srv y = X ∧ s.wset A y) := fun hev => by
        simp only [St.deliver, hev, and_self] at hw; exact absurd hw (by simp)
      have hw' : s.cache c' y = some w := by
        simp only [St.deliver, hev, ite_false] at hw; exact hw
      obtain ⟨hwy, hnew⟩ := h.cache_ok c' y w hw'
      refine ⟨hwy, fun B hB hlt => hold c' (srv y) B (hnew B hB hlt) ?_⟩
      by_cases hBA : B = A
      · subst hBA
        exact Or.inr fun ⟨hc, hx⟩ => hev ⟨hc, hx, hB⟩
      · exact Or.inl hBA
    chan_ok := by
      intro c' X' B hB
      rw [hchan] at hB
      show s.validated B ∧ (if c' = c ∧ X' = X then s.its A else s.latest c' X') < s.its B ∧ _
      by_cases hcx : c' = c ∧ X' = X
      · simp only [hcx] at hB ⊢
        have := h.chan_ok c X B (hrest B hB)
        exact ⟨this.1, hsort.1 B hB, this.2.2⟩
      · simp only [hcx, ite_false] at hB ⊢
        exact h.chan_ok c' X' B hB
    chan_sorted := by
      intro c' X'
      rw [hchan]
      by_cases hcx : c' = c ∧ X' = X
      · simp only [hcx]; exact hsort.2
      · simp only [hcx, ite_false]; exact h.chan_sorted c' X'
    latest_le := by
      intro c' X'
      show (if c' = c ∧ X' = X then s.its A else s.latest c' X') ≤ s.ctr
      by_cases hcx : c' = c ∧ X' = X
      · simp only [hcx]; exact hA.2.2
      · simp only [hcx, ite_false]; exact h.latest_le c' X' }

/-! ### Commits -/

theorem Inv.commitLocal (h : Inv srv s) {c : C} {t tsv : Nat} (hrun : s.run c = some t)
    (hts : ∀ u, s.Committed u → s.ts u ≠ tsv)
    (hchk : ∀ x w, s.reads t x w → s.req c (srv x) ≤ s.latest c (srv x)) :
    Inv srv (s.commitLocal c t tsv) := by
  have htc : ¬ s.Committed t := (h.run_ok c t hrun).1
  have ht0 : (0 : Nat) ≠ t := fun e => htc (Or.inl e.symm)
  have hne : ∀ {u}, s.Committed u → u ≠ t := fun hu e => htc (e ▸ hu)
  have hwne : ∀ {u x}, s.wset u x → u ≠ t := fun hu => hne (h.wset_committed _ _ hu)
  have hvalne : ∀ {u}, s.validated u → u ≠ t := fun hu => hne (h.validated_ok _ hu).1
  have hcomm : ∀ u, (s.commitLocal c t tsv).Committed u ↔ s.Committed u ∨ u = t := by
    intro u
    show (u = 0 ∨ u ∈ s.log ++ [t]) ↔ _
    rw [List.mem_append, List.mem_singleton]
    exact or_assoc.symm
  have hv : ∀ {u}, u ≠ t → (s.commitLocal c t tsv).vpos u = s.vpos u := fun hu => by
    simp [St.commitLocal, hu]
  have hvt : (s.commitLocal c t tsv).vpos t = s.npos := by simp [St.commitLocal]
  have hts' : ∀ {u}, u ≠ t → (s.commitLocal c t tsv).ts u = s.ts u := fun hu => by
    simp [St.commitLocal, hu]
  have htst : (s.commitLocal c t tsv).ts t = tsv := by simp [St.commitLocal]
  have hr : ∀ {u}, u ≠ t → (s.commitLocal c t tsv).rset u = s.rset u := fun hu => by
    simp [St.commitLocal, hu]
  have hrt : (s.commitLocal c t tsv).rset t = s.reads t := by simp [St.commitLocal]
  have hm : ∀ {u}, u ≠ t → (s.commitLocal c t tsv).ms u = s.ms u := fun hu => by
    simp [St.commitLocal, hu]
  have hmt : (s.commitLocal c t tsv).ms t = s.req c := by simp [St.commitLocal]
  have hl : ∀ {u}, u ≠ t → (s.commitLocal c t tsv).latq u = s.latq u := fun hu => by
    simp [St.commitLocal, hu]
  have hlt : (s.commitLocal c t tsv).latq t = s.latest c := by simp [St.commitLocal]
  have hrun' : ∀ c' t', (s.commitLocal c t tsv).run c' = some t' →
      c' ≠ c ∧ s.run c' = some t' := by
    intro c' t' ht'
    simp only [St.commitLocal] at ht'
    by_cases hcc : c' = c
    · simp only [hcc, ite_true] at ht'; exact absurd ht' (by simp)
    · simp only [hcc, ite_false] at ht'; exact ⟨hcc, ht'⟩
  have hrunne : ∀ {c' t'}, (s.commitLocal c t tsv).run c' = some t' → t' ≠ t := by
    intro c' t' ht' e
    obtain ⟨hcc, ht'⟩ := hrun' c' t' ht'
    exact hcc (h.run_inj c' c t' ht' (e ▸ hrun))
  have hrd : ∀ {x w}, s.reads t x w → s.wset w x := fun hr => (h.reads_ok c t _ _ hrun hr).1
  have hrsne : ∀ {u x w}, (s.commitLocal c t tsv).rset u x w → w ≠ t := by
    intro u x w hrs
    by_cases hut : u = t
    · subst hut; rw [hrt] at hrs; exact hwne (hrd hrs)
    · rw [hr hut] at hrs; exact hwne (h.rset_ok u x w hrs).2.2.1
  exact { h with
    vpos_zero := (hv ht0).trans h.vpos_zero
    vpos_lt := by
      intro u hu
      show _ < s.npos + 1
      rcases (hcomm u).mp hu with hu | rfl
      · rw [hv (hne hu)]; exact Nat.lt_succ_of_lt (h.vpos_lt u hu)
      · rw [hvt]; exact Nat.lt_succ_self _
    vpos_inj := by
      intro a b ha hb hab
      rcases (hcomm a).mp ha with ha' | ea <;> rcases (hcomm b).mp hb with hb' | eb
      · rw [hv (hne ha'), hv (hne hb')] at hab; exact h.vpos_inj a b ha' hb' hab
      · rw [eb, hv (hne ha'), hvt] at hab; exact absurd hab (Nat.ne_of_lt (h.vpos_lt a ha'))
      · rw [ea, hvt, hv (hne hb')] at hab
        exact absurd hab.symm (Nat.ne_of_lt (h.vpos_lt b hb'))
      · exact ea.trans eb.symm
    ts_zero := (hts' ht0).trans h.ts_zero
    ts_inj := by
      intro a b ha hb hab
      rcases (hcomm a).mp ha with ha' | ea <;> rcases (hcomm b).mp hb with hb' | eb
      · rw [hts' (hne ha'), hts' (hne hb')] at hab; exact h.ts_inj a b ha' hb' hab
      · rw [eb, hts' (hne ha'), htst] at hab; exact absurd hab (hts a ha')
      · rw [ea, htst, hts' (hne hb')] at hab; exact absurd hab.symm (hts b hb')
      · exact ea.trans eb.symm
    lt_fresh := by
      intro u hu
      rcases (hcomm u).mp hu with hu | rfl
      · exact h.lt_fresh u hu
      · exact (h.run_ok c _ hrun).2
    wset_committed := fun u x hu => (hcomm u).mpr (Or.inl (h.wset_committed u x hu))
    validated_ok := fun u hu => ⟨(hcomm u).mpr (Or.inl (h.validated_ok u hu).1), (h.validated_ok u hu).2⟩
    rset_ok := by
      intro u x w hrs
      have hwt := hrsne hrs
      by_cases hut : u = t
      · subst hut
        rw [hrt] at hrs
        have hw := hrd hrs
        refine ⟨(hcomm u).mpr (Or.inr rfl), ht0.symm, hw, ?_⟩
        rw [hv hwt, hvt]; exact h.vpos_lt w (h.wset_committed w x hw)
      · rw [hr hut] at hrs
        obtain ⟨hu, hu0, hw, hlt⟩ := h.rset_ok u x w hrs
        refine ⟨(hcomm u).mpr (Or.inl hu), hu0, hw, ?_⟩
        rw [hv hut, hv hwt]; exact hlt
    vc := by
      intro t0 x w u ht0' hrs hu hlt
      have h1 := hvalne ht0'
      rw [hr h1] at hrs
      rw [hv (hwne hu), hv h1] at hlt
      rw [hv (hwne hu), hv (hwne (h.rset_ok t0 x w hrs).2.2.1)]
      exact h.vc t0 x w u ht0' hrs hu hlt
    lr := by
      intro t0 x w u ht0' hrs hu hlt hts0
      have h1 := hvalne ht0'
      rw [hr h1] at hrs
      rw [hv (hwne hu), hv h1] at hlt
      rw [hts' (hwne hu), hts' h1] at hts0
      exact h.lr t0 x w u ht0' hrs hu hlt hts0
    lw := by
      intro t0 x u w ht0' hu hlt hts0 hrs
      have h1 := hvalne hu
      rw [hr h1] at hrs
      rw [hv (hwne ht0'), hv h1] at hlt
      rw [hts' (hwne ht0'), hts' h1] at hts0
      exact h.lw t0 x u w ht0' hu hlt hts0 hrs
    cur_ok := by
      intro x
      refine ⟨(h.cur_ok x).1, fun u hu => ?_⟩
      change (s.commitLocal c t tsv).vpos u ≤ (s.commitLocal c t tsv).vpos (s.cur x)
      rw [hv (hwne hu), hv (hwne (h.cur_ok x).1)]
      exact (h.cur_ok x).2 u hu
    run_ok := by
      intro c' t' ht'
      have hne' := hrunne ht'
      obtain ⟨-, ht'⟩ := hrun' c' t' ht'
      refine ⟨fun hc => ?_, (h.run_ok c' t' ht').2⟩
      rcases (hcomm t').mp hc with hc | hc
      · exact (h.run_ok c' t' ht').1 hc
      · exact hne' hc
    run_inj := fun c₁ c₂ t' h₁ h₂ => h.run_inj c₁ c₂ t' (hrun' c₁ t' h₁).2 (hrun' c₂ t' h₂).2
    cache_ok := by
      intro c' x w hw
      obtain ⟨hwx, hnew⟩ := h.cache_ok c' x w hw
      refine ⟨hwx, fun B hB hlt => hnew B hB ?_⟩
      rw [hv (hwne hwx), hv (hwne hB)] at hlt; exact hlt
    reads_ok := by
      intro c' t' x w ht' hrs
      obtain ⟨hwx, hnew⟩ := h.reads_ok c' t' x w (hrun' c' t' ht').2 hrs
      refine ⟨hwx, fun B hB hlt => hnew B hB ?_⟩
      rw [hv (hwne hwx), hv (hwne hB)] at hlt; exact hlt
    own := by
      intro u x hu hw
      rw [hm (hvalne hu)]; exact h.own u x hu hw
    ms_cur := by
      intro j x X hj
      change (s.commitLocal c t tsv).ms j X ≤ (s.commitLocal c t tsv).ms (s.cur x) X
      rw [hm (hwne hj), hm (hwne (h.cur_ok x).1)]; exact h.ms_cur j x X hj
    ww_ms := by
      intro u j x X hu hj hlt
      rw [hv (hwne hu), hv (hwne hj)] at hlt
      rw [hm (hwne hu), hm (hwne hj)]; exact h.ww_ms u j x X hu hj hlt
    wr_ms := by
      intro u x j X hrs
      have hjt := hrsne hrs
      rw [hm hjt]
      by_cases hut : u = t
      · subst hut; rw [hrt] at hrs; rw [hmt]; exact h.req_ms c u x j X hrun hrs
      · rw [hr hut] at hrs; rw [hm hut]; exact h.wr_ms u x j X hrs
    req_ms := by
      intro c' t' x w X ht' hrs
      obtain ⟨-, ht''⟩ := hrun' c' t' ht'
      rw [hm (hwne (h.reads_ok c' t' x w ht'' hrs).1)]
      exact h.req_ms c' t' x w X ht'' hrs
    loc_check := by
      intro q x w hq hrs
      by_cases hqt : q = t
      · subst hqt; rw [hrt] at hrs; rw [hmt, hlt]; exact hchk x w hrs
      · rw [hr hqt] at hrs; rw [hm hqt, hl hqt]; exact h.loc_check q x w hq hrs
    loc_coh := by
      intro q y k B hq hrs hB hkB
      have hkt := hrsne hrs
      rw [hv hkt, hv (hwne hB)] at hkB
      by_cases hqt : q = t
      · subst hqt
        rw [hrt] at hrs
        rw [hlt]
        exact (h.chan_ok c (srv y) B ((h.reads_ok c q y k hrun hrs).2 B hB hkB)).2.1
      · rw [hr hqt] at hrs; rw [hl hqt]; exact h.loc_coh q y k B hq hrs hB hkB
    latq_le := by
      intro q X
      by_cases hqt : q = t
      · subst hqt; rw [hlt]; exact h.latest_le c X
      · rw [hl hqt]; exact h.latq_le q X }

theorem Inv.commit (h : Inv srv s) {c : C} {t tsv : Nat} {m : S → Nat} {W : O → Prop}
    (hrun : s.run c = some t) (hts : ∀ u, s.Committed u → s.ts u ≠ tsv)
    (hinv : ∀ x w, s.reads t x w → ∀ A ∈ s.chan c (srv x), ¬ s.wset A x)
    (hlater : ∀ u, s.validated u → tsv < s.ts u →
      (∀ x w, s.reads t x w → ¬ s.wset u x) ∧ (∀ x, W x → ∀ w, ¬ s.rset u x w))
    (hm1 : ∀ X, s.req c X ≤ m X) (hm2 : ∀ x, W x → ∀ X, s.ms (s.cur x) X ≤ m X)
    (hm3 : ∀ x, W x → s.ctr + 1 ≤ m (srv x)) : Inv srv (s.commit c t tsv m W) := by
  have htc : ¬ s.Committed t := (h.run_ok c t hrun).1
  have ht0 : (0 : Nat) ≠ t := fun e => htc (Or.inl e.symm)
  have hne : ∀ {u}, s.Committed u → u ≠ t := fun hu e => htc (e ▸ hu)
  have hwne : ∀ {u x}, s.wset u x → u ≠ t := fun hu => hne (h.wset_committed _ _ hu)
  have hvalne : ∀ {u}, s.validated u → u ≠ t := fun hu => hne (h.validated_ok _ hu).1
  have hcomm : ∀ u, (s.commit c t tsv m W).Committed u ↔ s.Committed u ∨ u = t := by
    intro u
    show (u = 0 ∨ u ∈ s.log ++ [t]) ↔ _
    rw [List.mem_append, List.mem_singleton]
    exact or_assoc.symm
  have hv : ∀ {u}, u ≠ t → (s.commit c t tsv m W).vpos u = s.vpos u := fun hu => by
    simp [St.commit, hu]
  have hvt : (s.commit c t tsv m W).vpos t = s.npos := by simp [St.commit]
  have hts' : ∀ {u}, u ≠ t → (s.commit c t tsv m W).ts u = s.ts u := fun hu => by
    simp [St.commit, hu]
  have htst : (s.commit c t tsv m W).ts t = tsv := by simp [St.commit]
  have hr : ∀ {u}, u ≠ t → (s.commit c t tsv m W).rset u = s.rset u := fun hu => by
    simp [St.commit, hu]
  have hrt : (s.commit c t tsv m W).rset t = s.reads t := by simp [St.commit]
  have hw : ∀ {u}, u ≠ t → (s.commit c t tsv m W).wset u = s.wset u := fun hu => by
    simp [St.commit, hu]
  have hwt : (s.commit c t tsv m W).wset t = W := by simp [St.commit]
  have hm : ∀ {u}, u ≠ t → (s.commit c t tsv m W).ms u = s.ms u := fun hu => by
    simp [St.commit, hu]
  have hmt : (s.commit c t tsv m W).ms t = m := by simp [St.commit]
  have hi : ∀ {u}, u ≠ t → (s.commit c t tsv m W).its u = s.its u := fun hu => by
    simp [St.commit, hu]
  have hit : (s.commit c t tsv m W).its t = s.ctr + 1 := by simp [St.commit]
  have hwc : ∀ {u x}, (s.commit c t tsv m W).wset u x → (u = t ∧ W x) ∨ (u ≠ t ∧ s.wset u x) := by
    intro u x hu
    by_cases hut : u = t
    · subst hut; rw [hwt] at hu; exact Or.inl ⟨rfl, hu⟩
    · rw [hw hut] at hu; exact Or.inr ⟨hut, hu⟩
  have hval : ∀ {u}, (s.commit c t tsv m W).validated u → s.validated u ∨ u = t := fun hu => hu
  have hchan : ∀ c' X, (s.commit c t tsv m W).chan c' X =
      if c' = c then s.chan c' X else s.chan c' X ++ [t] := fun _ _ => rfl
  have hchan_old : ∀ {c' X B}, B ∈ s.chan c' X → B ∈ (s.commit c t tsv m W).chan c' X := by
    intro c' X B hB
    rw [hchan]
    by_cases hcc : c' = c
    · simp only [hcc, ite_true]; subst hcc; exact hB
    · simp only [hcc, ite_false]; exact List.mem_append_left _ hB
  have hchan_new : ∀ {c' X}, c' ≠ c → t ∈ (s.commit c t tsv m W).chan c' X := by
    intro c' X hcc
    rw [hchan]
    simp only [hcc, ite_false]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hrun' : ∀ c' t', (s.commit c t tsv m W).run c' = some t' → c' ≠ c ∧ s.run c' = some t' := by
    intro c' t' ht'
    simp only [St.commit] at ht'
    by_cases hcc : c' = c
    · simp only [hcc, ite_true] at ht'; exact absurd ht' (by simp)
    · simp only [hcc, ite_false] at ht'; exact ⟨hcc, ht'⟩
  have hrunne : ∀ {c' t'}, (s.commit c t tsv m W).run c' = some t' → t' ≠ t := by
    intro c' t' ht' e
    obtain ⟨hcc, ht'⟩ := hrun' c' t' ht'
    exact hcc (h.run_inj c' c t' ht' (e ▸ hrun))
  have hrd : ∀ {x w}, s.reads t x w → s.wset w x := fun hr => (h.reads_ok c t _ _ hrun hr).1
  have hrsne : ∀ {u x w}, (s.commit c t tsv m W).rset u x w → w ≠ t := by
    intro u x w hrs
    by_cases hut : u = t
    · subst hut; rw [hrt] at hrs; exact hwne (hrd hrs)
    · rw [hr hut] at hrs; exact hwne (h.rset_ok u x w hrs).2.2.1
  have hnew_lt : ∀ {u}, s.Committed u → (s.commit c t tsv m W).vpos u < (s.commit c t tsv m W).vpos t := by
    intro u hu; rw [hv (hne hu), hvt]; exact h.vpos_lt u hu
  exact {
    vpos_zero := (hv ht0).trans h.vpos_zero
    vpos_lt := by
      intro u hu
      show _ < s.npos + 1
      rcases (hcomm u).mp hu with hu | rfl
      · rw [hv (hne hu)]; exact Nat.lt_succ_of_lt (h.vpos_lt u hu)
      · rw [hvt]; exact Nat.lt_succ_self _
    vpos_inj := by
      intro a b ha hb hab
      rcases (hcomm a).mp ha with ha' | ea <;> rcases (hcomm b).mp hb with hb' | eb
      · rw [hv (hne ha'), hv (hne hb')] at hab; exact h.vpos_inj a b ha' hb' hab
      · rw [eb, hv (hne ha'), hvt] at hab; exact absurd hab (Nat.ne_of_lt (h.vpos_lt a ha'))
      · rw [ea, hvt, hv (hne hb')] at hab
        exact absurd hab.symm (Nat.ne_of_lt (h.vpos_lt b hb'))
      · exact ea.trans eb.symm
    ts_zero := (hts' ht0).trans h.ts_zero
    ts_inj := by
      intro a b ha hb hab
      rcases (hcomm a).mp ha with ha' | ea <;> rcases (hcomm b).mp hb with hb' | eb
      · rw [hts' (hne ha'), hts' (hne hb')] at hab; exact h.ts_inj a b ha' hb' hab
      · rw [eb, hts' (hne ha'), htst] at hab; exact absurd hab (hts a ha')
      · rw [ea, htst, hts' (hne hb')] at hab; exact absurd hab.symm (hts b hb')
      · exact ea.trans eb.symm
    lt_fresh := by
      intro u hu
      rcases (hcomm u).mp hu with hu | rfl
      · exact h.lt_fresh u hu
      · exact (h.run_ok c _ hrun).2
    wset_zero := fun x => by rw [hw ht0]; exact h.wset_zero x
    wset_committed := by
      intro u x hu
      rcases hwc hu with ⟨rfl, -⟩ | ⟨-, hu⟩
      · exact (hcomm _).mpr (Or.inr rfl)
      · exact (hcomm u).mpr (Or.inl (h.wset_committed u x hu))
    local_ro := by
      intro u x hu
      rcases hwc hu with ⟨rfl, -⟩ | ⟨-, hu⟩
      · exact Or.inr (Or.inr rfl)
      · rcases h.local_ro u x hu with h0 | hv'
        · exact Or.inl h0
        · exact Or.inr (Or.inl hv')
    validated_ok := by
      intro u hu
      rcases hval hu with hu | rfl
      · exact ⟨(hcomm u).mpr (Or.inl (h.validated_ok u hu).1), (h.validated_ok u hu).2⟩
      · exact ⟨(hcomm _).mpr (Or.inr rfl), ht0.symm⟩
    rset_ok := by
      intro u x w hrs
      have hwt' := hrsne hrs
      by_cases hut : u = t
      · subst hut
        rw [hrt] at hrs
        have hwx := hrd hrs
        refine ⟨(hcomm u).mpr (Or.inr rfl), ht0.symm, by rw [hw hwt']; exact hwx, ?_⟩
        rw [hv hwt', hvt]; exact h.vpos_lt w (h.wset_committed w x hwx)
      · rw [hr hut] at hrs
        obtain ⟨hu, hu0, hwx, hlt⟩ := h.rset_ok u x w hrs
        refine ⟨(hcomm u).mpr (Or.inl hu), hu0, by rw [hw hwt']; exact hwx, ?_⟩
        rw [hv hut, hv hwt']; exact hlt
    vc := by
      intro t0 x w u ht0' hrs hu hlt
      have hwt' := hrsne hrs
      rcases hwc hu with ⟨eu, -⟩ | ⟨hut, hu'⟩
      · rw [eu] at hlt
        rcases hval ht0' with hv0 | e0
        · exact absurd hlt (Nat.lt_asymm (hnew_lt (h.validated_ok t0 hv0).1))
        · rw [e0] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      · rw [hv hut, hv hwt']
        rcases hval ht0' with hv0 | e0
        · have h1 := hvalne hv0
          rw [hr h1] at hrs
          rw [hv hut, hv h1] at hlt
          exact h.vc t0 x w u hv0 hrs hu' hlt
        · rw [e0, hrt] at hrs
          refine Nat.le_of_not_lt fun hwu => ?_
          exact hinv x w hrs u ((h.reads_ok c t x w hrun hrs).2 u hu' hwu) hu'
    lr := by
      intro t0 x w u ht0' hrs hu hlt hts0
      rcases hwc hu with ⟨eu, -⟩ | ⟨hut, hu'⟩
      · rw [eu] at hlt
        rcases hval ht0' with hv0 | e0
        · exact Nat.lt_asymm hlt (hnew_lt (h.validated_ok t0 hv0).1)
        · rw [e0] at hlt; exact Nat.lt_irrefl _ hlt
      · rw [hts' hut] at hts0
        rcases hval ht0' with hv0 | e0
        · have h1 := hvalne hv0
          rw [hr h1] at hrs
          rw [hv hut, hv h1] at hlt
          rw [hts' h1] at hts0
          exact h.lr t0 x w u hv0 hrs hu' hlt hts0
        · rw [e0, hrt] at hrs
          rw [e0, htst] at hts0
          rcases h.local_ro u x hu' with e | hvu
          · rw [e, h.ts_zero] at hts0; exact Nat.not_lt_zero _ hts0
          · exact (hlater u hvu hts0).1 x w hrs hu'
    lw := by
      intro t0 x u w ht0' hu hlt hts0 hrs
      rcases hval hu with hu' | eu
      · have h1 := hvalne hu'
        rw [hr h1] at hrs
        rw [hts' h1] at hts0
        rcases hwc ht0' with ⟨e0, hWx⟩ | ⟨h0t, ht0''⟩
        · rw [e0, htst] at hts0
          exact (hlater u hu' hts0).2 x hWx w hrs
        · rw [hv h0t, hv h1] at hlt
          rw [hts' h0t] at hts0
          exact h.lw t0 x u w ht0'' hu' hlt hts0 hrs
      · rw [eu] at hlt
        rcases hwc ht0' with ⟨e0, -⟩ | ⟨h0t, ht0''⟩
        · rw [e0] at hlt; exact Nat.lt_irrefl _ hlt
        · exact Nat.lt_asymm hlt (hnew_lt (h.wset_committed t0 x ht0''))
    cur_ok := by
      intro x
      show (s.commit c t tsv m W).wset (if W x then t else s.cur x) x ∧
        ∀ u, (s.commit c t tsv m W).wset u x →
          (s.commit c t tsv m W).vpos u ≤ (s.commit c t tsv m W).vpos (if W x then t else s.cur x)
      by_cases hWx : W x
      · simp only [hWx, ite_true]
        refine ⟨by rw [hwt]; exact hWx, fun u hu => ?_⟩
        rcases hwc hu with ⟨rfl, -⟩ | ⟨-, hu⟩
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (hnew_lt (h.wset_committed u x hu))
      · simp only [hWx, ite_false]
        have hc0 := hwne (h.cur_ok x).1
        refine ⟨by rw [hw hc0]; exact (h.cur_ok x).1, fun u hu => ?_⟩
        rcases hwc hu with ⟨-, hWx'⟩ | ⟨hut, hu⟩
        · exact absurd hWx' hWx
        · rw [hv hut, hv hc0]; exact (h.cur_ok x).2 u hu
    run_ok := by
      intro c' t' ht'
      have hne' := hrunne ht'
      obtain ⟨-, ht'⟩ := hrun' c' t' ht'
      refine ⟨fun hc => ?_, (h.run_ok c' t' ht').2⟩
      rcases (hcomm t').mp hc with hc | hc
      · exact (h.run_ok c' t' ht').1 hc
      · exact hne' hc
    run_inj := fun c₁ c₂ t' h₁ h₂ => h.run_inj c₁ c₂ t' (hrun' c₁ t' h₁).2 (hrun' c₂ t' h₂).2
    fresh_empty := h.fresh_empty
    cache_ok := by
      intro c' y w hcw
      change (if c' = c ∧ W y then some t else s.cache c' y) = some w at hcw
      by_cases hcy : c' = c ∧ W y
      · simp only [hcy, and_self, ite_true, Option.some.injEq] at hcw
        subst hcw
        refine ⟨by rw [hwt]; exact hcy.2, fun A hA hlt => ?_⟩
        rcases hwc hA with ⟨rfl, -⟩ | ⟨-, hA⟩
        · exact absurd hlt (Nat.lt_irrefl _)
        · exact absurd hlt (Nat.lt_asymm (hnew_lt (h.wset_committed A y hA)))
      · simp only [hcy, ite_false] at hcw
        obtain ⟨hwy, hnew⟩ := h.cache_ok c' y w hcw
        have hwt' := hwne hwy
        refine ⟨by rw [hw hwt']; exact hwy, fun A hA hlt => ?_⟩
        rcases hwc hA with ⟨rfl, hWy⟩ | ⟨hAt, hA⟩
        · exact hchan_new fun hcc => hcy ⟨hcc, hWy⟩
        · rw [hv hwt', hv hAt] at hlt; exact hchan_old (hnew A hA hlt)
    reads_ok := by
      intro c' t' x w ht' hrs
      obtain ⟨hcc, ht''⟩ := hrun' c' t' ht'
      obtain ⟨hwx, hnew⟩ := h.reads_ok c' t' x w ht'' hrs
      have hwt' := hwne hwx
      refine ⟨by rw [hw hwt']; exact hwx, fun A hA hlt => ?_⟩
      rcases hwc hA with ⟨rfl, -⟩ | ⟨hAt, hA⟩
      · exact hchan_new hcc
      · rw [hv hwt', hv hAt] at hlt; exact hchan_old (hnew A hA hlt)
    chan_ok := by
      intro c' X B hB
      rw [hchan] at hB
      by_cases hcc : c' = c
      · simp only [hcc, ite_true] at hB
        subst hcc
        obtain ⟨hvB, hlt, hle⟩ := h.chan_ok c' X B hB
        refine ⟨Or.inl hvB, ?_, ?_⟩
        · rw [hi (hvalne hvB)]; exact hlt
        · rw [hi (hvalne hvB)]; exact Nat.le_succ_of_le hle
      · simp only [hcc, ite_false, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · obtain ⟨hvB, hlt, hle⟩ := h.chan_ok c' X B hB
          refine ⟨Or.inl hvB, ?_, ?_⟩
          · rw [hi (hvalne hvB)]; exact hlt
          · rw [hi (hvalne hvB)]; exact Nat.le_succ_of_le hle
        · refine ⟨Or.inr rfl, ?_, ?_⟩
          · rw [hit]; exact Nat.lt_succ_of_le (h.latest_le c' X)
          · rw [hit]; exact Nat.le_refl _
    chan_sorted := by
      intro c' X
      have hold : (s.chan c' X).Pairwise
          (fun a b => (s.commit c t tsv m W).its a < (s.commit c t tsv m W).its b) :=
        pairwise_imp_mem (fun a b ha hb hab => by
          rw [hi (hvalne (h.chan_ok c' X a ha).1), hi (hvalne (h.chan_ok c' X b hb).1)]
          exact hab) (h.chan_sorted c' X)
      rw [hchan]
      by_cases hcc : c' = c
      · simp only [hcc, ite_true]; subst hcc; exact hold
      · simp only [hcc, ite_false]
        refine List.pairwise_append.mpr ⟨hold, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb
        subst hb
        rw [hi (hvalne (h.chan_ok c' X a ha).1), hit]
        exact Nat.lt_succ_of_le (h.chan_ok c' X a ha).2.2
    latest_le := fun c' X => Nat.le_succ_of_le (h.latest_le c' X)
    its_zero := (hi ht0).trans h.its_zero
    own := by
      intro u x hu hwx
      rcases hwc hwx with ⟨rfl, hWx⟩ | ⟨hut, hwx⟩
      · rw [hit, hmt]; exact hm3 x hWx
      · rcases hval hu with hu | hu
        · rw [hi hut, hm hut]; exact h.own u x hu hwx
        · exact absurd hu hut
    ms_cur := by
      intro j x X hj
      change (s.commit c t tsv m W).ms j X ≤
        (s.commit c t tsv m W).ms (if W x then t else s.cur x) X
      by_cases hWx : W x
      · simp only [hWx, ite_true]
        rw [hmt]
        rcases hwc hj with ⟨rfl, -⟩ | ⟨hjt, hj⟩
        · rw [hmt]; exact Nat.le_refl _
        · rw [hm hjt]; exact Nat.le_trans (h.ms_cur j x X hj) (hm2 x hWx X)
      · simp only [hWx, ite_false]
        rcases hwc hj with ⟨-, hWx'⟩ | ⟨hjt, hj⟩
        · exact absurd hWx' hWx
        · rw [hm hjt, hm (hwne (h.cur_ok x).1)]; exact h.ms_cur j x X hj
    ww_ms := by
      intro u j x X hu hj hlt
      rcases hwc hu with ⟨rfl, hWx⟩ | ⟨hut, hu⟩ <;> rcases hwc hj with ⟨ej, -⟩ | ⟨hjt, hj⟩
      · rw [ej]; exact Nat.le_refl _
      · rw [hmt, hm hjt]; exact Nat.le_trans (h.ms_cur j x X hj) (hm2 x hWx X)
      · rw [ej] at hlt; exact absurd hlt (Nat.lt_asymm (hnew_lt (h.wset_committed u x hu)))
      · rw [hv hut, hv hjt] at hlt
        rw [hm hut, hm hjt]; exact h.ww_ms u j x X hu hj hlt
    wr_ms := by
      intro u x j X hrs
      have hjt := hrsne hrs
      rw [hm hjt]
      by_cases hut : u = t
      · subst hut; rw [hrt] at hrs; rw [hmt]
        exact Nat.le_trans (h.req_ms c u x j X hrun hrs) (hm1 X)
      · rw [hr hut] at hrs; rw [hm hut]; exact h.wr_ms u x j X hrs
    req_ms := by
      intro c' t' x w X ht' hrs
      obtain ⟨-, ht''⟩ := hrun' c' t' ht'
      rw [hm (hwne (h.reads_ok c' t' x w ht'' hrs).1)]
      exact h.req_ms c' t' x w X ht'' hrs
    loc_check := by
      intro q x w hq hrs
      have hqt : q ≠ t := fun e => hq (Or.inr e)
      have hq' : ¬ s.validated q := fun h' => hq (Or.inl h')
      rw [hr hqt] at hrs
      rw [hm hqt]; exact h.loc_check q x w hq' hrs
    loc_coh := by
      intro q y k B hq hrs hB hkB
      have hqt : q ≠ t := fun e => hq (Or.inr e)
      have hq' : ¬ s.validated q := fun h' => hq (Or.inl h')
      have hkt := hrsne hrs
      rw [hr hqt] at hrs
      rcases hwc hB with ⟨rfl, -⟩ | ⟨hBt, hB⟩
      · rw [hit]; exact Nat.lt_succ_of_le (h.latq_le q (srv y))
      · rw [hv hkt, hv hBt] at hkB
        rw [hi hBt]; exact h.loc_coh q y k B hq' hrs hB hkB
    latq_le := fun q X => Nat.le_succ_of_le (h.latq_le q X) }

/-- **Every reachable state satisfies the invariant.** -/
theorem Reachable.inv {s : St C S O} (h : Reachable srv s) : Inv srv s := by
  induction h with
  | init => exact inv_init
  | step _ hst ih =>
    cases hst with
    | begin c hc => exact ih.begin hc
    | fetch c x => exact ih.fetch c x
    | evict c x => exact ih.evict c x
    | read c t x w ht hw => exact ih.read ht hw
    | abort c => exact ih.abort c
    | commit c t tsv m W ht hts hinv hlater hm1 hm2 hm3 =>
      exact ih.commit ht hts hinv hlater hm1 hm2 hm3
    | commitLocal c t tsv ht hts hchk => exact ih.commitLocal ht hts hchk
    | deliver c X A rest hch => exact ih.deliver hch

/-! ## The history of a state -/

/-- The committed part of a state, as an Adya history: `0` and the log, one version per object
written, the reads recorded at commit, and the version order of commit positions. -/
noncomputable def hist (s : St C S O) (h : Inv srv s) : History Nat O where
  txns := 0 :: s.log
  nw t x := if s.wset t x then 1 else 0
  rd t x w k := s.rset t x w ∧ k = 0
  pos _ t := s.vpos t
  rd_valid := by
    rintro t x w k ⟨hr, rfl⟩
    simp [(h.rset_ok t x w hr).2.2.1]
  pos_inj := by
    intro x a b ha _ hb _ hab
    exact h.vpos_inj a b (List.mem_cons.mp ha) (List.mem_cons.mp hb) hab

variable {h : Inv srv s}

theorem hist_committed {t : Nat} : (hist s h).Committed t ↔ s.Committed t := List.mem_cons

theorem hist_installs {t : Nat} {x : O} : (hist s h).Installs t x ↔ s.wset t x := by
  constructor
  · rintro ⟨-, hn⟩
    by_cases hw : s.wset t x
    · exact hw
    · simp [hist, hw] at hn
  · intro hw
    exact ⟨hist_committed.mpr (h.wset_committed t x hw), by simp [hist, hw]⟩

theorem hist_final {t : Nat} {x : O} (hw : s.wset t x) : (hist s h).final t x = 0 := by
  simp [History.final, hist, hw]

theorem hist_vo {x : O} {a b : Nat} :
    (hist s h).VO x a b ↔ s.wset a x ∧ s.wset b x ∧ s.vpos a < s.vpos b :=
  ⟨fun ⟨ha, hb, hlt⟩ => ⟨hist_installs.mp ha, hist_installs.mp hb, hlt⟩,
   fun ⟨ha, hb, hlt⟩ => ⟨hist_installs.mpr ha, hist_installs.mpr hb, hlt⟩⟩

/-- The levels: validated transactions (and `0`) at PL-3, read-only local commits at PL-2. -/
noncomputable def lvOf (s : St C S O) (t : Nat) : Level :=
  if t = 0 ∨ s.validated t then .pl3 else .pl2

/-- **The reachable histories come with a CLOCC run.** `lv` may put at PL-3 only transactions
that were validated. -/
noncomputable def cloccRun (h : Inv srv s) (lv : Nat → Level)
    (hlv : ∀ t, s.Committed t → lv t = .pl3 → t = 0 ∨ s.validated t) : CLOCCRun (hist s h) lv where
  vpos := s.vpos
  ts := s.ts
  vpos_inj a b ha hb := h.vpos_inj a b (hist_committed.mp ha) (hist_committed.mp hb)
  ts_inj a b ha hb := h.ts_inj a b (hist_committed.mp ha) (hist_committed.mp hb)
  vo_vpos _ _ _ hvo := hvo.2.2
  reads_committed := by
    rintro r x w k - ⟨hrs, rfl⟩ -
    obtain ⟨-, -, hwx, hlt⟩ := h.rset_ok r x w hrs
    exact ⟨hist_installs.mpr hwx, (hist_final hwx).symm, hlt⟩
  version_check := by
    rintro t u x w k ht hl hu hlt - ⟨hrs, rfl⟩ -
    rcases hlv t (hist_committed.mp ht) hl with h0 | hval
    · exact absurd h0 (h.rset_ok t x w hrs).2.1
    · have hle := h.vc t x w u hval hrs (hist_installs.mp hu) hlt
      have hwx := (h.rset_ok t x w hrs).2.2.1
      rcases Nat.lt_or_eq_of_le hle with hlt' | heq
      · exact Or.inr (hist_vo.mpr ⟨hist_installs.mp hu, hwx, hlt'⟩)
      · exact Or.inl (h.vpos_inj u w (h.wset_committed u x (hist_installs.mp hu))
          (h.wset_committed w x hwx) heq)
  later_rw := by
    rintro t u x w k ht hl hu hlt hts ⟨hrs, rfl⟩
    rcases hlv t (hist_committed.mp ht) hl with h0 | hval
    · exact absurd h0 (h.rset_ok t x w hrs).2.1
    · exact h.lr t x w u hval hrs (hist_installs.mp hu) hlt hts
  later_wr := by
    rintro t u x w k - hl ht hlt hts ⟨hrs, rfl⟩
    rcases hlv u (h.rset_ok u x w hrs).1 hl with h0 | hval
    · exact absurd h0 (h.rset_ok u x w hrs).2.1
    · exact h.lw t x u w (hist_installs.mp ht) hval hlt hts hrs

/-- **Reachable histories are mixing-correct**, validated transactions at PL-3 and local
read-only commits at PL-2. -/
theorem reachable_mixingCorrect (hr : Reachable srv s) :
    (hist s hr.inv).MixingCorrect (lvOf s) :=
  (cloccRun hr.inv (lvOf s) fun t _ hl => by
    unfold lvOf at hl
    by_cases hc : t = 0 ∨ s.validated t
    · exact hc
    · simp only [hc, ite_false] at hl; exact Level.noConfusion hl).mixingCorrect

/-- **When every transaction is validated, reachable histories are PL-3.** -/
theorem reachable_PL3 (hr : Reachable srv s) (hall : ∀ t, s.Committed t → t = 0 ∨ s.validated t) :
    (hist s hr.inv).PL3 :=
  (cloccRun hr.inv (fun _ => .pl3) fun t ht _ => hall t ht).PL3

/-- **A read-only transaction committed at its client passed a multistamp check.** -/
noncomputable def multistampRun (h : Inv srv s) {q : Nat} (hq : s.Committed q)
    (hloc : ¬ s.validated q) (hq0 : q ≠ 0) : MultistampRun (hist s h) srv q where
  its t _ := s.its t
  ms := s.ms
  req := s.ms q
  latest := s.latq q
  q_committed := hist_committed.mpr hq
  q_readOnly x := by
    have : ¬ s.wset q x := fun hw => by
      rcases h.local_ro q x hw with h0 | hv
      · exact hq0 h0
      · exact hloc hv
    simp [hist, this]
  cover := by
    refine cover_of_merge (H := hist s h) (srv := srv) (its := fun t _ => s.its t) (ms := s.ms)
      (fun A x hA => ?_) (fun j t X hjt => ?_)
    · have hw := hist_installs.mp hA
      rcases h.local_ro A x hw with rfl | hv
      · show s.its 0 ≤ _; rw [h.its_zero]; exact Nat.zero_le _
      · exact h.own A x hv hw
    · rcases hjt with ⟨-, x, hn⟩ | ⟨-, -, x, -, hrd⟩
      · obtain ⟨hj, ht, hlt⟩ := hist_vo.mp hn.1
        exact h.ww_ms t j x X ht hj hlt
      · exact h.wr_ms t x j X hrd.1
  req_dom x w hrd X := h.wr_ms q x w X hrd.2.1
  check x w k hrd := h.loc_check q x w hloc hrd.1
  coherent y k A hrd hvo hle := by
    obtain ⟨-, hA, hlt⟩ := hist_vo.mp hvo
    have := h.loc_coh q y k A hloc hrd.2.1 hA hlt
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le this hle)

/-- **Read-only transactions committed at their clients get PL-2+**: none is the source of a
G-single cycle. -/
theorem reachable_localPL2plus (hr : Reachable srv s) {q : Nat} (hq : s.Committed q)
    (hloc : ¬ s.validated q) (hq0 : q ≠ 0) :
    ¬ ∃ u, (hist s hr.inv).RW q u ∧ Star (hist s hr.inv).Dep u q :=
  (multistampRun hr.inv hq hloc hq0).noGSingle

/-! ## The model is not vacuous

Two clients (`false`, `true`), one server, one object. `T1` starts at `false`, `T2` at `true`;
`T2` reads `x0`; `T1` writes `x1` and is validated; then `T2` commits at its client — its
invalidation for `x` is still in flight, so `LATEST` has not passed `REQ` — and it is serialized
before `T1` (`T2 →rw T1`). -/

noncomputable def ex1 : St Bool Unit Unit := ((init.begin false).begin true)
noncomputable def ex2 : St Bool Unit Unit := (ex1.fetch true ()).read true 2 () 0
noncomputable def ex3 : St Bool Unit Unit := ex2.commit false 1 1 (fun _ => 1) (fun _ => True)
noncomputable def ex4 : St Bool Unit Unit := ex3.commitLocal true 2 5

theorem ex4_reachable : Reachable (fun _ : Unit => ()) ex4 := by
  have r1 : Reachable (fun _ : Unit => ()) (init.begin false : St Bool Unit Unit) :=
    .step .init (.begin _ _ (by simp [init]))
  have r2 : Reachable (fun _ : Unit => ()) ex1 :=
    .step r1 (.begin _ _ (by simp [St.begin, init]))
  have r3 : Reachable (fun _ : Unit => ()) (ex1.fetch true ()) := .step r2 (.fetch _ _ _)
  have r4 : Reachable (fun _ : Unit => ()) ex2 :=
    .step r3 (.read _ _ _ _ _ (by simp [ex1, St.fetch, St.begin, init])
      (by simp [ex1, St.fetch, St.begin, init]))
  have r5 : Reachable (fun _ : Unit => ()) ex3 := by
    refine .step r4 (.commit _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp [ex2, ex1, St.read, St.fetch, St.begin, init]
    · intro u hu
      have : u = 0 := by
        rcases hu with hu | hu
        · exact hu
        · simp [ex2, ex1, St.read, St.fetch, St.begin, init] at hu
      subst this; simp [ex2, ex1, St.read, St.fetch, St.begin, init]
    · intro x w hr
      simp [ex2, ex1, St.read, St.fetch, St.begin, init] at hr
    · intro u hu
      simp [ex2, ex1, St.read, St.fetch, St.begin, init] at hu
    · intro X; simp [ex2, ex1, St.read, St.fetch, St.begin, init]
    · intro x _ X; simp [ex2, ex1, St.read, St.fetch, St.begin, init]
    · intro x _; simp [ex2, ex1, St.read, St.fetch, St.begin, init]
  refine .step r5 (.commitLocal _ _ _ _ ?_ ?_ ?_)
  · simp [ex3, ex2, ex1, St.commit, St.read, St.fetch, St.begin, init]
  · intro u hu
    have : u = 0 ∨ u = 1 := by
      rcases hu with hu | hu
      · exact Or.inl hu
      · simp [ex3, ex2, ex1, St.commit, St.read, St.fetch, St.begin, init] at hu
        exact Or.inr hu
    rcases this with rfl | rfl <;> simp [ex3, ex2, ex1, St.commit, St.read, St.fetch, St.begin, init]
  · intro x w _
    simp [ex3, ex2, ex1, St.commit, St.read, St.fetch, St.begin, init]

theorem ex4_validated : ex4.validated 1 ∧ ¬ ex4.validated 2 ∧ ex4.Committed 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ex4, ex3, St.commitLocal, St.commit]
  · simp [ex4, ex3, ex2, ex1, St.commitLocal, St.commit, St.read, St.fetch, St.begin, init]
  · simp [St.Committed, ex4, ex3, St.commitLocal, St.commit]

/-- In the history of `ex4`, `T2` anti-depends on `T1`: it read `x0`, and `T1` installed `x1`. -/
theorem ex4_rw : (hist ex4 ex4_reachable.inv).RW 2 1 := by
  have hw : ∀ c, ex4.wset c () ↔ c = 0 ∨ c = 1 := by
    intro c
    by_cases hc : c = 1
    · subst hc; simp [ex4, ex3, St.commitLocal, St.commit]
    · simp [ex4, ex3, ex2, ex1, St.commitLocal, St.commit, St.read, St.fetch, St.begin, init, hc]
  have hv0 : ex4.vpos 0 = 0 := by
    simp [ex4, ex3, ex2, ex1, St.commitLocal, St.commit, St.read, St.fetch, St.begin, init]
  have hv1 : ex4.vpos 1 = 1 := by
    simp [ex4, ex3, ex2, ex1, St.commitLocal, St.commit, St.read, St.fetch, St.begin, init]
  refine ⟨by decide, hist_committed.mpr ex4_validated.2.2, (), 0, ⟨hist_installs.mpr
    ((hw 0).mpr (Or.inl rfl)), ?_, ?_⟩, hist_vo.mpr ⟨(hw 0).mpr (Or.inl rfl), (hw 1).mpr (Or.inr rfl),
      by rw [hv0, hv1]; exact Nat.zero_lt_one⟩, ?_⟩
  · show ex4.rset 2 () 0
    simp [ex4, ex3, ex2, ex1, St.commitLocal, St.commit, St.read, St.fetch, St.begin, init]
  · exact hist_final ((hw 0).mpr (Or.inl rfl))
  · intro c hc ⟨h₁, h₂⟩
    have hc' := (hw c).mp (hist_installs.mp hc)
    change ex4.vpos 0 < ex4.vpos c at h₁
    change ex4.vpos c < ex4.vpos 1 at h₂
    rcases hc' with rfl | rfl
    · exact Nat.lt_irrefl _ h₁
    · exact Nat.lt_irrefl _ h₂

/-- Both kinds of commit happen in a reachable state, and the theorems apply to it. -/
theorem ex4_nonvacuous :
    (hist ex4 ex4_reachable.inv).MixingCorrect (lvOf ex4) ∧ ex4.validated 1 ∧
      ¬ ex4.validated 2 ∧ (hist ex4 ex4_reachable.inv).RW 2 1 ∧
      ¬ ∃ u, (hist ex4 ex4_reachable.inv).RW 2 u ∧ Star (hist ex4 ex4_reachable.inv).Dep u 2 :=
  ⟨reachable_mixingCorrect ex4_reachable, ex4_validated.1, ex4_validated.2.1, ex4_rw,
    reachable_localPL2plus ex4_reachable ex4_validated.2.2 ex4_validated.2.1 (by decide)⟩

end Thor

end Adya
