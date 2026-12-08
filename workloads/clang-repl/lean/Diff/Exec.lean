import Diff.Value
import Diff.SimpAttr

namespace Diff.Sim
open Cpp Gen

/-- An equation simp is to use as a rewrite with a proof, not as a definitional step: the
kernel then checks each step by its proof instead of re-deriving it by unfolding. -/
theorem nrfl {α} {a b : α} (h : a = b) : a = b := h

theorem ite_t {c : Prop} [Decidable c] {α} (h : c) (t e : α) : (if c then t else e) = t := by simp [h]
theorem ite_f {c : Prop} [Decidable c] {α} (h : ¬ c) (t e : α) : (if c then t else e) = e := by simp [h]

@[simp] theorem exec_pure {α} (a : α) (w : World) : exec (pure a : M α) w = (.ok a, w) := nrfl rfl

theorem exec_bind {α β} (x : M α) (f : α → M β) (w : World) :
    exec (x >>= f) w = (match exec x w with
      | (.ok a, w') => exec (f a) w'
      | (.error e, w') => (.error e, w')) := by
  simp only [exec, bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.run, StateT.bind]
  rcases h : x w with ⟨r, w'⟩
  cases r <;> rfl

theorem exec_map {α β} (f : α → β) (x : M α) (w : World) :
    exec (f <$> x) w = (match exec x w with
      | (.ok a, w') => (.ok (f a), w')
      | (.error e, w') => (.error e, w')) := by
  simp only [exec, Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk, StateT.run, bind, StateT.bind,
    StateT.map]
  rcases h : x w with ⟨r, w'⟩
  cases r <;> rfl

@[simp] theorem exec_throw {α} (e : Sig) (w : World) : exec (throw e : M α) w = (.error e, w) := nrfl rfl
@[simp] theorem exec_get (w : World) : exec (get : M World) w = (.ok w, w) := nrfl rfl
@[simp] theorem exec_set (w w' : World) : exec (set w' : M PUnit) w = (.ok ⟨⟩, w') := nrfl rfl
@[simp] theorem exec_modify (f : World → World) (w : World) : exec (modify f : M PUnit) w = (.ok ⟨⟩, f w) := nrfl rfl

/-! Continuations: the rest of a computation, waiting for the result of its first part. Simp
reduces them only once that result is known, so it does not keep retrying a `match` on it. -/

/-- After a bind. -/
def kBind {α β} (r : Except Sig α × World) (k : α → World → Except Sig β × World) : Except Sig β × World :=
  match r with
  | (.ok a, w') => k a w'
  | (.error e, w') => (.error e, w')

/-- After a `try`. -/
def kTry {α} (r : Except Sig α × World) (h : Sig → World → Except Sig α × World) : Except Sig α × World :=
  match r with
  | (.ok a, w') => (.ok a, w')
  | (.error e, w') => h e w'

@[sx] theorem kBind_ok {α β} (a : α) (w : World) (k : α → World → Except Sig β × World) :
    kBind (.ok a, w) k = k a w := nrfl rfl
@[sx] theorem kBind_err {α β} (e : Sig) (w : World) (k : α → World → Except Sig β × World) :
    kBind (.error e, w) k = (.error e, w) := nrfl rfl
@[sx] theorem kTry_ok {α} (a : α) (w : World) (h : Sig → World → Except Sig α × World) :
    kTry (.ok a, w) h = (.ok a, w) := nrfl rfl
@[sx] theorem kTry_err {α} (e : Sig) (w : World) (h : Sig → World → Except Sig α × World) :
    kTry (.error e, w) h = h e w := nrfl rfl

/-- Simp works on the first part only; the continuation is simplified once it runs. -/
theorem kBind_congr {α β} (r r' : Except Sig α × World) (h : r = r') (k : α → World → Except Sig β × World) :
    kBind r k = kBind r' k := by rw [h]

theorem kTry_congr {α} (r r' : Except Sig α × World) (h : r = r') (k : Sig → World → Except Sig α × World) :
    kTry r k = kTry r' k := by rw [h]

/-- A branch: taken once its condition is decided, the other never simplified. -/
def kIte {α} (c : Bool) (x y : Unit → Except Sig α × World) : Except Sig α × World := if c then x () else y ()

theorem kIte_congr {α} (c c' : Bool) (h : c = c') (x y : Unit → Except Sig α × World) :
    kIte c x y = kIte c' x y := by rw [h]

theorem kIte_pos {α} (c : Bool) (h : c = true) (x y : Unit → Except Sig α × World) : kIte c x y = x () := by
  subst h; rfl
theorem kIte_neg {α} (c : Bool) (h : c = false) (x y : Unit → Except Sig α × World) : kIte c x y = y () := by
  subst h; rfl

@[sx] theorem kIte_true {α} (x y : Unit → Except Sig α × World) : kIte true x y = x () := nrfl rfl
@[sx] theorem kIte_false {α} (x y : Unit → Except Sig α × World) : kIte false x y = y () := nrfl rfl

@[sx] theorem exec_ite {α} (c : Prop) [Decidable c] (x y : M α) (w : World) :
    exec (if c then x else y) w = kIte (decide c) (fun _ => exec x w) (fun _ => exec y w) := by
  unfold kIte; by_cases h : c <;> simp [h]

@[sx] theorem exec_bind' {α β} (x : M α) (f : α → M β) (w : World) :
    exec (x >>= f) w = kBind (exec x w) (fun a w' => exec (f a) w') := by
  rw [exec_bind]; rfl

@[sx] theorem exec_map' {α β} (f : α → β) (x : M α) (w : World) :
    exec (f <$> x) w = kBind (exec x w) (fun a w' => (.ok (f a), w')) := by
  rw [exec_map]; rfl

theorem exec_tryCatch {α} (x : M α) (h : Sig → M α) (w : World) :
    exec (tryCatch x h) w = (match exec x w with
      | (.ok a, w') => (.ok a, w')
      | (.error e, w') => exec (h e) w') := by
  simp only [exec, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.run,
    ExceptT.mk, StateT.run, bind, StateT.bind]
  rcases h : x w with ⟨r, w'⟩
  cases r
  · rfl
  · rfl

@[sx] theorem exec_tryCatch' {α} (x : M α) (h : Sig → M α) (w : World) :
    exec (tryCatch x h) w = kTry (exec x w) (fun e w' => exec (h e) w') := by
  rw [exec_tryCatch]; rfl

/-- After a block statement's body: free its locals, unless a fault or fuel stops everything. -/
def kScope {α} (d : String → Val → M Unit) (r : Except Sig α × World) : Except Sig α × World :=
  match r with
  | (.error (.fault m), w1) => (.error (.fault m), { w1 with scopes := w1.scopes.tail })
  | (.error .fuel, w1) => (.error .fuel, { w1 with scopes := w1.scopes.tail })
  | (res, w1) => kBind (exec (runCleanups d (w1.scopes.headD [])) { w1 with scopes := w1.scopes.tail })
      (fun _ w3 => match res with
        | .ok a => (.ok a, w3)
        | .error e => (.error e, w3))

theorem kScope_congr {α} (d : String → Val → M Unit) (r r' : Except Sig α × World) (h : r = r') :
    kScope d r = kScope d r' := by rw [h]

theorem exec_scope {α} (d : String → Val → M Unit) (b : M α) (w : World) :
    exec (scope d b) w = kScope d (exec b { w with scopes := [] :: w.scopes }) := by
  unfold scope kScope
  simp only [exec_bind, exec_modify, exec_tryCatch, exec_get, exec_pure, exec_throw]
  rcases exec b { w with scopes := [] :: w.scopes } with ⟨r, w1⟩
  have key : ∀ (q : Except Sig Unit × World) (res : Except Sig α),
      (match q with
        | (.ok _, w') => exec (match res with | .ok a => pure a | .error e => throw e) w'
        | (.error e, w') => (.error e, w')) =
      kBind q (fun _ w3 => match res with | .ok a => (.ok a, w3) | .error e => (.error e, w3)) := by
    intro q res
    rcases q with ⟨r2, w2⟩
    cases r2 <;> cases res <;> rfl
  cases r with
  | ok a => dsimp only; rw [exec_bind]; unfold kBind; split <;> simp_all
  | error e =>
    cases e <;> dsimp only <;> first | rfl | (rw [exec_bind]; unfold kBind; split <;> simp_all [exec_throw])

@[sx] theorem kScope_ok {α} (d : String → Val → M Unit) (a : α) (w1 : World) :
    kScope d (.ok a, w1) = kBind (exec (runCleanups d (w1.scopes.headD [])) { w1 with scopes := w1.scopes.tail })
      (fun _ w3 => (.ok a, w3)) := nrfl rfl
@[sx] theorem kScope_ret {α} (d : String → Val → M Unit) (v : Val) (w1 : World) :
    kScope (α := α) d (.error (.ret v), w1) =
      kBind (exec (runCleanups d (w1.scopes.headD [])) { w1 with scopes := w1.scopes.tail })
        (fun _ w3 => (.error (.ret v), w3)) := nrfl rfl
@[sx] theorem kScope_fault {α} (d : String → Val → M Unit) (m : String) (w1 : World) :
    kScope (α := α) d (.error (.fault m), w1) = (.error (.fault m), { w1 with scopes := w1.scopes.tail }) := nrfl rfl
@[sx] theorem kScope_fuel {α} (d : String → Val → M Unit) (w1 : World) :
    kScope (α := α) d (.error .fuel, w1) = (.error .fuel, { w1 with scopes := w1.scopes.tail }) := nrfl rfl

/-- After a function body: a `return` is its result. -/
def kBody (r : Except Sig Unit × World) : Except Sig Val × World :=
  match r with
  | (.ok _, w') => (.ok .unit, w')
  | (.error (.ret v), w') => (.ok v, w')
  | (.error e, w') => (.error e, w')

theorem kBody_congr (r r' : Except Sig Unit × World) (h : r = r') : kBody r = kBody r' := by rw [h]

theorem exec_body (b : M Unit) (w : World) : exec (Cpp.body b) w = kBody (exec b w) := by
  unfold Cpp.body kBody
  simp only [exec_tryCatch, exec_bind, exec_pure]
  rcases exec b w with ⟨r, w1⟩
  cases r with
  | ok a => rfl
  | error e => cases e <;> rfl

@[sx] theorem kBody_ok (u : Unit) (w : World) : kBody (.ok u, w) = (.ok .unit, w) := nrfl rfl
@[sx] theorem kBody_ret (v : Val) (w : World) : kBody (.error (.ret v), w) = (.ok v, w) := nrfl rfl
@[sx] theorem kBody_fault (m : String) (w : World) : kBody (.error (.fault m), w) = (.error (.fault m), w) := nrfl rfl
@[sx] theorem kBody_fuel (w : World) : kBody (.error .fuel, w) = (.error .fuel, w) := nrfl rfl

/-- After a full expression: free its temporaries. -/
def kFull {α} (d : String → Val → M Unit) (r : Except Sig α × World) : Except Sig α × World :=
  match r with
  | (.ok a, w1) => kBind (exec (runCleanups d (w1.temps.headD [])) { w1 with temps := w1.temps.tail })
      (fun _ w3 => (.ok a, w3))
  | (.error e, w1) => (.error e, w1)

theorem kFull_congr {α} (d : String → Val → M Unit) (r r' : Except Sig α × World) (h : r = r') :
    kFull d r = kFull d r' := by rw [h]

theorem exec_fullExpr {α} (d : String → Val → M Unit) (b : M α) (w : World) :
    exec (fullExpr d b) w = kFull d (exec b { w with temps := [] :: w.temps }) := by
  unfold fullExpr kFull
  simp only [exec_bind, exec_modify, exec_get, exec_pure]
  rcases exec b { w with temps := [] :: w.temps } with ⟨r, w1⟩
  cases r with
  | ok a =>
    dsimp only
    unfold kBind
    rcases exec (runCleanups d (w1.temps.headD [])) { w1 with temps := w1.temps.tail } with ⟨r2, w2⟩
    cases r2 <;> rfl
  | error e => rfl

@[sx] theorem kFull_ok {α} (d : String → Val → M Unit) (a : α) (w1 : World) :
    kFull d (.ok a, w1) = kBind (exec (runCleanups d (w1.temps.headD [])) { w1 with temps := w1.temps.tail })
      (fun _ w3 => (.ok a, w3)) := nrfl rfl
@[sx] theorem kFull_err {α} (d : String → Val → M Unit) (e : Sig) (w1 : World) :
    kFull (α := α) d (.error e, w1) = (.error e, w1) := nrfl rfl

@[sx] theorem exec_runCleanups_nil (d : String → Val → M Unit) (w : World) :
    exec (runCleanups d []) w = (.ok ⟨⟩, w) := nrfl rfl

@[sx] theorem exec_runCleanups_free (d : String → Val → M Unit) (p : Val) (cs : List Cleanup) (w : World) :
    exec (runCleanups d ({ obj := p, free := true } :: cs)) w =
      kBind (exec (free p) w) (fun _ w' => exec (runCleanups d cs) w') := by
  show exec (do free p; runCleanups d cs) w = _
  rw [exec_bind]; rfl


/-- Simp never looks inside a program: it rewrites the world, and the program only through the
`exec_*` lemmas, which take it apart one statement at a time. -/
theorem exec_congr {α} (x : M α) (w w' : World) (h : w = w') : exec x w = exec x w' := by rw [h]

@[sx] theorem exec_param (v : Val) (t : Ty) (what : String) (w : World) :
    exec (param v t what) w =
      exec (do let p ← alloc t.size what; store p t v; pushCleanup { obj := p, free := true }; pure p) w := nrfl rfl

@[sx] theorem exec_local (n : Nat) (what : String) (w : World) :
    exec («local» n what) w = exec (do let p ← alloc n what; pushCleanup { obj := p, free := true }; pure p) w := nrfl rfl

@[sx] theorem exec_temp (n : Nat) (e : Bool) (w : World) :
    exec (temp n e) w = exec (do
      let p ← alloc n "temporary"
      if e then pushCleanup { obj := p, free := true } else pushTemp { obj := p, free := true }
      pure p) w := nrfl rfl

theorem exec_pushCleanup (c : Cleanup) (w : World) (h : w.scopes ≠ []) :
    exec (pushCleanup c) w = (.ok ⟨⟩, { w with scopes := (c :: w.scopes.headD []) :: w.scopes.tail }) := by
  simp only [pushCleanup, exec_modify]
  cases hs : w.scopes with
  | nil => exact absurd hs h
  | cons f fs => simp [hs]

theorem exec_pushTemp (c : Cleanup) (w : World) (h : w.temps ≠ []) :
    exec (pushTemp c) w = (.ok ⟨⟩, { w with temps := (c :: w.temps.headD []) :: w.temps.tail }) := by
  simp only [pushTemp, exec_modify]
  cases hs : w.temps with
  | nil => exact absurd hs h
  | cons f fs => simp [hs]

@[sx] theorem exec_newBlock (n : Nat) (what : String) (w : World) : exec (newBlock n what) w = exec (alloc n what) w := nrfl rfl
@[sx] theorem exec_deleteBlock (p : Val) (w : World) : exec (deleteBlock p) w = exec (free p) w := nrfl rfl
@[sx] theorem exec_callPtr (call : Fn → List Val → M Val) (n : String) (args : List Val) (w : World) :
    exec (callPtr call (.fn n) args) w = exec (call (Fn.ofName n) args) w := nrfl rfl

/-! ## Cells -/

/-- `setCells`' update of a block's cells. -/
def setMany : Array Cell → Nat → List Cell → Array Cell
  | a, _, [] => a
  | a, o, c :: cs => setMany (a.set! o c) (o + 1) cs

theorem foldl_set_eq (cs : List Cell) (a : Array Cell) (off k : Nat) :
    (cs.zipIdx k).foldl (fun a (p : Cell × Nat) => a.set! (off + p.2) p.1) a = setMany a (off + k) cs := by
  induction cs generalizing a k with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, setMany]
    rw [ih]
    congr 1 <;> omega

@[simp] theorem size_setMany (a : Array Cell) (o : Nat) (cs : List Cell) : (setMany a o cs).size = a.size := by
  induction cs generalizing a o with
  | nil => rfl
  | cons c cs ih => simp [setMany, ih, Array.set!]

theorem getElem?_setMany (a : Array Cell) (o : Nat) (cs : List Cell) (j : Nat) :
    (setMany a o cs)[j]? = if o ≤ j ∧ j < o + cs.length ∧ j < a.size then cs[j - o]? else a[j]? := by
  induction cs generalizing a o with
  | nil => simp [setMany]; intros; omega
  | cons c cs ih =>
    simp only [setMany, ih, Array.set!, Array.size_setIfInBounds, Array.getElem?_setIfInBounds, List.length_cons]
    by_cases h1 : o + 1 ≤ j ∧ j < o + 1 + cs.length ∧ j < a.size
    · rw [ite_t h1, ite_t (by omega)]
      have : j - o = (j - (o + 1)) + 1 := by omega
      rw [this, List.getElem?_cons_succ]
    · rw [ite_f h1]
      by_cases h2 : o = j
      · subst h2
        by_cases h3 : o < a.size <;> simp [h3]
      · rw [ite_f h2]
        have : ¬ (o ≤ j ∧ j < o + (cs.length + 1) ∧ j < a.size) := by omega
        rw [ite_f this]

/-- The `n` cells from `o`. -/
def cellsAt (a : Array Cell) (o n : Nat) : List Cell := (a.extract o (o + n)).toList

theorem cellsAt_length (a : Array Cell) (o n : Nat) (h : o + n ≤ a.size) : (cellsAt a o n).length = n := by
  simp [cellsAt]; omega

theorem getElem?_cellsAt (a : Array Cell) (o n i : Nat) :
    (cellsAt a o n)[i]? = if i < n ∧ o + i < a.size then a[o + i]? else none := by
  simp only [cellsAt, Array.getElem?_toList, Array.getElem?_extract]
  by_cases h : i < n ∧ o + i < a.size
  · rw [ite_t (by omega), ite_t h]
  · rw [ite_f h]
    by_cases h' : i < min (o + n) a.size - o
    · omega
    · rw [ite_f h']

theorem cellsAt_eq (a : Array Cell) (o n : Nat) (L : List Cell) (h : o + n ≤ a.size) (hL : L.length = n)
    (hpt : ∀ i < n, a[o + i]? = L[i]?) : cellsAt a o n = L := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_cellsAt]
  by_cases hi : i < n
  · rw [ite_t ⟨hi, by omega⟩, hpt i hi]
  · rw [ite_f (by omega), List.getElem?_eq_none (by omega)]

theorem cellsAt_setMany_same (a : Array Cell) (o : Nat) (cs : List Cell) (h : o + cs.length ≤ a.size) :
    cellsAt (setMany a o cs) o cs.length = cs := by
  apply cellsAt_eq _ _ _ _ (by simp; omega) rfl
  intro i hi
  rw [getElem?_setMany, ite_t (by omega)]
  congr 1; omega

theorem cellsAt_setMany_disj (a : Array Cell) (o o' n : Nat) (cs : List Cell)
    (hd : o + n ≤ o' ∨ o' + cs.length ≤ o) :
    cellsAt (setMany a o' cs) o n = cellsAt a o n := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_cellsAt, getElem?_cellsAt, size_setMany]
  by_cases hi : i < n ∧ o + i < a.size
  · rw [ite_t hi, ite_t hi, getElem?_setMany, ite_f (by omega)]
  · rw [ite_f hi, ite_f hi]

/-! ## Integers as bytes -/

theorem bytesOf_succ (n : Nat) (v : Int) :
    bytesOf (n + 1) v = .byte (UInt8.ofNat (v % 256).toNat) :: bytesOf n (v / 256) := by
  simp only [bytesOf, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [Int.ediv_ediv_of_nonneg (by decide), show 8 * (i + 1) = 8 + 8 * i by omega, Int.pow_add]
    simp


theorem emod_mul_split (v M : Int) : v % (256 * M) = v % 256 + 256 * ((v / 256) % M) := by
  rw [Int.emod_def v (256 * M), Int.emod_def v 256, Int.emod_def (v / 256) M,
    ← Int.ediv_ediv_of_nonneg (by decide : (0:Int) ≤ 256)]
  generalize v / 256 = r
  generalize r / M = q
  rw [Int.mul_assoc]
  generalize M * q = P
  omega

theorem decode_cons_byte (x : UInt8) (cs : List Cell) :
    decode (.byte x :: cs) = (decode cs).map (fun a => (x.toNat : Int) + 256 * a) := by
  unfold decode
  simp only [List.foldr_cons]
  split
  · rename_i heq; simp_all
  · rename_i hne
    cases h : List.foldr (fun c acc => match c, acc with
      | .byte x, some a => some ((x.toNat : Int) + 256 * a) | _, _ => none) (some 0) cs
    · rfl
    · exfalso; exact hne _ _ rfl h

@[simp] theorem decode_bytesOf (n : Nat) (v : Int) (hv : 0 ≤ v) : decode (bytesOf n v) = some (v % 2 ^ (8 * n)) := by
  induction n generalizing v with
  | zero => simp [bytesOf, decode]
  | succ n ih =>
    rw [bytesOf_succ, decode_cons_byte, ih _ (Int.ediv_nonneg hv (by decide))]
    simp only [Option.map_some]
    congr 1
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, Int.pow_add, show (2:Int) ^ 8 = 256 by decide, emod_mul_split]
    have : ((UInt8.ofNat (v % 256).toNat).toNat : Int) = v % 256 := by
      simp; omega
    rw [this]


theorem wrap_unsigned (s : Nat) (x : Int) : wrap s false x = x % 2 ^ (8 * s) := by
  simp [wrap]

theorem wrap_small (s : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ (8 * s)) : wrap s false x = x := by
  rw [wrap_unsigned, Int.emod_eq_of_lt h0 h1]

/-- Discharging side conditions: arithmetic by `omega`, the rest by `simp` with the hypotheses. -/
syntax "sdisch0" : tactic
macro_rules
  | `(tactic| sdisch0) => `(tactic| first | omega | ((try dsimp only) <;> simp only [sx, sxd, *] <;> omega) | fail)

syntax "sdisch" : tactic
macro_rules
  | `(tactic| sdisch) => `(tactic| first | sdisch0 | ((try dsimp only) <;> simp (disch := sdisch0) only [sx, sxc, sxd, *] <;> omega) | fail)

/-! ## The world, block by block -/

/-- Block `b` of a heap (a dummy if there is none). -/
def blk (m : Array Block) (b : Nat) : Block := (m[b]?).getD default

theorem blk_of {m : Array Block} {b : Nat} {bl : Block} (h : m[b]? = some bl) : blk m b = bl := by
  simp [blk, h]

@[simp] theorem blk_push_lt (m : Array Block) (x : Block) (b : Nat) (h : b < m.size) :
    blk (m.push x) b = blk m b := by
  simp [blk, Array.getElem?_push, Nat.ne_of_lt h]

@[simp] theorem blk_push_eq (m : Array Block) (x : Block) (b : Nat) (h : b = m.size) : blk (m.push x) b = x := by
  subst h; simp [blk, Array.getElem?_push]

@[simp] theorem blk_set_same (m : Array Block) (x : Block) (b c : Nat) (hc : c = b) (h : b < m.size) :
    blk (m.set! c x) b = x := by
  subst hc; simp [blk, Array.set!, Array.getElem?_setIfInBounds, h]

@[simp] theorem blk_set_ne (m : Array Block) (x : Block) (b c : Nat) (h : c ≠ b) :
    blk (m.set! c x) b = blk m b := by
  simp [blk, Array.set!, Array.getElem?_setIfInBounds, h]

@[simp] theorem blk_setIf_same (m : Array Block) (x : Block) (b c : Nat) (hc : c = b) (h : b < m.size) :
    blk (m.setIfInBounds c x) b = x := blk_set_same m x b c hc h

@[simp] theorem blk_setIf_ne (m : Array Block) (x : Block) (b c : Nat) (h : c ≠ b) :
    blk (m.setIfInBounds c x) b = blk m b := blk_set_ne m x b c h

/-! ## The runtime's primitives -/

@[simp] theorem exec_ptrAdd (b : Nat) (off n : Int) (w : World) :
    exec (ptrAdd (.ptr b off) n) w = (.ok (.ptr b (off + n)), w) := nrfl rfl

@[simp] theorem exec_toInt (v : Int) (w : World) : exec (Val.toInt (.int v)) w = (.ok v, w) := nrfl rfl

@[simp] theorem exec_truthy_int (v : Int) (w : World) : exec (truthy (.int v)) w = (.ok (v != 0), w) := nrfl rfl

theorem exec_block (w : World) (b : Nat) (off : Int) (n : Nat) (why : String)
    (h0 : b ≠ 0) (hb : b < w.mem.size) (hl : (blk w.mem b).live = true) (ho : 0 ≤ off)
    (hs : off.toNat + n ≤ (blk w.mem b).cells.size) :
    exec (block (.ptr b off) n why) w = (.ok (b, off.toNat, blk w.mem b), w) := by
  have h' : w.mem[b]? = some (blk w.mem b) := by simp [blk, Array.getElem?_eq_getElem hb]
  unfold block
  simp only [beq_iff_eq, h0, ↓reduceIte, exec_bind, exec_get, h', hl, Bool.not_true, Bool.false_eq_true]
  have : ¬ (off < 0 ∨ off.toNat + n > (blk w.mem b).cells.size) := by omega
  simp [this]

@[simp] theorem length_bytesOf (n : Nat) (v : Int) : (bytesOf n v).length = n := by simp [bytesOf]

@[simp] theorem cellsAt_setMany_same' (a : Array Cell) (o n : Nat) (cs : List Cell) (hn : cs.length = n)
    (h : o + n ≤ a.size) : cellsAt (setMany a o cs) o n = cs := by
  subst hn; exact cellsAt_setMany_same a o cs h

/-- The cells a pointer-typed store writes. -/
def ptrCells (v : Val) : List Cell :=
  match v with
  | .ptr 0 off => bytesOf 8 off
  | .int n => bytesOf 8 n
  | _ => (List.range 8).map fun i => .frag v i 8

/-- What a pointer-typed load gives for these cells. -/
def ptrVal (cs : List Cell) : Val :=
  match cs with
  | .frag v 0 8 :: rest =>
    if rest.length == 7 && (rest.zipIdx.all fun (c, i) => match c with
        | .frag _ j 8 => j == i + 1 | _ => false) then v else .undef
  | _ => match decode cs with
    | some n => .ptr 0 n
    | none => .undef

theorem exec_ptrVal (cs : List Cell) (w : World) :
    exec (match cs with
      | .frag v 0 8 :: rest =>
        if rest.length == 7 && (rest.zipIdx.all fun (c, i) => match c with
            | .frag _ j 8 => j == i + 1 | _ => false) then (pure v : M Val) else pure .undef
      | _ => match decode cs with
        | some n => pure (.ptr 0 n)
        | none => pure .undef) w = (.ok (ptrVal cs), w) := by
  unfold ptrVal
  split
  · split <;> rfl
  · split <;> rfl

theorem exec_load_ptr (w : World) (b : Nat) (off : Int)
    (h0 : b ≠ 0) (hb : b < w.mem.size) (hl : (blk w.mem b).live = true) (ho : 0 ≤ off)
    (hs : off.toNat + 8 ≤ (blk w.mem b).cells.size) :
    exec (load (.ptr b off) .ptr) w = (.ok (ptrVal (cellsAt (blk w.mem b).cells off.toNat 8)), w) := by
  unfold load
  simp only [Ty.size]
  rw [exec_bind, exec_block w b off _ _ h0 hb hl ho hs]
  exact exec_ptrVal _ w

theorem exec_load_int (w : World) (b : Nat) (off : Int) (s : Nat) (sg : Bool)
    (h0 : b ≠ 0) (hb : b < w.mem.size) (hl : (blk w.mem b).live = true) (ho : 0 ≤ off)
    (hs : off.toNat + s ≤ (blk w.mem b).cells.size)
    (hd : (decode (cellsAt (blk w.mem b).cells off.toNat s)).isSome = true) :
    exec (load (.ptr b off) (.int s sg)) w =
      (.ok (.int (wrap s sg ((decode (cellsAt (blk w.mem b).cells off.toNat s)).getD 0))), w) := by
  unfold load
  simp only [Ty.size]
  rw [exec_bind, exec_block w b off _ _ h0 hb hl ho hs]
  dsimp only
  unfold cellsAt at hd ⊢
  cases h : decode (((blk w.mem b).cells.extract off.toNat (off.toNat + s)).toList) with
  | none => rw [h] at hd; cases hd
  | some x => rfl

theorem exec_load_bool (w : World) (b : Nat) (off : Int)
    (h0 : b ≠ 0) (hb : b < w.mem.size) (hl : (blk w.mem b).live = true) (ho : 0 ≤ off)
    (hs : off.toNat + 1 ≤ (blk w.mem b).cells.size)
    (hd : (decode (cellsAt (blk w.mem b).cells off.toNat 1)).isSome = true) :
    exec (load (.ptr b off) .bool) w =
      (.ok (ofBool ((decode (cellsAt (blk w.mem b).cells off.toNat 1)).getD 0 != 0)), w) := by
  unfold load
  simp only [Ty.size]
  rw [exec_bind, exec_block w b off _ _ h0 hb hl ho hs]
  dsimp only
  unfold cellsAt at hd ⊢
  cases h : decode (((blk w.mem b).cells.extract off.toNat (off.toNat + 1)).toList) with
  | none => rw [h] at hd; cases hd
  | some x => rfl

theorem exec_setCells (w : World) (b off : Nat) (cs : List Cell) (hb : b < w.mem.size) :
    exec (setCells b off cs) w =
      (.ok ⟨⟩, { w with mem := w.mem.set! b { blk w.mem b with cells := setMany (blk w.mem b).cells off cs } }) := by
  have h' : w.mem[b]? = some (blk w.mem b) := by simp [blk, Array.getElem?_eq_getElem hb]
  unfold setCells
  simp only [exec_modify, h']
  have := foldl_set_eq cs (blk w.mem b).cells off 0
  simp only [Nat.add_zero] at this
  rw [← this]

theorem exec_store_int (w : World) (b : Nat) (off : Int) (s : Nat) (sg : Bool) (x : Int)
    (h0 : b ≠ 0) (hb : b < w.mem.size) (hl : (blk w.mem b).live = true) (ho : 0 ≤ off)
    (hs : off.toNat + s ≤ (blk w.mem b).cells.size) :
    exec (store (.ptr b off) (.int s sg) (.int x)) w =
      (.ok ⟨⟩, { w with mem := w.mem.set! b { blk w.mem b with cells := setMany (blk w.mem b).cells off.toNat (bytesOf s x) } }) := by
  unfold store
  simp only [Ty.size]
  rw [exec_bind, exec_block w b off _ _ h0 hb hl ho hs]
  simp only [exec_bind, exec_toInt]
  exact exec_setCells w b off.toNat _ hb

theorem exec_store_bool (w : World) (b : Nat) (off : Int) (x : Int)
    (h0 : b ≠ 0) (hb : b < w.mem.size) (hl : (blk w.mem b).live = true) (ho : 0 ≤ off)
    (hs : off.toNat + 1 ≤ (blk w.mem b).cells.size) :
    exec (store (.ptr b off) .bool (.int x)) w =
      (.ok ⟨⟩, { w with mem := w.mem.set! b { blk w.mem b with cells := setMany (blk w.mem b).cells off.toNat (bytesOf 1 (if x != 0 then 1 else 0)) } }) := by
  unfold store
  simp only [Ty.size]
  rw [exec_bind, exec_block w b off _ _ h0 hb hl ho hs]
  simp only [exec_bind, exec_truthy_int]
  exact exec_setCells w b off.toNat _ hb

theorem exec_store_ptr (w : World) (b : Nat) (off : Int) (v : Val)
    (h0 : b ≠ 0) (hb : b < w.mem.size) (hl : (blk w.mem b).live = true) (ho : 0 ≤ off)
    (hs : off.toNat + 8 ≤ (blk w.mem b).cells.size) :
    exec (store (.ptr b off) .ptr v) w =
      (.ok ⟨⟩, { w with mem := w.mem.set! b { blk w.mem b with cells := setMany (blk w.mem b).cells off.toNat (ptrCells v) } }) := by
  unfold store
  simp only [Ty.size]
  rw [exec_bind, exec_block w b off _ _ h0 hb hl ho hs]
  dsimp only
  cases v with
  | ptr c o =>
    cases c with
    | zero => exact exec_setCells w b off.toNat _ hb
    | succ c => exact exec_setCells w b off.toNat _ hb
  | int n => exact exec_setCells w b off.toNat _ hb
  | flt f => exact exec_setCells w b off.toNat _ hb
  | fn n => exact exec_setCells w b off.toNat _ hb
  | vt n => exact exec_setCells w b off.toNat _ hb
  | undef => exact exec_setCells w b off.toNat _ hb
  | unit => exact exec_setCells w b off.toNat _ hb

@[simp] theorem exec_alloc (n : Nat) (what : String) (w : World) :
    exec (alloc n what) w = (.ok (.ptr w.mem.size 0),
      { w with mem := w.mem.push { cells := Array.replicate n .undef, what } }) := nrfl rfl

theorem exec_free (w : World) (b : Nat) (h0 : b ≠ 0) (hb : b < w.mem.size) (hl : (blk w.mem b).live = true) :
    exec (free (.ptr b 0)) w = (.ok ⟨⟩, { w with mem := w.mem.set! b { blk w.mem b with live := false } }) := by
  have h' : w.mem[b]? = some (blk w.mem b) := by simp [blk, Array.getElem?_eq_getElem hb]
  unfold free
  cases b with
  | zero => exact absurd rfl h0
  | succ b => simp [h', hl, exec_bind]

theorem cellsAt_setMany_sub (a : Array Cell) (o o' n : Nat) (cs : List Cell)
    (h1 : o ≤ o') (h2 : o' + n ≤ o + cs.length) (h3 : o + cs.length ≤ a.size) :
    cellsAt (setMany a o cs) o' n = (cs.drop (o' - o)).take n := by
  apply cellsAt_eq _ _ _ _ (by simp; omega) (by simp; omega)
  intro i hi
  rw [getElem?_setMany, ite_t (by omega), List.getElem?_take, ite_t hi, List.getElem?_drop]
  congr 1; omega

theorem exec_memcpy (w : World) (d s : Nat) (od os : Int) (n : Nat) (hn : n ≠ 0)
    (hd0 : d ≠ 0) (hd : d < w.mem.size) (hdl : (blk w.mem d).live = true) (hod : 0 ≤ od)
    (hds : od.toNat + n ≤ (blk w.mem d).cells.size)
    (hs0 : s ≠ 0) (hs : s < w.mem.size) (hsl : (blk w.mem s).live = true) (hos : 0 ≤ os)
    (hss : os.toNat + n ≤ (blk w.mem s).cells.size) :
    exec (memcpy (.ptr d od) (.ptr s os) n) w =
      (.ok ⟨⟩, { w with mem := w.mem.set! d { blk w.mem d with
        cells := setMany (blk w.mem d).cells od.toNat (cellsAt (blk w.mem s).cells os.toNat n) } }) := by
  unfold memcpy
  have : (n == 0) = false := by simp [hn]
  simp only [this, Bool.false_eq_true, ↓reduceIte, exec_bind]
  rw [exec_block w s os n _ hs0 hs hsl hos hss]
  dsimp only
  rw [exec_block w d od n _ hd0 hd hdl hod hds]
  exact exec_setCells w d od.toNat _ hd

@[simp] theorem exec_valEq_int (a b : Int) (w : World) : exec (valEq (.int a) (.int b)) w = (.ok (a == b), w) := nrfl rfl

@[simp] theorem exec_truthy_ptr (b : Nat) (o : Int) (w : World) :
    exec (truthy (.ptr b o)) w = (.ok (b != 0 || o != 0), w) := nrfl rfl

@[simp] theorem exec_truthy_fn (f : String) (w : World) : exec (truthy (.fn f)) w = (.ok true, w) := nrfl rfl

theorem exec_global_found (w : World) (name : String) (size : Nat) (init : Val → M Unit)
    (h : (w.globals.lookup name).isSome = true) :
    exec (global name size init) w = (.ok ((w.globals.lookup name).getD .undef), w) := by
  unfold global
  cases hl : w.globals.lookup name with
  | none => rw [hl] at h; cases h
  | some p => simp [hl, exec_bind]

theorem exec_strLit_found (w : World) (s : String) (h : (w.globals.lookup ("lit:" ++ s)).isSome = true) :
    exec (strLit s) w = (.ok ((w.globals.lookup ("lit:" ++ s)).getD .undef), w) := by
  unfold strLit
  cases hl : w.globals.lookup ("lit:" ++ s) with
  | none => rw [hl] at h; cases h
  | some p => simp [hl, exec_bind]

@[simp] theorem length_ptrCells (v : Val) : (ptrCells v).length = 8 := by
  unfold ptrCells; split <;> simp

theorem frag_ok (v : Val) : ptrVal ((List.range 8).map fun i => .frag v i 8) = v := by
  simp [ptrVal, List.range_succ]

@[simp] theorem ptrVal_ptrCells_ptr (b : Nat) (o : Int) (h : b ≠ 0) : ptrVal (ptrCells (.ptr b o)) = .ptr b o := by
  cases b with
  | zero => exact absurd rfl h
  | succ b => exact frag_ok _

@[simp] theorem ptrVal_ptrCells_fn (f : String) : ptrVal (ptrCells (.fn f)) = .fn f := frag_ok _
@[simp] theorem ptrVal_ptrCells_undef : ptrVal (ptrCells .undef) = .undef := frag_ok _
@[simp] theorem ptrVal_ptrCells_null : ptrVal (ptrCells (.ptr 0 0)) = .ptr 0 0 := by rfl

attribute [sx] exec_pure exec_throw exec_get exec_set exec_modify exec_ptrAdd exec_toInt exec_truthy_int exec_truthy_ptr exec_truthy_fn exec_valEq_int exec_alloc size_setMany length_bytesOf length_ptrCells ptrVal_ptrCells_fn ptrVal_ptrCells_undef ptrVal_ptrCells_null
attribute [sxc] blk_push_lt blk_push_eq blk_set_same blk_set_ne blk_setIf_same blk_setIf_ne cellsAt_setMany_same' cellsAt_setMany_disj cellsAt_setMany_sub decode_bytesOf ptrVal_ptrCells_ptr

attribute [sx] exec_scope exec_body exec_fullExpr
attribute [sx, sxd] Int.reduceNatCast' Int.reduceNatCast

@[sx] theorem arg_eq (args : List Val) (i : Nat) : arg args i = args.getD i .undef := nrfl rfl
@[sx, sxd] theorem size_int (s : Nat) (sg : Bool) : (Ty.int s sg).size = s := nrfl rfl
@[sx, sxd] theorem size_ptr : Ty.ptr.size = 8 := nrfl rfl
@[sx, sxd] theorem size_bool : Ty.bool.size = 1 := nrfl rfl
@[sx, sxd] theorem wrap_eq (s : Nat) (sg : Bool) (x : Int) :
    wrap s sg x = if sg && x % 2 ^ (8 * s) ≥ 2 ^ (8 * s) / 2 then x % 2 ^ (8 * s) - 2 ^ (8 * s) else x % 2 ^ (8 * s) :=
  nrfl rfl
@[sx, sxd] theorem ofBool_eq (b : Bool) : ofBool b = .int (if b then 1 else 0) := nrfl rfl

attribute [sx] List.getD_cons_zero List.getD_cons_succ Int.toNat_zero Array.size_push Array.size_setIfInBounds Array.size_set!

@[sx] theorem exec_ptrDiff_same (b : Nat) (o r : Int) (w : World) :
    exec (ptrDiff (.ptr b o) (.ptr b r)) w = (.ok (o - r), w) := by
  simp [exec, ptrDiff]; rfl

@[sx] theorem exec_valEq_ptr (b c : Nat) (o r : Int) (w : World) :
    exec (valEq (.ptr b o) (.ptr c r)) w = (.ok (b == c && o == r), w) := nrfl rfl

/-! ## `memcmp` -/

/-- Cells that are all bytes. -/
def isBytes : List Cell → Bool
  | [] => true
  | .byte _ :: r => isBytes r
  | _ => false

/-- Their bytes. -/
def bytesOfCells : List Cell → List UInt8
  | [] => []
  | .byte x :: r => x :: bytesOfCells r
  | _ :: r => bytesOfCells r

/-- `memcmp`'s answer, purely. -/
def cmpGo : List Cell → List Cell → Option Int
  | .byte a :: r, .byte b :: s => if a == b then cmpGo r s else some ((a.toNat : Int) - b.toNat)
  | [], [] => some 0
  | _, _ => none

theorem exec_memcmp_go (xs ys : List Cell) (w : World) (h : (cmpGo xs ys).isSome = true) :
    exec (memcmp.go xs ys) w = (.ok ((cmpGo xs ys).getD 0), w) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [cmpGo] at h
  | cons x xs ih =>
    cases x with
    | byte a =>
      cases ys with
      | nil => simp [cmpGo] at h
      | cons y ys =>
        cases y with
        | byte b =>
          unfold memcmp.go cmpGo
          by_cases hab : a = b
          · subst hab
            simp only [beq_self_eq_true, ↓reduceIte]
            exact ih ys (by simpa [cmpGo] using h)
          · have : (a == b) = false := by simpa using hab
            simp only [this, Bool.false_eq_true, ↓reduceIte]
            rfl
        | _ => simp [cmpGo] at h
    | _ => cases ys <;> simp [cmpGo] at h

theorem cmpGo_bytes (xs ys : List Cell) (hx : isBytes xs = true) (hy : isBytes ys = true)
    (hl : xs.length = ys.length) :
    (cmpGo xs ys).isSome = true ∧ (((cmpGo xs ys).getD 0 == 0) = (bytesOfCells xs == bytesOfCells ys)) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => simp [cmpGo, bytesOfCells]
    | cons => simp at hl
  | cons x xs ih =>
    cases x with
    | byte a =>
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        cases y with
        | byte b =>
          simp only [isBytes] at hx hy
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          obtain ⟨ih1, ih2⟩ := ih ys hx hy hl
          by_cases hab : a = b
          · subst hab
            simp [cmpGo, bytesOfCells, ih1, ih2]
          · have : (a == b) = false := by simpa using hab
            simp only [cmpGo, this, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, Option.getD_some,
              bytesOfCells, true_and]
            have hne : (a.toNat : Int) - b.toNat ≠ 0 := by
              intro h; apply hab; apply UInt8.toNat_inj.mp; omega
            have h1 : ((a.toNat : Int) - b.toNat == 0) = false := by simpa using hne
            have h2 : (a :: bytesOfCells xs == b :: bytesOfCells ys) = false := by simp [hab]
            rw [h1, h2]
        | _ => simp [isBytes] at hy
    | _ => simp [isBytes] at hx

@[sxd] theorem cmpGo_isSome (xs ys : List Cell) (hx : isBytes xs = true) (hy : isBytes ys = true)
    (hl : xs.length = ys.length) : (cmpGo xs ys).isSome = true := (cmpGo_bytes xs ys hx hy hl).1

@[sxc] theorem cmpGo_zero (xs ys : List Cell) (hx : isBytes xs = true) (hy : isBytes ys = true)
    (hl : xs.length = ys.length) :
    ((cmpGo xs ys).getD 0 == 0) = (bytesOfCells xs == bytesOfCells ys) := (cmpGo_bytes xs ys hx hy hl).2

theorem exec_memcmp (w : World) (b c : Nat) (o r : Int) (n : Nat) (hn : n ≠ 0)
    (hb0 : b ≠ 0) (hb : b < w.mem.size) (hbl : (blk w.mem b).live = true) (hob : 0 ≤ o)
    (hbs : o.toNat + n ≤ (blk w.mem b).cells.size)
    (hc0 : c ≠ 0) (hc : c < w.mem.size) (hcl : (blk w.mem c).live = true) (hoc : 0 ≤ r)
    (hcs : r.toNat + n ≤ (blk w.mem c).cells.size)
    (h : (cmpGo (cellsAt (blk w.mem b).cells o.toNat n) (cellsAt (blk w.mem c).cells r.toNat n)).isSome = true) :
    exec (memcmp (.ptr b o) (.ptr c r) n) w =
      (.ok ((cmpGo (cellsAt (blk w.mem b).cells o.toNat n) (cellsAt (blk w.mem c).cells r.toNat n)).getD 0), w) := by
  unfold memcmp
  have : (n == 0) = false := by simp [hn]
  simp only [this, Bool.false_eq_true, ↓reduceIte, exec_bind]
  rw [exec_block w b o n _ hb0 hb hbl hob hbs]
  dsimp only
  rw [exec_block w c r n _ hc0 hc hcl hoc hcs]
  exact exec_memcmp_go _ _ w h

/-! ## Loops -/

/-- A loop whose `i`-th iteration takes world `W i` to `W (i + 1)`, through `B i` after the body,
and whose condition holds exactly for `i < e`, ends at `W e` given `e + 1` fuel. -/
theorem exec_loop_go (cond : M Bool) (body inc : M Unit) (W B : Nat → World) (e : Nat)
    (hc : ∀ i, i ≤ e → exec cond (W i) = (.ok (decide (i < e)), W i))
    (hb : ∀ i, i < e → exec body (W i) = (.ok ⟨⟩, B i))
    (hi : ∀ i, i < e → exec inc (B i) = (.ok ⟨⟩, W (i + 1))) :
    ∀ k i fuel first, i + k = e → k + 1 ≤ fuel →
      exec (loop.go cond body inc false fuel first) (W i) = (.ok ⟨⟩, W e) := by
  intro k
  induction k with
  | zero =>
    intro i fuel first hk hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hie : i = e := by omega
    subst hie
    simp only [loop.go, Bool.and_false, Bool.not_false, ↓reduceIte, exec_bind, hc i (Nat.le_refl _),
      Nat.lt_irrefl, decide_false, Bool.not_false]
    rfl
  | succ k ih =>
    intro i fuel first hk hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hie : i < e := by omega
    simp only [loop.go, Bool.and_false, Bool.not_false, ↓reduceIte, exec_bind, hc i (by omega),
      decide_eq_true hie, Bool.not_true, Bool.false_eq_true, exec_tryCatch, hb i hie, exec_pure, hi i hie]
    exact ih (i + 1) f false (by omega) (by omega)

/-- A loop, from world `w0`, over the family `F w0 i` (iteration `i` starts at `F w0 i`; its body
ends at `B w0 i`). -/
theorem exec_loop_from (fuel : Nat) (cond : M Bool) (body inc : M Unit) (w0 : World)
    (F B : World → Nat → World) (e : Nat)
    (hc : ∀ i, i ≤ e → exec cond (F w0 i) = (.ok (decide (i < e)), F w0 i))
    (hb : ∀ i, i < e → exec body (F w0 i) = (.ok ⟨⟩, B w0 i))
    (hi : ∀ i, i < e → exec inc (B w0 i) = (.ok ⟨⟩, F w0 (i + 1)))
    (hf : e + 1 ≤ fuel) (h0 : F w0 0 = w0) :
    exec (loop fuel cond body inc) w0 = (.ok ⟨⟩, F w0 e) := by
  unfold loop
  have := exec_loop_go cond body inc (F w0) (B w0) e hc hb hi e 0 fuel true (by omega) hf
  rw [h0] at this
  exact this

/-- Simp rewrites a loop's fuel, never inside its condition, body or increment: those are handled
by a lemma about the whole loop (`exec_loop_go`). -/
theorem loop_congr (fuel fuel' : Nat) (h : fuel = fuel') (cond : M Bool) (b inc : M Unit) (d : Bool) :
    loop fuel cond b inc d = loop fuel' cond b inc d := by rw [h]

/-! ## Heaps in normal form: the blocks written, then the blocks pushed -/

@[sx] theorem set!_eq (m : Array Block) (i : Nat) (x : Block) : m.set! i x = m.setIfInBounds i x := nrfl rfl

@[sxc] theorem push_set_last (m : Array Block) (x y : Block) (i : Nat) (h : i = m.size) :
    (m.push x).setIfInBounds i y = m.push y := by
  subst h; apply Array.ext_getElem?; intro j
  simp only [Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_push]
  by_cases hj : m.size = j
  · subst hj; simp
  · simp [hj, Ne.symm hj]

@[sxc] theorem push_set_lt (m : Array Block) (x y : Block) (i : Nat) (h : i < m.size) :
    (m.push x).setIfInBounds i y = (m.setIfInBounds i y).push x := by
  apply Array.ext_getElem?; intro j
  simp only [Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_push, Array.size_setIfInBounds]
  by_cases hj : i = j
  · subst hj; simp [h, Nat.ne_of_lt h, show i < m.size + 1 by omega]
  · simp [hj]

@[sx] theorem set_set_same (m : Array Block) (x y : Block) (i : Nat) :
    (m.setIfInBounds i x).setIfInBounds i y = m.setIfInBounds i y := by
  apply Array.ext_getElem?; intro j
  simp only [Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases hj : i = j <;> simp [hj]

@[sxc, sxd] theorem cellsAt_length' (a : Array Cell) (o n : Nat) (h : o + n ≤ a.size) : (cellsAt a o n).length = n :=
  cellsAt_length a o n h

attribute [sx, sxd] String.reduceAppend Nat.reduceBNe Nat.reduceBEq eq_self_iff_true or_true true_or false_or or_false
  and_true true_and Nat.zero_add Nat.add_zero

attribute [sxd] blk_push_lt blk_push_eq blk_set_same blk_set_ne blk_setIf_same blk_setIf_ne size_setMany
  cellsAt_setMany_same' cellsAt_setMany_disj cellsAt_setMany_sub decode_bytesOf length_bytesOf length_ptrCells
  Array.size_push Array.size_setIfInBounds Array.size_set! Array.size_replicate Option.isSome_some Option.getD_some
  Int.reduceAdd Int.reduceToNat Nat.reduceAdd Int.reduceLE Int.reduceLT Nat.reduceLeDiff Nat.reduceLT
  ne_eq not_false_eq_true Int.toNat_zero List.length_take List.length_drop List.cons_ne_nil reduceCtorEq

attribute [sx] Int.reduceAdd Int.reduceToNat Nat.reduceAdd Int.reduceSub Int.reduceMul Int.reduceNeg Int.reduceMod
  Int.reducePow Int.reduceBEq Int.reduceBNe Int.reduceEq Int.reduceNe Int.reduceLT Int.reduceLE Int.reduceGT Nat.reducePow
  reduceIte Bool.and_true Bool.true_and Bool.and_false Bool.false_and Bool.not_true Bool.not_false
  Bool.or_true Bool.true_or Bool.or_false Bool.false_or bne_self_eq_false beq_self_eq_true
  decide_true decide_false ite_true ite_false Int.zero_add Int.add_zero Bool.false_eq_true Option.getD_some
  Option.isSome_some List.cons_append List.nil_append List.append_nil
  List.headD_cons List.tail_cons List.head?_cons Int.tdiv_one Nat.reduceMul
  Int.emod_emod

attribute [sxc] Int.emod_eq_of_lt decide_eq_true decide_eq_false ite_t ite_f

@[sx] theorem ite_one_zero_bne (b : Bool) : ((if b = true then (1 : Int) else 0) != 0) = b := by cases b <;> rfl
@[sx] theorem ite_one_zero_ne (b : Bool) : ((if b = true then (1 : Int) else 0) ≠ 0) = (b = true) := by cases b <;> simp

attribute [sx] Int.ofNat_lt Int.ofNat_le Int.mul_one Int.one_mul

attribute [sxd] Int.natCast_nonneg

@[sx] theorem toNat_32_add (a : Nat) : ((32 : Int) + (a : Int)).toNat = 32 + a := by omega

attribute [sx] Nat.mul_one Nat.one_mul

attribute [sx, sxd] List.length_replicate List.length_append List.length_cons List.length_nil List.length_drop List.length_set

attribute [sx] Int.natCast_add Int.natCast_one Int.natCast_zero Array.push_append Array.append_empty

attribute [sx] beq_iff_eq bne_iff_ne not_true_eq_false not_false_eq_true ne_eq


open Lean Elab Tactic in
/-- `rw` with `t`, every side condition closed by `sdisch`, or fail. -/
elab "rwd " t:term : tactic => focus do
  evalTactic (← `(tactic| rw [$t:term]))
  let gs ← getGoals
  match gs with
  | [] => pure ()
  | g :: side =>
    for s in side do
      setGoals [s]
      evalTactic (← `(tactic| sdisch))
      unless (← getGoals).isEmpty do throwError "rwd: a side condition is left"
    setGoals [g]

/-- One step of a primitive whose result depends on the heap. -/
syntax "xstep" "[" term,* "]" : tactic
macro_rules
  | `(tactic| xstep [$ts,*]) => do
    let base : Array (Lean.TSyntax `term) := #[
      ← `(exec_load_int), ← `(exec_load_bool), ← `(exec_load_ptr), ← `(exec_store_int), ← `(exec_store_bool),
      ← `(exec_store_ptr), ← `(exec_memcpy), ← `(exec_memcmp), ← `(exec_free), ← `(exec_global_found),
      ← `(exec_strLit_found), ← `(exec_pushCleanup), ← `(exec_pushTemp), ← `(kIte_pos), ← `(kIte_neg)]
    let alts ← (ts.getElems ++ base).mapM fun t => `(tactic| rwd $t)
    `(tactic| first $[| $alts:tactic]*)

/-- Run a program symbolically: the plumbing by `simp`, the heap-dependent steps by `xstep`. -/
syntax "xrun" "[" term,* "]" : tactic
macro_rules
  | `(tactic| xrun [$ts,*]) =>
    `(tactic| (repeat (first | (simp only [sx]) | (xstep [$ts,*]; try (simp (disch := sdisch) only [sx, sxc, sxd, *])) | (simp (disch := sdisch) only [sx, sxc, sxd, *]))))

end Diff.Sim

