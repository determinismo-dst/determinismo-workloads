import Adya.Phenomena
import Adya.Build

/-!
# PL-2+ and Theorem 2+ (Section 4.1)

PL-2+ ("consistent reads", the weakest level that gives basic consistency) proscribes G1 and
G-single. The thesis characterises G-single with:

* **Definition 12 (missing transaction updates).** `Tj` misses the effects of `Ti` if `Ti`
  installs `x_i` and `Tj` read some `x_k` with `x_k ≪ x_i`.
* **Definition 13 (no-depend-misses).** If `Tj` depends on `Ti` (a path of dependency edges
  from `Ti` to `Tj`), then `Tj` does not miss the effects of `Ti`.
* **Theorem 2+.** "History H does not exhibit phenomena G-single iff it satisfies the
  no-depend-misses property."

## What the formalization finds

* **Part B** (no-depend-misses ⇒ no G-single) holds as stated: `noGSingle_of_noDependMisses`.
* **Part A** (no G-single ⇒ no-depend-misses) is **false as stated**: `theorem2plus_counterexample`
  is a history with no G-single that violates no-depend-misses. The thesis's proof takes the
  transaction `Tu` that installs the version after the one `Tj` read and uses the
  anti-dependency `Tj →rw Tu`; it notes that `Tu` may be `Ti`, but not that `Tu` may be `Tj`
  itself (the reader also wrote `x`). Then there is no anti-dependency edge (edges join
  different transactions), and the cycle it closes is a G1c cycle instead.
* With **G1c excluded**, Part A holds: `noDependMisses_of_noGSingle`. Since PL-2+ excludes G1
  anyway, the thesis's use of the theorem is sound: `PL2plus_iff`, PL-2+ is exactly PL-2 plus
  no-depend-misses.
-/

open Relation

namespace Adya

namespace History

variable {T O : Type} (H : History T O)

/-- `Tj` depends on `Ti` (Def. 9): a path of dependency edges from `Ti` to `Tj`. -/
def Depends (j i : T) : Prop := TransGen H.Dep i j

/-- `Tj` misses the effects of `Ti` (Def. 12): `Ti` installs `x_i` and `Tj` read an installed
`x_k` with `x_k ≪ x_i`. -/
def Misses (j i : T) : Prop := ∃ x k, H.ReadsInst j x k ∧ H.VO x k i

/-- The no-depend-misses property (Def. 13). -/
def NoDependMisses : Prop := ∀ i j, H.Depends j i → ¬ H.Misses j i

variable {H}

/-- **Theorem 2+, Part B.** No-depend-misses rules out G-single. -/
theorem noGSingle_of_noDependMisses (h : H.NoDependMisses) : ¬ H.GSingle := by
  rintro ⟨a, b, ⟨hne, -, x, w, hrd, hn⟩, hba⟩
  rcases Star.cases_head hba with rfl | ⟨c, hbc, hca⟩
  · exact hne rfl
  · -- `a` depends on `b`, and read `x_w ≪ x_b`
    exact h b a (TG.of_head_star hbc hca) ⟨x, w, hrd, hn.1⟩

/-- **Theorem 2+, Part A, with G1c excluded.** -/
theorem noDependMisses_of_noGSingle (h1c : ¬ H.G1c) (hs : ¬ H.GSingle) : H.NoDependMisses := by
  rintro i j hdep ⟨x, k, hrd, hvo⟩
  have hj : H.Committed j := by
    obtain ⟨b, -, hb⟩ := TG.cases_tail hdep
    exact (Dep.committed hb).2
  -- `u` installs the version of `x` right after the one `j` read; `x_u` is `x_i` or before it
  obtain ⟨u, hn, hui⟩ := VO.exists_next hvo
  have hustar : Star H.Dep u i := by
    rcases hui with rfl | h
    · exact Star.refl _
    · exact TG.toStar (TG.mono (fun _ _ h => WW.dep h) (VO.ww_chain h))
  by_cases huj : u = j
  · -- the case the thesis's proof misses: then `j →ww* i →dep⁺ j` is a G1c cycle
    subst huj
    exact h1c ⟨u, TG.of_star_trans hustar hdep⟩
  · exact hs ⟨j, u, ⟨Ne.symm huj, hj, x, k, hrd, hn⟩, Star.trans hustar (TG.toStar hdep)⟩

/-- PL-2+ is PL-2 together with no-depend-misses. -/
theorem PL2plus_iff : H.PL2plus ↔ H.PL2 ∧ H.NoDependMisses := by
  constructor
  · rintro ⟨h1, hs⟩
    exact ⟨h1, noDependMisses_of_noGSingle (fun h => h1 (Or.inr (Or.inr h))) hs⟩
  · rintro ⟨h1, hn⟩
    exact ⟨h1, noGSingle_of_noDependMisses hn⟩

/-! ## The counterexample to Theorem 2+ as stated

Objects `x = 0`, `y = 1`; transactions:

* `T0` (the initial transaction) writes `x0`, `y0`;
* `T1` reads `x0`, writes `x1`, then reads `y2`;
* `T2` writes `x2` and `y2`.

All commit; version orders `x0 ≪ x1 ≪ x2` and `y0 ≪ y2`. `T1` depends on `T2` (it read `y2`)
yet read `x0 ≪ x2`: it misses `T2`'s effects. But the DSG has no anti-dependency edge at all:
the version after `x0` is `T1`'s own, and nothing overwrites `y2`. So there is no G-single.
(There is a G1c cycle, `T1 →ww T2 →wr T1`.)
-/

/-- The history of the counterexample. -/
abbrev H2plus : History Nat Nat :=
  simple [0, 1, 2] [(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)] [(1, 0, 0), (1, 1, 2)] id
    (by intro a _ b _ h; exact h)

theorem H2plus_noRW {a b : Nat} : ¬ H2plus.RW a b := by
  rintro ⟨hne, -, x, w, hri, hn⟩
  have hr := (simple_readsInst.mp hri).2.2
  have hvo := simple_vo.mp hn.1
  simp at hr
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- read `x0`: the next version is `x1`, the reader's own
    have hgap := hn.2 1 (simple_installs.mpr ⟨by decide, by decide⟩)
    have hlt := hvo.2.2
    simp at hgap hlt
    omega
  · -- read `y2`: no later version of `y`
    have hb := hvo.2.1.2
    have hlt := hvo.2.2
    simp at hb hlt
    omega

theorem H2plus_noGSingle : ¬ H2plus.GSingle := fun ⟨_, _, h, _⟩ => H2plus_noRW h

theorem H2plus_misses : ¬ H2plus.NoDependMisses := by
  intro h
  apply h 2 1
  · -- T1 read y2, so it depends on T2
    exact .single (Or.inr ⟨by decide, show (1 : Nat) ∈ [0, 1, 2] by decide, 1,
      simple_readsInst.mpr ⟨by decide, by decide, by decide⟩⟩)
  · -- and it read x0 ≪ x2
    exact ⟨0, 0, simple_readsInst.mpr ⟨by decide, by decide, by decide⟩,
      simple_vo.mpr ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩⟩

/-- **Theorem 2+ fails as stated**: a history without G-single that violates no-depend-misses. -/
theorem theorem2plus_counterexample :
    ∃ H : History Nat Nat, ¬ H.GSingle ∧ ¬ H.NoDependMisses :=
  ⟨H2plus, H2plus_noGSingle, H2plus_misses⟩

/-- The counterexample does exhibit G1c, as it must by `noDependMisses_of_noGSingle`. -/
theorem H2plus_G1c : H2plus.G1c := by
  have h12 : H2plus.Dep 1 2 := Or.inl ⟨by decide, 0,
    simple_next (a := 1) (b := 2) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide)
      (by intro c _ _ h; simp only [id] at h; omega)⟩
  have h21 : H2plus.Dep 2 1 := Or.inr ⟨by decide, show (1 : Nat) ∈ [0, 1, 2] by decide, 1,
    simple_readsInst.mpr ⟨by decide, by decide, by decide⟩⟩
  exact ⟨1, .tail (.single h12) h21⟩

end History

end Adya
