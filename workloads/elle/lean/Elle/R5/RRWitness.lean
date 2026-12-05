import Elle.R5.RRCycle

/-!
# Round 5: rw-register's hypotheses are satisfiable

Theorem 1 for rw-register quantifies over clean interpretations of well-formed histories; this
file shows one, so the theorem is not vacuous. The history is a read skew: `T1` writes `x = 1`
and `y = 1`; `T3` reads `x = nil` and `y = 1`. Its one clean interpretation commits both, each
key's order holding `T1`, and its DSG has the G-single Elle reports (`T3 -rw-> T1 -wr-> T3`).
Its reads see only committed writes, so it satisfies D13's assumption too.
-/

namespace Elle.R5.RR.Witness

open Elle Elle.R4 Elle.R4.LA Elle.RwRegister RInterp

def wx : Mop := { f := .w, k := 0, v := .int 1 }
def wy : Mop := { f := .w, k := 1, v := .int 1 }
def rx (v : Val) : Mop := { f := .r, k := 0, v }
def ry (v : Val) : Mop := { f := .r, k := 1, v }

/-- The read skew: `T1` writes `x = 1, y = 1`; `T3` reads `x = nil, y = 1`. -/
def skew : History := #[
  { index := 0, type := .invoke, process := 0, value := [wx, wy] },
  { index := 1, type := .ok, process := 0, value := [wx, wy] },
  { index := 2, type := .invoke, process := 1, value := [rx .nil, ry .nil] },
  { index := 3, type := .ok, process := 1, value := [rx .nil, ry (.int 1)] }]

/-- Both transactions commit; each key's order holds `T1`. -/
def skewI : RInterp where
  com i := i = 1 ∨ i = 3
  ord k := if k = 0 ∨ k = 1 then [1] else []

theorem skew_at {i : Nat} {o : Op} (h : skew[i]? = some o) :
    (i = 0 ∧ o = skew[0]) ∨ (i = 1 ∧ o = skew[1]) ∨ (i = 2 ∧ o = skew[2]) ∨ (i = 3 ∧ o = skew[3]) := by
  rcases i with _ | _ | _ | _ | i <;> simp [skew] at h ⊢ <;> simp [h]

theorem skew_mem {o : Op} (h : o ∈ skew.toList) : o = skew[0] ∨ o = skew[1] ∨ o = skew[2] ∨ o = skew[3] := by
  simpa [skew] using h

theorem skew_wfr : WFR skew where
  wf := {
    index := by decide
    intW := by
      intro o ho m hm hf
      rcases skew_mem ho with rfl | rfl | rfl | rfl <;>
        simp [skew, wx, wy, rx, ry] at hm <;> rcases hm with rfl | rfl <;> simp_all
    uniqW := by
      intro i i' p p' o o' m m' hi hi' ht ht' hp hp' hf hf' hk hv
      rcases skew_at hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases skew_at hi' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [skew] at ht ht' <;>
        rcases p with _ | _ | p <;> rcases p' with _ | _ | p' <;>
        simp [skew, wx, wy, rx, ry] at hp hp' <;> subst hp hp' <;> simp_all }
  rw := by
    intro o ho m hm
    rcases skew_mem ho with rfl | rfl | rfl | rfl <;>
      simp [skew, wx, wy, rx, ry] at hm <;> rcases hm with rfl | rfl <;> simp
  nilReads := by
    intro o ho ht m hm hf
    rcases skew_mem ho with rfl | rfl | rfl | rfl <;> simp [skew] at ht <;>
      simp [skew, wx, wy, rx, ry] at hm <;> rcases hm with rfl | rfl <;> simp_all

theorem ew1 : extWrites [wx, wy] = [(0, .int 1), (1, .int 1)] := rfl
theorem ew2 : extWrites [rx .nil, ry .nil] = [] := rfl
theorem ew3 : extWrites [rx .nil, ry (.int 1)] = [] := rfl

theorem lookup_ew1 (k : Nat) : List.lookup k [((0 : Nat), Val.int 1), (1, .int 1)] =
    if k = 0 ∨ k = 1 then some (.int 1) else none := by
  rcases k with _ | _ | k <;> simp [List.lookup]

/-- What each op writes (the invocation lists `T1`'s writes too; it never commits). -/
theorem skew_fw (w k : Nat) : fw skew w k = if (w = 0 ∨ w = 1) ∧ (k = 0 ∨ k = 1) then some (.int 1) else none := by
  rcases w with _ | _ | _ | _ | w
  · simp only [fw, skew]; simp [ew1, lookup_ew1]
  · simp only [fw, skew]; simp [ew1, lookup_ew1]
  · simp only [fw, skew]; simp [ew2]
  · simp only [fw, skew]; simp [ew3]
  · simp [fw, skew]

/-- **A clean interpretation of the read skew.** -/
theorem skew_clean : skewI.Clean skew where
  okCom := by
    intro i o hi ht
    rcases skew_at hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [skew, skewI] at ht ⊢
  comPoss := by
    intro i hi
    rcases hi with rfl | rfl <;> simp [skew]
  ordNodup := by intro k; simp only [skewI]; split <;> simp
  ordMem := by
    intro k w
    simp only [skewI, skew_fw]
    by_cases hk : k = 0 ∨ k = 1
    · simp only [hk, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hw, hs⟩; rcases hw with rfl | rfl
        · rfl
        · simp at hs
    · simp [hk]
  extRead := by
    intro t o ht hok j m hj hf hwb
    rcases skew_at ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [skew] at hok
    · rcases j with _ | _ | j <;> simp [skew, wx, wy] at hj <;> subst hj <;> simp at hf
    · rcases j with _ | _ | j <;> simp [skew, rx, ry] at hj <;> subst hj
      · exact ⟨0, by simp, rfl, Or.inl rfl⟩
      · refine ⟨1, by simp [skewI], ?_, Or.inr (by simp [skewI])⟩
        simp [ver, skewI, skew_fw]

/-- Its DSG has the G-single Elle reports for it: `T3` anti-depends on `T1` (it read the version
before `T1`'s `x`), and read `T1`'s `y`. -/
theorem skew_gsingle : (dsg skew skewI).GSingle .none := by
  have hx : ExtRead skew skewI 3 0 0 := ⟨skew[3], 0, rx .nil, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hy : ExtRead skew skewI 3 1 1 :=
    ⟨skew[3], 1, ry (.int 1), rfl, rfl, rfl, rfl, rfl, rfl, by simp [ver, skewI, skew_fw, ry]⟩
  refine ⟨3, 1, ⟨0, 0, hx, by simp [skewI], by decide⟩, .one (Or.inr ⟨1, 0, hy, by simp [skewI], by decide⟩)⟩

/-- **The hypotheses of rw-register's Theorem 1 hold together**: a well-formed history, a clean
interpretation, and the version-graph sources sound in it. -/
theorem rr_hypotheses_satisfiable :
    ∃ h I, WFR h ∧ RInterp.Clean h I ∧ ∀ src ∈ sources {} h, VGSound h I src.2 :=
  ⟨skew, skewI, skew_wfr, skew_clean,
    sources_sound skew_wfr skew_clean rfl rfl rfl (fun h => by cases h)⟩

/-- Its reads see only committed writes: `T3`'s `y = 1` is `T1`'s. -/
theorem skew_readsCommitted : ReadsCommitted skew skewI := by
  intro t o ht hok m hm hf
  rcases skew_at ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [skew] at hok
  · simp [skew] at hm
    rcases hm with rfl | rfl <;> simp [wx, wy] at hf
  · simp [skew] at hok
  · simp [skew] at hm
    rcases hm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨1, skew[1], wy, Or.inl rfl, rfl, by simp [skew], rfl, rfl, rfl⟩)

/-- **The hypotheses of Theorem 1 with D13's fix hold together too**: the version-graph sources
sound for D13's fix, and reads that see only committed writes. -/
theorem rr_hypotheses_satisfiable13 :
    ∃ h I, WFR h ∧ RInterp.Clean h I ∧ ReadsCommitted h I ∧
      ∀ src ∈ sources { fixD13 := true } h, VGSound13 h I src.2 :=
  ⟨skew, skewI, skew_wfr, skew_clean, skew_readsCommitted,
    sources_sound13 skew_wfr skew_clean rfl rfl rfl (fun h => by cases h)⟩

end Elle.R5.RR.Witness
