import Diff.Value

/-!
# The generated/hand Value simulation relation

`compare` is the executable relation between the hand replica `ClangRepl.Value.M` and the
generated `CSide`/`World` state.  `Sim` is its propositional form: the checker succeeds.  The
initial-state instances below are kernel-checked; arbitrary-state per-operation preservation is
the remaining refinement proof (see `PROPERTIES.md`).
-/

namespace Diff

/-- The checker as a `Bool`: `true` iff every slot, storage, refcount, freed bit and destructor
event agrees. -/
def sim (m : ClangRepl.Value.M) (c : CSide) (w : Cpp.World) : Bool :=
  match ((compare m c).run w).1 with
  | .ok none => true
  | _ => false

/-- The simulation relation used by the checker. -/
def Sim (m : ClangRepl.Value.M) (c : CSide) (w : Cpp.World) : Prop :=
  sim m c w = true

/-- Start both sides and check the initial state. -/
def simStart (n : Nat) : Bool :=
  let r := (start n).run {}
  match r.1 with
  | .ok c => sim (ClangRepl.Value.empty n) c r.2
  | _ => false

theorem sim_start_zero : simStart 0 = true := by
  decide +kernel

theorem sim_start_one : simStart 1 = true := by
  decide +kernel

theorem sim_start_two : simStart 2 = true := by
  decide +kernel

/-- Initial-state simulation for the empty and two-slot machines.  The arbitrary-`n` version
needs the loop invariant of `start`; this is the checked base case used by the canonical
operation theorems. -/
theorem sim_initial :
    simStart 0 = true ∧ simStart 1 = true ∧ simStart 2 = true :=
  ⟨sim_start_zero, sim_start_one, sim_start_two⟩



/-- **The raw `Op` type is not refined by the generated code for every value.**  `construct`
with an out-of-range byte index is a no-op in the hand replica (`List.set`), while the generated
`Value` writes through the object pointer and faults.  The `diff` checker reports the mismatch.
This is why the general refinement theorem must restrict to well-formed operations (bytes inside
the constructed object). -/
theorem value_diff_out_of_range_construct :
    (diff 2 [.create 0 true (some 1) 8 1, .construct 0 [(100, 1)]]).isSome = true := by
  decide +kernel

end Diff
