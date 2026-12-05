import Diff.ListProps
import Diff.InterpProps

/-!
# More properties of the generated `Interpreter::Undo`

Longer lists, several `N`, and the error paths, stated directly about
`Gen.«clang::Interpreter::Undo(unsigned int)»`.
-/

namespace Diff

open Cpp Gen

/-- Three fragment-encoded PTUs. -/
def abc : List Val := [.fn "a", .fn "b", .fn "c"]

/-- `Undo(1)` on three PTUs leaves the first two. -/
theorem gen_undo_three_one :
    (genUndo abc 1).map (fun r => (r.ok, r.size, tuNames r.tus)) =
      some (true, 2, ["a", "b"]) := by
  decide +kernel

/-- `Undo(2)` on three PTUs leaves the first. -/
theorem gen_undo_three_two :
    (genUndo abc 2).map (fun r => (r.ok, r.size, tuNames r.tus)) =
      some (true, 1, ["a"]) := by
  decide +kernel

/-- `Undo(3)` on three PTUs empties the list. -/
theorem gen_undo_three_three :
    (genUndo abc 3).map (fun r => (r.ok, r.size, tuNames r.tus)) =
      some (true, 0, []) := by
  decide +kernel

/-- `Undo(4)` on three PTUs errors before the loop and leaves them untouched. -/
theorem gen_undo_three_four_error :
    (genUndo abc 4).map (fun r => (r.ok, r.size, tuNames r.tus)) =
      some (false, 3, ["a", "b", "c"]) := by
  decide +kernel

/-- `Undo(0)` on three PTUs succeeds and changes nothing. -/
theorem gen_undo_three_zero :
    (genUndo abc 0).map (fun r => (r.ok, r.size, tuNames r.tus)) =
      some (true, 3, ["a", "b", "c"]) := by
  decide +kernel

/-- `Undo(4)` on four PTUs empties the list. -/
theorem gen_undo_four_four :
    (genUndo [.fn "a", .fn "b", .fn "c", .fn "d"] 4).map
      (fun r => (r.ok, r.size, tuNames r.tus)) = some (true, 0, []) := by
  decide +kernel

end Diff
