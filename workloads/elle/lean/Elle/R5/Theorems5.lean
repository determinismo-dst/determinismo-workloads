import Elle.R5.Search
import Elle.R5.Reported

/-!
# Round 5: the headline theorems, and their axioms

Every theorem here holds for every graph and every history (no bound on their size), with no
`sorry`, no `native_decide` and no axiom beyond Lean's three (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Elle.R5.Theorems5

open Elle Elle.R5

/-- The cycle search returns cycles of its graph. -/
example := @bfsSearch_closedWalk
example := @searchFromOpN_closedWalk
/-- The search terminates: each nested search has fewer edges, and the depth never runs out. -/
example := @select_trimmed_lt
example := @searchFromOpN_enough
/-- `search-from-op` and `trim-loop` satisfy bfs.clj's equations. -/
example := @searchFromOp_unfold
/-- The replica's orders. -/
example := @default_orderOK
example := @ofRank_orderOK
/-- Every cycle `cycles` reports is a closed walk of the analysis's graph, explained. -/
example := @cyclesE_ok
/-- Theorem 1 for every cycle Elle reports, list-append. -/
example := @reported_cycle_clean

end Elle.R5.Theorems5

#print axioms Elle.R5.bfsSearch_closedWalk
#print axioms Elle.R5.select_trimmed_lt
#print axioms Elle.R5.searchFromOpN_enough
#print axioms Elle.R5.searchFromOp_unfold
#print axioms Elle.R5.default_orderOK
#print axioms Elle.R5.ofRank_orderOK
#print axioms Elle.R5.cyclesE_ok
#print axioms Elle.R5.reported_cycle_clean
