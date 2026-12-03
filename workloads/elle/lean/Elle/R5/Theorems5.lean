import Elle.R5.Search
import Elle.R5.Reported
import Elle.R5.NoThrow
import Elle.R5.Analyze
import Elle.R5.NoThrowLA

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
/-- `pair-index` pairs both ways; the process and real-time graphs go forward and explain. -/
example := @pairIndex_symm
example := @processGraph_edge
example := @realtimeGraph_edge
/-- Every edge explains; unexplained-by-list-append steps go forward; a cycle always classifies. -/
example := @combined_explained
example := @combined_forward
example := @classify_some
/-- Theorem 1 for every cycle list-append's check reports. -/
example := @analyze_cycles_ok
example := @analyze_cycle_clean
/-- List-append's cycle analysis throws no exception. -/
example := @cycleInSccOfType_noThrow
example := @la_cycles_noThrow
/-- A timed-out search's fallback cycle is a cycle of its graph. -/
example := @fallbackCycle_walk
example := @cycleCasesInSccE_ok_any
/-- List-append's check throws no exception (D8's fix, unique appends). -/
example := @verifyMopTypes_none
example := @verifyUniqueAppends_none
example := @dirtyUpdateCases_some
example := @preprocess_ok
example := @analyze_noThrow

end Elle.R5.Theorems5

#print axioms Elle.R5.bfsSearch_closedWalk
#print axioms Elle.R5.select_trimmed_lt
#print axioms Elle.R5.searchFromOpN_enough
#print axioms Elle.R5.searchFromOp_unfold
#print axioms Elle.R5.default_orderOK
#print axioms Elle.R5.ofRank_orderOK
#print axioms Elle.R5.cyclesE_ok
#print axioms Elle.R5.reported_cycle_clean
#print axioms Elle.R5.pairIndex_symm
#print axioms Elle.R5.combined_explained
#print axioms Elle.R5.classify_some
#print axioms Elle.R5.la_cycles_noThrow
#print axioms Elle.R5.analyze_cycle_clean
#print axioms Elle.R5.fallbackCycle_walk
#print axioms Elle.R5.verifyUniqueAppends_none
#print axioms Elle.R5.analyze_noThrow
