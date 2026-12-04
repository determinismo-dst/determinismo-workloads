import Elle.R5.Search
import Elle.R5.Reported
import Elle.R5.NoThrow
import Elle.R5.Analyze
import Elle.R5.NoThrowLA
import Elle.R5.RRCycle
import Elle.R5.RRWitness
import Elle.R5.RRNoThrow
import Elle.R5.RRKeys
import Elle.R5.RRDeployed
import Elle.R5.RRTxnOrder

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
/-- Rw-register's model: versions are distinct, and an external read is a version. -/
example := @RR.ver_inj
example := @RR.extRead_of
/-- What rw-register's graphs and explainers hold. -/
example := @RR.extIndex_inv
example := @RR.wrGraph_pair
example := @RR.txnGraph_pair
example := @RR.graphWith_ok
example := @RR.explainWr_some
example := @RR.explainWwRw_some
/-- Rw-register's version graphs: edges of the sources, sound from the initial state and, under
writes-follow-reads, from `:wfr-keys?`. -/
example := @RR.versionGraphs_edge
example := @RR.initialState_sound
example := @RR.wfr_sound
example := @RR.sources_sound
/-- Theorem 1 for rw-register: every edge leaves an `:ok` op, every step lifts, every reported
cycle shows what `classify` names it. -/
example := @RR.rr_pair
example := @RR.rr_step_lift
example := @RR.un_lift
example := @RR.unreadPairsRR_ok
example := @RR.rr_cycle_cleanU
example := @RR.rr_cycle_clean
example := @RR.rr_analyze_cycle_clean
example := @RR.rr_analyze_claim
example := @RR.rr_analyze_cycle_clean_wfr
/-- Its hypotheses hold together (a read skew, its clean interpretation, its G-single). -/
example := @RR.Witness.rr_hypotheses_satisfiable
example := @RR.Witness.skew_gsingle
/-- rw-register's check throws no exception: one writer per value, every edge explains, every
cycle classifies. -/
example := @RR.extIndex_sorted
example := @RR.wrGraph_some
example := @RR.rr_explainsU
example := @RR.rr_explains
example := @RR.cycles_noThrow_of
example := @RR.rr_analyze_noThrow
example := @RR.rr_check_noThrow
/-- rw-register's sequential-keys and linearizable-keys sources, sound where each key's versions
follow the process or real-time order. -/
example := @RR.kgOf_inv
example := @RR.vgOfEntry_edge
example := @RR.entry_edge_sound
example := @RR.txnGraphVG_sound
example := @RR.sources_sound_keys
example := @RR.rr_analyze_cycle_clean_keys
/-- D13's fix for rw-register (the deployed service's): `:info` writers committed where an `:ok`
read saw their write, stepping over versions only they wrote sound, Theorem 1 and no exception. -/
example := @RR.idxGet_op13
example := @RR.com_of_read
example := @RR.com_of_observed
example := @RR.tg_pair
example := @RR.vq_step
example := @RR.stepOverInfo_inv
example := @RR.stepOverInfo_sound
example := @RR.sources_sound13
example := @RR.vgsOf_sound
example := @RR.vgsOf_keys
example := @RR.rr_analyze_clean
example := @RR.rr_analyze_cycle_clean13
example := @RR.Witness.rr_hypotheses_satisfiable13
example := @RR.additionalGraphs_ok
example := @RR.rr_deployed_claim
example := @RR.rr_deployed_judge
example := @RR.la_deployed_claim
/-- The service's per-key real-time graph (strict-serializable-per-key): its edges leave `:ok` ops,
go forward from an op that completed before the target's invocation, and explain. -/
example := @Elle.R4.LA.realtimePerKeyGraph_src_ok_ix
example := @realtimePerKeyGraph_edge
example := @realtimePerKeyGraph_explained
/-- rw-register's transaction-order source, sound where each key's versions follow the places;
so Theorem 1 with every version-graph source. -/
example := @RR.kw_entry
example := @RR.txnOrder_edge
example := @RR.txnOrder_sound
example := @RR.sources_sound_all
example := @RR.rr_analyze_cycle_clean_all
example := @RR.rr_hypotheses_satisfiable_txn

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
#print axioms Elle.R5.RR.ver_inj
#print axioms Elle.R5.RR.txnGraph_pair
#print axioms Elle.R5.RR.wfr_sound
#print axioms Elle.R5.RR.rr_step_lift
#print axioms Elle.R5.RR.rr_analyze_cycle_clean
#print axioms Elle.R5.RR.rr_analyze_claim
#print axioms Elle.R5.RR.rr_analyze_cycle_clean_wfr
#print axioms Elle.R5.RR.Witness.rr_hypotheses_satisfiable
#print axioms Elle.R5.RR.rr_check_noThrow
#print axioms Elle.R5.RR.rr_analyze_cycle_clean_keys
#print axioms Elle.R5.RR.stepOverInfo_sound
#print axioms Elle.R5.RR.rr_analyze_clean
#print axioms Elle.R5.RR.rr_analyze_cycle_clean13
#print axioms Elle.R5.RR.Witness.rr_hypotheses_satisfiable13
#print axioms Elle.R5.RR.rr_deployed_claim
#print axioms Elle.R5.RR.rr_deployed_judge
#print axioms Elle.R5.RR.txnOrder_sound
#print axioms Elle.R5.RR.rr_analyze_cycle_clean_all
#print axioms Elle.R5.RR.rr_hypotheses_satisfiable_txn
#print axioms Elle.R5.RR.la_deployed_claim
#print axioms Elle.R5.realtimePerKeyGraph_edge
