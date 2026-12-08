import Adya

/-!
Prints the axioms each headline theorem depends on. Run with `lake env lean Axioms.lean`.
Every line should list at most `propext`, `Classical.choice` and `Quot.sound` (Lean's standard
axioms); `sorryAx` would mean an unfinished proof.
-/

open Adya Adya.History Adya.PHistory Adya.Thor

-- Chapter 3: the DSG phenomena as stated (cycles) agree with the relational forms
#print axioms G0_iff_G0Cycle
#print axioms G1c_iff_G1cCycle
#print axioms G2_iff_G2Cycle
#print axioms GSingle_iff_GSingleCycle
-- Section 3.4: PL-3 is serializability
#print axioms PL3_iff_serializable
-- Section 3.4: the Flexibility Theorem
#print axioms PL1_of_preventative
#print axioms PL2_of_preventative
#print axioms PL3_of_preventative
#print axioms strict_P0
#print axioms strict_P1
#print axioms strict_P2
#print axioms EflexSerial_preventative
-- Section 4.1: Theorem 2+
#print axioms noGSingle_of_noDependMisses
#print axioms noDependMisses_of_noGSingle
#print axioms PL2plus_iff
#print axioms theorem2plus_counterexample
-- Section 4.3: Snapshot Isolation, Theorem 2
#print axioms PLSI_iff
#print axioms theorem2_counterexample
#print axioms GSIb_iff_GSIbCycle
#print axioms PLSI.PL2plus
-- Cerone and Gotsman
#print axioms SIrealizable_iff
#print axioms CG_iff_noCGCycle
#print axioms PL3.exists_PLSI
-- Examples
#print axioms hierarchy_strict
-- Section 3.3: mixed histories
#print axioms mixingCorrect_iff
#print axioms mixingCorrect_all_pl1
#print axioms mixingCorrect_all_pl2
#print axioms mixingCorrect_all_pl3
#print axioms mixingCorrect_of_locking
-- Sections 3.1.3, 3.2: predicates
#print axioms PL3_iff_of_noPred
#print axioms PL299_iff_of_noPred
#print axioms serial_of_PL3
#print axioms PL299_strictly_weaker
#print axioms Hatomicreads_not_PL2dd
-- Sections 3.2, 3.3.2, 3.4: G1-predA and PL-2′, predicate locking (P3), SQL statements
#print axioms G1predA.G1predB
#print axioms PL2d_strict
#print axioms PL3_of_preventative_pred
#print axioms P3_strict
#print axioms statement_atomic_of_PL3
#print axioms Hsql_statement
#print axioms Hsql_not_mixingCorrect_pl3
-- Section 3.5, Appendix A: running transactions
#print axioms ESingle_iff_dependMiss
#print axioms commitRO_ESingle_iff
#print axioms commitRO_E2_iff
#print axioms commitRO_RunP1_iff
#print axioms Hantidepcycle_EPL3
#print axioms HantidepcycleCommitted_not_PL3
-- Section 4.1.2: basic consistency
#print axioms basicConsistent_of_noGSingle
#print axioms PL2plus.basicConsistent
#print axioms basic_consistency_needs_PL2plus
-- Section 4.2: PL-2L
#print axioms Unfold.PL2L.lockMonotonic
#print axioms gmonotonicR_iff_not_lockMonotonic
#print axioms lockMonotonic_counterexample
#print axioms PL2plus.PL2L
#print axioms PL2L_strictly_weaker
#print axioms gmonotonic_iff_not_lockMonotonic_of_rbw
#print axioms HlmU_not_readBeforeWrite
-- Appendix A: EPL-2L and EPL-MSR on the UTG
#print axioms emonotonic_iff_not_lockMonotonic
#print axioms Unfold.EPL2L_of_EPL2plus
#print axioms Unfold.EPLMSR.EPL2L
#print axioms EPL2L_strictly_weaker
-- Section 4.5: PL-MSR
#print axioms Unfold.PLMSR.PL2L
#print axioms PLMSR_PL2plus_incomparable
-- Sections 4.6, 4.7, 4.9: PL-CS, PL-3U, PL-SS
#print axioms GCursorAt_iff_GCursorCycle
#print axioms PL2plus.PLCS
#print axioms GUpdate_iff_updateConflictMiss
#print axioms PL3U.PL2plus
#print axioms PLSS_iff
#print axioms more_levels_strict
-- Chapter 5: CLOCC and multistamps
#print axioms CLOCCRun.mixingCorrect
#print axioms CLOCCRun.PL3
#print axioms CLOCCRun.PL2
#print axioms CLOCCRun.ts_forward
#print axioms clocc_blind_counterexample
#print axioms cover_of_merge
#print axioms MultistampRun.noDependMisses
#print axioms MultistampRun.noGSingle
-- Sections 5.3.5, 5.4, Appendix B: more mechanisms
#print axioms StampedReads.EPL2plus
#print axioms StampedReads.EPL3U
#print axioms StampedReads.EPL3
#print axioms StampedReads.globalCausality
#print axioms StampedReads.localCausality
#print axioms StampedReads.readFromNoMiss
#print axioms PL3U_of_stamps
#print axioms causality_not_isolation
#print axioms Unfold.StampedRun.lockMonotonic
#print axioms Unfold.StampedRun.EPL2L
#print axioms Unfold.StampedRun.PL2L
#print axioms Unfold.StampedRun.PL2L_readOnly
#print axioms WatermarkRead.PL3
#print axioms WatermarkRead.EPL3
#print axioms watermark_lt_counterexample
-- A message-level model of CLOCC with invalidations and multistamps
#print axioms Reachable.inv
#print axioms reachable_mixingCorrect
#print axioms reachable_PL3
#print axioms reachable_localPL2plus
#print axioms ex4_nonvacuous
