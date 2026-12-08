import Adya

/-!
Prints the axioms each headline theorem depends on. Run with `lake env lean Axioms.lean`.
Every line should list at most `propext`, `Classical.choice` and `Quot.sound` (Lean's standard
axioms); `sorryAx` would mean an unfinished proof.
-/

open Adya Adya.History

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
