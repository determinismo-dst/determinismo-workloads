/-
  The lease-client Lean models with determinismo's Lean SDK and the Lean Elle
  replica, in one Lean project: the Aeneas model of the Rust core
  (`LockCore`), determinismo's fault world (`Determinismo`), and Elle's
  consistency checker (`Elle`).

  This module only imports the existing libraries and checks that their
  interfaces are available at the same Lean version; the theorems are the
  libraries' own.
-/
import LockCore
import Determinismo
import Elle

open LockCore
open Determinismo
open Elle

-- The lease-client core's Aeneas theorems.
#check LockCore.step_spec
#check LockCore.fence_spec
#check LockCore.hold_window_spec
#check LockCore.is_valid_spec
#check LockCore.give_up_at_spec

-- determinismo's Lean SDK: the fault world and the history checker.
#check Determinismo.runCluster
#check Determinismo.World.checkInvariant
#check Determinismo.linearizable
#check Determinismo.explore

-- The Lean Elle replica: the service's checker and the list-append proof.
#check Elle.Service.check
#check Elle.ListAppend.check
#check Elle.R5.analyze_cycle_clean
#check Elle.R5.RR.rr_deployed_judge
