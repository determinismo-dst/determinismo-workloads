import Lean

/-- The lemmas the symbolic execution of generated code rewrites with. -/
register_simp_attr sx

/-- The lemmas its side conditions are discharged with. -/
register_simp_attr sxd

/-- Conditional lemmas, for the results once the program is gone. -/
register_simp_attr sxc
