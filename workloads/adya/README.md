# Adya

Not a workload: Atul Adya's 1999 MIT PhD thesis, *Weak Consistency: A Generalized Theory and
Optimistic Implementations for Distributed Transactions*
([MIT-LCS-TR-786](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-786.pdf)), is where
the isolation-level definitions that Elle and determinismo's checks use come from (G0, G1a–c,
G2, G-single, PL-1 … PL-3, PL-SI). [lean/](lean/README.md) formalizes its theory in Lean 4 and
checks its theorems; two of them turn out to be false as stated and are repaired there.
[lean/REVIEW.md](lean/REVIEW.md) reviews the thesis.
