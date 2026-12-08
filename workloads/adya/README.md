# Adya

Not a workload: Atul Adya's 1999 MIT PhD thesis, *Weak Consistency: A Generalized Theory and
Optimistic Implementations for Distributed Transactions*
([MIT-LCS-TR-786](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-786.pdf)), is where
the isolation-level definitions that Elle and determinismo's checks use come from (G0, G1a–c,
G2, G-single, PL-1 … PL-3, PL-SI). [lean/](lean/README.md) formalizes its theory (Chapters 3–4,
Appendix A) and the correctness of its mechanisms (Chapter 5, Appendix B, and a message-level
model of CLOCC with multistamps) in Lean 4; three of its results turn out to be false as stated
and are repaired there.
[lean/REVIEW.md](lean/REVIEW.md) reviews the thesis.
