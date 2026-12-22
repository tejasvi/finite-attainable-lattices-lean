import ISP.Main9
import ISP.FunctorFinal
import ISP.NonQnB
import ISP.NonQnVC
import ISP.NonQn2D
import ISP.CountAllNec

/-!
# Version 4: Theorem 9.8, Theorem 9.1 (iii) ⇒ (i), Proposition 8.5, Theorem 10.1 necessity, assembled

* Theorem 9.8 for the functor of a gap datum with `k(0) = 0` (part (b) not stated as such), Theorem 9.1 (iii) ⇒ (i)
  relative to `stmt_genpos_exists` and, for gap data whose lattice `M` is distributive, relative to
  `stmt_A5_exists`, and the realizations of Corollary 9.2(a), (b) (first assignment) and Examples 9.3, 9.4
  relative to `stmt_A5_exists`: `ISP/FunctorFinal.lean` (statements in `ISP/SpecFunctor.lean`,
  `ISP/SpecGenPosDist.lean`, `ISP/SpecGapReal.lean`).
* Proposition 8.5 (i), (iii) and, relative to `stmt_A5_exists`, (ii): `ISP/NonQnB.lean`, `ISP/NonQnVC.lean`,
  `ISP/NonQn2D.lean` (statements in `ISP/SpecNonQn.lean`, `ISP/SpecNonQn2.lean`).
* Theorem 10.1, necessity, for every countable poset: `ISP/CountAllNec.lean` (statement in
  `ISP/SpecCountAll.lean`).
-/
