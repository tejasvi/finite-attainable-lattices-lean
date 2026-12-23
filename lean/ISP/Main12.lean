import ISP.Main11
import ISP.ThmDistInfB
import ISP.ThmFin
import ISP.FunctorAll
import ISP.GenPosExists
import ISP.GenPosCor
import ISP.GenPosUse

/-!
# Version 4: Theorem B (finite lattices), Theorem 8.4 for general `δ` from the case `δ ≡ ∞`, Theorem 9.8 for every
functor, and operators in general position for every finite lattice, assembled

* Theorem B of version 4, relative to `stmt_genpos_exists`: `ISP/ThmFin.lean` (statement in `ISP/SpecThmFin.lean`).
* The deduction in the last paragraph of Section 9: `ISP/ThmDistInfA.lean`, `ISP/ThmDistInfB.lean` (statement in
  `ISP/SpecThmDistInf.lean`).
* Theorem 9.8 for every functor `F` with `F(0) = 0`: `ISP/FunctorAll.lean` (statements in `ISP/SpecFunctorAll.lean`).
* The proof of `stmt_genpos_exists`: `ISP/Base41A.lean` to `ISP/Base41O.lean`, `ISP/GenPosExists.lean`.
* Theorem B, Theorem 9.1, Corollary 9.2, Examples 9.3 and 9.4, and Theorem 8.4, (i) ⇔ (ii), without premises, and further
  consequences: `ISP/GenPosCor.lean`, `ISP/GenPosUse.lean`.
-/
