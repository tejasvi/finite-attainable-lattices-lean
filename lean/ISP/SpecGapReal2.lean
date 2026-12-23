import ISP.SpecFunctor
import ISP.SpecGapEx

/-!
# Lean statements: realization of the gap assignments of Corollary 9.2(c) and the second assignment of 9.2(b)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 4, Section 9 "Finite
lattices": Corollary 9.2 (`cor:gapcases`), "The following assignments are realized by quasinilpotent operators on
`ℓ²`", item (c) and the second assignment of (b), and the sentence after its proof: "Here [LG26] is needed only for (c)
and for the second assignment in (b)".

These are the cases whose gap data have a lattice `M` that is not distributive (`M = N₅` for the second assignment of
(b), `M = M₃` for (c)), so they follow from Theorem 9.1 (iii) ⇒ (i) for general gap data (`stmt_thm_gap_iii_i`,
`ISP/SpecFunctor.lean`). They are stated relative to the named premise `stmt_genpos_exists` of the record (the input
from Lemma 9.7, which uses the construction of [LG26], `ISP/SpecFunctor.lean`).

* `stmt_gapcases_b2_real` (**Corollary 9.2(b)**, second assignment): the lattice `Lat6` of two incomparable two-element
  chains with only the middle gap `d ⊖ c` one-dimensional and the other gaps infinite-dimensional (`lat6One`).
* `stmt_gapcases_c_real` (**Corollary 9.2(c)**): `M₃` with one atom replaced by a two-element chain whose gap is
  one-dimensional, all other gaps infinite-dimensional (`M3x` with `m3xAssign`).

Encoding choices (in addition to `ISP/SpecFunctor.lean` and `ISP/SpecGapEx.lean`).
* "Realized by a quasinilpotent operator on `ℓ²`" is `GapRealizable L δ` (`ISP/SpecFunctor.lean`): a quasinilpotent
  `T` on `ℓ²` and an order isomorphism `L ≃o Lat T` carrying `δ` to the gap dimensions (`1` or `∞`).
* The elements `a0, a1, b0, b1` of `Lat6` are the paper's `a, b, c, d` in `{0 < a < b < 1, 0 < c < d < 1}`, as in
  `stmt_gapcases_b` (`ISP/SpecGapEx.lean`), so `lat6One` makes `d ⊖ c` one-dimensional; in `M3x` the doubled atom is
  `p₀ < p₁`.
-/

namespace ISP

/-- **Corollary 9.2(b)** (`cor:gapcases`), second assignment, relative to `stmt_genpos_exists`: the lattice
`{0 < a < b < 1, 0 < c < d < 1}` (`a, b` incomparable to `c, d`) with only `d ⊖ c` one-dimensional and all other gaps
infinite-dimensional is realized by a quasinilpotent operator on `ℓ²`. -/
def stmt_gapcases_b2_real : Prop :=
  stmt_genpos_exists → GapRealizable Lat6 lat6One

/-- **Corollary 9.2(c)** (`cor:gapcases`), relative to `stmt_genpos_exists`: `M₃` with one atom replaced by a
two-element chain whose gap is one-dimensional, and all other gaps infinite-dimensional, is realized by a
quasinilpotent operator on `ℓ²`. -/
def stmt_gapcases_c_real : Prop :=
  stmt_genpos_exists → GapRealizable M3x m3xAssign

end ISP
