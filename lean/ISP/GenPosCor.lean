import ISP.GenPosExists
import ISP.ThmFin
import ISP.FunctorIIIF

/-!
# Consequences of `genpos_exists` for finite lattices

The following results of "Attainable lattices after a counterexample to the invariant subspace problem", version 4, are
stated elsewhere in this record with the hypothesis `stmt_genpos_exists`. That statement is proved in
`ISP/GenPosExists.lean` (`ISP.genpos_exists`), so they hold without this hypothesis.

* `thmB_v4`: Theorem B (`thmFin`), from `ISP.thmFin`.
* `thm_gap_iii_i_all`: Theorem 9.1 (`thm:gappatterns`), (iii) ⇒ (i), from `ISP.thm_gap_iii_i`.
* `gapcases_b2_all`, `gapcases_c_all`: Corollary 9.2 (`cor:gapcases`), second assignment of (b), and (c), from
  `ISP.gapcases_b2_real` and `ISP.gapcases_c_real`.
-/

namespace ISP

/-- **Theorem B** (`thmFin`, version 4): for a finite lattice `L` and an assignment `δ` of `1` or `∞` to its covers,
there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism of `L` onto `Lat T` that carries `δ` to the
gap dimensions if and only if `δ` is admissible. -/
theorem thmB_v4 (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (δ : L → L → Bool) :
    GapRealizable L δ ↔ IsAdmissible3 L δ := thmFin genpos_exists L δ

/-- **Theorem 9.1** (`thm:gappatterns`), (iii) ⇒ (i). -/
theorem thm_gap_iii_i_all : stmt_thm_gap_iii_i := thm_gap_iii_i genpos_exists

/-- **Corollary 9.2(b)** (`cor:gapcases`), second assignment: the lattice `{0 < a < b < 1, 0 < c < d < 1}` (`a, b`
incomparable to `c, d`) with only `d ⊖ c` one-dimensional and all other gaps infinite-dimensional is realized by a
quasinilpotent operator on `ℓ²`. -/
theorem gapcases_b2_all : GapRealizable Lat6 lat6One := gapcases_b2_real genpos_exists

/-- **Corollary 9.2(c)** (`cor:gapcases`): `M₃` with one atom replaced by a two-element chain whose gap is
one-dimensional, and all other gaps infinite-dimensional, is realized by a quasinilpotent operator on `ℓ²`. -/
theorem gapcases_c_all : GapRealizable M3x m3xAssign := gapcases_c_real genpos_exists

end ISP
