import ISP.SpecGapReal2
import ISP.FunctorFinal
import ISP.GapEx1

/-!
# Corollary 9.2(c) and the second assignment of 9.2(b): realizations relative to `stmt_genpos_exists`

The gap data are `gapN5c` on `M = N₅` (`k = 1` at `c`) and `gapM3` on `M = M₃` (`k = 1` at one atom), with
`(Lat6, lat6One) ≅ L(N₅; k, κ)` and `(M3x, m3xAssign) ≅ L(M₃; k, κ)` (`gapcases_b`, `gapcases_c`). Since `N₅` and `M₃`
are not distributive, the realizations come from Theorem 9.1 (iii) ⇒ (i) for general gap data (`thm_gap_iii_i_of`),
relative to Theorem 9.8 (`stmt_thm_functor_gap`) and the input `stmt_genpos_exists` from Lemma 9.7. With Theorem 9.8
proved (`thm_functor_gap`), `gapcases_b2_real` and `gapcases_c_real` are relative to `stmt_genpos_exists` only.
-/

namespace ISP

/-- **Corollary 9.2(b)**, second assignment: two incomparable two-element chains with only `d ⊖ c` one-dimensional
are realized, relative to Theorem 9.8 and `stmt_genpos_exists`. -/
theorem gapcases_b2_real_of (hF : stmt_thm_functor_gap.{0}) : stmt_gapcases_b2_real := fun hG => by
  obtain ⟨-, hD, hiso⟩ := gapcases_b
  obtain ⟨instL, -, hL⟩ := gap_lattice gapN5c hD
  exact thm_gap_iii_i_of hF hG Lat6 lat6One ⟨gapN5c, hD, instL, hL, hiso instL hL⟩

/-- **Corollary 9.2(c)**: `M₃` with one atom doubled by a one-dimensional gap is realized, relative to Theorem 9.8
and `stmt_genpos_exists`. -/
theorem gapcases_c_real_of (hF : stmt_thm_functor_gap.{0}) : stmt_gapcases_c_real := fun hG => by
  obtain ⟨hD, hiso⟩ := gapcases_c
  obtain ⟨instL, -, hL⟩ := gap_lattice gapM3 hD
  exact thm_gap_iii_i_of hF hG M3x m3xAssign ⟨gapM3, hD, instL, hL, hiso instL hL⟩

/-- **Corollary 9.2(b)**, second assignment, relative to `stmt_genpos_exists`. -/
theorem gapcases_b2_real : stmt_gapcases_b2_real := gapcases_b2_real_of thm_functor_gap

/-- **Corollary 9.2(c)**, relative to `stmt_genpos_exists`. -/
theorem gapcases_c_real : stmt_gapcases_c_real := gapcases_c_real_of thm_functor_gap

end ISP
