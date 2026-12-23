import ISP.SpecFunctorB

/-!
# `stmt_thm_functor_gap_b` implies `stmt_thm_functor_gap`

The conclusion of `stmt_thm_functor_gap_b` is that of `stmt_thm_functor_gap` with one more conjunct.
-/

namespace ISP

universe u

/-- Theorem 9.8 with part (b) (`stmt_thm_functor_gap_b`) implies the statement without it. -/
theorem thm_functor_gap_of_b (h : stmt_thm_functor_gap_b.{u}) : stmt_thm_functor_gap.{u} := by
  intro H _ _ _ _ D T Hm r hD hk0 hb hgp hr hkr
  obtain ⟨R, i1, i2, i3, X, S, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h H D T Hm r hD hk0 hb hgp hr hkr
  exact ⟨R, i1, i2, i3, X, S, h1, h2, h3, h4, h5, h6, h7, h8⟩

end ISP
