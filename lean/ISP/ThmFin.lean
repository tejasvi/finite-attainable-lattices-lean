import ISP.SpecThmFin
import ISP.GapNecB
import ISP.GapII
import ISP.FunctorFinal

/-!
# Theorem B (finite lattices), relative to `stmt_genpos_exists`

`thmFin : stmt_thmFin`. "Only if" is Theorem 9.1 (i) ⇒ (ii) (`thm_gap_i_ii`, no premise). "If": an admissible `δ`
gives `(L, δ) ≅ L(M; k, κ)` for a gap datum by Theorem 9.1 (ii) ⇒ (iii) (`thm_gap_ii_iff_iii3`), and then a realization
by Theorem 9.1 (iii) ⇒ (i) (`thm_gap_iii_i`, from Theorem 9.8 and `stmt_genpos_exists`).
-/

namespace ISP

/-- **Theorem B** (`thmFin`, version 4), relative to the input `stmt_genpos_exists` from Lemma 9.7. -/
theorem thmFin : stmt_thmFin := fun hG L _ _ _ δ =>
  ⟨thm_gap_i_ii L δ, fun h => thm_gap_iii_i hG L δ ((thm_gap_ii_iff_iii3 L δ).1 h)⟩

end ISP
