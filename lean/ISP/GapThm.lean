import ISP.GapA4
import ISP.GapDoub
import ISP.GapEx2

/-!
# Theorem `thm:gappatterns`, (ii) ⇔ (iii), from (ii) ⇒ (iii)

* `isAdmissible_of_gapIso`: an assignment isomorphic to the assignment of a gap datum is admissible (from
  `gap_iii_ii` and `DoubCore.isAdmissible_of_orderIso`).
* `thm_gap_ii_iff_iii_of : stmt_gap_ii_iii → stmt_thm_gap_ii_iff_iii`.
-/

namespace ISP

open Gap DoubCore

/-- An assignment isomorphic to that of `L(M; k, κ)` is admissible. -/
theorem isAdmissible_of_gapIso {L : Type} [Lattice L] [BoundedOrder L] {δ : L → L → Bool} {D : GapDatum}
    (hD : IsGapDatum D) (instL : Lattice (GapLat D)) (hL : IsGapLat D instL) (h : IsGapIso L δ D instL) :
    IsAdmissible L δ := by
  obtain ⟨e, he⟩ := h
  let instB : @BoundedOrder (GapLat D) instL.toLE := gapBoundedOrder hD instL hL
  have hadm := gap_iii_ii D hD instL instB hL
  refine @isAdmissible_of_orderIso (GapLat D) L instL instB _ _ gapAssign δ e.symm (fun a b hab => ?_) hadm
  have hc : e.symm a ⋖ e.symm b := (orderIso_covBy_iff e.symm).mpr hab
  rw [he _ _ hc]
  simp

/-- **Theorem `thm:gappatterns`, (ii) ⇔ (iii)**, from (ii) ⇒ (iii). -/
theorem thm_gap_ii_iff_iii_of (h : stmt_gap_ii_iii) : stmt_thm_gap_ii_iff_iii := by
  intro L _ _ _ δ
  constructor
  · intro hadm
    obtain ⟨_, D, hD, hiso⟩ := h L δ hadm
    obtain ⟨e, he, -, -, -⟩ := hiso (gapLattice hD) (isGapLat_gapLattice hD)
    exact ⟨D, hD, gapLattice hD, isGapLat_gapLattice hD, e, he⟩
  · rintro ⟨D, hD, instL, hL, hiso⟩
    exact isAdmissible_of_gapIso hD instL hL hiso

end ISP
