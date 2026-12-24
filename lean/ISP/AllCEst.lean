import ISP.AllCPath
import ISP.CountOpAux

/-!
# Two additions to the main step of Lemma 10.4

* `countProj κ`: the coordinate projections of `⊕_n BlockSp (κ n)` satisfy `ProjSys` (`ISP/AllCPath.lean`), so the
  results of that file apply to the operators on this space.
* `sum_conv_le`: the estimate behind Lemma 10.4(c). If `α_{m-r} ≤ C_r M` for `r ≤ m`, then
  `∑_{j < m} ρ_j ∑_{s < m-j} γ_s α_{m-1-j-s} ≤ (∑_j ρ_j C_{2j+1}) (∑_s γ_s C_{2s+1}) M`. Here `C` is monotone and at
  least `1`, and `C_{j+s+1} ≤ C_{2j+1} C_{2s+1}`. So no distinction between small and large `j`, `s` is needed.
-/

namespace ISP.AllC

open Finset CountOp

/-- The coordinate projections of `⊕_n BlockSp (κ n)`. -/
noncomputable def countProj (κ : ℕ → Bool) : ProjSys (CountSp κ) where
  P := lpProjOn κ
  mul A B := ContinuousLinearMap.ext fun x => lpProjOn_lpProjOn_apply κ A B x
  add A B h := ContinuousLinearMap.ext fun x => lp.ext (funext fun j => by
    classical
    change lpProjOn κ (A ∪ B) x j = lpProjOn κ A x j + lpProjOn κ B x j
    rw [lpProjOn_apply, lpProjOn_apply, lpProjOn_apply]
    by_cases hA : j ∈ A
    · have hB : j ∉ B := Set.disjoint_left.1 h hA
      simp [hA, hB]
    · simp [hA])
  norm_le := norm_lpProjOn_le κ

theorem sum_conv_le {ρ γ C α : ℕ → ℝ} (hρ : ∀ j, 0 ≤ ρ j) (hγ : ∀ s, 0 ≤ γ s) (hC : ∀ n, 1 ≤ C n) (hCm : Monotone C)
    {R G M : ℝ} (hR : ∀ n, ∑ j ∈ range n, ρ j * C (2 * j + 1) ≤ R) (hG : ∀ n, ∑ s ∈ range n, γ s * C (2 * s + 1) ≤ G)
    (hM : 0 ≤ M) {m : ℕ} (hα : ∀ r ≤ m, α (m - r) ≤ C r * M) :
    ∑ j ∈ range m, ρ j * ∑ s ∈ range (m - j), γ s * α (m - 1 - j - s) ≤ R * G * M := by
  have hC0 : ∀ n, 0 ≤ C n := fun n => zero_le_one.trans (hC n)
  have hG0 : 0 ≤ G := by simpa using hG 0
  have h1 : ∀ j s, C (j + s + 1) ≤ C (2 * j + 1) * C (2 * s + 1) := fun j s => by
    rcases le_total j s with h | h
    · exact (hCm (by omega)).trans (le_mul_of_one_le_left (hC0 _) (hC _))
    · exact (hCm (by omega)).trans (le_mul_of_one_le_right (hC0 _) (hC _))
  have h2 : ∀ j ∈ range m, ρ j * ∑ s ∈ range (m - j), γ s * α (m - 1 - j - s) ≤ ρ j * C (2 * j + 1) * (G * M) :=
    fun j hj => by
      have hj' := mem_range.1 hj
      have h3 : ∑ s ∈ range (m - j), γ s * α (m - 1 - j - s) ≤ C (2 * j + 1) * (G * M) := by
        have h4 : ∀ s ∈ range (m - j), γ s * α (m - 1 - j - s) ≤ C (2 * j + 1) * M * (γ s * C (2 * s + 1)) :=
          fun s hs => by
            have hs' := mem_range.1 hs
            have h5 := hα (j + s + 1) (by omega)
            rw [show m - (j + s + 1) = m - 1 - j - s by omega] at h5
            have h6 := h5.trans (mul_le_mul_of_nonneg_right (h1 j s) hM)
            refine (mul_le_mul_of_nonneg_left h6 (hγ s)).trans (le_of_eq ?_)
            ring
        refine (sum_le_sum h4).trans ?_
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (hG _) (mul_nonneg (hC0 _) hM)).trans (le_of_eq ?_)
        ring
      refine (mul_le_mul_of_nonneg_left h3 (hρ j)).trans (le_of_eq ?_)
      ring
  refine (sum_le_sum h2).trans ?_
  rw [← sum_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hR m) (mul_nonneg hG0 hM)

end ISP.AllC
