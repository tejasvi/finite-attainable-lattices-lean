import ISP.Main3
import ISP.CountRealizesBound
import ISP.WFFinBound

/-!
# Normalized powers and test vectors: the part of Lemma 10.5 that takes place in one infinite block

Let `A = β B` with `B`, `u`, exponents `m` and test vectors `ψ` as in `TVProps`, and let `W_s` be the limits of
`A^{m_n - s} / ‖A^{m_n}‖` along an ultrafilter (`tv_limits`). Let `z ∈ ℓ²`, and let `γ_1, γ_2, …` be numbers with
`∑ |γ_s| C_s < ∞`.

* `tendsto_row`: `⟨w, (A^{m_n} z + ∑_{1 ≤ s ≤ m_n} γ_s A^{m_n - s} u) / ‖A^{m_n}‖⟩` converges to
  `⟨w, W_0 z⟩ + ∑_s γ_s ⟨w, W_s u⟩`.
* `eq_zero_of_limit_zero`: if this limit is `0` for all `w`, and the numbers `|γ_s| C_s ‖ψ_n^{(1)}‖` are at most `K
  2^{-s}` for large `s` with `m_n ≤ s + 2`, then `z = 0`. The pairing with the test vectors `ψ_n^{(t)}` gives `γ_t = 0`
  for all `t`, and `W_0` is injective.

The proofs are those of `ISP/WFFinStep1.lean`, without the block space.
-/

namespace ISP.AllC

open scoped InnerProductSpace
open Filter Topology WFFinProof CountOp DistG57 CountReal

section Tv

variable {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2} {β : ℝ}

theorem ratio_nonneg (hB1 : ‖B‖ ≤ 1) (htv : TVProps B u m ψ) (hβ0 : 0 < β) (s : ℕ) :
    0 ≤ ratioConst ((β : ℂ) • B) m s := by
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  exact le_trans (inv_nonneg.2 (pow_nonneg hβ0.le s))
    (DistG3.inv_pow_le_ratioConst hβ0 hB1 htv.1 (fun n => (hBpos n).1) htv.2.2.1 s)

theorem norm_pow_pos (htv : TVProps B u m ψ) (hβ0 : 0 < β) (n : ℕ) : 0 < ‖((β : ℂ) • B) ^ m n‖ := by
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  exact norm_smul_pow_pos hβ0 (hBpos n).1

theorem tendsto_row (hB1 : ‖B‖ ≤ 1) (htv : TVProps B u m ψ) (hβ0 : 0 < β) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {W : ℕ → ell2 →L[ℂ] ell2}
    (hWot : ∀ s, Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM (‖((β : ℂ) • B) ^ m n‖⁻¹ •
      ((β : ℂ) • B) ^ (m n - s)) : ell2 →WOT[ℂ] ell2)) (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM (W s))))
    (z : ell2) {γ : ℕ → ℂ} (hγ0 : γ 0 = 0) (hγC : Summable fun s : ℕ => ‖γ s‖ * ratioConst ((β : ℂ) • B) m s)
    (w : ell2) :
    Tendsto (fun n => ⟪w, ((‖((β : ℂ) • B) ^ m n‖⁻¹ : ℝ) : ℂ) • (((β : ℂ) • B) ^ m n) z +
      ((‖((β : ℂ) • B) ^ m n‖⁻¹ : ℝ) : ℂ) • ∑ s ∈ Finset.Icc 1 (m n), γ s • (((β : ℂ) • B) ^ (m n - s)) u⟫_ℂ)
      (𝒰 : Filter ℕ) (𝓝 (⟪w, W 0 z⟫_ℂ + ∑' s : ℕ, γ s * ⟪w, W s u⟫_ℂ)) := by
  set A := (β : ℂ) • B with hA
  have hApos : ∀ n, 0 < ‖A ^ m n‖ := norm_pow_pos htv hβ0
  have hC0 : ∀ s, 0 ≤ ratioConst A m s := ratio_nonneg hB1 htv hβ0
  let Fop : ℕ → ℕ → ell2 →L[ℂ] ell2 := fun s n => ‖A ^ m n‖⁻¹ • A ^ (m n - s)
  have hFop_tendsto : ∀ (s : ℕ) (v : ell2), Tendsto (fun n => ⟪w, Fop s n v⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w, W s v⟫_ℂ) :=
    fun s v => (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hWot s)) v w
  let term : ℕ → ℕ → ℂ := fun n s => if s ≤ m n then γ s * ⟪w, Fop s n u⟫_ℂ else 0
  have hterm_tendsto : ∀ s : ℕ, Tendsto (fun n => term n s) (𝒰 : Filter ℕ) (𝓝 (γ s * ⟪w, W s u⟫_ℂ)) := by
    intro s
    refine ((hFop_tendsto s u).const_mul (γ s)).congr' ?_
    filter_upwards [h𝒰 (htv.1.eventually_ge_atTop s)] with n hn
    dsimp only [term]
    rw [ite_eq_left hn]
  have hterm_bound : ∀ n s : ℕ, ‖term n s‖ ≤ (‖w‖ * ‖u‖) * (‖γ s‖ * ratioConst A m s) := by
    intro n s
    dsimp only [term]
    split_ifs with hs
    · have hFnorm : ‖Fop s n‖ ≤ ratioConst A m s := by
        dsimp only [Fop]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hApos n).le), inv_mul_eq_div]
        exact norm_pow_sub_div_le_ratioConst hβ0 htv.2.2.1 hs
      rw [norm_mul]
      calc ‖γ s‖ * ‖⟪w, Fop s n u⟫_ℂ‖ ≤ ‖γ s‖ * (‖w‖ * (ratioConst A m s * ‖u‖)) :=
            mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
              (((Fop s n).le_opNorm _).trans (mul_le_mul_of_nonneg_right hFnorm (norm_nonneg _))) (norm_nonneg _)))
              (norm_nonneg _)
        _ = (‖w‖ * ‖u‖) * (‖γ s‖ * ratioConst A m s) := by ring
    · rw [norm_zero]
      have := hC0 s
      positivity
  have htsum_tendsto := tendsto_tsum_of_dominated_convergence (hγC.mul_left (‖w‖ * ‖u‖)) hterm_tendsto
    (Eventually.of_forall hterm_bound)
  refine ((hFop_tendsto 0 z).add htsum_tendsto).congr fun n => ?_
  have hts : ∑' s : ℕ, term n s = ∑ s ∈ Finset.Icc 1 (m n), γ s * ⟪w, Fop s n u⟫_ℂ := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (m n))]
    · refine Finset.sum_congr rfl fun s hs => ?_
      dsimp only [term]
      rw [ite_eq_left (Finset.mem_Icc.1 hs).2]
    · intro s hs
      dsimp only [term]
      by_cases hle : s ≤ m n
      · have hs0 : s = 0 := by
          by_contra hne
          exact hs (Finset.mem_Icc.2 ⟨by omega, hle⟩)
        rw [hs0, hγ0, zero_mul, ite_self]
      · rw [ite_eq_right hle]
  rw [hts, inner_add_right, inner_smul_right, inner_smul_right, inner_sum, Finset.mul_sum]
  congr 1
  · dsimp only [Fop]
    rw [Nat.sub_zero, smul_apply, CountReal.real_inner_smul_right]
  · refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [Fop]
    rw [inner_smul_right, smul_apply, CountReal.real_inner_smul_right]
    ring

theorem eq_zero_of_limit_zero (hB1 : ‖B‖ ≤ 1) (htv : TVProps B u m ψ) (hβ0 : 0 < β) {W : ℕ → ell2 →L[ℂ] ell2}
    (hWbd : ∀ s, ‖W s‖ ≤ ratioConst ((β : ℂ) • B) m s ∧ (β ^ s)⁻¹ ≤ ratioConst ((β : ℂ) • B) m s)
    (hWker : LinearMap.ker (W 0 : ell2 →ₗ[ℂ] ell2) = ⊥)
    (hWadj : ∀ n t, 2 ≤ n → 1 ≤ t → t + 1 ≤ m n → ‖ContinuousLinearMap.adjoint (W 0) (ψ n t)‖ ≤ 8 / 2 ^ n)
    (hWpair : ∀ n s t, 2 ≤ n → 1 ≤ s → s + 2 ≤ m n → 1 ≤ t → t + 2 ≤ m n →
      ‖(β : ℂ) ^ s * ⟪ψ n t, W s u⟫_ℂ - (if s = t then 1 else 0)‖ ≤ 4 / 2 ^ n)
    (z : ell2) {γ : ℕ → ℂ} (hγ0 : γ 0 = 0) (hγC : Summable fun s : ℕ => ‖γ s‖ * ratioConst ((β : ℂ) • B) m s)
    {K : ℝ} {s₀ : ℕ} (hγψ : ∀ n s, 2 ≤ n → s₀ ≤ s → m n ≤ s + 2 →
      ‖γ s‖ * ratioConst ((β : ℂ) • B) m s * ‖ψ n 1‖ ≤ K * (2 ^ s : ℝ)⁻¹)
    (hid : ∀ w : ell2, ⟪w, W 0 z⟫_ℂ + ∑' s : ℕ, γ s * ⟪w, W s u⟫_ℂ = 0) : z = 0 := by
  set A := (β : ℂ) • B with hA
  have hC0 : ∀ s, 0 ≤ ratioConst A m s := ratio_nonneg hB1 htv hβ0
  have hγ'_zero : ∀ t : ℕ, γ t = 0 := by
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact hγ0
    · set SγC : ℝ := ∑' s : ℕ, ‖γ s‖ * ratioConst A m s
      let tail2 : ℕ → ℝ := fun k => ∑' j : ℕ, (2 ^ (j + k) : ℝ)⁻¹
      let E : ℕ → ℝ := fun n => (8 / (2 : ℝ) ^ n) * ‖z‖ + (4 / (2 : ℝ) ^ n) * SγC + (K * ‖u‖) * tail2 (m n - 1)
      have hE_tendsto : Tendsto E atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (8 / (2 : ℝ) ^ n) * ‖z‖) atTop (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_const_div_two_pow 8).mul_const ‖z‖
        have h2 : Tendsto (fun n : ℕ => (4 / (2 : ℝ) ^ n) * SγC) atTop (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_const_div_two_pow 4).mul_const SγC
        have h3 : Tendsto (fun n : ℕ => (K * ‖u‖) * tail2 (m n - 1)) atTop (𝓝 0) := by
          have ht0 : Tendsto tail2 atTop (𝓝 0) := tendsto_sum_nat_add fun s : ℕ => (2 ^ s : ℝ)⁻¹
          simpa only [Function.comp_def, mul_zero] using (ht0.comp (tendsto_sub_one_atTop htv.1)).const_mul (K * ‖u‖)
        simpa only [add_zero] using (h1.add h2).add h3
      have hev : ∀ᶠ n in atTop, ‖γ t * (((β ^ t : ℝ) : ℂ)⁻¹)‖ ≤ E n := by
        obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (htv.1.eventually_ge_atTop (max (t + 2) (s₀ + 1)))
        refine eventually_atTop.2 ⟨max 2 n₁, fun n hn => ?_⟩
        have hn2 : 2 ≤ n := (le_max_left 2 n₁).trans hn
        have hmn := hn₁ n ((le_max_right 2 n₁).trans hn)
        have htm : t + 2 ≤ m n := (le_max_left _ _).trans hmn
        have hsim : s₀ + 1 ≤ m n := (le_max_right _ _).trans hmn
        set M : ℕ := m n - 1 with hM
        have htK : t ∈ Finset.range M := Finset.mem_range.2 (by omega)
        let f : ℕ → ℂ := fun s => γ s * ⟪ψ n t, W s u⟫_ℂ
        have hf_le : ∀ s, ‖f s‖ ≤ ‖ψ n t‖ * ‖u‖ * (‖γ s‖ * ratioConst A m s) := fun s => by
          dsimp only [f]
          rw [norm_mul]
          calc ‖γ s‖ * ‖⟪ψ n t, W s u⟫_ℂ‖ ≤ ‖γ s‖ * (‖ψ n t‖ * (ratioConst A m s * ‖u‖)) :=
                mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
                  (((W s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hWbd s).1 (norm_nonneg _))) (norm_nonneg _)))
                  (norm_nonneg _)
            _ = ‖ψ n t‖ * ‖u‖ * (‖γ s‖ * ratioConst A m s) := by ring
        have hf_sum : Summable f := Summable.of_norm_bounded (hγC.mul_left (‖ψ n t‖ * ‖u‖)) hf_le
        have hdecomp : γ t * (((β ^ t : ℝ) : ℂ)⁻¹) = -⟪ψ n t, W 0 z⟫_ℂ -
            ((∑ s ∈ Finset.range M, f s) - γ t * (((β ^ t : ℝ) : ℂ)⁻¹)) - ∑' j : ℕ, f (j + M) := by
          have h0 : ⟪ψ n t, W 0 z⟫_ℂ + ((∑ s ∈ Finset.range M, f s) + ∑' j : ℕ, f (j + M)) = 0 := by
            rw [hf_sum.sum_add_tsum_nat_add M]
            exact hid (ψ n t)
          linear_combination h0
        have hterm1 : ‖⟪ψ n t, W 0 z⟫_ℂ‖ ≤ (8 / (2 : ℝ) ^ n) * ‖z‖ := by
          rw [← ContinuousLinearMap.adjoint_inner_left]
          exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hWadj n t hn2 ht (by omega)) (norm_nonneg _))
        have hterm2 : ‖(∑ s ∈ Finset.range M, f s) - γ t * (((β ^ t : ℝ) : ℂ)⁻¹)‖ ≤ (4 / (2 : ℝ) ^ n) * SγC := by
          have hsing : γ t * (((β ^ t : ℝ) : ℂ)⁻¹) =
              ∑ s ∈ Finset.range M, if s = t then γ s * (((β ^ s : ℝ) : ℂ)⁻¹) else 0 := by
            rw [Finset.sum_ite_eq' (Finset.range M) t, ite_eq_left htK]
          rw [hsing, ← Finset.sum_sub_distrib]
          have hsum_le : ‖∑ s ∈ Finset.range M, (f s - if s = t then γ s * (((β ^ s : ℝ) : ℂ)⁻¹) else 0)‖ ≤
              ∑ s ∈ Finset.range M, (4 / (2 : ℝ) ^ n) * (‖γ s‖ * ratioConst A m s) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
            have hsK : s < M := Finset.mem_range.1 hs
            by_cases hs0 : s = 0
            · subst hs0
              have h0t : (0 : ℕ) ≠ t := by omega
              simp only [f, hγ0, zero_mul, h0t, ↓reduceIte, sub_zero, norm_zero, mul_zero]
              exact le_rfl
            · have hp := hWpair n s t hn2 (by omega) (by omega) ht htm
              have hβs : (β : ℂ) ^ s ≠ 0 := pow_ne_zero s (Complex.ofReal_ne_zero.2 hβ0.ne')
              have hrew : f s - (if s = t then γ s * (((β ^ s : ℝ) : ℂ)⁻¹) else 0) =
                  γ s * ((β : ℂ) ^ s)⁻¹ * ((β : ℂ) ^ s * ⟪ψ n t, W s u⟫_ℂ - (if s = t then 1 else 0)) := by
                dsimp only [f]
                split_ifs <;> · field_simp [hβs]; push_cast; ring
              rw [hrew, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
              calc ‖γ s‖ * (β ^ s)⁻¹ * ‖(β : ℂ) ^ s * ⟪ψ n t, W s u⟫_ℂ - (if s = t then 1 else 0)‖
                  ≤ ‖γ s‖ * ratioConst A m s * (4 / (2 : ℝ) ^ n) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (hWbd s).2 (norm_nonneg _)) hp (norm_nonneg _)
                      (mul_nonneg (norm_nonneg _) (hC0 s))
                _ = (4 / (2 : ℝ) ^ n) * (‖γ s‖ * ratioConst A m s) := by ring
          refine hsum_le.trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (hγC.sum_le_tsum (Finset.range M) fun s _ => mul_nonneg (norm_nonneg _) (hC0 s)) (by positivity)
        have hterm3 : ‖∑' j : ℕ, f (j + M)‖ ≤ (K * ‖u‖) * tail2 M := by
          have htsum_b : Summable fun j : ℕ => (K * ‖u‖) * (2 ^ (j + M) : ℝ)⁻¹ :=
            ((summable_nat_add_iff M).2 summable_inv_two_pow).mul_left _
          rw [← tsum_mul_left]
          refine tsum_of_norm_bounded htsum_b.hasSum fun j => (hf_le (j + M)).trans ?_
          have hψle : ‖ψ n t‖ ≤ ‖ψ n 1‖ := htv.2.2.2.1 n t ht
          have h5 := hγψ n (j + M) hn2 (by omega) (by omega)
          have h6 : 0 ≤ ‖γ (j + M)‖ * ratioConst A m (j + M) := mul_nonneg (norm_nonneg _) (hC0 _)
          calc ‖ψ n t‖ * ‖u‖ * (‖γ (j + M)‖ * ratioConst A m (j + M))
              ≤ ‖ψ n 1‖ * ‖u‖ * (‖γ (j + M)‖ * ratioConst A m (j + M)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hψle (norm_nonneg _)) h6
            _ = ‖γ (j + M)‖ * ratioConst A m (j + M) * ‖ψ n 1‖ * ‖u‖ := by ring
            _ ≤ K * (2 ^ (j + M) : ℝ)⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
            _ = (K * ‖u‖) * (2 ^ (j + M) : ℝ)⁻¹ := by ring
        rw [hdecomp]
        refine (norm_sub_le _ _).trans ?_
        refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
        rw [norm_neg]
        dsimp only [E]
        linarith
      have hle0 : ‖γ t * (((β ^ t : ℝ) : ℂ)⁻¹)‖ ≤ 0 := ge_of_tendsto hE_tendsto hev
      have hmul0 : γ t * (((β ^ t : ℝ) : ℂ)⁻¹) = 0 := norm_eq_zero.1 (le_antisymm hle0 (norm_nonneg _))
      have hne : (((β ^ t : ℝ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 (pow_pos hβ0 t).ne')
      exact (mul_eq_zero.1 hmul0).resolve_right hne
  have hW0 : W 0 z = 0 := by
    refine ext_inner_left ℂ fun w => ?_
    have hw := hid w
    have hsum0 : (∑' s : ℕ, γ s * ⟪w, W s u⟫_ℂ) = 0 :=
      (tsum_congr fun s => by rw [hγ'_zero s, zero_mul]).trans tsum_zero
    rw [hsum0, add_zero] at hw
    rw [hw, inner_zero_right]
  have hmemker : z ∈ LinearMap.ker (W 0 : ell2 →ₗ[ℂ] ell2) := hW0
  rwa [hWker, Submodule.mem_bot] at hmemker

end Tv

end ISP.AllC
