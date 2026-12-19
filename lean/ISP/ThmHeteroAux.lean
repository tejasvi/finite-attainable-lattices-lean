import ISP.Spec19
import ISP.Graph
import ISP.DistLimits

/-!
# Theorem 7.5 (v3: Theorem 7.7): powers, decay bounds, and ultrafilter weak-limit identity

Auxiliary lemmas for `ISP.thm_hetero_gen`:
* `WithLp 2` norm/inner-product helpers, weak closedness of closed subspaces along ultrafilters,
  and elementary geometric-series limits;
* explicit power formulas `blockOp_rank1_pow_snd` and `blockOp_rank1_pow_fst` for the block
  operator `T = [[A, u ⊗ v^*], [0, B]]` on `ℓ² ⊕ H₂`;
* consequences of the decay bounds `DecayCond A m ψ B`;
* `exists_scalar_id`: passing to an ultrafilter weak limit of `‖A^{m_k}‖⁻¹ T^{m_k} p₀` for a
  vector `p₀ ∈ M` with `M ∩ (ℓ² ⊕ 0) = 0`, using `ISP.tv_limits`, `ISP.weak_lim` and dominated
  convergence (`tendsto_tsum_of_dominated_convergence`), gives WOT limit operators `W_s` and
  `⟪w, W_0 p₀.fst⟫ + ∑'_j ⟪v, B^j p₀.snd⟫ ⟪w, W_{j + 1} u⟫ = 0` for every `w ∈ ℓ²`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace ThmHeteroProof

/-! ### General Hilbert-space, real-analysis, and `WithLp` auxiliaries -/

section Aux

variable {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

omit [InnerProductSpace ℂ H₁] [InnerProductSpace ℂ H₂] in
theorem norm_toLp_le (a : H₁) (b : H₂) :
    ‖(WithLp.toLp 2 (a, b) : WithLp 2 (H₁ × H₂))‖ ≤ ‖a‖ + ‖b‖ := by
  have e : (WithLp.toLp 2 (a, b) : WithLp 2 (H₁ × H₂)) =
      WithLp.toLp 2 (a, 0) + WithLp.toLp 2 (0, b) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

omit [InnerProductSpace ℂ H₁] [InnerProductSpace ℂ H₂] in
theorem norm_le_fst_add_snd (q : WithLp 2 (H₁ × H₂)) : ‖q‖ ≤ ‖q.fst‖ + ‖q.snd‖ := by
  have e : q = WithLp.toLp 2 (q.fst, q.snd) := GraphCrit.ext_fst_snd rfl rfl
  rw [e]
  exact norm_toLp_le q.fst q.snd

theorem inner_prod_eq (p q : WithLp 2 (H₁ × H₂)) :
    ⟪p, q⟫_ℂ = ⟪p.fst, q.fst⟫_ℂ + ⟪p.snd, q.snd⟫_ℂ := rfl

theorem real_inner_smul_right (w x : ell2) (r : ℝ) :
    ⟪w, r • x⟫_ℂ = (r : ℂ) * ⟪w, x⟫_ℂ := by
  rw [← algebraMap_smul ℂ r x, inner_smul_right, RCLike.algebraMap_eq_ofReal]
  rfl

/-- A closed subspace of a Hilbert space is weakly closed along ultrafilters. -/
theorem mem_of_weak_tendsto [CompleteSpace H] {M : Submodule ℂ H} (hM : IsClosed (M : Set H))
    {x : ℕ → H} (hx : ∀ k, x k ∈ M) {𝒰 : Ultrafilter ℕ} {y : H}
    (hy : ∀ w : H, Tendsto (fun k => ⟪w, x k⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w, y⟫_ℂ)) : y ∈ M := by
  have hyoo : y ∈ Mᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro ξ hξ
    have h0 : (fun k => ⟪ξ, x k⟫_ℂ) = fun _ => (0 : ℂ) := funext fun k => by
      rw [← inner_conj_symm, hξ (x k) (hx k), map_zero]
    have ht := hy ξ
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  rwa [Submodule.orthogonal_orthogonal_eq_closure, hM.submodule_topologicalClosure_eq] at hyoo

theorem pow_apply_mem (T : H →L[ℂ] H) {M : Submodule ℂ H} (hM : ∀ z ∈ M, T z ∈ M) :
    ∀ (k : ℕ) (z : H), z ∈ M → (T ^ k) z ∈ M
  | 0, z, hz => by rw [pow_zero, one_apply_eq_self]; exact hz
  | k + 1, z, hz => by
      rw [pow_succ', mul_apply_eq_comp]
      exact hM _ (pow_apply_mem T hM k z hz)

theorem summable_inv_two_pow : Summable fun j : ℕ => (2 ^ j : ℝ)⁻¹ := by
  have h := summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  exact h.congr fun j => inv_pow 2 j

theorem tendsto_const_div_two_pow (c : ℝ) :
    Tendsto (fun n : ℕ => c / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) (by norm_num)
  have h' : Tendsto (fun n : ℕ => c * (1 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [pow_zero, mul_zero] using h.const_mul c
  refine h'.congr fun n => ?_
  ring

theorem tendsto_inv_two_pow : Tendsto (fun n : ℕ => (2 ^ n : ℝ)⁻¹) atTop (𝓝 0) := by
  refine (tendsto_const_div_two_pow 1).congr fun n => ?_
  rw [one_div]

theorem tendsto_sub_two_atTop {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => m n - 2) atTop atTop := by
  rw [tendsto_atTop] at hm ⊢
  intro b
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hm (b + 2))
  exact eventually_atTop.2 ⟨N, fun n hn => by have := hN n hn; omega⟩

end Aux

/-! ### Powers of the block operator `[[A, u ⊗ v^*], [0, B]]` -/

section BlockPow

variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

theorem blockOp_rank1_pow_snd (A : ell2 →L[ℂ] ell2) (u : ell2) (B : H₂ →L[ℂ] H₂) (v : H₂)
    (p : WithLp 2 (ell2 × H₂)) :
    ∀ k : ℕ, ((blockOp A ((innerSL ℂ v).smulRight u) B ^ k) p).snd = (B ^ k) p.snd
  | 0 => by rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
  | k + 1 => by
      rw [pow_succ', mul_apply_eq_comp, GraphCrit.blockOp_snd,
        blockOp_rank1_pow_snd A u B v p k, pow_succ', mul_apply_eq_comp]

theorem blockOp_rank1_pow_fst (A : ell2 →L[ℂ] ell2) (u : ell2) (B : H₂ →L[ℂ] H₂) (v : H₂)
    (p : WithLp 2 (ell2 × H₂)) :
    ∀ k : ℕ, ((blockOp A ((innerSL ℂ v).smulRight u) B ^ k) p).fst =
      (A ^ k) p.fst +
        ∑ j ∈ Finset.range k, ⟪v, (B ^ j) p.snd⟫_ℂ • (A ^ (k - (j + 1))) u
  | 0 => by
      rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self, Finset.range_zero,
        Finset.sum_empty, add_zero]
  | k + 1 => by
      rw [pow_succ', mul_apply_eq_comp, GraphCrit.blockOp_fst,
        blockOp_rank1_pow_fst A u B v p k, blockOp_rank1_pow_snd A u B v p k]
      change A ((A ^ k) p.fst +
          ∑ j ∈ Finset.range k, ⟪v, (B ^ j) p.snd⟫_ℂ • (A ^ (k - (j + 1))) u) +
        ⟪v, (B ^ k) p.snd⟫_ℂ • u = _
      rw [map_add, map_sum, Finset.sum_range_succ, ← add_assoc]
      congr 1
      · congr 1
        · rw [pow_succ', mul_apply_eq_comp]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j < k := Finset.mem_range.1 hj
          have hexp : k - (j + 1) + 1 = k + 1 - (j + 1) := by omega
          rw [map_smul, ← mul_apply_eq_comp, ← pow_succ', hexp]
      · rw [Nat.sub_self, pow_zero, one_apply_eq_self]

end BlockPow

/-! ### Decay inequalities -/

section Decay

variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The decay conditions of Theorem 7.5 (`thm:hetero`). -/
abbrev DecayCond (A : ell2 →L[ℂ] ell2) (m : ℕ → ℕ) (ψ : ℕ → ℕ → ell2) (B : H₂ →L[ℂ] H₂) : Prop :=
  ∀ i, 1 ≤ i →
    ‖B ^ i‖ * 2 ^ i * (1 + ratioConst A m (i + 1)) ≤ 1 ∧
    (∀ n, m n = i → ‖B ^ i‖ * 2 ^ i ≤ ‖A ^ i‖) ∧
    ∀ n, 2 ≤ n → m n ≤ i + 2 → ‖B ^ i‖ * 2 ^ i * (1 + ratioConst A m (i + 1) * ‖ψ n 1‖) ≤ 1

theorem norm_B_pow_le {A : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2} {B : H₂ →L[ℂ] H₂}
    (hdec : DecayCond A m ψ B) {i : ℕ} (hi : 1 ≤ i) (hC : 0 ≤ ratioConst A m (i + 1)) :
    ‖B ^ i‖ ≤ (2 ^ i : ℝ)⁻¹ := by
  have h1 : ‖B ^ i‖ * (2 : ℝ) ^ i ≤ 1 := by
    have h := (hdec i hi).1
    have hge : 1 ≤ 1 + ratioConst A m (i + 1) := by linarith
    calc ‖B ^ i‖ * (2 : ℝ) ^ i = ‖B ^ i‖ * (2 : ℝ) ^ i * 1 := (mul_one _).symm
      _ ≤ ‖B ^ i‖ * (2 : ℝ) ^ i * (1 + ratioConst A m (i + 1)) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
      _ ≤ 1 := h
  rw [← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) i)]
  exact h1

theorem norm_B_pow_mul_ratio_le {A : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    {B : H₂ →L[ℂ] H₂} (hdec : DecayCond A m ψ B) {i : ℕ} (hi : 1 ≤ i) :
    ‖B ^ i‖ * ratioConst A m (i + 1) ≤ (2 ^ i : ℝ)⁻¹ := by
  have h1 : ‖B ^ i‖ * ratioConst A m (i + 1) * (2 : ℝ) ^ i ≤ 1 := by
    have h := (hdec i hi).1
    have hle : ratioConst A m (i + 1) ≤ 1 + ratioConst A m (i + 1) := by linarith
    calc ‖B ^ i‖ * ratioConst A m (i + 1) * (2 : ℝ) ^ i
        = ‖B ^ i‖ * (2 : ℝ) ^ i * ratioConst A m (i + 1) := by ring
      _ ≤ ‖B ^ i‖ * (2 : ℝ) ^ i * (1 + ratioConst A m (i + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ 1 := h
  rw [← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) i)]
  exact h1

theorem norm_inv_A_mul_B_le {A : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    {B : H₂ →L[ℂ] H₂} (hdec : DecayCond A m ψ B) {k : ℕ} (hmk : 1 ≤ m k)
    (hApos : 0 < ‖A ^ m k‖) :
    ‖A ^ m k‖⁻¹ * ‖B ^ m k‖ ≤ (2 ^ m k : ℝ)⁻¹ := by
  have h := (hdec (m k) hmk).2.1 k rfl
  rw [inv_mul_eq_div, ← one_div, div_le_div_iff₀ hApos (pow_pos (by norm_num : (0 : ℝ) < 2) (m k)),
    one_mul]
  exact h

theorem norm_B_pow_mul_ratio_psi_le {A : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    {B : H₂ →L[ℂ] H₂} (hdec : DecayCond A m ψ B) {i n : ℕ} (hi : 1 ≤ i) (hn : 2 ≤ n)
    (hmn : m n ≤ i + 2) :
    ‖B ^ i‖ * ratioConst A m (i + 1) * ‖ψ n 1‖ ≤ (2 ^ i : ℝ)⁻¹ := by
  have h1 : ‖B ^ i‖ * ratioConst A m (i + 1) * ‖ψ n 1‖ * (2 : ℝ) ^ i ≤ 1 := by
    have h := (hdec i hi).2.2 n hn hmn
    have hle : ratioConst A m (i + 1) * ‖ψ n 1‖ ≤ 1 + ratioConst A m (i + 1) * ‖ψ n 1‖ := by
      linarith
    calc ‖B ^ i‖ * ratioConst A m (i + 1) * ‖ψ n 1‖ * (2 : ℝ) ^ i
        = ‖B ^ i‖ * (2 : ℝ) ^ i * (ratioConst A m (i + 1) * ‖ψ n 1‖) := by ring
      _ ≤ ‖B ^ i‖ * (2 : ℝ) ^ i * (1 + ratioConst A m (i + 1) * ‖ψ n 1‖) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ 1 := h
  rw [← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) i)]
  exact h1

theorem norm_inner_B_pow_le {A : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    {B : H₂ →L[ℂ] H₂} (hdec : DecayCond A m ψ B) (hC : ∀ s, 0 ≤ ratioConst A m s)
    (v z₀ : H₂) (j : ℕ) :
    ‖⟪v, (B ^ j) z₀⟫_ℂ‖ ≤ ‖v‖ * ‖z₀‖ * (2 ^ j : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, one_apply_eq_self, pow_zero, inv_one, mul_one]
    exact norm_inner_le_norm v z₀
  · calc ‖⟪v, (B ^ j) z₀⟫_ℂ‖
        ≤ ‖v‖ * ‖(B ^ j) z₀‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖B ^ j‖ * ‖z₀‖) :=
          mul_le_mul_of_nonneg_left ((B ^ j).le_opNorm z₀) (norm_nonneg v)
      _ = ‖v‖ * ‖z₀‖ * ‖B ^ j‖ := by ring
      _ ≤ ‖v‖ * ‖z₀‖ * (2 ^ j : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_B_pow_le hdec hj (hC (j + 1))) (by positivity)

theorem norm_coeff_mul_ratio_le {A : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    {B : H₂ →L[ℂ] H₂} (hdec : DecayCond A m ψ B) (hC : ∀ s, 0 ≤ ratioConst A m s)
    (v z₀ : H₂) (j : ℕ) :
    ‖⟪v, (B ^ j) z₀⟫_ℂ‖ * ratioConst A m (j + 1) ≤
      (‖v‖ * ‖z₀‖ * (ratioConst A m 1 + 1)) * (2 ^ j : ℝ)⁻¹ := by
  have hC1 : 0 ≤ ratioConst A m 1 := hC 1
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, one_apply_eq_self, zero_add, pow_zero, inv_one, mul_one]
    calc ‖⟪v, z₀⟫_ℂ‖ * ratioConst A m 1
        ≤ (‖v‖ * ‖z₀‖) * ratioConst A m 1 :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm v z₀) hC1
      _ ≤ ‖v‖ * ‖z₀‖ * (ratioConst A m 1 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · calc ‖⟪v, (B ^ j) z₀⟫_ℂ‖ * ratioConst A m (j + 1)
        ≤ (‖v‖ * (‖B ^ j‖ * ‖z₀‖)) * ratioConst A m (j + 1) :=
          mul_le_mul_of_nonneg_right
            ((norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left ((B ^ j).le_opNorm z₀) (norm_nonneg v)))
            (hC (j + 1))
      _ = ‖v‖ * ‖z₀‖ * (‖B ^ j‖ * ratioConst A m (j + 1)) := by ring
      _ ≤ ‖v‖ * ‖z₀‖ * (2 ^ j : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_B_pow_mul_ratio_le hdec hj) (by positivity)
      _ = ‖v‖ * ‖z₀‖ * 1 * (2 ^ j : ℝ)⁻¹ := by ring
      _ ≤ (‖v‖ * ‖z₀‖ * (ratioConst A m 1 + 1)) * (2 ^ j : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)

end Decay

/-! ### Weak limit and dominated convergence -/

section WeakLimitId

variable {H₂ : Type} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Passing to an ultrafilter weak limit gives the limit operators `W` and the scalar identity
`⟪w, W 0 p₀.fst⟫ + ∑'_j ⟪v, B^j p₀.snd⟫ ⟪w, W (j + 1) u⟫ = 0` for every `w : ell2`. -/
theorem exists_scalar_id {A : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    {B : H₂ →L[ℂ] H₂} {v : H₂} (hAtr : IsTransitive A) (hA1 : ‖A‖ ≤ 1)
    (hTV : TVProps A u m ψ) (hdec : DecayCond A m ψ B)
    {M : Submodule ℂ (WithLp 2 (ell2 × H₂))}
    (hM : M ∈ Lat (blockOp A ((innerSL ℂ v).smulRight u) B))
    (hnone : ∀ x : ell2, WithLp.toLp 2 (x, (0 : H₂)) ∈ M → x = 0)
    {p₀ : WithLp 2 (ell2 × H₂)} (hp₀ : p₀ ∈ M) :
    ∃ W : ℕ → ell2 →L[ℂ] ell2,
      (∀ s, ‖W s‖ ≤ ratioConst A m s ∧ 1 ≤ ratioConst A m s) ∧
      (∀ n t, 2 ≤ n → 1 ≤ t → t + 1 ≤ m n →
        ‖ContinuousLinearMap.adjoint (W 0) (ψ n t)‖ ≤ 8 / 2 ^ n) ∧
      (∀ n s t, 2 ≤ n → 1 ≤ s → s + 2 ≤ m n → 1 ≤ t → t + 2 ≤ m n →
        ‖⟪ψ n t, W s u⟫_ℂ - (if s = t then 1 else 0)‖ ≤ 4 / 2 ^ n) ∧
      ∀ w : ell2, ⟪w, W 0 p₀.fst⟫_ℂ +
        ∑' j : ℕ, ⟪v, (B ^ j) p₀.snd⟫_ℂ * ⟪w, W (j + 1) u⟫_ℂ = 0 := by
  set T := blockOp A ((innerSL ℂ v).smulRight u) B
  have hm : Tendsto m atTop atTop := hTV.1
  obtain ⟨_, _, _, _, hApers⟩ := hTV.2.1
  have hApos : ∀ k, 0 < ‖A ^ m k‖ := fun k => (hApers k).1
  have hratio : ∀ s, BddAbove {r : ℝ | ∃ k, s ≤ m k ∧ r = ‖A ^ (m k - s)‖ / ‖A ^ m k‖} :=
    hTV.2.2.1
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨W, hWot, -, hWbd, -, hWadj, hWpair, -⟩ :=
    ISP.tv_limits A u m ψ 1 hAtr hA1 hTV zero_lt_one le_rfl 𝒰 h𝒰
  simp only [Complex.ofReal_one, one_smul, one_pow, inv_one, one_mul] at hWot hWbd hWpair
  have hCnonneg : ∀ s, 0 ≤ ratioConst A m s := fun s => zero_le_one.trans (hWbd s).2
  let Fop : ℕ → ℕ → ell2 →L[ℂ] ell2 := fun s k => ‖A ^ m k‖⁻¹ • A ^ (m k - s)
  have hFop_norm : ∀ {s k}, s ≤ m k → ‖Fop s k‖ ≤ ratioConst A m s := fun {s k} hsk => by
    dsimp only [Fop]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
    exact le_csSup (hratio s) ⟨k, hsk, rfl⟩
  let D : ℝ := ‖v‖ * ‖p₀.snd‖ * ‖u‖ * (ratioConst A m 1 + 1)
  have hD0 : 0 ≤ D := by
    have := hCnonneg 1
    dsimp only [D]
    positivity
  let dom : ℕ → ℝ := fun j => D * (2 ^ j : ℝ)⁻¹
  have hdom_sum : Summable dom := summable_inv_two_pow.mul_left D
  let seq : ℕ → WithLp 2 (ell2 × H₂) := fun k =>
    if 1 ≤ m k then ((‖A ^ m k‖⁻¹ : ℝ) : ℂ) • ((T ^ m k) p₀) else 0
  have hseq_mem : ∀ k, seq k ∈ M := fun k => by
    dsimp only [seq]
    split_ifs
    · exact M.smul_mem _ (pow_apply_mem T hM.2 (m k) p₀ hp₀)
    · exact M.zero_mem
  have hseq_snd_le : ∀ k, 1 ≤ m k → ‖(seq k).snd‖ ≤ (2 ^ m k : ℝ)⁻¹ * ‖p₀.snd‖ := fun k hmk => by
    dsimp only [seq]
    rw [ite_eq_left hmk]
    change ‖((‖A ^ m k‖⁻¹ : ℝ) : ℂ) • ((T ^ m k) p₀).snd‖ ≤ _
    rw [blockOp_rank1_pow_snd, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (hApos k).le)]
    calc ‖A ^ m k‖⁻¹ * ‖(B ^ m k) p₀.snd‖
        ≤ ‖A ^ m k‖⁻¹ * (‖B ^ m k‖ * ‖p₀.snd‖) :=
          mul_le_mul_of_nonneg_left ((B ^ m k).le_opNorm _) (inv_nonneg.2 (hApos k).le)
      _ = (‖A ^ m k‖⁻¹ * ‖B ^ m k‖) * ‖p₀.snd‖ := by ring
      _ ≤ (2 ^ m k : ℝ)⁻¹ * ‖p₀.snd‖ :=
          mul_le_mul_of_nonneg_right (norm_inv_A_mul_B_le hdec hmk (hApos k)) (norm_nonneg _)
  let R : ℝ := ‖p₀.fst‖ + (∑' j : ℕ, dom j) + ‖p₀.snd‖
  have htsum_dom_nonneg : 0 ≤ ∑' j : ℕ, dom j := tsum_nonneg fun j => by
    dsimp only [dom]; positivity
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hseq_norm : ∀ k, ‖seq k‖ ≤ R := fun k => by
    by_cases hmk : 1 ≤ m k
    · refine (norm_le_fst_add_snd (seq k)).trans ?_
      have hfst : ‖(seq k).fst‖ ≤ ‖p₀.fst‖ + ∑' j : ℕ, dom j := by
        dsimp only [seq]
        rw [ite_eq_left hmk]
        change ‖((‖A ^ m k‖⁻¹ : ℝ) : ℂ) • ((T ^ m k) p₀).fst‖ ≤ _
        rw [blockOp_rank1_pow_fst, smul_add, Finset.smul_sum]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hApos k).le)]
          calc ‖A ^ m k‖⁻¹ * ‖(A ^ m k) p₀.fst‖
              ≤ ‖A ^ m k‖⁻¹ * (‖A ^ m k‖ * ‖p₀.fst‖) :=
                mul_le_mul_of_nonneg_left ((A ^ m k).le_opNorm _) (inv_nonneg.2 (hApos k).le)
            _ = (‖A ^ m k‖⁻¹ * ‖A ^ m k‖) * ‖p₀.fst‖ := by ring
            _ = ‖p₀.fst‖ := by rw [inv_mul_cancel₀ (hApos k).ne', one_mul]
        · refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_sum fun j hj => ?_).trans
            (hdom_sum.sum_le_tsum (Finset.range (m k)) fun j _ => by dsimp only [dom]; positivity)
          have hjm : j + 1 ≤ m k := Finset.mem_range.1 hj
          have hsm : ((‖A ^ m k‖⁻¹ : ℝ) : ℂ) •
              (⟪v, (B ^ j) p₀.snd⟫_ℂ • (A ^ (m k - (j + 1))) u) =
              ⟪v, (B ^ j) p₀.snd⟫_ℂ • Fop (j + 1) k u := by
            dsimp only [Fop]
            rw [smul_apply, ← algebraMap_smul ℂ ‖A ^ m k‖⁻¹,
              RCLike.algebraMap_eq_ofReal, smul_comm]
            rfl
          rw [hsm, norm_smul]
          calc ‖⟪v, (B ^ j) p₀.snd⟫_ℂ‖ * ‖Fop (j + 1) k u‖
              ≤ ‖⟪v, (B ^ j) p₀.snd⟫_ℂ‖ * (‖Fop (j + 1) k‖ * ‖u‖) :=
                mul_le_mul_of_nonneg_left ((Fop (j + 1) k).le_opNorm u) (norm_nonneg _)
            _ ≤ ‖⟪v, (B ^ j) p₀.snd⟫_ℂ‖ * (ratioConst A m (j + 1) * ‖u‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hFop_norm hjm) (norm_nonneg u)) (norm_nonneg _)
            _ = (‖⟪v, (B ^ j) p₀.snd⟫_ℂ‖ * ratioConst A m (j + 1)) * ‖u‖ := by ring
            _ ≤ ((‖v‖ * ‖p₀.snd‖ * (ratioConst A m 1 + 1)) * (2 ^ j : ℝ)⁻¹) * ‖u‖ :=
                mul_le_mul_of_nonneg_right
                  (norm_coeff_mul_ratio_le hdec hCnonneg v p₀.snd j) (norm_nonneg u)
            _ = dom j := by dsimp only [dom, D]; ring
      have hsnd : ‖(seq k).snd‖ ≤ ‖p₀.snd‖ := by
        refine (hseq_snd_le k hmk).trans ?_
        have h1 : (2 ^ m k : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        calc (2 ^ m k : ℝ)⁻¹ * ‖p₀.snd‖ ≤ 1 * ‖p₀.snd‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖p₀.snd‖ := one_mul _
      dsimp only [R]
      linarith
    · dsimp only [seq]
      rw [ite_eq_right hmk, norm_zero]
      exact hR0
  obtain ⟨y, -, hy⟩ := ISP.weak_lim (WithLp 2 (ell2 × H₂)) seq R hseq_norm 𝒰
  have hyM : y ∈ M := mem_of_weak_tendsto hM.1 hseq_mem hy
  have hysnd : y.snd = 0 := by
    let wy : WithLp 2 (ell2 × H₂) := WithLp.toLp 2 (0, y.snd)
    have hwy : ⟪wy, y⟫_ℂ = ⟪y.snd, y.snd⟫_ℂ := by
      change ⟪(0 : ell2), y.fst⟫_ℂ + ⟪y.snd, y.snd⟫_ℂ = _
      rw [inner_zero_left, zero_add]
    have ht1 : Tendsto (fun k => ⟪wy, seq k⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪y.snd, y.snd⟫_ℂ) := by
      rw [← hwy]
      exact hy wy
    have ht2 : Tendsto (fun k => ⟪wy, seq k⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 0) := by
      have hmul : Tendsto (fun k => ‖y.snd‖ * ((2 ^ m k : ℝ)⁻¹ * ‖p₀.snd‖))
          (𝒰 : Filter ℕ) (𝓝 0) := by
        have h1 : Tendsto (fun k => (2 ^ m k : ℝ)⁻¹ * ‖p₀.snd‖) atTop (𝓝 0) := by
          simpa only [Function.comp_def, zero_mul] using
            (tendsto_inv_two_pow.comp hm).mul_const ‖p₀.snd‖
        have h2 := (h1.const_mul ‖y.snd‖).mono_left h𝒰
        simpa only [mul_zero] using h2
      refine squeeze_zero_norm' ?_ hmul
      filter_upwards [h𝒰 (hm.eventually_ge_atTop 1)] with k hmk
      have hinner : ⟪wy, seq k⟫_ℂ = ⟪y.snd, (seq k).snd⟫_ℂ := by
        change ⟪(0 : ell2), (seq k).fst⟫_ℂ + ⟪y.snd, (seq k).snd⟫_ℂ = _
        rw [inner_zero_left, zero_add]
      rw [hinner]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hseq_snd_le k hmk) (norm_nonneg _))
    exact inner_self_eq_zero.1 (tendsto_nhds_unique ht1 ht2)
  have hyfst : y.fst = 0 := by
    have e : WithLp.toLp 2 (y.fst, (0 : H₂)) = y := GraphCrit.ext_fst_snd rfl hysnd.symm
    exact hnone y.fst (e.symm ▸ hyM)
  refine ⟨W, hWbd, hWadj, hWpair, fun w => ?_⟩
  let w' : WithLp 2 (ell2 × H₂) := WithLp.toLp 2 (w, 0)
  have hyw : Tendsto (fun k => ⟪w, (seq k).fst⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 0) := by
    have ht := hy w'
    have hwy : ⟪w', y⟫_ℂ = 0 := by
      change ⟪w, y.fst⟫_ℂ + ⟪(0 : H₂), y.snd⟫_ℂ = 0
      rw [hyfst, inner_zero_right, inner_zero_left, add_zero]
    rw [hwy] at ht
    refine ht.congr fun k => ?_
    change ⟪w, (seq k).fst⟫_ℂ + ⟪(0 : H₂), (seq k).snd⟫_ℂ = _
    rw [inner_zero_left, add_zero]
  have hFop_tendsto : ∀ (s : ℕ) (x : ell2),
      Tendsto (fun k => ⟪w, Fop s k x⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w, W s x⟫_ℂ) := fun s x =>
    (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hWot s)) x w
  let term : ℕ → ℕ → ℂ := fun k j =>
    if j + 1 ≤ m k then ⟪v, (B ^ j) p₀.snd⟫_ℂ * ⟪w, Fop (j + 1) k u⟫_ℂ else 0
  have hterm_tendsto : ∀ j : ℕ,
      Tendsto (fun k => term k j) (𝒰 : Filter ℕ)
        (𝓝 (⟪v, (B ^ j) p₀.snd⟫_ℂ * ⟪w, W (j + 1) u⟫_ℂ)) := by
    intro j
    have hlim := (hFop_tendsto (j + 1) u).const_mul ⟪v, (B ^ j) p₀.snd⟫_ℂ
    refine hlim.congr' ?_
    filter_upwards [h𝒰 (hm.eventually_ge_atTop (j + 1))] with k hjk
    dsimp only [term]
    rw [ite_eq_left hjk]
  have hterm_bound : ∀ k j : ℕ, ‖term k j‖ ≤ ‖w‖ * dom j := by
    intro k j
    dsimp only [term]
    split_ifs with hjk
    · rw [norm_mul]
      calc ‖⟪v, (B ^ j) p₀.snd⟫_ℂ‖ * ‖⟪w, Fop (j + 1) k u⟫_ℂ‖
          ≤ ‖⟪v, (B ^ j) p₀.snd⟫_ℂ‖ * (‖w‖ * ‖Fop (j + 1) k u‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ ‖⟪v, (B ^ j) p₀.snd⟫_ℂ‖ * (‖w‖ * (ratioConst A m (j + 1) * ‖u‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (((Fop (j + 1) k).le_opNorm u).trans
                  (mul_le_mul_of_nonneg_right (hFop_norm hjk) (norm_nonneg u)))
                (norm_nonneg w))
              (norm_nonneg _)
        _ = (‖w‖ * ‖u‖) * (‖⟪v, (B ^ j) p₀.snd⟫_ℂ‖ * ratioConst A m (j + 1)) := by ring
        _ ≤ (‖w‖ * ‖u‖) * ((‖v‖ * ‖p₀.snd‖ * (ratioConst A m 1 + 1)) * (2 ^ j : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (norm_coeff_mul_ratio_le hdec hCnonneg v p₀.snd j) (by positivity)
        _ = ‖w‖ * dom j := by dsimp only [dom, D]; ring
    · rw [norm_zero]
      dsimp only [dom]
      positivity
  have htsum_tendsto : Tendsto (fun k => ∑' j : ℕ, term k j) (𝒰 : Filter ℕ)
      (𝓝 (∑' j : ℕ, ⟪v, (B ^ j) p₀.snd⟫_ℂ * ⟪w, W (j + 1) u⟫_ℂ)) :=
    tendsto_tsum_of_dominated_convergence (hdom_sum.mul_left ‖w‖) hterm_tendsto
      (Eventually.of_forall hterm_bound)
  have hsum_tendsto : Tendsto (fun k => ⟪w, Fop 0 k p₀.fst⟫_ℂ + ∑' j : ℕ, term k j)
      (𝒰 : Filter ℕ)
      (𝓝 (⟪w, W 0 p₀.fst⟫_ℂ + ∑' j : ℕ, ⟪v, (B ^ j) p₀.snd⟫_ℂ * ⟪w, W (j + 1) u⟫_ℂ)) :=
    (hFop_tendsto 0 p₀.fst).add htsum_tendsto
  have hev_eq : ∀ᶠ k in (𝒰 : Filter ℕ),
      ⟪w, Fop 0 k p₀.fst⟫_ℂ + ∑' j : ℕ, term k j = ⟪w, (seq k).fst⟫_ℂ := by
    filter_upwards [h𝒰 (hm.eventually_ge_atTop 1)] with k hmk
    have hts : ∑' j : ℕ, term k j =
        ∑ j ∈ Finset.range (m k), ⟪v, (B ^ j) p₀.snd⟫_ℂ * ⟪w, Fop (j + 1) k u⟫_ℂ := by
      rw [tsum_eq_sum (s := Finset.range (m k))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only [term]
        have hjk : j + 1 ≤ m k := Finset.mem_range.1 hj
        rw [ite_eq_left hjk]
      · intro j hj
        dsimp only [term]
        have hnot : ¬ (j + 1 ≤ m k) := fun h => hj (Finset.mem_range.2 h)
        rw [ite_eq_right hnot]
    rw [hts]
    dsimp only [seq]
    rw [ite_eq_left hmk]
    change _ = ⟪w, ((‖A ^ m k‖⁻¹ : ℝ) : ℂ) • ((T ^ m k) p₀).fst⟫_ℂ
    rw [blockOp_rank1_pow_fst, inner_smul_right, inner_add_right, mul_add, inner_sum,
      Finset.mul_sum]
    congr 1
    · dsimp only [Fop]
      rw [Nat.sub_zero, smul_apply, real_inner_smul_right]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Fop]
      rw [inner_smul_right, smul_apply, real_inner_smul_right]
      ring
  exact tendsto_nhds_unique (hsum_tendsto.congr' hev_eq) hyw

end WeakLimitId

end ThmHeteroProof

end ISP
