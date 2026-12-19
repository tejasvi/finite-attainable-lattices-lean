import ISP.ThmHeteroAux
import ISP.LevelEstimate
import ISP.Persistent
import ISP.Ratios
import ISP.DistTestVec
import ISP.HatStar
import ISP.DistW2

/-!
# Theorem 7.5 (v3: Theorem 7.7): a heterogeneous three-element chain

Let `A : ℓ² →L ℓ²` be transitive with `‖A‖ ≤ 1` and `TVProps A u m ψ`, and let `B` be transitive on
a separable infinite-dimensional Hilbert space `H₂` satisfying the decay bounds `‖B^i‖ ≤ ρ_i` for
all `i ≥ 1`, with `v ∈ H₂ \ {0}`. Then `Lat [[A, u ⊗ v^*], [0, B]] = {0, ℓ² ⊕ 0, ℓ² ⊕ H₂}`.

Given the ultrafilter weak-limit scalar identity (`ThmHeteroProof.exists_scalar_id` in
`ISP/ThmHeteroAux.lean`), pairing with the test vectors `ψ_n^{(1)}` and splitting the series at
`K = m_n - 2` forces `⟪v, z₀⟫ = 0`, contradicting the choice of `z₀` in the dense domain of any
graph invariant subspace `grOp Γ`. By `ISP.lem_graph` this establishes `ISP.thm_hetero_gen`.
Assembling `TVProps` for the operator of the construction under `(S_u)` from Lemmas 3.1, 3.3, 7.2
and 7.3 yields `ISP.thm_hetero_construction`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace ThmHeteroProof

/-! ### Test-vector pairing and exclusion of graph invariant subspaces -/

section Pairing

variable {H₂ : Type} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

omit [CompleteSpace H₂] in
/-- Pairing the scalar identity with `ψ n 1` and letting `n → ∞` forces `⟪v, z₀⟫ = 0`. -/
theorem inner_snd_eq_zero {A : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    {B : H₂ →L[ℂ] H₂} {v : H₂} (hm : Tendsto m atTop atTop) (hdec : DecayCond A m ψ B)
    {W : ℕ → ell2 →L[ℂ] ell2}
    (hWbd : ∀ s, ‖W s‖ ≤ ratioConst A m s ∧ 1 ≤ ratioConst A m s)
    (hWadj : ∀ n t, 2 ≤ n → 1 ≤ t → t + 1 ≤ m n →
      ‖ContinuousLinearMap.adjoint (W 0) (ψ n t)‖ ≤ 8 / 2 ^ n)
    (hWpair : ∀ n s t, 2 ≤ n → 1 ≤ s → s + 2 ≤ m n → 1 ≤ t → t + 2 ≤ m n →
      ‖⟪ψ n t, W s u⟫_ℂ - (if s = t then 1 else 0)‖ ≤ 4 / 2 ^ n)
    {y₀ : ell2} {z₀ : H₂}
    (hid : ∀ w : ell2, ⟪w, W 0 y₀⟫_ℂ +
      ∑' j : ℕ, ⟪v, (B ^ j) z₀⟫_ℂ * ⟪w, W (j + 1) u⟫_ℂ = 0) :
    ⟪v, z₀⟫_ℂ = 0 := by
  have hCnonneg : ∀ s, 0 ≤ ratioConst A m s := fun s => zero_le_one.trans (hWbd s).2
  set S2 : ℝ := ∑' j : ℕ, (2 ^ j : ℝ)⁻¹
  let tail2 : ℕ → ℝ := fun k => ∑' j : ℕ, (2 ^ (j + k) : ℝ)⁻¹
  let E : ℕ → ℝ := fun n =>
    (8 / (2 : ℝ) ^ n) * ‖y₀‖ + (4 / (2 : ℝ) ^ n) * (‖v‖ * ‖z₀‖ * S2) +
      (‖v‖ * ‖z₀‖ * ‖u‖) * tail2 (m n - 2)
  have hE_tendsto : Tendsto E atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (8 / (2 : ℝ) ^ n) * ‖y₀‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_const_div_two_pow 8).mul_const ‖y₀‖
    have h2 : Tendsto (fun n : ℕ => (4 / (2 : ℝ) ^ n) * (‖v‖ * ‖z₀‖ * S2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_const_div_two_pow 4).mul_const (‖v‖ * ‖z₀‖ * S2)
    have h3 : Tendsto (fun n : ℕ => (‖v‖ * ‖z₀‖ * ‖u‖) * tail2 (m n - 2)) atTop (𝓝 0) := by
      have ht0 : Tendsto tail2 atTop (𝓝 0) :=
        tendsto_sum_nat_add fun j : ℕ => (2 ^ j : ℝ)⁻¹
      have hcomp := ht0.comp (tendsto_sub_two_atTop hm)
      simpa only [Function.comp_def, mul_zero] using hcomp.const_mul (‖v‖ * ‖z₀‖ * ‖u‖)
    simpa only [add_zero] using (h1.add h2).add h3
  have hev : ∀ᶠ n in atTop, ‖⟪v, z₀⟫_ℂ‖ ≤ E n := by
    obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hm.eventually_ge_atTop 3)
    refine eventually_atTop.2 ⟨max 2 n₁, fun n hn => ?_⟩
    have hn2 : 2 ≤ n := (le_max_left 2 n₁).trans hn
    have hmn3 : 3 ≤ m n := hn₁ n ((le_max_right 2 n₁).trans hn)
    set K : ℕ := m n - 2
    have h0K : 0 ∈ Finset.range K := Finset.mem_range.2 (by omega)
    let f : ℕ → ℂ := fun j => ⟪v, (B ^ j) z₀⟫_ℂ * ⟪ψ n 1, W (j + 1) u⟫_ℂ
    have hf_sum : Summable f := by
      refine Summable.of_norm_bounded
        (summable_inv_two_pow.mul_left
          (‖ψ n 1‖ * ‖u‖ * (‖v‖ * ‖z₀‖ * (ratioConst A m 1 + 1)))) fun j => ?_
      dsimp only [f]
      rw [norm_mul]
      calc ‖⟪v, (B ^ j) z₀⟫_ℂ‖ * ‖⟪ψ n 1, W (j + 1) u⟫_ℂ‖
          ≤ ‖⟪v, (B ^ j) z₀⟫_ℂ‖ * (‖ψ n 1‖ * (ratioConst A m (j + 1) * ‖u‖)) :=
            mul_le_mul_of_nonneg_left
              ((norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left
                  (((W (j + 1)).le_opNorm u).trans
                    (mul_le_mul_of_nonneg_right (hWbd (j + 1)).1 (norm_nonneg u)))
                  (norm_nonneg _)))
              (norm_nonneg _)
        _ = (‖ψ n 1‖ * ‖u‖) * (‖⟪v, (B ^ j) z₀⟫_ℂ‖ * ratioConst A m (j + 1)) := by ring
        _ ≤ (‖ψ n 1‖ * ‖u‖) * ((‖v‖ * ‖z₀‖ * (ratioConst A m 1 + 1)) * (2 ^ j : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (norm_coeff_mul_ratio_le hdec hCnonneg v z₀ j) (by positivity)
        _ = (‖ψ n 1‖ * ‖u‖ * (‖v‖ * ‖z₀‖ * (ratioConst A m 1 + 1))) * (2 ^ j : ℝ)⁻¹ := by ring
    have hsplit : (∑ j ∈ Finset.range K, f j) + ∑' j' : ℕ, f (j' + K) = ∑' j : ℕ, f j :=
      hf_sum.sum_add_tsum_nat_add K
    have hdecomp : ⟪v, z₀⟫_ℂ =
        -⟪ψ n 1, W 0 y₀⟫_ℂ - ((∑ j ∈ Finset.range K, f j) - ⟪v, z₀⟫_ℂ) -
          ∑' j' : ℕ, f (j' + K) := by
      have h0 : ⟪ψ n 1, W 0 y₀⟫_ℂ +
          ((∑ j ∈ Finset.range K, f j) + ∑' j' : ℕ, f (j' + K)) = 0 := by
        rw [hsplit]
        exact hid (ψ n 1)
      linear_combination h0
    have hterm1 : ‖⟪ψ n 1, W 0 y₀⟫_ℂ‖ ≤ (8 / (2 : ℝ) ^ n) * ‖y₀‖ := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      calc ‖⟪ContinuousLinearMap.adjoint (W 0) (ψ n 1), y₀⟫_ℂ‖
          ≤ ‖ContinuousLinearMap.adjoint (W 0) (ψ n 1)‖ * ‖y₀‖ := norm_inner_le_norm _ _
        _ ≤ (8 / (2 : ℝ) ^ n) * ‖y₀‖ :=
            mul_le_mul_of_nonneg_right (hWadj n 1 hn2 le_rfl (by omega)) (norm_nonneg _)
    have hterm2 : ‖(∑ j ∈ Finset.range K, f j) - ⟪v, z₀⟫_ℂ‖ ≤
        (4 / (2 : ℝ) ^ n) * (‖v‖ * ‖z₀‖ * S2) := by
      have hsing : ⟪v, z₀⟫_ℂ = ∑ j ∈ Finset.range K, if j = 0 then ⟪v, z₀⟫_ℂ else 0 := by
        rw [Finset.sum_ite_eq' (Finset.range K) 0]
        rw [ite_eq_left h0K]
      rw [hsing, ← Finset.sum_sub_distrib]
      have hsum_le : ‖∑ j ∈ Finset.range K, (f j - if j = 0 then ⟪v, z₀⟫_ℂ else 0)‖ ≤
          ∑ j ∈ Finset.range K, (4 / (2 : ℝ) ^ n) * (‖v‖ * ‖z₀‖) * (2 ^ j : ℝ)⁻¹ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hjK : j < K := Finset.mem_range.1 hj
        have hrew : f j - (if j = 0 then ⟪v, z₀⟫_ℂ else 0) =
            ⟪v, (B ^ j) z₀⟫_ℂ * (⟪ψ n 1, W (j + 1) u⟫_ℂ - (if j + 1 = 1 then 1 else 0)) := by
          dsimp only [f]
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · simp only [pow_zero, one_apply_eq_self, zero_add, ↓reduceIte, mul_sub, mul_one]
          · have hne0 : j ≠ 0 := by omega
            have hne1 : j + 1 ≠ 1 := by omega
            rw [ite_eq_right hne0, ite_eq_right hne1, sub_zero, sub_zero]
        have hp := hWpair n (j + 1) 1 hn2 (Nat.succ_pos j) (by omega) le_rfl (by omega)
        rw [hrew, norm_mul]
        calc ‖⟪v, (B ^ j) z₀⟫_ℂ‖ * ‖⟪ψ n 1, W (j + 1) u⟫_ℂ - (if j + 1 = 1 then 1 else 0)‖
            ≤ (‖v‖ * ‖z₀‖ * (2 ^ j : ℝ)⁻¹) * (4 / (2 : ℝ) ^ n) :=
              mul_le_mul (norm_inner_B_pow_le hdec hCnonneg v z₀ j) hp
                (norm_nonneg _) (by positivity)
          _ = (4 / (2 : ℝ) ^ n) * (‖v‖ * ‖z₀‖) * (2 ^ j : ℝ)⁻¹ := by ring
      refine hsum_le.trans ?_
      rw [← Finset.mul_sum]
      calc (4 / (2 : ℝ) ^ n) * (‖v‖ * ‖z₀‖) * ∑ j ∈ Finset.range K, (2 ^ j : ℝ)⁻¹
          ≤ (4 / (2 : ℝ) ^ n) * (‖v‖ * ‖z₀‖) * S2 :=
            mul_le_mul_of_nonneg_left
              (summable_inv_two_pow.sum_le_tsum (Finset.range K) fun j _ => by positivity)
              (by positivity)
        _ = (4 / (2 : ℝ) ^ n) * (‖v‖ * ‖z₀‖ * S2) := by ring
    have hterm3 : ‖∑' j' : ℕ, f (j' + K)‖ ≤ (‖v‖ * ‖z₀‖ * ‖u‖) * tail2 K := by
      have htsum_b : Summable fun j' : ℕ => (‖v‖ * ‖z₀‖ * ‖u‖) * (2 ^ (j' + K) : ℝ)⁻¹ :=
        ((summable_nat_add_iff K).2 summable_inv_two_pow).mul_left (‖v‖ * ‖z₀‖ * ‖u‖)
      rw [← tsum_mul_left]
      refine tsum_of_norm_bounded htsum_b.hasSum fun j' => ?_
      set j := j' + K
      have hj1 : 1 ≤ j := by omega
      have hmnj : m n ≤ j + 2 := by omega
      dsimp only [f]
      rw [norm_mul]
      calc ‖⟪v, (B ^ j) z₀⟫_ℂ‖ * ‖⟪ψ n 1, W (j + 1) u⟫_ℂ‖
          ≤ (‖v‖ * (‖B ^ j‖ * ‖z₀‖)) * (‖ψ n 1‖ * (ratioConst A m (j + 1) * ‖u‖)) :=
            mul_le_mul
              ((norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left ((B ^ j).le_opNorm z₀) (norm_nonneg v)))
              ((norm_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left
                  (((W (j + 1)).le_opNorm u).trans
                    (mul_le_mul_of_nonneg_right (hWbd (j + 1)).1 (norm_nonneg u)))
                  (norm_nonneg _)))
              (norm_nonneg _) (by positivity)
        _ = (‖v‖ * ‖z₀‖ * ‖u‖) * (‖B ^ j‖ * ratioConst A m (j + 1) * ‖ψ n 1‖) := by ring
        _ ≤ (‖v‖ * ‖z₀‖ * ‖u‖) * (2 ^ j : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (norm_B_pow_mul_ratio_psi_le hdec hj1 hn2 hmnj) (by positivity)
    rw [hdecomp]
    calc ‖-⟪ψ n 1, W 0 y₀⟫_ℂ - ((∑ j ∈ Finset.range K, f j) - ⟪v, z₀⟫_ℂ) -
            ∑' j' : ℕ, f (j' + K)‖
        ≤ ‖-⟪ψ n 1, W 0 y₀⟫_ℂ - ((∑ j ∈ Finset.range K, f j) - ⟪v, z₀⟫_ℂ)‖ +
            ‖∑' j' : ℕ, f (j' + K)‖ := norm_sub_le _ _
      _ ≤ ‖-⟪ψ n 1, W 0 y₀⟫_ℂ‖ + ‖(∑ j ∈ Finset.range K, f j) - ⟪v, z₀⟫_ℂ‖ +
            ‖∑' j' : ℕ, f (j' + K)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖⟪ψ n 1, W 0 y₀⟫_ℂ‖ + ‖(∑ j ∈ Finset.range K, f j) - ⟪v, z₀⟫_ℂ‖ +
            ‖∑' j' : ℕ, f (j' + K)‖ := by rw [norm_neg]
      _ ≤ E n := by
          dsimp only [E]
          linarith
  have hle0 : ‖⟪v, z₀⟫_ℂ‖ ≤ 0 := ge_of_tendsto hE_tendsto hev
  exact norm_eq_zero.1 (le_antisymm hle0 (norm_nonneg _))

/-- No graph invariant subspace can occur for `[[A, u ⊗ v^*], [0, B]]`. -/
theorem no_graph {A : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    {B : H₂ →L[ℂ] H₂} {v : H₂} (hAtr : IsTransitive A) (hA1 : ‖A‖ ≤ 1)
    (hTV : TVProps A u m ψ) (hv : v ≠ 0) (hdec : DecayCond A m ψ B)
    {M : Submodule ℂ (WithLp 2 (ell2 × H₂))}
    (hM : M ∈ Lat (blockOp A ((innerSL ℂ v).smulRight u) B))
    (Γ : H₂ →ₗ.[ℂ] ell2) (hdense : Dense (Γ.domain : Set H₂)) (hMgr : M = grOp Γ) : False := by
  have hopen : IsOpen ((innerSL ℂ v) ⁻¹' {(0 : ℂ)}ᶜ) :=
    isOpen_compl_singleton.preimage (innerSL ℂ v).continuous
  have hne : ((innerSL ℂ v) ⁻¹' {(0 : ℂ)}ᶜ).Nonempty :=
    ⟨v, by simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
      innerSL_apply_apply, inner_self_eq_zero, hv, not_false_eq_true]⟩
  obtain ⟨z₀, hz₀_ne, hz₀_dom⟩ := hdense.inter_open_nonempty _ hopen hne
  have hcz₀ : ⟪v, z₀⟫_ℂ ≠ 0 := hz₀_ne
  let p₀ : WithLp 2 (ell2 × H₂) := WithLp.toLp 2 (Γ ⟨z₀, hz₀_dom⟩, z₀)
  have hp₀ : p₀ ∈ M := by
    rw [hMgr, GraphCrit.mem_grOp]
    exact Γ.mem_graph ⟨z₀, hz₀_dom⟩
  have hnone : ∀ x : ell2, WithLp.toLp 2 (x, (0 : H₂)) ∈ M → x = 0 := by
    intro x hx
    rw [hMgr, GraphCrit.mem_grOp] at hx
    have h0 : (0 : H₂) ∈ Γ.domain := Γ.domain.zero_mem
    have hx1 : x = Γ ⟨0, h0⟩ := (LinearPMap.image_iff h0).2 hx
    exact hx1.trans (map_zero Γ.toFun)
  obtain ⟨W, hWbd, hWadj, hWpair, hid⟩ :=
    exists_scalar_id hAtr hA1 hTV hdec hM hnone hp₀
  exact hcz₀ (inner_snd_eq_zero hTV.1 hdec hWbd hWadj hWpair hid)

end Pairing

/-! ### `TVProps` for the operator of the construction under `(S_u)` -/

section Construction

theorem mSeq_zero_eq_one (D : ℕ → ℕ) : mSeq D 0 = mSeq D 1 := rfl

/-- The operator of the construction under `(S_u)` satisfies `TVProps` along `mSeq c.D`. -/
theorem tvProps_of_construction (c : A5Data) (u : Blk c.D 1) (hc : IsA5Construction c)
    (hP7 : c.HasP7) (hu : u ∉ Set.range (c.T 1)) (hSu : c.SatisfiesSu u) :
    ∃ (m : ℕ → ℕ) (ψ : ℕ → ℕ → ell2), TVProps c.A (c.J 1 u) m ψ := by
  have hpers := lem_persistent_of level_estimate c hc
  have hrat := lem_ratios_of level_estimate c hc
  have hW2 := w2_construction_of testvectors hat_star
  have htv := (testvectors c u hc hP7 hu).2
  let ψ1 : ∀ k, 1 ≤ k → Blk c.D (k + 1) := fun k hk => Classical.choose (htv k hk)
  have hψ1_spec : ∀ k (hk : 1 ≤ k), c.testSet u k 1 = {ψ1 k hk} ∧
      ∀ t, 1 ≤ t → t + 1 ≤ mSeq c.D (k + 1) →
        c.testSet u k t = {(ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) (ψ1 k hk)} ∧
        ‖(ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) (ψ1 k hk)‖ ≤ ‖ψ1 k hk‖ :=
    fun k hk => Classical.choose_spec (htv k hk)
  let ψ : ℕ → ℕ → ell2 := fun n t =>
    match n with
    | 0 => 0
    | 1 => 0
    | k + 2 =>
      if 1 ≤ t ∧ t + 1 ≤ mSeq c.D (k + 2) then
        c.J (k + 2) ((ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1))
          (ψ1 (k + 1) (Nat.succ_pos k)))
      else 0
  refine ⟨mSeq c.D, ψ, hpers.1, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ξ, ζ, hξ, hζ, hpers'⟩ := hpers.2
    refine ⟨c.J 1 ξ, c.J 1 ζ, ?_, ?_, fun n => ?_⟩
    · rw [(c.J 1).norm_map]; exact hξ
    · rw [(c.J 1).norm_map]; exact hζ
    · rcases n with _ | n
      · rw [mSeq_zero_eq_one]
        exact hpers' 1 le_rfl
      · exact hpers' (n + 1) (Nat.succ_pos n)
  · intro s
    obtain ⟨B, hB⟩ := hrat s
    refine ⟨B, ?_⟩
    rintro r ⟨n, hsm, rfl⟩
    rcases n with _ | n
    · rw [mSeq_zero_eq_one] at hsm ⊢
      exact hB ⟨1, le_rfl, hsm, rfl⟩
    · exact hB ⟨n + 1, Nat.succ_pos n, hsm, rfl⟩
  · intro n t ht
    rcases n with _ | _ | k
    · simp only [ψ, norm_zero, le_rfl]
    · simp only [ψ, norm_zero, le_rfl]
    · have hm2 : 2 ≤ mSeq c.D (k + 2) := (Persist.mSeq_bounds hc.1 (k + 1)).1
      have h1 : ψ (k + 2) 1 = c.J (k + 2) (ψ1 (k + 1) (Nat.succ_pos k)) := by
        simp only [ψ, ite_eq_left (show 1 ≤ 1 ∧ 1 + 1 ≤ mSeq c.D (k + 2) by omega), Nat.sub_self,
          pow_zero, one_apply_eq_self]
      rw [h1]
      by_cases htm : t + 1 ≤ mSeq c.D (k + 2)
      · have ht' : ψ (k + 2) t = c.J (k + 2)
            ((ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1))
              (ψ1 (k + 1) (Nat.succ_pos k))) := by
          simp only [ψ, ite_eq_left (And.intro ht htm)]
        rw [ht', (c.J (k + 2)).norm_map, (c.J (k + 2)).norm_map]
        exact ((hψ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm).2
      · have ht' : ψ (k + 2) t = 0 := by
          simp only [ψ, ite_eq_right
            (show ¬ (1 ≤ t ∧ t + 1 ≤ mSeq c.D (k + 2)) from fun h => htm h.2)]
        rw [ht', norm_zero]
        exact norm_nonneg _
  · intro n t k' hn ht htm hnk'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let ψt : Blk c.D (k + 2) :=
      (ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1)) (ψ1 (k + 1) (Nat.succ_pos k))
    have hmem : ψt ∈ c.testSet u (k + 1) t := by
      rw [((hψ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm).1]
      exact Set.mem_singleton _
    have hψ : ψ (k + 2) t = c.J (k + 2) ψt := by
      simp only [ψ, ite_eq_left (And.intro ht htm)]
      rfl
    rw [hψ]
    exact (hW2 c u hc hP7 hu hSu (k + 1) t ψt (Nat.succ_pos k) ht hmem).1 htm k' hnk'
  · intro n s t hn hs hsm ht htm e he
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have htm1 : t + 1 ≤ mSeq c.D (k + 2) := by omega
    let ψt : Blk c.D (k + 2) :=
      (ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1)) (ψ1 (k + 1) (Nat.succ_pos k))
    have hmem : ψt ∈ c.testSet u (k + 1) t := by
      rw [((hψ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm1).1]
      exact Set.mem_singleton _
    have hψ : ψ (k + 2) t = c.J (k + 2) ψt := by
      simp only [ψ, ite_eq_left (And.intro ht htm1)]
      rfl
    rw [hψ]
    exact (hW2 c u hc hP7 hu hSu (k + 1) t ψt (Nat.succ_pos k) ht hmem).2 htm s hs hsm e he

end Construction

end ThmHeteroProof

/-- **Theorem 7.5** (v3: **Theorem 7.7**, `thm:hetero`), general form. -/
theorem thm_hetero_gen : stmt_thm_hetero_gen := by
  intro H₂ _ _ _ _ A u m ψ B v _ hAtr hA1 hTV hBtr hv hdec
  ext M
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hM
    rcases GraphCrit.mem_cases A ((innerSL ℂ v).smulRight u) B hAtr hBtr hM with
      h | ⟨Γ, -, hdense, -, -, hMgr⟩
    · exact h
    · exact False.elim (ThmHeteroProof.no_graph hAtr hA1 hTV hv hdec hM Γ hdense hMgr)
  · rintro (rfl | rfl | rfl)
    · exact GraphCrit.bot_mem_Lat _
    · exact GraphCrit.firstSummand_mem_Lat A ((innerSL ℂ v).smulRight u) B
    · exact GraphCrit.top_mem_Lat _

/-- **Theorem 7.5** (v3: **Theorem 7.7**, `thm:hetero`), for the operator of the construction. -/
theorem thm_hetero_construction : stmt_thm_hetero_construction := by
  intro c u hc htr hP7 hu hSu
  have hA1 : ‖c.A‖ ≤ 1 := hc.2.2.2.2.2.2.2.2.1
  obtain ⟨m, ψ, hTV⟩ := ThmHeteroProof.tvProps_of_construction c u hc hP7 hu hSu
  exact ⟨m, ψ, hTV, fun H₂ _ _ _ _ B v hinf hBtr hv hdec =>
    thm_hetero_gen H₂ c.A (c.J 1 u) m ψ B v hinf htr hA1 hTV hBtr hv hdec⟩

end ISP
