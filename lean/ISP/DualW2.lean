import ISP.DualW2Aux
import ISP.DistLimits
import ISP.LevelEstimate
import ISP.Persistent
import ISP.Ratios

/-!
# Lemma 7.6 (`lem:W2star`): finite-stage and ultrafilter limit estimates for dual test vectors

Assembles both forms of Lemma 7.6 (version 3, §7.3, `main.tex` l.1170–1201):
* `ISP.w2star_construction_of`: finite-stage bounds `(a^*)` and `(b^*)` under `(S^*_v)`, from
  `DualW2.exists_goodEtaStar`, `DualW2.partAStar_final` and `DualW2.partBStar_ind`
  (`ISP/DualW2Aux.lean`) together with `DualW2.partBStar_final`.
* `ISP.w2star_limits_of`: for `A_β = β A` (`0 < β ≤ 1`) and any ultrafilter `𝒰 ≤ atTop`, the WOT
  limits `W_s` of `‖A_β^{m_n}‖⁻¹ A_β^{m_n − s}` exist with `‖W_s‖ ≤ ratioConst A_β m s` and
  `A_β W_{s + 1} = W_s = W_{s + 1} A_β` (`DistG3.exists_W_seq`, `DistG3.shift_eq`), and satisfy:
  - `(a^*)` `‖W_0 (J_n φ)‖ ≤ 8 / 2^n` for `1 ≤ t ≤ m_n − 1`;
  - `(b^*)` `‖β^s ⟪J_1 v, W_s (J_n φ)⟫ − δ_{st}‖ ≤ 4 / 2^n` for `1 ≤ s, t ≤ m_n − 2`;
  - `(c^*)` `‖⟪J_1 v, W_s (J_n φ)⟫‖ ≤ ratioConst A_β m s * ‖v‖ * ‖φ₁‖` for all `s ≥ 1`, using
    `‖φ‖ ≤ ‖φ₁‖` for every `φ ∈ dualTestSet c v k t` (`DualW2.norm_dualTest_le`);
  - `J_1 v ∉ ran (A_β^*)`, since `J_1 v = A_β^* h` gives
    `β ⟪J_1 v, W_1 (J_n φ₁)⟫ = β ⟪h, W_0 (J_n φ₁)⟫ → 0`, contradicting `(b^*)`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace DualW2

open Persist DistC3 DistC5 DistG3

theorem partBStar_final {c : A5Data} {v : Blk c.D 1} {k t s : ℕ} {φ : Blk c.D (k + 1)}
    {ηs : ℕ → ℝ} (hc : IsA5Construction c) (hk : 1 ≤ k) (hη : GoodEta c v (k + 1) φ ηs)
    (hφ : φ ∈ c.dualTestSet v k t) (hs : 1 ≤ s) (hsm : s + 2 ≤ mSeq c.D (k + 1))
    (htm : t + 2 ≤ mSeq c.D (k + 1)) {e : ℝ} (he : 0 < e) :
    ∀ᶠ k' in Filter.atTop,
      ‖⟪c.J 1 v, (c.A ^ (mSeq c.D k' - s)) (c.J (k + 1) φ)⟫_ℂ -
          (if s = t then (‖c.A ^ mSeq c.D k'‖ : ℂ) else 0)‖ ≤
        (4 / 2 ^ (k + 1) + e) * ‖c.A ^ mSeq c.D k'‖ := by
  refine Filter.eventually_atTop.mpr ⟨k + 1 + 5, fun k' hk' => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + 1 + d := ⟨k' - (k + 1), by omega⟩
  have hd5 : 5 ≤ d := by omega
  have hn : 2 ≤ k + 1 := by omega
  have hbd : 0 < ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := b_pos hc (by omega)
  have hηj := hη (k + 1 + d + 1) (by omega)
  have hpow64 : ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ / 64 := by
    have h1 : (2 : ℝ) ^ (k + 1) * 64 ≤ (2 : ℝ) ^ (k + 1 + d + 1) := by
      calc (2 : ℝ) ^ (k + 1) * 64 = (2 : ℝ) ^ (k + 1 + 6) := by
            rw [pow_add 2 (k + 1) 6]
            norm_num
        _ ≤ (2 : ℝ) ^ (k + 1 + d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1) * 64) h1
    rw [mul_inv] at h2
    rw [div_eq_mul_inv]
    exact h2
  have hpow164 : ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ ≤ 1 / 64 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have h2 : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := by
      rw [← inv_one]
      exact inv_anti₀ zero_lt_one h1
    linarith
  have hAerr0 := A_step_Su hc hn hη (show k + 1 ≤ k + 1 + d by omega)
    (le_refl (mSeq c.D (k + 1 + d)))
  have hAerrs := A_step_Su hc hn hη (show k + 1 ≤ k + 1 + d by omega)
    (Nat.sub_le (mSeq c.D (k + 1 + d)) s)
  have hA_b : |‖c.A ^ mSeq c.D (k + 1 + d)‖ - ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖| ≤
      ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    have hhat : ‖c.hat (k + 1 + d) (c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d))‖ =
        ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := (fact_P4b c hc (k + 1 + d) (by omega) _).1
    calc |‖c.A ^ mSeq c.D (k + 1 + d)‖ - ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖|
        = |‖c.A ^ mSeq c.D (k + 1 + d)‖ -
            ‖c.hat (k + 1 + d) (c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d))‖| := by rw [hhat]
      _ ≤ ‖c.A ^ mSeq c.D (k + 1 + d) -
            c.hat (k + 1 + d) (c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d))‖ :=
          abs_norm_sub_norm_le _ _
      _ ≤ ηs (k + 1 + d + 1) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := hAerr0
      _ ≤ ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ :=
          mul_le_mul_of_nonneg_right hηj.2.2.1 hbd.le
  have hAlo : 63 / 64 * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ ≤
      ‖c.A ^ mSeq c.D (k + 1 + d)‖ := by
    have := (abs_le.mp hA_b).1
    nlinarith
  have hhat_in : ⟪c.J 1 v,
      c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s)) (c.J (k + 1) φ)⟫_ℂ =
      innerBStar c k s v φ d := by
    rw [← J_iterEmbed hc k v, ← J_iterFrom hc (by omega) d (c.iterEmbed k v),
      ← J_iterFrom hc (by omega) d φ,
      (fact_P4b c hc (k + 1 + d) (by omega) _).2, (c.J (k + 1 + d)).inner_map_map]
    rfl
  let δ : ℂ := if s = t then 1 else 0
  have hδ1 : ‖δ‖ ≤ 1 := by
    change ‖(if s = t then (1 : ℂ) else 0)‖ ≤ 1
    split_ifs <;> simp
  have hpiece1 : ‖⟪c.J 1 v,
      (c.A ^ (mSeq c.D (k + 1 + d) - s) -
        c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s))) (c.J (k + 1) φ)⟫_ℂ‖ ≤
      ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    calc ‖⟪c.J 1 v,
            (c.A ^ (mSeq c.D (k + 1 + d) - s) -
              c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s)))
                (c.J (k + 1) φ)⟫_ℂ‖
        ≤ ‖c.J 1 v‖ *
            ‖(c.A ^ (mSeq c.D (k + 1 + d) - s) -
              c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s)))
                (c.J (k + 1) φ)‖ := norm_inner_le_norm _ _
      _ ≤ ‖c.J 1 v‖ *
            (‖c.A ^ (mSeq c.D (k + 1 + d) - s) -
              c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s))‖ *
                ‖c.J (k + 1) φ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖v‖ * (‖c.A ^ (mSeq c.D (k + 1 + d) - s) -
            c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s))‖ * ‖φ‖) := by
          rw [(c.J 1).norm_map, (c.J (k + 1)).norm_map]
      _ ≤ ‖v‖ * ((ηs (k + 1 + d + 1) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖) * ‖φ‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAerrs (norm_nonneg φ))
            (norm_nonneg v)
      _ = (ηs (k + 1 + d + 1) * ‖v‖ * ‖φ‖) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by ring
      _ ≤ ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ :=
          mul_le_mul_of_nonneg_right hηj.2.2.2.2.1 hbd.le
  have hpiece2 : ‖innerBStar c k s v φ d - δ * (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ)‖ ≤
      24 / 7 * ((2 : ℝ) ^ (k + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    have hq := (partBStar_ind hc hk hη hφ hs hsm htm d).1
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 1 + d))⁻¹ := by positivity
    have hq' : ‖quotBStar c k s v φ d - δ‖ ≤ 24 / 7 * ((2 : ℝ) ^ (k + 1))⁻¹ := by linarith
    have hbC : (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hbd.ne'
    have heq : innerBStar c k s v φ d - δ * (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ) =
        (quotBStar c k s v φ d - δ) * (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ) := by
      rw [quotBStar, sub_mul, div_mul_cancel₀ _ hbC]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hbd.le]
    exact mul_le_mul_of_nonneg_right hq' hbd.le
  have hpiece3 : ‖δ * ((‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ -
      ‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℝ) : ℂ)‖ ≤
      ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    calc ‖δ‖ * |‖c.A ^ mSeq c.D (k + 1 + d)‖ - ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖|
        ≤ 1 * (((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖) :=
          mul_le_mul hδ1 hA_b (abs_nonneg _) zero_le_one
      _ = ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := one_mul _
  have hsplit : ⟪c.J 1 v, (c.A ^ (mSeq c.D (k + 1 + d) - s)) (c.J (k + 1) φ)⟫_ℂ -
      (if s = t then (‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℂ) else 0) =
      ⟪c.J 1 v,
        (c.A ^ (mSeq c.D (k + 1 + d) - s) -
          c.hat (k + 1 + d) (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s))) (c.J (k + 1) φ)⟫_ℂ +
      (innerBStar c k s v φ d - δ * (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ)) +
      δ * ((‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ -
        ‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℝ) : ℂ) := by
    have hite : (if s = t then (‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℂ) else 0) =
        δ * (‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℂ) := by
      change _ = (if s = t then (1 : ℂ) else 0) * _
      split_ifs <;> simp
    rw [hite, ← hhat_in, sub_apply, inner_sub_right]
    push_cast
    ring
  have htot : ‖⟪c.J 1 v, (c.A ^ (mSeq c.D (k + 1 + d) - s)) (c.J (k + 1) φ)⟫_ℂ -
      (if s = t then (‖c.A ^ mSeq c.D (k + 1 + d)‖ : ℂ) else 0)‖ ≤
      (24 / 7 * ((2 : ℝ) ^ (k + 1))⁻¹ + 2 * ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹) *
        ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    rw [hsplit]
    calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ +
            24 / 7 * ((2 : ℝ) ^ (k + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖) +
            ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ :=
          add_le_add (add_le_add hpiece1 hpiece2) hpiece3
      _ = (24 / 7 * ((2 : ℝ) ^ (k + 1))⁻¹ + 2 * ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹) *
            ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by ring
  have h2pos : (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
  have hA0 : 0 ≤ ‖c.A ^ mSeq c.D (k + 1 + d)‖ := norm_nonneg _
  rw [div_eq_mul_inv]
  nlinarith

theorem mSeq_zero_eq_one (D : ℕ → ℕ) : mSeq D 0 = mSeq D 1 := rfl

/-- Norm bound `‖φ‖ ≤ ‖φ₁‖` for every `φ ∈ dualTestSet c v k t` (`t ≥ 1`) and
`φ₁ ∈ dualTestSet c v k 1`, covering both `t + 1 ≤ m_n` (from `hDT`) and `m_n ≤ t` (by uniqueness
at `t = 1` applied to `φ₁ + (φ - T_n^{m_n - 1} φ₁)`). -/
theorem norm_dualTest_le {c : A5Data} {v : Blk c.D 1} (hDT : stmt_dual_testvectors)
    (hc : IsA5Construction c) (hP7 : c.HasP7Jordan)
    (hv : v ∉ LinearMap.range (ContinuousLinearMap.adjoint (c.T 1) : Blk c.D 1 →ₗ[ℂ] Blk c.D 1))
    {k t : ℕ} {φ₁ φ : Blk c.D (k + 1)} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hφ₁ : φ₁ ∈ c.dualTestSet v k 1) (hφ : φ ∈ c.dualTestSet v k t) :
    ‖φ‖ ≤ ‖φ₁‖ := by
  obtain ⟨φ₁', hφ₁'set, hφt⟩ := hDT c v hc hP7 hv k hk
  have hφ₁eq : φ₁ = φ₁' := Set.mem_singleton_iff.mp (hφ₁'set ▸ hφ₁)
  subst hφ₁eq
  by_cases htm : t + 1 ≤ mSeq c.D (k + 1)
  · obtain ⟨hset, hnorm⟩ := hφt t ht htm
    rw [hset] at hφ
    rw [Set.mem_singleton_iff.mp hφ]
    exact hnorm
  · set m := mSeq c.D (k + 1)
    have hm2 : 2 ≤ m := (mSeq_bounds (fact_D c hc) k).1
    let φ' : Blk c.D (k + 1) := (c.T (k + 1) ^ (m - 1)) φ₁
    have hφ'mem : φ' ∈ c.dualTestSet v k t := by
      refine ⟨?_, fun j hj => ?_⟩
      · dsimp only [φ']
        rw [← mul_apply_eq_comp, ← pow_add, add_comm (mSeq c.D (k + 1)) (m - 1), pow_add,
          mul_apply_eq_comp, hφ₁.1, map_zero]
      · have hmt : m - t = 0 := by omega
        rw [hmt]
        have hstep : ⟪φ', (ContinuousLinearMap.adjoint (c.T (k + 1)) ^ j) (c.iterEmbed k v)⟫_ℂ =
            ⟪φ₁, (ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (m - 1 + j))
              (c.iterEmbed k v)⟫_ℂ := by
          dsimp only [φ']
          rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_pow, ← mul_apply_eq_comp,
            ← pow_add]
        rw [hstep]
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [add_zero, ite_eq_left rfl]
          have h := hφ₁.2 (m - 1) (by omega)
          rw [ite_eq_left (rfl : m - 1 = mSeq c.D (k + 1) - 1)] at h
          exact h
        · have hne : j ≠ 0 := by omega
          rw [ite_eq_right hne]
          have hexp : m - 1 + j = m + (j - 1) := by omega
          rw [hexp, pow_add, mul_apply_eq_comp, ← adjoint_pow,
            ContinuousLinearMap.adjoint_inner_right, hφ₁.1, inner_zero_left]
    have hdiff_mem : φ₁ + (φ - φ') ∈ c.dualTestSet v k 1 := by
      refine ⟨?_, fun j hj => ?_⟩
      · rw [map_add, map_sub, hφ₁.1, hφ.1, hφ'mem.1, sub_self, add_zero]
      · rw [inner_add_left, inner_sub_left, hφ.2 j hj, hφ'mem.2 j hj, sub_self, add_zero]
        exact hφ₁.2 j hj
    have hφeq : φ = φ' := by
      have heq : φ₁ + (φ - φ') = φ₁ := Set.mem_singleton_iff.mp (hφ₁'set ▸ hdiff_mem)
      exact sub_eq_zero.mp (add_left_cancel (heq.trans (add_zero φ₁).symm))
    have hT1 : ‖c.T (k + 1)‖ ≤ 1 := fact_P2b c hc (k + 1) (by omega)
    have hTp : ‖c.T (k + 1) ^ (m - 1)‖ ≤ 1 :=
      (norm_pow_le' _ (by omega)).trans (pow_le_one₀ (norm_nonneg _) hT1)
    calc ‖φ‖ = ‖(c.T (k + 1) ^ (m - 1)) φ₁‖ := by rw [hφeq]
      _ ≤ ‖c.T (k + 1) ^ (m - 1)‖ * ‖φ₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖φ₁‖ := mul_le_mul_of_nonneg_right hTp (norm_nonneg φ₁)
      _ = ‖φ₁‖ := one_mul _

/-- Limit form of Lemma 7.6`(a^*)`: `‖W_0 (J_{k+1} φ)‖ ≤ 8 / 2^{k+1}`. -/
theorem norm_W0_dual_le {c : A5Data} {W0 : ell2 →L[ℂ] ell2} {β : ℝ} (hβ0 : 0 < β)
    (hpos : ∀ n, 0 < ‖c.A ^ mSeq c.D n‖) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hlim0 : Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM
        (‖((β : ℂ) • c.A) ^ mSeq c.D n‖⁻¹ • ((β : ℂ) • c.A) ^ (mSeq c.D n - 0)) :
          ell2 →WOT[ℂ] ell2))
      (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM W0)))
    {k : ℕ} {φ : Blk c.D (k + 1)}
    (hfin : ∀ k', k + 1 ≤ k' →
      ‖(c.A ^ mSeq c.D k') (c.J (k + 1) φ)‖ ≤ 8 / 2 ^ (k + 1) * ‖c.A ^ mSeq c.D k'‖) :
    ‖W0 (c.J (k + 1) φ)‖ ≤ 8 / 2 ^ (k + 1) := by
  refine norm_le_of_forall_norm_inner_le (by positivity) fun x => ?_
  have hconv : Tendsto (fun k' => ⟪x,
      (‖((β : ℂ) • c.A) ^ mSeq c.D k'‖⁻¹ • ((β : ℂ) • c.A) ^ (mSeq c.D k' - 0))
        (c.J (k + 1) φ)⟫_ℂ)
      (𝒰 : Filter ℕ) (𝓝 ⟪x, W0 (c.J (k + 1) φ)⟫_ℂ) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hlim0 (c.J (k + 1) φ) x
  refine le_of_tendsto ((continuous_norm.tendsto _).comp hconv) ?_
  filter_upwards [h𝒰 (eventually_ge_atTop (k + 1))] with k' hk'
  dsimp only [Function.comp_apply]
  rw [norm_inv_smul_pow_zero hβ0]
  have h1 : ‖⟪x, (‖c.A ^ mSeq c.D k'‖⁻¹ • c.A ^ mSeq c.D k') (c.J (k + 1) φ)⟫_ℂ‖ =
      ‖c.A ^ mSeq c.D k'‖⁻¹ * ‖⟪x, (c.A ^ mSeq c.D k') (c.J (k + 1) φ)⟫_ℂ‖ := by
    show ‖⟪x, ‖c.A ^ mSeq c.D k'‖⁻¹ • (c.A ^ mSeq c.D k') (c.J (k + 1) φ)⟫_ℂ‖ = _
    rw [inner_smul_right_eq_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos k').le)]
  rw [h1]
  calc ‖c.A ^ mSeq c.D k'‖⁻¹ * ‖⟪x, (c.A ^ mSeq c.D k') (c.J (k + 1) φ)⟫_ℂ‖
      ≤ ‖c.A ^ mSeq c.D k'‖⁻¹ * (‖x‖ * ‖(c.A ^ mSeq c.D k') (c.J (k + 1) φ)‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (inv_nonneg.mpr (hpos k').le)
    _ ≤ ‖c.A ^ mSeq c.D k'‖⁻¹ * (‖x‖ * (8 / 2 ^ (k + 1) * ‖c.A ^ mSeq c.D k'‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hfin k' hk') (norm_nonneg x))
          (inv_nonneg.mpr (hpos k').le)
    _ = (‖c.A ^ mSeq c.D k'‖⁻¹ * ‖c.A ^ mSeq c.D k'‖) * (8 / 2 ^ (k + 1) * ‖x‖) := by ring
    _ = 8 / 2 ^ (k + 1) * ‖x‖ := by rw [inv_mul_cancel₀ (hpos k').ne', one_mul]

/-- Limit form of Lemma 7.6`(b^*)`:
`‖β^s ⟪J_1 v, W_s (J_{k+1} φ)⟫ − δ_{st}‖ ≤ 4 / 2^{k+1}`. -/
theorem inner_Ws_dual_approx {c : A5Data} {v : Blk c.D 1} {Ws : ell2 →L[ℂ] ell2} {β : ℝ}
    (hβ0 : 0 < β) (hm : Tendsto (mSeq c.D) atTop atTop) (hpos : ∀ n, 0 < ‖c.A ^ mSeq c.D n‖)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {k t s : ℕ} {φ : Blk c.D (k + 1)}
    (hlims : Tendsto (fun n => (ContinuousLinearMapWOT.ofCLM
        (‖((β : ℂ) • c.A) ^ mSeq c.D n‖⁻¹ • ((β : ℂ) • c.A) ^ (mSeq c.D n - s)) :
          ell2 →WOT[ℂ] ell2))
      (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM Ws)))
    (hfin : ∀ e : ℝ, 0 < e → ∀ᶠ k' in atTop,
      ‖⟪c.J 1 v, (c.A ^ (mSeq c.D k' - s)) (c.J (k + 1) φ)⟫_ℂ -
          (if s = t then (‖c.A ^ mSeq c.D k'‖ : ℂ) else 0)‖ ≤
        (4 / 2 ^ (k + 1) + e) * ‖c.A ^ mSeq c.D k'‖) :
    ‖(β : ℂ) ^ s * ⟪c.J 1 v, Ws (c.J (k + 1) φ)⟫_ℂ - (if s = t then 1 else 0)‖ ≤
      4 / 2 ^ (k + 1) := by
  have hle : ∀ e : ℝ, 0 < e →
      ‖(β : ℂ) ^ s * ⟪c.J 1 v, Ws (c.J (k + 1) φ)⟫_ℂ - (if s = t then 1 else 0)‖ ≤
        4 / 2 ^ (k + 1) + e := by
    intro e he
    have hconv : Tendsto (fun k' => ⟪c.J 1 v,
        (‖((β : ℂ) • c.A) ^ mSeq c.D k'‖⁻¹ • ((β : ℂ) • c.A) ^ (mSeq c.D k' - s))
          (c.J (k + 1) φ)⟫_ℂ)
        (𝒰 : Filter ℕ) (𝓝 ⟪c.J 1 v, Ws (c.J (k + 1) φ)⟫_ℂ) :=
      ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hlims (c.J (k + 1) φ) (c.J 1 v)
    have htend : Tendsto (fun k' => ‖(β : ℂ) ^ s * ⟪c.J 1 v,
        (‖((β : ℂ) • c.A) ^ mSeq c.D k'‖⁻¹ • ((β : ℂ) • c.A) ^ (mSeq c.D k' - s))
          (c.J (k + 1) φ)⟫_ℂ - (if s = t then (1 : ℂ) else 0)‖)
        (𝒰 : Filter ℕ)
        (𝓝 ‖(β : ℂ) ^ s * ⟪c.J 1 v, Ws (c.J (k + 1) φ)⟫_ℂ - (if s = t then 1 else 0)‖) :=
      (continuous_norm.tendsto _).comp ((hconv.const_mul ((β : ℂ) ^ s)).sub tendsto_const_nhds)
    refine le_of_tendsto htend ?_
    filter_upwards [h𝒰 (hm.eventually_ge_atTop s), h𝒰 (hfin e he)] with k' hsk' hb
    have h1 : (β : ℂ) ^ s * ⟪c.J 1 v,
        (‖((β : ℂ) • c.A) ^ mSeq c.D k'‖⁻¹ • ((β : ℂ) • c.A) ^ (mSeq c.D k' - s))
          (c.J (k + 1) φ)⟫_ℂ =
        ((‖c.A ^ mSeq c.D k'‖⁻¹ : ℝ) : ℂ) *
          ⟪c.J 1 v, (c.A ^ (mSeq c.D k' - s)) (c.J (k + 1) φ)⟫_ℂ := by
      have e1 : (β : ℂ) ^ s * ⟪c.J 1 v,
          (‖((β : ℂ) • c.A) ^ mSeq c.D k'‖⁻¹ • ((β : ℂ) • c.A) ^ (mSeq c.D k' - s))
            (c.J (k + 1) φ)⟫_ℂ =
          ⟪c.J 1 v, ((β : ℂ) ^ s • (‖((β : ℂ) • c.A) ^ mSeq c.D k'‖⁻¹ •
            ((β : ℂ) • c.A) ^ (mSeq c.D k' - s))) (c.J (k + 1) φ)⟫_ℂ := by
        rw [← inner_smul_right]
        rfl
      rw [e1, smul_norm_inv_smul_pow hβ0 hsk']
      show ⟪c.J 1 v, ‖c.A ^ mSeq c.D k'‖⁻¹ • (c.A ^ (mSeq c.D k' - s)) (c.J (k + 1) φ)⟫_ℂ = _
      rw [real_smul_eq_complex_smul, inner_smul_right]
    have h2 : (if s = t then (1 : ℂ) else 0) =
        ((‖c.A ^ mSeq c.D k'‖⁻¹ : ℝ) : ℂ) * (if s = t then (‖c.A ^ mSeq c.D k'‖ : ℂ) else 0) := by
      by_cases hst : s = t
      · rw [ite_eq_left hst, ite_eq_left hst, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (hpos k').ne', Complex.ofReal_one]
      · rw [ite_eq_right hst, ite_eq_right hst, mul_zero]
    rw [h1, h2, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (hpos k').le)]
    calc ‖c.A ^ mSeq c.D k'‖⁻¹ * ‖⟪c.J 1 v, (c.A ^ (mSeq c.D k' - s)) (c.J (k + 1) φ)⟫_ℂ -
          (if s = t then (‖c.A ^ mSeq c.D k'‖ : ℂ) else 0)‖
        ≤ ‖c.A ^ mSeq c.D k'‖⁻¹ * ((4 / 2 ^ (k + 1) + e) * ‖c.A ^ mSeq c.D k'‖) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (hpos k').le)
      _ = 4 / 2 ^ (k + 1) + e := by
          rw [mul_left_comm, inv_mul_cancel₀ (hpos k').ne', mul_one]
  by_contra hlt
  rw [not_le] at hlt
  have h := hle ((‖(β : ℂ) ^ s * ⟪c.J 1 v, Ws (c.J (k + 1) φ)⟫_ℂ - (if s = t then 1 else 0)‖ -
      4 / 2 ^ (k + 1)) / 2) (by linarith)
  linarith

/-- Non-membership `J_1 v ∉ ran ((β A)^*)`, from `(a^*)` and `(b^*)` at `s = t = 1`. -/
theorem notMem_range_adjoint_smul {c : A5Data} {v : Blk c.D 1} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hm : Tendsto (mSeq c.D) atTop atTop) {W : ℕ → ell2 →L[ℂ] ell2}
    (hshift : ((β : ℂ) • c.A) * W 1 = W 0)
    (hex : ∀ k, 1 ≤ k → ∃ φ₁ : Blk c.D (k + 1), φ₁ ∈ c.dualTestSet v k 1)
    (ha : ∀ k (φ₁ : Blk c.D (k + 1)), 1 ≤ k → φ₁ ∈ c.dualTestSet v k 1 → 2 ≤ mSeq c.D (k + 1) →
      ‖W 0 (c.J (k + 1) φ₁)‖ ≤ 8 / 2 ^ (k + 1))
    (hb : ∀ k (φ₁ : Blk c.D (k + 1)), 1 ≤ k → φ₁ ∈ c.dualTestSet v k 1 → 3 ≤ mSeq c.D (k + 1) →
      ‖(β : ℂ) ^ 1 * ⟪c.J 1 v, W 1 (c.J (k + 1) φ₁)⟫_ℂ - (if (1 : ℕ) = 1 then 1 else 0)‖ ≤
        4 / 2 ^ (k + 1)) :
    c.J 1 v ∉ Set.range (ContinuousLinearMap.adjoint ((β : ℂ) • c.A)) := by
  rintro ⟨h, hh⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hm.eventually_ge_atTop 3)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 + 8 * ‖h‖)
  let k : ℕ := max 1 (max N₁ N₂)
  have hk : 1 ≤ k := le_max_left _ _
  have hmn : 3 ≤ mSeq c.D (k + 1) :=
    hN₁ (k + 1) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_succ k))
  have hN2n : (N₂ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_succ k))
  have hpow2 : ((k + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (k + 1) := by
    have hlt : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    exact_mod_cast hlt
  obtain ⟨φ₁, hφ₁⟩ := hex k hk
  have hW1 : ⟪c.J 1 v, W 1 (c.J (k + 1) φ₁)⟫_ℂ = ⟪h, W 0 (c.J (k + 1) φ₁)⟫_ℂ := by
    rw [← hh, ContinuousLinearMap.adjoint_inner_left]
    have hsh : ((β : ℂ) • c.A) (W 1 (c.J (k + 1) φ₁)) = W 0 (c.J (k + 1) φ₁) := by
      change (((β : ℂ) • c.A) * W 1) (c.J (k + 1) φ₁) = W 0 (c.J (k + 1) φ₁)
      rw [hshift]
    rw [hsh]
  have h1 : ‖(β : ℂ) * ⟪h, W 0 (c.J (k + 1) φ₁)⟫_ℂ - 1‖ ≤ 4 / 2 ^ (k + 1) := by
    have h' := hb k φ₁ hk hφ₁ hmn
    rw [pow_one, ite_eq_left rfl, hW1] at h'
    exact h'
  have h2 : ‖(β : ℂ) * ⟪h, W 0 (c.J (k + 1) φ₁)⟫_ℂ‖ ≤ 8 * ‖h‖ / 2 ^ (k + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
    calc β * ‖⟪h, W 0 (c.J (k + 1) φ₁)⟫_ℂ‖
        ≤ β * (‖h‖ * ‖W 0 (c.J (k + 1) φ₁)‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hβ0.le
      _ ≤ 1 * (‖h‖ * (8 / 2 ^ (k + 1))) :=
          mul_le_mul hβ1
            (mul_le_mul_of_nonneg_left (ha k φ₁ hk hφ₁ (by omega)) (norm_nonneg h))
            (mul_nonneg (norm_nonneg h) (norm_nonneg _)) zero_le_one
      _ = 8 * ‖h‖ / 2 ^ (k + 1) := by ring
  have h3 : (1 : ℝ) ≤ 8 * ‖h‖ / 2 ^ (k + 1) + 4 / 2 ^ (k + 1) := by
    have htri : (1 : ℝ) ≤ ‖(β : ℂ) * ⟪h, W 0 (c.J (k + 1) φ₁)⟫_ℂ‖ +
        ‖(β : ℂ) * ⟪h, W 0 (c.J (k + 1) φ₁)⟫_ℂ - 1‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖(β : ℂ) * ⟪h, W 0 (c.J (k + 1) φ₁)⟫_ℂ -
              ((β : ℂ) * ⟪h, W 0 (c.J (k + 1) φ₁)⟫_ℂ - 1)‖ := by ring_nf
        _ ≤ ‖(β : ℂ) * ⟪h, W 0 (c.J (k + 1) φ₁)⟫_ℂ‖ +
              ‖(β : ℂ) * ⟪h, W 0 (c.J (k + 1) φ₁)⟫_ℂ - 1‖ := norm_sub_le _ _
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have h4 : (2 : ℝ) ^ (k + 1) ≤ 4 + 8 * ‖h‖ := by
    have h3' : (1 : ℝ) ≤ (4 + 8 * ‖h‖) / 2 ^ (k + 1) := by
      rw [add_div, add_comm]
      exact h3
    have h5 : (1 : ℝ) * (2 : ℝ) ^ (k + 1) ≤ ((4 + 8 * ‖h‖) / 2 ^ (k + 1)) * (2 : ℝ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right h3' h2pos.le
    rw [one_mul, div_mul_cancel₀ _ h2pos.ne'] at h5
    exact h5
  linarith

end DualW2

open DualW2 DistG3

/-- **Lemma 7.6** (`lem:W2star`), finite-stage form under `(S^*_v)`. -/
theorem w2star_construction_of (hDT : stmt_dual_testvectors) : stmt_W2star_construction := by
  intro c v hc hP7 hv hSu k t φ hk ht hφ
  refine ⟨fun htm k' hk' => ?_, fun htm s hs hsm e he => ?_⟩
  · obtain ⟨ηs, hη⟩ := exists_goodEtaStar hDT hc hP7 hv hSu hk ht htm hφ
    exact partAStar_final hc (by omega) hη hφ.1 hk'
  · obtain ⟨ηs, hη⟩ := exists_goodEtaStar hDT hc hP7 hv hSu hk ht (by omega) hφ
    exact partBStar_final hc hk hη hφ hs hsm htm he

/-- **Lemma 7.6** (`lem:W2star`), full ultrafilter limit and scaling form. -/
theorem w2star_limits_of (hDT : stmt_dual_testvectors) (hW2s : stmt_W2star_construction) :
    stmt_W2star_limits := by
  intro c v β hc hP7 hv hSu hβ0 hβ1 𝒰 h𝒰
  have hA1 : ‖c.A‖ ≤ 1 := Persist.fact_A1 c hc
  have hpers := lem_persistent_of level_estimate c hc
  have hm : Tendsto (mSeq c.D) atTop atTop := hpers.1
  have hpos : ∀ n, 0 < ‖c.A ^ mSeq c.D n‖ := by
    obtain ⟨ξ, ζ, -, -, hpers'⟩ := hpers.2
    intro n
    rcases n with _ | n
    · rw [mSeq_zero_eq_one]
      exact (hpers' 1 le_rfl).1
    · exact (hpers' (n + 1) (Nat.succ_pos n)).1
  have hratio : ∀ s : ℕ,
      BddAbove {r : ℝ | ∃ n, s ≤ mSeq c.D n ∧ r = ‖c.A ^ (mSeq c.D n - s)‖ / ‖c.A ^ mSeq c.D n‖} := by
    intro s
    obtain ⟨B, hB⟩ := lem_ratios_of level_estimate c hc s
    refine ⟨B, ?_⟩
    rintro r ⟨n, hsm, rfl⟩
    rcases n with _ | n
    · rw [mSeq_zero_eq_one] at hsm ⊢
      exact hB ⟨1, le_rfl, hsm, rfl⟩
    · exact hB ⟨n + 1, Nat.succ_pos n, hsm, rfl⟩
  obtain ⟨W, hWnorm, hWlim⟩ := exists_W_seq hβ0 hA1 hm hpos hratio 𝒰 h𝒰
  have hshift : ∀ s, ((β : ℂ) • c.A) * W (s + 1) = W s ∧ W (s + 1) * ((β : ℂ) • c.A) = W s :=
    shift_eq hm h𝒰 hWlim
  have hparts : ∀ (k t : ℕ) (φ₁ φ : Blk c.D (k + 1)), 1 ≤ k → 1 ≤ t →
      φ₁ ∈ c.dualTestSet v k 1 → φ ∈ c.dualTestSet v k t →
      (t + 1 ≤ mSeq c.D (k + 1) → ‖W 0 (c.J (k + 1) φ)‖ ≤ 8 / 2 ^ (k + 1)) ∧
      (t + 2 ≤ mSeq c.D (k + 1) → ∀ s, 1 ≤ s → s + 2 ≤ mSeq c.D (k + 1) →
        ‖(β : ℂ) ^ s * ⟪c.J 1 v, W s (c.J (k + 1) φ)⟫_ℂ - (if s = t then 1 else 0)‖ ≤
          4 / 2 ^ (k + 1)) ∧
      ∀ s, 1 ≤ s →
        ‖⟪c.J 1 v, W s (c.J (k + 1) φ)⟫_ℂ‖ ≤
          ratioConst ((β : ℂ) • c.A) (mSeq c.D) s * ‖v‖ * ‖φ₁‖ := by
    intro k t φ₁ φ hk ht hφ₁ hφ
    have hfin := hW2s c v hc hP7 hv hSu k t φ hk ht hφ
    refine ⟨fun htm => norm_W0_dual_le hβ0 hpos h𝒰 (hWlim 0) (hfin.1 htm),
      fun htm s hs hsm => inner_Ws_dual_approx hβ0 hm hpos h𝒰 (hWlim s) (hfin.2 htm s hs hsm),
      fun s _ => ?_⟩
    calc ‖⟪c.J 1 v, W s (c.J (k + 1) φ)⟫_ℂ‖
        ≤ ‖c.J 1 v‖ * ‖W s (c.J (k + 1) φ)‖ := norm_inner_le_norm _ _
      _ ≤ ‖c.J 1 v‖ * (‖W s‖ * ‖c.J (k + 1) φ‖) :=
          mul_le_mul_of_nonneg_left ((W s).le_opNorm _) (norm_nonneg _)
      _ = ‖W s‖ * ‖v‖ * ‖φ‖ := by
          rw [(c.J 1).norm_map, (c.J (k + 1)).norm_map]; ring
      _ ≤ ratioConst ((β : ℂ) • c.A) (mSeq c.D) s * ‖v‖ * ‖φ₁‖ :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (hWnorm s) (norm_nonneg v))
            (norm_dualTest_le hDT hc hP7 hv hk ht hφ₁ hφ)
            (norm_nonneg φ)
            (mul_nonneg ((norm_nonneg (W s)).trans (hWnorm s)) (norm_nonneg v))
  have hex : ∀ k, 1 ≤ k → ∃ φ₁ : Blk c.D (k + 1), φ₁ ∈ c.dualTestSet v k 1 := fun k hk => by
    obtain ⟨φ₁, hset, -⟩ := hDT c v hc hP7 hv k hk
    exact ⟨φ₁, hset ▸ Set.mem_singleton φ₁⟩
  refine ⟨W, hWlim, hshift, hWnorm, hparts,
    notMem_range_adjoint_smul hβ0 hβ1 hm (hshift 0).1 hex
      (fun k φ₁ hk hφ₁ hm2 => (hparts k 1 φ₁ φ₁ hk le_rfl hφ₁ hφ₁).1 hm2)
      (fun k φ₁ hk hφ₁ hm3 => (hparts k 1 φ₁ φ₁ hk le_rfl hφ₁ hφ₁).2.1 hm3 1 le_rfl hm3)⟩

end ISP
