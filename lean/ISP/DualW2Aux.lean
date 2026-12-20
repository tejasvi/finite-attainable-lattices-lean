import ISP.Spec20
import ISP.DistW2Aux

/-!
# Lemma 7.6 for the construction under `(S^*_v)`, at finite stages: auxiliary proof

Let `c : A5Data` satisfy `IsA5Construction c`, `c.HasP7Jordan`, `v ∉ ran T_1^*` and
`c.SatisfiesSuStar v`, and let `n = k + 1 ≥ 2`, `1 ≤ t` and `φ ∈ c.dualTestSet v k t`.

* Extraction of `η^*` from `SatisfiesSuStar v` satisfying `DistC5.GoodEta c v (k + 1) φ ηs`
  (`exists_goodEtaStar`).
* **Part `(a^*)`.** If `t + 1 ≤ m_n`, let `R_d = T_{n+d}^{m_{n+d}} φ^{(n+d)}` and
  `r_d = ‖R_d‖ / b_d` where `b_d = ‖T_{n+d}^{m_{n+d}}‖`. Then `r_0 = 0` since `T_n^{m_n} φ = 0`,
  and `(1 − η^*_{n+d+1}) r_{d+1} ≤ r_d + 2^{-(n+d+1)}` via `DistC5.level_step_adj_Su`. Multiplying
  by the Weierstrass product `P_d = ∏_{i < d} (1 − η^*_{n+1+i}) ∈ [7/8, 1]` and telescoping gives
  `r_d ≤ (8 / 7) 2^{-n}`; passing from `T̂_{k'}` to `A` via (P4) yields
  `‖A^{m_{k'}} (J_n φ)‖ ≤ (8 / 2^n) ‖A^{m_{k'}}‖` for every `k' ≥ n`.
* **Part `(b^*)`.** If `t + 2 ≤ m_n`, `1 ≤ s` and `s + 2 ≤ m_n`, let
  `a_d = ⟪v^{(n+d)}, T_{n+d}^{m_{n+d} − s} φ^{(n+d)}⟫` and `q_d = a_d / b_d`. Then `q_0 = δ_{st}`
  by conjugating `⟪φ, (T_n^*)^{m_n − s} v^{(n)}⟫ = δ_{st} b_n`, and induction via
  `DistC5.complex_ratio_step` gives `‖q_d − δ_{st}‖ ≤ (24 / 7) (2^{-n} − 2^{-(n+d)})` and
  `‖q_d‖ ≤ 2`. Passing from `T̂_{k'}` to `A` for `k' ≥ n + 5` yields
  `‖⟪J_1 v, A^{m_{k'} − s} (J_n φ)⟫ − δ_{st} ‖A^{m_{k'}}‖‖ ≤ (4 / 2^n + e) ‖A^{m_{k'}}‖` for every
  `e > 0`.
-/

namespace ISP

open scoped InnerProductSpace

namespace DualW2

open Persist DistC3 DistC5

/-! ### Extraction of `η^*` from `(S^*_v)` -/

section SuStarData

theorem exists_goodEtaStar {c : A5Data} {v : Blk c.D 1} (hDT : stmt_dual_testvectors)
    (hc : IsA5Construction c) (hP7 : c.HasP7Jordan)
    (hv : v ∉ LinearMap.range (ContinuousLinearMap.adjoint (c.T 1) : Blk c.D 1 →ₗ[ℂ] Blk c.D 1))
    (hSu : c.SatisfiesSuStar v) {k t : ℕ} {φ : Blk c.D (k + 1)} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (htm : t + 1 ≤ mSeq c.D (k + 1)) (hφ : φ ∈ c.dualTestSet v k t) :
    ∃ ηs : ℕ → ℝ, GoodEta c v (k + 1) φ ηs := by
  obtain ⟨φ₁, hφ₁set, hφt⟩ := hDT c v hc hP7 hv k hk
  have hφ₁mem : φ₁ ∈ c.dualTestSet v k 1 := by
    rw [hφ₁set]
    exact Set.mem_singleton φ₁
  obtain ⟨hset, hnorm⟩ := hφt t ht htm
  have hφnorm : ‖φ‖ ≤ ‖φ₁‖ := by
    rw [hset] at hφ
    rw [Set.mem_singleton_iff.mp hφ]
    exact hnorm
  have hex : ∀ j : ℕ, ∃ ηj : ℝ, k + 2 ≤ j →
      0 < ηj ∧ ηj ≤ c.η j ∧
      ηj ≤ ((2 : ℝ) ^ j)⁻¹ ∧
      ηj * ‖φ‖ ≤ ((2 : ℝ) ^ j)⁻¹ ∧
      ηj * ‖v‖ * ‖φ‖ ≤ ((2 : ℝ) ^ j)⁻¹ ∧
      ∀ r, 1 ≤ r → r < blockDim c.D (j - 1) →
        c.τ j * (4 * (blockDim c.D (j - 1) : ℝ) + 6) ≤ ηj * ‖c.T (j - 1) ^ r‖ := by
    intro j
    by_cases hj : k + 2 ≤ j
    · obtain ⟨ηj, hpos, hle, hbd, hS⟩ := hSu j (by omega)
      have hmain : ηj * (1 + (1 + ‖v‖) * ‖φ₁‖) ≤ ((2 : ℝ) ^ j)⁻¹ := by
        have h := hbd (k + 1) φ₁ (by omega) (by omega) hφ₁mem
        rwa [inv_pow] at h
      have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
      have hφ0 : 0 ≤ ‖φ‖ := norm_nonneg φ
      have hφ₁0 : 0 ≤ ‖φ₁‖ := norm_nonneg φ₁
      have h1 : ηj ≤ ((2 : ℝ) ^ j)⁻¹ := by
        calc ηj = ηj * 1 := (mul_one ηj).symm
          _ ≤ ηj * (1 + (1 + ‖v‖) * ‖φ₁‖) :=
              mul_le_mul_of_nonneg_left (by nlinarith) hpos.le
          _ ≤ ((2 : ℝ) ^ j)⁻¹ := hmain
      have h2 : ηj * ‖φ‖ ≤ ((2 : ℝ) ^ j)⁻¹ :=
        (mul_le_mul_of_nonneg_left (by nlinarith : ‖φ‖ ≤ 1 + (1 + ‖v‖) * ‖φ₁‖) hpos.le).trans
          hmain
      have h3 : ηj * ‖v‖ * ‖φ‖ ≤ ((2 : ℝ) ^ j)⁻¹ := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (by nlinarith : ‖v‖ * ‖φ‖ ≤ 1 + (1 + ‖v‖) * ‖φ₁‖)
          hpos.le).trans hmain
      exact ⟨ηj, fun _ => ⟨hpos, hle, h1, h2, h3, hS⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose ηs hηs using hex
  exact ⟨ηs, fun j hj => hηs j hj⟩

end SuStarData

/-! ### Part `(a^*)`: finite-stage bound `‖A^{m_{k'}} (J_n φ)‖ ≤ (8 / 2^n) ‖A^{m_{k'}}‖` -/

section PartAStar

/-- The forward image `T_{n+d}^{m_{n+d}} φ^{(n+d)}`. -/
noncomputable def fwdR (c : A5Data) (n : ℕ) (φ : Blk c.D n) (d : ℕ) : Blk c.D (n + d) :=
  (c.T (n + d) ^ mSeq c.D (n + d)) (iterFrom c n d φ)

/-- The normalized forward norm `‖T_{n+d}^{m_{n+d}} φ^{(n+d)}‖ / ‖T_{n+d}^{m_{n+d}}‖`. -/
noncomputable def ratioAStar (c : A5Data) (n : ℕ) (φ : Blk c.D n) (d : ℕ) : ℝ :=
  ‖fwdR c n φ d‖ / ‖c.T (n + d) ^ mSeq c.D (n + d)‖

theorem partAStar_base {c : A5Data} {n : ℕ} {φ : Blk c.D n}
    (hker : (c.T n ^ mSeq c.D n) φ = 0) : ratioAStar c n φ 0 = 0 := by
  have h0 : fwdR c n φ 0 = 0 := hker
  rw [ratioAStar, h0, norm_zero, zero_div]

theorem partAStar_step {c : A5Data} {v : Blk c.D 1} {n : ℕ} {φ : Blk c.D n} {ηs : ℕ → ℝ}
    (hc : IsA5Construction c) (hn : 2 ≤ n) (hη : GoodEta c v n φ ηs) (d : ℕ) :
    (1 - ηs (n + d + 1)) * ratioAStar c n φ (d + 1) ≤
      ratioAStar c n φ d + ((2 : ℝ) ^ (n + d + 1))⁻¹ := by
  have hbd : 0 < ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := b_pos hc (by omega)
  have hbd1 : 0 < ‖c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖ := b_pos hc (by omega)
  have heps : 0 < c.ε (n + d + 1) := (fact_P1 c hc (n + d) (by omega)).1
  let einv : ℝ := (c.ε (n + d + 1) ^ 2)⁻¹
  have heinv : 0 < einv := inv_pos.mpr (pow_pos heps 2)
  have hm2 : 0 + 2 ≤ mSeq c.D (n + d) := by
    have := (mSeq_bounds_of_pos (fact_D c hc) (show 1 ≤ n + d by omega)).1
    omega
  obtain ⟨Q, hQ1, hQ2, hQ3, -⟩ := level_step_adj_Su hc hn hη (show n ≤ n + d by omega) hm2
  simp only [Nat.sub_zero] at hQ1 hQ2 hQ3
  have hηj := hη (n + d + 1) (by omega)
  have heinv_b : (1 - ηs (n + d + 1)) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ ≤
      einv * ‖c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖ := by
    have hnorm : ‖((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖ =
        einv * ‖c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg heinv.le]
    have htri : ‖Q‖ ≤ ‖((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖ +
        ‖((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q‖ := by
      have e : Q = ((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) -
          (((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q) := by abel
      conv_lhs => rw [e]
      exact norm_sub_le _ _
    rw [hQ2, hnorm] at htri
    linarith
  have heinv_R : einv * ‖fwdR c n φ (d + 1)‖ ≤
      ‖fwdR c n φ d‖ + ((2 : ℝ) ^ (n + d + 1))⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
    have hfwd_diff :
        (((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q)
          (iterFrom c n (d + 1) φ) =
        ((einv : ℝ) : ℂ) • fwdR c n φ (d + 1) - c.embedBlk (n + d) (fwdR c n φ d) := by
      rw [sub_apply, smul_apply]
      congr 1
      exact hQ3 (iterFrom c n d φ)
    have hdiff_le : ‖((einv : ℝ) : ℂ) • fwdR c n φ (d + 1) -
        c.embedBlk (n + d) (fwdR c n φ d)‖ ≤
        ((2 : ℝ) ^ (n + d + 1))⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
      rw [← hfwd_diff]
      calc ‖(((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q)
              (iterFrom c n (d + 1) φ)‖
          ≤ ‖((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q‖ *
              ‖iterFrom c n (d + 1) φ‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖((einv : ℝ) : ℂ) • c.T (n + d + 1) ^ mSeq c.D (n + d + 1) - Q‖ * ‖φ‖ := by
            rw [norm_iterFrom hc (by omega)]
        _ ≤ (ηs (n + d + 1) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖) * ‖φ‖ :=
            mul_le_mul_of_nonneg_right hQ1 (norm_nonneg φ)
        _ = (ηs (n + d + 1) * ‖φ‖) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by ring
        _ ≤ ((2 : ℝ) ^ (n + d + 1))⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ :=
            mul_le_mul_of_nonneg_right hηj.2.2.2.1 hbd.le
    have hnormR : ‖((einv : ℝ) : ℂ) • fwdR c n φ (d + 1)‖ = einv * ‖fwdR c n φ (d + 1)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg heinv.le]
    have htri : ‖((einv : ℝ) : ℂ) • fwdR c n φ (d + 1)‖ ≤
        ‖c.embedBlk (n + d) (fwdR c n φ d)‖ +
          ‖((einv : ℝ) : ℂ) • fwdR c n φ (d + 1) - c.embedBlk (n + d) (fwdR c n φ d)‖ := by
      have e : ((einv : ℝ) : ℂ) • fwdR c n φ (d + 1) =
          c.embedBlk (n + d) (fwdR c n φ d) +
            (((einv : ℝ) : ℂ) • fwdR c n φ (d + 1) - c.embedBlk (n + d) (fwdR c n φ d)) := by
        abel
      conv_lhs => rw [e]
      exact norm_add_le _ _
    rw [hnormR, norm_embedBlk hc (by omega)] at htri
    linarith
  have hmul : (1 - ηs (n + d + 1)) * ratioAStar c n φ (d + 1) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ ≤
      (ratioAStar c n φ d + ((2 : ℝ) ^ (n + d + 1))⁻¹) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
    calc (1 - ηs (n + d + 1)) * ratioAStar c n φ (d + 1) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖
        = ((1 - ηs (n + d + 1)) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖) *
            ratioAStar c n φ (d + 1) := by ring
      _ ≤ (einv * ‖c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖) *
            (‖fwdR c n φ (d + 1)‖ / ‖c.T (n + d + 1) ^ mSeq c.D (n + d + 1)‖) :=
          mul_le_mul_of_nonneg_right heinv_b (div_nonneg (norm_nonneg _) hbd1.le)
      _ = einv * ‖fwdR c n φ (d + 1)‖ := by
          rw [mul_assoc, mul_div_cancel₀ _ hbd1.ne']
      _ ≤ ‖fwdR c n φ d‖ + ((2 : ℝ) ^ (n + d + 1))⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ :=
          heinv_R
      _ = (ratioAStar c n φ d + ((2 : ℝ) ^ (n + d + 1))⁻¹) *
            ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
          rw [ratioAStar, add_mul, div_mul_cancel₀ _ hbd.ne']
  exact le_of_mul_le_mul_right hmul hbd

theorem partAStar_ind {c : A5Data} {v : Blk c.D 1} {n : ℕ} {φ : Blk c.D n} {ηs : ℕ → ℝ}
    (hc : IsA5Construction c) (hn : 2 ≤ n) (hη : GoodEta c v n φ ηs)
    (hker : (c.T n ^ mSeq c.D n) φ = 0) (d : ℕ) :
    ratioAStar c n φ d ≤ 8 / 7 * ((2 : ℝ) ^ n)⁻¹ := by
  have ha : ∀ i : ℕ, 0 ≤ ηs (n + 1 + i) ∧ ηs (n + 1 + i) ≤ 1 := fun i =>
    ⟨(hη (n + 1 + i) (by omega)).1.le,
      (goodEta_le_eighth hc hn hη (show n + 1 ≤ n + 1 + i by omega)).trans (by norm_num)⟩
  have hPge : ∀ m : ℕ, 7 / 8 ≤ ∏ i ∈ Finset.range m, (1 - ηs (n + 1 + i)) := fun m => by
    have h1 := weierstrass_ge ha m
    have h2 := sum_goodEta_le_eighth hc hn hη m
    linarith
  have hPtel : ∀ m : ℕ, (∏ i ∈ Finset.range m, (1 - ηs (n + 1 + i))) * ratioAStar c n φ m ≤
      ∑ i ∈ Finset.range m, ((2 : ℝ) ^ (n + 1 + i))⁻¹ := by
    intro m
    induction m with
    | zero =>
      rw [Finset.prod_range_zero, Finset.sum_range_zero, one_mul, partAStar_base hker]
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, mul_assoc]
      have hP0 : 0 ≤ ∏ i ∈ Finset.range m, (1 - ηs (n + 1 + i)) :=
        le_trans (by norm_num) (hPge m)
      have hP1 : ∏ i ∈ Finset.range m, (1 - ηs (n + 1 + i)) ≤ 1 := weierstrass_le_one ha m
      have hstep := partAStar_step hc hn hη m
      have hidx : n + 1 + m = n + m + 1 := by omega
      rw [hidx]
      calc (∏ i ∈ Finset.range m, (1 - ηs (n + 1 + i))) *
            ((1 - ηs (n + m + 1)) * ratioAStar c n φ (m + 1))
          ≤ (∏ i ∈ Finset.range m, (1 - ηs (n + 1 + i))) *
              (ratioAStar c n φ m + ((2 : ℝ) ^ (n + m + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left hstep hP0
        _ = (∏ i ∈ Finset.range m, (1 - ηs (n + 1 + i))) * ratioAStar c n φ m +
              (∏ i ∈ Finset.range m, (1 - ηs (n + 1 + i))) * ((2 : ℝ) ^ (n + m + 1))⁻¹ :=
            mul_add _ _ _
        _ ≤ ∑ i ∈ Finset.range m, ((2 : ℝ) ^ (n + 1 + i))⁻¹ + 1 * ((2 : ℝ) ^ (n + m + 1))⁻¹ :=
            add_le_add ih (mul_le_mul_of_nonneg_right hP1 (by positivity))
        _ = ∑ i ∈ Finset.range m, ((2 : ℝ) ^ (n + 1 + i))⁻¹ + ((2 : ℝ) ^ (n + m + 1))⁻¹ := by
            rw [one_mul]
  have hr0 : 0 ≤ ratioAStar c n φ d := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgeom : ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (n + 1 + i))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ := by
    rw [geom_two_sum]
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + d))⁻¹ := by positivity
    linarith
  have h78 : 7 / 8 * ratioAStar c n φ d ≤ ((2 : ℝ) ^ n)⁻¹ :=
    (mul_le_mul_of_nonneg_right (hPge d) hr0).trans ((hPtel d).trans hgeom)
  linarith

theorem partAStar_final {c : A5Data} {v : Blk c.D 1} {n : ℕ} {φ : Blk c.D n} {ηs : ℕ → ℝ}
    (hc : IsA5Construction c) (hn : 2 ≤ n) (hη : GoodEta c v n φ ηs)
    (hker : (c.T n ^ mSeq c.D n) φ = 0) {k' : ℕ} (hk' : n ≤ k') :
    ‖(c.A ^ mSeq c.D k') (c.J n φ)‖ ≤ 8 / 2 ^ n * ‖c.A ^ mSeq c.D k'‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, k' = n + d := ⟨k' - n, by omega⟩
  have hbd : 0 < ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := b_pos hc (by omega)
  have hAerr := A_step_Su hc hn hη (show n ≤ n + d by omega) (le_refl (mSeq c.D (n + d)))
  have hηj := hη (n + d + 1) (by omega)
  have hη8 := goodEta_le_eighth hc hn hη (show n + 1 ≤ n + d + 1 by omega)
  have hAlo : 7 / 8 * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ ≤ ‖c.A ^ mSeq c.D (n + d)‖ := by
    have hhat : ‖c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))‖ =
        ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := (fact_P4b c hc (n + d) (by omega) _).1
    have htri : ‖c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))‖ ≤
        ‖c.A ^ mSeq c.D (n + d)‖ +
          ‖c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))‖ := by
      have e : c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d)) =
          c.A ^ mSeq c.D (n + d) -
            (c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) := by abel
      conv_lhs => rw [e]
      exact norm_sub_le _ _
    rw [hhat] at htri
    nlinarith
  have hhat_fwd : ‖c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d)) (c.J n φ)‖ =
      ‖fwdR c n φ d‖ := by
    rw [← J_iterFrom hc (by omega) d φ, (fact_P4b c hc (n + d) (by omega) _).2,
      (c.J (n + d)).norm_map]
    rfl
  have hdiff : ‖(c.A ^ mSeq c.D (n + d)) (c.J n φ) -
      c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d)) (c.J n φ)‖ ≤
      ((2 : ℝ) ^ n)⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
    have he : (c.A ^ mSeq c.D (n + d)) (c.J n φ) -
        c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d)) (c.J n φ) =
        (c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) (c.J n φ) := by
      rw [sub_apply]
    rw [he]
    have hpow : ((2 : ℝ) ^ (n + d + 1))⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    calc ‖(c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))) (c.J n φ)‖
        ≤ ‖c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))‖ *
            ‖c.J n φ‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖c.A ^ mSeq c.D (n + d) - c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d))‖ * ‖φ‖ := by
          rw [(c.J n).norm_map]
      _ ≤ (ηs (n + d + 1) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖) * ‖φ‖ :=
          mul_le_mul_of_nonneg_right hAerr (norm_nonneg φ)
      _ = (ηs (n + d + 1) * ‖φ‖) * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by ring
      _ ≤ ((2 : ℝ) ^ (n + d + 1))⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ :=
          mul_le_mul_of_nonneg_right hηj.2.2.2.1 hbd.le
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ :=
          mul_le_mul_of_nonneg_right hpow hbd.le
  have hRle : ‖fwdR c n φ d‖ ≤ 8 / 7 * ((2 : ℝ) ^ n)⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
    have h := partAStar_ind hc hn hη hker d
    rw [ratioAStar, div_le_iff₀ hbd] at h
    exact h
  have htri : ‖(c.A ^ mSeq c.D (n + d)) (c.J n φ)‖ ≤
      ‖fwdR c n φ d‖ + ((2 : ℝ) ^ n)⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
    have e : (c.A ^ mSeq c.D (n + d)) (c.J n φ) =
        c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d)) (c.J n φ) +
        ((c.A ^ mSeq c.D (n + d)) (c.J n φ) -
          c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d)) (c.J n φ)) := by abel
    calc ‖(c.A ^ mSeq c.D (n + d)) (c.J n φ)‖
        ≤ ‖c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d)) (c.J n φ)‖ +
          ‖(c.A ^ mSeq c.D (n + d)) (c.J n φ) -
            c.hat (n + d) (c.T (n + d) ^ mSeq c.D (n + d)) (c.J n φ)‖ := by
          conv_lhs => rw [e]
          exact norm_add_le _ _
      _ ≤ ‖fwdR c n φ d‖ + ((2 : ℝ) ^ n)⁻¹ * ‖c.T (n + d) ^ mSeq c.D (n + d)‖ := by
          rw [hhat_fwd]
          exact add_le_add le_rfl hdiff
  have h2pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [div_eq_mul_inv]
  nlinarith

end PartAStar

/-! ### Part `(b^*)`: finite-stage pairing approximation -/

section PartBStar

/-- The finite-stage inner product `⟪v^{(k+1+d)}, T_{k+1+d}^{m_{k+1+d} − s} φ^{(k+1+d)}⟫`. -/
noncomputable def innerBStar (c : A5Data) (k s : ℕ) (v : Blk c.D 1) (φ : Blk c.D (k + 1))
    (d : ℕ) : ℂ :=
  ⟪iterFrom c (k + 1) d (c.iterEmbed k v),
    (c.T (k + 1 + d) ^ (mSeq c.D (k + 1 + d) - s)) (iterFrom c (k + 1) d φ)⟫_ℂ

/-- The normalized finite-stage inner product `a_d / b_d`. -/
noncomputable def quotBStar (c : A5Data) (k s : ℕ) (v : Blk c.D 1) (φ : Blk c.D (k + 1))
    (d : ℕ) : ℂ :=
  innerBStar c k s v φ d / (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ)

theorem partBStar_base {c : A5Data} {v : Blk c.D 1} {k t s : ℕ} {φ : Blk c.D (k + 1)}
    (hc : IsA5Construction c) (hφ : φ ∈ c.dualTestSet v k t) (hs : 1 ≤ s)
    (hsm : s + 2 ≤ mSeq c.D (k + 1)) (htm : t + 2 ≤ mSeq c.D (k + 1)) :
    quotBStar c k s v φ 0 = if s = t then 1 else 0 := by
  have hb0 : 0 < ‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ := b_pos hc (by omega)
  have hbC : (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  have hconj : innerBStar c k s v φ 0 =
      (starRingEnd ℂ) (⟪φ, (ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (mSeq c.D (k + 1) - s))
        (c.iterEmbed k v)⟫_ℂ) := by
    change ⟪c.iterEmbed k v, (c.T (k + 1) ^ (mSeq c.D (k + 1) - s)) φ⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_pow, inner_conj_symm]
  have h0 : innerBStar c k s v φ 0 =
      (starRingEnd ℂ) (if mSeq c.D (k + 1) - s = mSeq c.D (k + 1) - t then
        (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ)
      else 0) := by
    rw [hconj, hφ.2 (mSeq c.D (k + 1) - s) (by omega)]
  change innerBStar c k s v φ 0 / (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) = if s = t then 1 else 0
  rw [h0]
  by_cases hst : s = t
  · have he : mSeq c.D (k + 1) - s = mSeq c.D (k + 1) - t := by rw [hst]
    rw [ite_eq_left he, Complex.conj_ofReal, ite_eq_left hst, div_self hbC]
  · have hne : mSeq c.D (k + 1) - s ≠ mSeq c.D (k + 1) - t := by omega
    rw [ite_eq_right hne, map_zero, ite_eq_right hst, zero_div]

theorem partBStar_step {c : A5Data} {v : Blk c.D 1} {k s : ℕ} {φ : Blk c.D (k + 1)} {ηs : ℕ → ℝ}
    (hc : IsA5Construction c) (hk : 1 ≤ k) (hη : GoodEta c v (k + 1) φ ηs)
    (hsm : s + 2 ≤ mSeq c.D (k + 1)) {d : ℕ} (hq2 : ‖quotBStar c k s v φ d‖ ≤ 2) :
    ‖quotBStar c k s v φ (d + 1) - quotBStar c k s v φ d‖ ≤
      24 / 7 * ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ := by
  have hn : 2 ≤ k + 1 := by omega
  have hbd : 0 < ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := b_pos hc (by omega)
  have heps : 0 < c.ε (k + 1 + d + 1) := (fact_P1 c hc (k + 1 + d) (by omega)).1
  let einv : ℝ := (c.ε (k + 1 + d + 1) ^ 2)⁻¹
  have heinv : 0 < einv := inv_pos.mpr (pow_pos heps 2)
  have hm_ge : s + 2 ≤ mSeq c.D (k + 1 + d) :=
    hsm.trans (mSeq_le_add (fact_D c hc) (by omega) d)
  have hm2 : 0 + 2 ≤ mSeq c.D (k + 1 + d) := by omega
  have hηj := hη (k + 1 + d + 1) (by omega)
  have hη8 := goodEta_le_eighth hc hn hη (show k + 1 + 1 ≤ k + 1 + d + 1 by omega)
  obtain ⟨Q0, hQ0_1, hQ0_2, -, -⟩ :=
    level_step_adj_Su hc hn hη (show k + 1 ≤ k + 1 + d by omega) hm2
  simp only [Nat.sub_zero] at hQ0_1 hQ0_2
  have hb_err : |einv * ‖c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ -
      ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖| ≤
      ηs (k + 1 + d + 1) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    have hnorm : ‖((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ =
        einv * ‖c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg heinv.le]
    calc |einv * ‖c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ -
            ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖|
        = |‖((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ - ‖Q0‖| := by
          rw [hnorm, hQ0_2]
      _ ≤ ‖((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1) - Q0‖ :=
          abs_norm_sub_norm_le _ _
      _ ≤ ηs (k + 1 + d + 1) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := hQ0_1
  obtain ⟨Qs, hQs_1, -, hQs_3, -⟩ :=
    level_step_adj_Su hc hn hη (show k + 1 ≤ k + 1 + d by omega) hm_ge
  have ha_err : ‖((einv : ℝ) : ℂ) * innerBStar c k s v φ (d + 1) - innerBStar c k s v φ d‖ ≤
      ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by
    have hQa : ⟪iterFrom c (k + 1) (d + 1) (c.iterEmbed k v),
        Qs (iterFrom c (k + 1) (d + 1) φ)⟫_ℂ = innerBStar c k s v φ d := by
      rw [iterFrom_succ, iterFrom_succ, hQs_3, inner_embedBlk hc (by omega)]
      rfl
    have he : ((einv : ℝ) : ℂ) * innerBStar c k s v φ (d + 1) - innerBStar c k s v φ d =
        ⟪iterFrom c (k + 1) (d + 1) (c.iterEmbed k v),
          (((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ (mSeq c.D (k + 1 + d + 1) - s) - Qs)
            (iterFrom c (k + 1) (d + 1) φ)⟫_ℂ := by
      rw [← hQa, sub_apply, smul_apply, inner_sub_right, inner_smul_right]
      rfl
    rw [he]
    calc ‖⟪iterFrom c (k + 1) (d + 1) (c.iterEmbed k v),
            (((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ (mSeq c.D (k + 1 + d + 1) - s) - Qs)
              (iterFrom c (k + 1) (d + 1) φ)⟫_ℂ‖
        ≤ ‖iterFrom c (k + 1) (d + 1) (c.iterEmbed k v)‖ *
            ‖(((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ (mSeq c.D (k + 1 + d + 1) - s) - Qs)
              (iterFrom c (k + 1) (d + 1) φ)‖ := norm_inner_le_norm _ _
      _ ≤ ‖iterFrom c (k + 1) (d + 1) (c.iterEmbed k v)‖ *
            (‖((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ (mSeq c.D (k + 1 + d + 1) - s) - Qs‖ *
              ‖iterFrom c (k + 1) (d + 1) φ‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖v‖ *
            (‖((einv : ℝ) : ℂ) • c.T (k + 1 + d + 1) ^ (mSeq c.D (k + 1 + d + 1) - s) - Qs‖ *
              ‖φ‖) := by
          rw [norm_iterFrom hc (by omega), norm_iterFrom hc (by omega), norm_iterEmbed hc]
      _ ≤ ‖v‖ * ((ηs (k + 1 + d + 1) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖) * ‖φ‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQs_1 (norm_nonneg φ))
            (norm_nonneg v)
      _ = (ηs (k + 1 + d + 1) * ‖v‖ * ‖φ‖) * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ := by ring
      _ ≤ ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ * ‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ :=
          mul_le_mul_of_nonneg_right hηj.2.2.2.2.1 hbd.le
  have hstep := (complex_ratio_step hbd hηj.1.le hη8 ha_err hb_err).2
  have hquot : (((einv : ℝ) : ℂ) * innerBStar c k s v φ (d + 1)) /
      ((einv * ‖c.T (k + 1 + d + 1) ^ mSeq c.D (k + 1 + d + 1)‖ : ℝ) : ℂ) =
      quotBStar c k s v φ (d + 1) := by
    rw [Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr heinv.ne')]
    rfl
  rw [hquot] at hstep
  have hq_eq : innerBStar c k s v φ d / (‖c.T (k + 1 + d) ^ mSeq c.D (k + 1 + d)‖ : ℂ) =
      quotBStar c k s v φ d := rfl
  rw [hq_eq] at hstep
  have hmul : ‖quotBStar c k s v φ d‖ * ηs (k + 1 + d + 1) ≤
      2 * ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ :=
    mul_le_mul hq2 hηj.2.2.1 hηj.1.le (by norm_num)
  linarith

theorem partBStar_ind {c : A5Data} {v : Blk c.D 1} {k t s : ℕ} {φ : Blk c.D (k + 1)} {ηs : ℕ → ℝ}
    (hc : IsA5Construction c) (hk : 1 ≤ k) (hη : GoodEta c v (k + 1) φ ηs)
    (hφ : φ ∈ c.dualTestSet v k t) (hs : 1 ≤ s) (hsm : s + 2 ≤ mSeq c.D (k + 1))
    (htm : t + 2 ≤ mSeq c.D (k + 1)) (d : ℕ) :
    ‖quotBStar c k s v φ d - (if s = t then 1 else 0)‖ ≤
      24 / 7 * (((2 : ℝ) ^ (k + 1))⁻¹ - ((2 : ℝ) ^ (k + 1 + d))⁻¹) ∧
    ‖quotBStar c k s v φ d‖ ≤ 2 := by
  have hδ1 : ‖(if s = t then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  have h2le : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    linarith
  induction d with
  | zero =>
    rw [partBStar_base hc hφ hs hsm htm, sub_self, norm_zero, Nat.add_zero, sub_self, mul_zero]
    exact ⟨le_rfl, hδ1.trans (by norm_num)⟩
  | succ d ih =>
    have hstep := partBStar_step hc hk hη hsm ih.2
    have hpow : ((2 : ℝ) ^ (k + 1 + d))⁻¹ - ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ =
        ((2 : ℝ) ^ (k + 1 + d + 1))⁻¹ := by
      have e : (2 : ℝ) ^ (k + 1 + d + 1) = 2 * (2 : ℝ) ^ (k + 1 + d) := pow_succ' 2 _
      rw [e, mul_inv]
      ring
    have hdist : ‖quotBStar c k s v φ (d + 1) - (if s = t then 1 else 0)‖ ≤
        24 / 7 * (((2 : ℝ) ^ (k + 1))⁻¹ - ((2 : ℝ) ^ (k + 1 + (d + 1)))⁻¹) := by
      have htri : ‖quotBStar c k s v φ (d + 1) - (if s = t then 1 else 0)‖ ≤
          ‖quotBStar c k s v φ (d + 1) - quotBStar c k s v φ d‖ +
            ‖quotBStar c k s v φ d - (if s = t then 1 else 0)‖ := by
        have e : quotBStar c k s v φ (d + 1) - (if s = t then (1 : ℂ) else 0) =
            (quotBStar c k s v φ (d + 1) - quotBStar c k s v φ d) +
              (quotBStar c k s v φ d - (if s = t then 1 else 0)) := by abel
        conv_lhs => rw [e]
        exact norm_add_le _ _
      have hidx : k + 1 + (d + 1) = k + 1 + d + 1 := by omega
      rw [hidx]
      linarith [ih.1]
    refine ⟨hdist, ?_⟩
    have htri2 : ‖quotBStar c k s v φ (d + 1)‖ ≤
        ‖(if s = t then (1 : ℂ) else 0)‖ +
          ‖quotBStar c k s v φ (d + 1) - (if s = t then 1 else 0)‖ := by
      have e : quotBStar c k s v φ (d + 1) = (if s = t then (1 : ℂ) else 0) +
          (quotBStar c k s v φ (d + 1) - (if s = t then 1 else 0)) := by abel
      conv_lhs => rw [e]
      exact norm_add_le _ _
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 1 + (d + 1)))⁻¹ := by positivity
    linarith

end PartBStar

end DualW2

end ISP
