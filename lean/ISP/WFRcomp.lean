import ISP.WFRcompInf

/-!
# Lemma 11.6 (`lem:Rcomp`): `O(‖A_i^{m_n}‖)` bound on `R`-components

This file proves `ISP.wf_Rcomp_of : ISP.stmt_wf_path → ISP.stmt_wf_Rcomp` (`main.tex` l.2073–2090)
by combining the unrolled `R`/`F` decompositions of `ISP/WFRcompAux.lean` with the unified
infinite-block sum bound of `ISP/WFRcompInf.lean`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter
open WFRcompProof

/-- **Lemma 11.6** (`lem:Rcomp`): `O(‖A_i^{m_n}‖)` bound on the `R`-components of `T_V^{m_n} x`,
derived from Lemma 11.4 (`stmt_wf_path`). -/
theorem wf_Rcomp_of (hPath : stmt_wf_path) : stmt_wf_Rcomp := by
  intro d hB hd V R F k hV hRV hFV hdisj hRκ hFκ hFfin hFcard hRsrc hFsrc _ i hiV hiκ
    T_V S_R A_i hSR1 hSR2 hζ x hxV hx0
  let S_F := lpProjOn d.κ F ∘L d.op hB ∘L lpProjOn d.κ F
  let P_R := lpProjOn d.κ R
  let P_F := lpProjOn d.κ F
  let P_inf := lpProjOn d.κ {q | q ∈ V ∧ d.κ q = true}
  let s_i := 12 * (i + 1) ^ 2
  have hGood_i := hd.2.2.1 i hiκ
  have hTV_i : TVProps (d.B i) (d.u i) (d.m i) (d.ψ i) := hGood_i.2.2.2.1
  have hβ0 : 0 < d.β i := hGood_i.2.2.2.2.1
  have hunroll_R : ∀ m, P_R ((T_V ^ m) x) = (S_R ^ m) (P_R x) +
      ∑ a ∈ Finset.range m, (S_R ^ a) (P_R (T_V (P_F ((T_V ^ (m - 1 - a)) x))) +
        P_R (T_V (P_inf ((T_V ^ (m - 1 - a)) x)))) :=
    unroll_proj T_V P_R S_R x
      (fun r => P_R (T_V (P_F ((T_V ^ r) x))) + P_R (T_V (P_inf ((T_V ^ r) x)))) fun r => by
        rw [pow_succ']
        change P_R (T_V ((T_V ^ r) x)) = _
        rw [lpProjOn_R_TV d hB hd hRV hdisj hRκ hFκ hRsrc ((T_V ^ r) x), add_assoc]
  have hunroll_F : ∀ r, P_F ((T_V ^ r) x) = (S_F ^ r) (P_F x) +
      ∑ j ∈ Finset.range r, (S_F ^ j) (P_F (T_V (P_inf ((T_V ^ (r - 1 - j)) x)))) :=
    unroll_proj T_V P_F S_F x (fun r => P_F (T_V (P_inf ((T_V ^ r) x)))) fun r => by
      rw [pow_succ']
      change P_F (T_V ((T_V ^ r) x)) = _
      exact lpProjOn_F_TV d hB hd hFV hFκ hFsrc ((T_V ^ r) x)
  have hSF_zero := SF_pow_proj_eq_zero d hB hd hFκ hFfin hFcard
  have hPF_norm : ∀ r, ‖P_F ((T_V ^ r) x)‖ ≤
      (if r < k then ‖(S_F ^ r) (P_F x)‖ else 0) +
      ∑ j ∈ Finset.range k,
        if j + 1 ≤ r then ‖S_F ^ j‖ * ‖T_V‖ * ‖P_inf ((T_V ^ (r - 1 - j)) x)‖ else 0 := by
    intro r
    rw [hunroll_F r]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases hrk : r < k
      · simp [hrk]
      · simp only [hrk, ↓reduceIte]; rw [hSF_zero r (not_lt.mp hrk) x, norm_zero]
    · have hsum_eq : ∑ j ∈ Finset.range r, (S_F ^ j) (P_F (T_V (P_inf ((T_V ^ (r - 1 - j)) x)))) =
          ∑ j ∈ Finset.range k, if j + 1 ≤ r then
            (S_F ^ j) (P_F (T_V (P_inf ((T_V ^ (r - 1 - j)) x)))) else 0 := by
        have h1 : ∑ j ∈ Finset.range r, (S_F ^ j) (P_F (T_V (P_inf ((T_V ^ (r - 1 - j)) x)))) =
            ∑ j ∈ (Finset.range r).filter (· < k),
              (S_F ^ j) (P_F (T_V (P_inf ((T_V ^ (r - 1 - j)) x)))) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnj => ?_
          have hjk : k ≤ j := not_lt.mp fun hlt => hnj (Finset.mem_filter.mpr ⟨hj, hlt⟩)
          exact hSF_zero j hjk _
        have h2 : ∑ j ∈ Finset.range k, (if j + 1 ≤ r then
              (S_F ^ j) (P_F (T_V (P_inf ((T_V ^ (r - 1 - j)) x)))) else 0) =
            ∑ j ∈ (Finset.range k).filter (· < r),
              (S_F ^ j) (P_F (T_V (P_inf ((T_V ^ (r - 1 - j)) x)))) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => by
            have : j + 1 ≤ r ↔ j < r := Nat.succ_le_iff
            simp [this]
        have hfilt : (Finset.range r).filter (· < k) = (Finset.range k).filter (· < r) := by
          ext j; simp [and_comm]
        rw [h1, h2, hfilt]
      rw [hsum_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases hjr : j + 1 ≤ r
      · simp only [hjr, ↓reduceIte]
        calc ‖(S_F ^ j) (P_F (T_V (P_inf ((T_V ^ (r - 1 - j)) x))))‖
            ≤ ‖S_F ^ j‖ * ‖P_F (T_V (P_inf ((T_V ^ (r - 1 - j)) x)))‖ := (S_F ^ j).le_opNorm _
          _ ≤ ‖S_F ^ j‖ * ‖T_V (P_inf ((T_V ^ (r - 1 - j)) x))‖ :=
              mul_le_mul_of_nonneg_left (CountOp.norm_lpProjOn_apply_le _ _ _) (norm_nonneg _)
          _ ≤ ‖S_F ^ j‖ * (‖T_V‖ * ‖P_inf ((T_V ^ (r - 1 - j)) x)‖) :=
              mul_le_mul_of_nonneg_left (T_V.le_opNorm _) (norm_nonneg _)
          _ = ‖S_F ^ j‖ * ‖T_V‖ * ‖P_inf ((T_V ^ (r - 1 - j)) x)‖ := by ring
      · simp [hjr]
  obtain ⟨C_inf, hC_inf0, hC_inf⟩ :=
    unified_inf_sum_bound hPath d hB hd hV hiV hiκ hSR1 hSR2 hζ hxV hx0
  let C_F0 : ℝ := 2 * barRatioConst A_i (d.m i) k * ‖T_V‖ * (max 1 ‖S_F‖) ^ k * ‖x‖
  let K_F : ℝ := ‖T_V‖ + ∑ j ∈ Finset.range k, ‖T_V‖ * (‖S_F ^ j‖ * ‖T_V‖)
  let C_big : ℝ := ‖x‖ + C_F0 + K_F * C_inf
  have hC_F0_nn : 0 ≤ C_F0 := by
    have := barRatioConst_nonneg hTV_i hβ0 k; positivity
  have hK_F_nn : 0 ≤ K_F := add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => by positivity)
  have hC_big_nn : 0 ≤ C_big := by positivity
  have hbig : ∀ n, s_i + k + i + 1 ≤ d.m i n →
      ‖P_R ((T_V ^ d.m i n) x)‖ ≤ C_big * ‖A_i ^ d.m i n‖ := by
    intro n hmn
    set m := d.m i n
    rw [hunroll_R m]
    have hP1 : ‖(S_R ^ m) (P_R x)‖ ≤ ‖x‖ * ‖A_i ^ m‖ := by
      have hm1 : i + 1 ≤ m := by omega
      calc ‖(S_R ^ m) (P_R x)‖ ≤ ‖S_R ^ m‖ * ‖P_R x‖ := (S_R ^ m).le_opNorm _
        _ ≤ (((2 : ℝ)⁻¹) ^ m * ‖A_i ^ m‖) * ‖x‖ :=
            mul_le_mul (hSR1 m hm1) (CountOp.norm_lpProjOn_apply_le _ _ _)
              (norm_nonneg _) (by positivity)
        _ ≤ (1 * ‖A_i ^ m‖) * ‖x‖ := by
            gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = ‖x‖ * ‖A_i ^ m‖ := by ring
    have hsum_le : ‖∑ a ∈ Finset.range m, (S_R ^ a) (P_R (T_V (P_F ((T_V ^ (m - 1 - a)) x))) +
          P_R (T_V (P_inf ((T_V ^ (m - 1 - a)) x))))‖ ≤
        (∑ a ∈ Finset.range m, ‖S_R ^ a‖ * ‖T_V‖ *
          (if m - 1 - a < k then ‖(S_F ^ (m - 1 - a)) (P_F x)‖ else 0)) +
        ‖T_V‖ * (∑ a ∈ Finset.range m,
          if a + 1 ≤ m then ‖S_R ^ a‖ * ‖P_inf ((T_V ^ (m - a - 1)) x)‖ else 0) +
        ∑ j ∈ Finset.range k, (‖T_V‖ * (‖S_F ^ j‖ * ‖T_V‖)) *
          (∑ a ∈ Finset.range m,
            if a + (j + 2) ≤ m then ‖S_R ^ a‖ * ‖P_inf ((T_V ^ (m - a - (j + 2))) x)‖ else 0) := by
      have hpt : ∀ a ∈ Finset.range m,
          ‖(S_R ^ a) (P_R (T_V (P_F ((T_V ^ (m - 1 - a)) x))) +
            P_R (T_V (P_inf ((T_V ^ (m - 1 - a)) x))))‖ ≤
          ‖S_R ^ a‖ * ‖T_V‖ * (if m - 1 - a < k then ‖(S_F ^ (m - 1 - a)) (P_F x)‖ else 0) +
          ‖T_V‖ * (if a + 1 ≤ m then ‖S_R ^ a‖ * ‖P_inf ((T_V ^ (m - a - 1)) x)‖ else 0) +
          ∑ j ∈ Finset.range k, (‖T_V‖ * (‖S_F ^ j‖ * ‖T_V‖)) *
            (if a + (j + 2) ≤ m then ‖S_R ^ a‖ * ‖P_inf ((T_V ^ (m - a - (j + 2))) x)‖ else 0) := by
        intro a ha
        have ha1 : a + 1 ≤ m := Finset.mem_range.mp ha
        have hstep1 : ‖(S_R ^ a) (P_R (T_V (P_F ((T_V ^ (m - 1 - a)) x))) +
              P_R (T_V (P_inf ((T_V ^ (m - 1 - a)) x))))‖ ≤
            ‖S_R ^ a‖ * ‖T_V‖ * ‖P_F ((T_V ^ (m - 1 - a)) x)‖ +
            ‖S_R ^ a‖ * ‖T_V‖ * ‖P_inf ((T_V ^ (m - 1 - a)) x)‖ := by
          calc _ ≤ ‖S_R ^ a‖ * ‖P_R (T_V (P_F ((T_V ^ (m - 1 - a)) x))) +
                    P_R (T_V (P_inf ((T_V ^ (m - 1 - a)) x)))‖ := (S_R ^ a).le_opNorm _
            _ ≤ ‖S_R ^ a‖ * (‖P_R (T_V (P_F ((T_V ^ (m - 1 - a)) x)))‖ +
                  ‖P_R (T_V (P_inf ((T_V ^ (m - 1 - a)) x)))‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
            _ ≤ ‖S_R ^ a‖ * (‖T_V‖ * ‖P_F ((T_V ^ (m - 1 - a)) x)‖ +
                  ‖T_V‖ * ‖P_inf ((T_V ^ (m - 1 - a)) x)‖) := by
                refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (norm_nonneg _)
                · exact (CountOp.norm_lpProjOn_apply_le _ _ _).trans (T_V.le_opNorm _)
                · exact (CountOp.norm_lpProjOn_apply_le _ _ _).trans (T_V.le_opNorm _)
            _ = _ := by ring
        have hstep2 := mul_le_mul_of_nonneg_left (hPF_norm (m - 1 - a))
          (mul_nonneg (norm_nonneg (S_R ^ a)) (norm_nonneg T_V))
        rw [mul_add, Finset.mul_sum] at hstep2
        have hsum_j : ∑ j ∈ Finset.range k,
              ‖S_R ^ a‖ * ‖T_V‖ * (if j + 1 ≤ m - 1 - a then
                ‖S_F ^ j‖ * ‖T_V‖ * ‖P_inf ((T_V ^ (m - 1 - a - 1 - j)) x)‖ else 0) =
            ∑ j ∈ Finset.range k, (‖T_V‖ * (‖S_F ^ j‖ * ‖T_V‖)) *
              (if a + (j + 2) ≤ m then
                ‖S_R ^ a‖ * ‖P_inf ((T_V ^ (m - a - (j + 2))) x)‖ else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : j + 1 ≤ m - 1 - a ↔ a + (j + 2) ≤ m := by omega
          by_cases hj : a + (j + 2) ≤ m
          · have hj' : j + 1 ≤ m - 1 - a := hiff.mpr hj
            have hsub : m - 1 - a - 1 - j = m - a - (j + 2) := by omega
            simp only [hj, hj', hsub, ↓reduceIte]; ring
          · have hj' : ¬ (j + 1 ≤ m - 1 - a) := fun h => hj (hiff.mp h)
            simp [hj, hj']
        rw [hsum_j] at hstep2
        have hinf1 : ‖S_R ^ a‖ * ‖T_V‖ * ‖P_inf ((T_V ^ (m - 1 - a)) x)‖ =
            ‖T_V‖ * (if a + 1 ≤ m then ‖S_R ^ a‖ * ‖P_inf ((T_V ^ (m - a - 1)) x)‖ else 0) := by
          have hsub : m - 1 - a = m - a - 1 := by omega
          simp only [ha1, hsub, ↓reduceIte]; ring
        linarith
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    have hP2 : (∑ a ∈ Finset.range m, ‖S_R ^ a‖ * ‖T_V‖ *
        (if m - 1 - a < k then ‖(S_F ^ (m - 1 - a)) (P_F x)‖ else 0)) ≤ C_F0 * ‖A_i ^ m‖ := by
      have hbar_k0 : 0 ≤ barRatioConst A_i (d.m i) k := barRatioConst_nonneg hTV_i hβ0 k
      have hpt : ∀ a ∈ Finset.range m,
          ‖S_R ^ a‖ * ‖T_V‖ * (if m - 1 - a < k then ‖(S_F ^ (m - 1 - a)) (P_F x)‖ else 0) ≤
            (barRatioConst A_i (d.m i) k * ‖T_V‖ * (max 1 ‖S_F‖) ^ k * ‖x‖ * ‖A_i ^ m‖) *
              ((2 : ℝ)⁻¹) ^ a := by
        intro a ha
        have ham : a < m := Finset.mem_range.mp ha
        by_cases hmk : m - 1 - a < k
        · simp only [hmk, ↓reduceIte]
          have ha_ge : i + 1 ≤ a := by omega
          have hma_le : m - a ≤ k := by omega
          have ha_eq : a = m - (m - a) := by omega
          have hAia : ‖A_i ^ a‖ ≤ barRatioConst A_i (d.m i) k * ‖A_i ^ m‖ := by
            rw [ha_eq]
            exact ((norm_smul_pow_le_ratioConst hTV_i hβ0 (m - a)).2 n (by omega)).trans
              (mul_le_mul_of_nonneg_right (ratioConst_le_barRatioConst _ _ hma_le) (norm_nonneg _))
          have hSRa : ‖S_R ^ a‖ ≤ ((2 : ℝ)⁻¹) ^ a * (barRatioConst A_i (d.m i) k * ‖A_i ^ m‖) :=
            (hSR1 a ha_ge).trans (mul_le_mul_of_nonneg_left hAia (by positivity))
          have hSFx : ‖(S_F ^ (m - 1 - a)) (P_F x)‖ ≤ (max 1 ‖S_F‖) ^ k * ‖x‖ := by
            calc ‖(S_F ^ (m - 1 - a)) (P_F x)‖ ≤ ‖S_F ^ (m - 1 - a)‖ * ‖P_F x‖ :=
                  (S_F ^ (m - 1 - a)).le_opNorm _
              _ ≤ (max 1 ‖S_F‖) ^ k * ‖x‖ :=
                  mul_le_mul (norm_pow_le_max_one_pow S_F hmk.le)
                    (CountOp.norm_lpProjOn_apply_le _ _ _) (norm_nonneg _) (by positivity)
          calc ‖S_R ^ a‖ * ‖T_V‖ * ‖(S_F ^ (m - 1 - a)) (P_F x)‖
              ≤ (((2 : ℝ)⁻¹) ^ a * (barRatioConst A_i (d.m i) k * ‖A_i ^ m‖)) * ‖T_V‖ *
                  ((max 1 ‖S_F‖) ^ k * ‖x‖) := by gcongr
            _ = (barRatioConst A_i (d.m i) k * ‖T_V‖ * (max 1 ‖S_F‖) ^ k * ‖x‖ * ‖A_i ^ m‖) *
                  ((2 : ℝ)⁻¹) ^ a := by ring
        · simp only [hmk, ↓reduceIte, mul_zero]; positivity
      calc (∑ a ∈ Finset.range m, ‖S_R ^ a‖ * ‖T_V‖ *
              (if m - 1 - a < k then ‖(S_F ^ (m - 1 - a)) (P_F x)‖ else 0))
          ≤ ∑ a ∈ Finset.range m,
              (barRatioConst A_i (d.m i) k * ‖T_V‖ * (max 1 ‖S_F‖) ^ k * ‖x‖ * ‖A_i ^ m‖) *
                ((2 : ℝ)⁻¹) ^ a := Finset.sum_le_sum hpt
        _ = (barRatioConst A_i (d.m i) k * ‖T_V‖ * (max 1 ‖S_F‖) ^ k * ‖x‖ * ‖A_i ^ m‖) *
              ∑ a ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ a := (Finset.mul_sum _ _ _).symm
        _ ≤ (barRatioConst A_i (d.m i) k * ‖T_V‖ * (max 1 ‖S_F‖) ^ k * ‖x‖ * ‖A_i ^ m‖) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_two_pow_le m) (by positivity)
        _ = C_F0 * ‖A_i ^ m‖ := by simp only [C_F0]; ring
    have hP3 : ‖T_V‖ * (∑ a ∈ Finset.range m,
        if a + 1 ≤ m then ‖S_R ^ a‖ * ‖P_inf ((T_V ^ (m - a - 1)) x)‖ else 0) ≤
        ‖T_V‖ * (C_inf * ‖A_i ^ m‖) :=
      mul_le_mul_of_nonneg_left (hC_inf n 1 le_rfl (by omega) hmn) (norm_nonneg _)
    have hP4 : (∑ j ∈ Finset.range k, (‖T_V‖ * (‖S_F ^ j‖ * ‖T_V‖)) *
        (∑ a ∈ Finset.range m,
          if a + (j + 2) ≤ m then ‖S_R ^ a‖ * ‖P_inf ((T_V ^ (m - a - (j + 2))) x)‖ else 0)) ≤
        (∑ j ∈ Finset.range k, ‖T_V‖ * (‖S_F ^ j‖ * ‖T_V‖)) * (C_inf * ‖A_i ^ m‖) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      exact mul_le_mul_of_nonneg_left (hC_inf n (j + 2) (by omega) (by omega) hmn) (by positivity)
    have htot := (norm_add_le _ _).trans
      (add_le_add hP1 (hsum_le.trans (add_le_add (add_le_add hP2 hP3) hP4)))
    calc ‖(S_R ^ m) (P_R x) + ∑ a ∈ Finset.range m, (S_R ^ a) (P_R (T_V (P_F ((T_V ^ (m - 1 - a)) x))) +
            P_R (T_V (P_inf ((T_V ^ (m - 1 - a)) x))))‖
        ≤ ‖x‖ * ‖A_i ^ m‖ + (C_F0 * ‖A_i ^ m‖ + ‖T_V‖ * (C_inf * ‖A_i ^ m‖) +
            (∑ j ∈ Finset.range k, ‖T_V‖ * (‖S_F ^ j‖ * ‖T_V‖)) * (C_inf * ‖A_i ^ m‖)) := htot
      _ = C_big * ‖A_i ^ m‖ := by simp only [C_big, K_F]; ring
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hTV_i.1.eventually (Filter.eventually_ge_atTop (s_i + k + i + 1)))
  let C_init : ℝ := ∑ n ∈ Finset.range N₀, ‖P_R ((T_V ^ d.m i n) x)‖ / ‖A_i ^ d.m i n‖
  have hC_init_nn : 0 ≤ C_init := Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨C_big + C_init, add_nonneg hC_big_nn hC_init_nn, fun n => ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hbig n (hN₀ n hn)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC_init_nn) (norm_nonneg _))
  · have hpos : 0 < ‖A_i ^ d.m i n‖ := DistG8.norm_smul_pow_pos hTV_i hβ0 (d.m i n)
    have hle : ‖P_R ((T_V ^ d.m i n) x)‖ / ‖A_i ^ d.m i n‖ ≤ C_init :=
      Finset.single_le_sum (f := fun r => ‖P_R ((T_V ^ d.m i r) x)‖ / ‖A_i ^ d.m i r‖)
        (fun _ _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_range.mpr (not_le.mp hn))
    have hle' : ‖P_R ((T_V ^ d.m i n) x)‖ / ‖A_i ^ d.m i n‖ ≤ C_big + C_init :=
      hle.trans (le_add_of_nonneg_left hC_big_nn)
    exact (div_le_iff₀ hpos).mp hle'

end ISP
