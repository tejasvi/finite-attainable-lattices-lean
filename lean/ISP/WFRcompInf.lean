import ISP.WFRcompAux

/-!
# Unified infinite-block sum bound for Lemma 11.6 (`lem:Rcomp`)

This file proves `unified_inf_sum_bound`: for any shift `1 ≤ δ ≤ k + 1` and any sufficiently
large `m_n`,
`∑_{a + δ ≤ m_n} ‖S_R^a‖ * ‖P_inf (T_V^{m_n - a - δ} x)‖ ≤ C_inf * ‖A_i^{m_n}‖`,
combining Lemma 11.4 (`stmt_wf_path`) with the `S_R^b` and `ζ` decay hypotheses of Lemma 11.6.
-/

namespace ISP

open scoped InnerProductSpace
open Filter

namespace WFRcompProof

/-! ### 1. Elementary norm and decay inequalities -/

lemma norm_pow_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) : ∀ e : ℕ, ‖A ^ e‖ ≤ 1
  | 0 => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  | e + 1 => by
    rw [pow_succ']
    calc ‖A * A ^ e‖ ≤ ‖A‖ * ‖A ^ e‖ := ContinuousLinearMap.opNorm_comp_le A (A ^ e)
      _ ≤ 1 * 1 := mul_le_mul hA (norm_pow_le_one A hA e) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma pow_succ_le_pow_add3 (s : ℕ) :
    ((s : ℝ) + 1) ^ (s + 1) ≤ ((s : ℝ) + 2) ^ (s + 3) ∧
    ((s : ℝ) + 1) ^ (s + 2) ≤ ((s : ℝ) + 2) ^ (s + 3) := by
  have h1 : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
  have h2 : (s : ℝ) + 1 ≤ (s : ℝ) + 2 := by linarith
  have h3 : (1 : ℝ) ≤ (s : ℝ) + 2 := by linarith
  refine ⟨?_, ?_⟩
  · calc ((s : ℝ) + 1) ^ (s + 1) ≤ ((s : ℝ) + 2) ^ (s + 1) := pow_le_pow_left₀ h1 h2 _
      _ ≤ ((s : ℝ) + 2) ^ (s + 3) := pow_le_pow_right₀ h3 (by omega)
  · calc ((s : ℝ) + 1) ^ (s + 2) ≤ ((s : ℝ) + 2) ^ (s + 2) := pow_le_pow_left₀ h1 h2 _
      _ ≤ ((s : ℝ) + 2) ^ (s + 3) := pow_le_pow_right₀ h3 (by omega)

lemma le_inv_two_pow_of_mul_le_one {x : ℝ} {s : ℕ} (h : x * (2 : ℝ) ^ s ≤ 1) :
    x ≤ ((2 : ℝ)⁻¹) ^ s := by
  calc x = x * (2 : ℝ) ^ s * ((2 : ℝ)⁻¹) ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ 1 * ((2 : ℝ)⁻¹) ^ s := mul_le_mul_of_nonneg_right h (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ s := one_mul _

lemma norm_pow_le_max_one_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) {t M : ℕ} (ht : t ≤ M) : ‖A ^ t‖ ≤ (max 1 ‖A‖) ^ M := by
  have hle : ∀ r, ‖A ^ r‖ ≤ (max 1 ‖A‖) ^ r := by
    intro r
    induction r with
    | zero =>
      rw [pow_zero]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    | succ r ih =>
      rw [pow_succ', pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le A (A ^ r)).trans
        (mul_le_mul (le_max_right 1 ‖A‖) ih (norm_nonneg _) (by positivity))
  exact (hle t).trans (pow_le_pow_right₀ (le_max_left 1 ‖A‖) ht)

lemma succ_le_twelve_mul_sq (i : ℕ) : i + 1 ≤ 12 * (i + 1) ^ 2 := by
  have h1 : 1 ≤ 12 * (i + 1) := by omega
  calc i + 1 = 1 * (i + 1) := (one_mul _).symm
    _ ≤ (12 * (i + 1)) * (i + 1) := Nat.mul_le_mul_right (i + 1) h1
    _ = 12 * (i + 1) ^ 2 := by ring

lemma two_le_twelve_mul_sq (i : ℕ) : 2 ≤ 12 * (i + 1) ^ 2 :=
  le_trans (by omega : 2 ≤ 12 * 1)
    (Nat.mul_le_mul_left 12 (Nat.one_le_pow 2 (i + 1) (Nat.succ_pos i)))

lemma zeta_consequences {A_i : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {ζ : ℕ → ℝ} {k : ℕ}
    (hAi_le : ∀ e, ‖A_i ^ e‖ ≤ 1) (hζpos : ∀ s, 0 < ζ s)
    (hbar0 : ∀ N, 0 ≤ barRatioConst A_i m N)
    (hζ : ∀ s, ζ s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖A_i ^ s‖ ∧
      ζ s * barRatioConst A_i m (2 * s + 2 * k + 3) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1) :
    (∀ t : ℕ, ((t : ℝ) + 1) ^ (t + 2) * ζ t ≤ ‖A_i ^ t‖) ∧
    (∀ s : ℕ, ((s : ℝ) + 1) ^ (s + 1) * ζ s ≤ ((2 : ℝ)⁻¹) ^ s) ∧
    (∀ s : ℕ, ((s : ℝ) + 1) ^ (s + 1) * ζ s *
      barRatioConst A_i m (2 * s + 2 * k + 3) ≤ ((2 : ℝ)⁻¹) ^ s) := by
  refine ⟨fun t => ?_, fun s => ?_, fun s => ?_⟩
  · have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have h1 : ζ t * 1 ≤ ζ t * (2 : ℝ) ^ t := mul_le_mul_of_nonneg_left h2t (hζpos t).le
    have h2 : ζ t * (2 : ℝ) ^ t * ((t : ℝ) + 1) ^ (t + 2) ≤
        ζ t * (2 : ℝ) ^ t * ((t : ℝ) + 2) ^ (t + 3) :=
      mul_le_mul_of_nonneg_left (pow_succ_le_pow_add3 t).2 (mul_nonneg (hζpos t).le (by positivity))
    calc ((t : ℝ) + 1) ^ (t + 2) * ζ t
        = (ζ t * 1) * ((t : ℝ) + 1) ^ (t + 2) := by ring
      _ ≤ (ζ t * (2 : ℝ) ^ t) * ((t : ℝ) + 1) ^ (t + 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ζ t * (2 : ℝ) ^ t * ((t : ℝ) + 2) ^ (t + 3) := h2
      _ ≤ ‖A_i ^ t‖ := (hζ t).1
  · refine le_inv_two_pow_of_mul_le_one ?_
    have h1 : ζ s * (2 : ℝ) ^ s * ((s : ℝ) + 1) ^ (s + 1) ≤
        ζ s * (2 : ℝ) ^ s * ((s : ℝ) + 2) ^ (s + 3) :=
      mul_le_mul_of_nonneg_left (pow_succ_le_pow_add3 s).1 (mul_nonneg (hζpos s).le (by positivity))
    calc ((s : ℝ) + 1) ^ (s + 1) * ζ s * (2 : ℝ) ^ s
        = ζ s * (2 : ℝ) ^ s * ((s : ℝ) + 1) ^ (s + 1) := by ring
      _ ≤ ζ s * (2 : ℝ) ^ s * ((s : ℝ) + 2) ^ (s + 3) := h1
      _ ≤ ‖A_i ^ s‖ := (hζ s).1
      _ ≤ 1 := hAi_le s
  · refine le_inv_two_pow_of_mul_le_one ?_
    have hnn : 0 ≤ ζ s * barRatioConst A_i m (2 * s + 2 * k + 3) * (2 : ℝ) ^ s :=
      mul_nonneg (mul_nonneg (hζpos s).le (hbar0 _)) (by positivity)
    calc ((s : ℝ) + 1) ^ (s + 1) * ζ s * barRatioConst A_i m (2 * s + 2 * k + 3) * (2 : ℝ) ^ s
        = (ζ s * barRatioConst A_i m (2 * s + 2 * k + 3) * (2 : ℝ) ^ s) * ((s : ℝ) + 1) ^ (s + 1) := by
          ring
      _ ≤ (ζ s * barRatioConst A_i m (2 * s + 2 * k + 3) * (2 : ℝ) ^ s) * ((s : ℝ) + 2) ^ (s + 3) :=
          mul_le_mul_of_nonneg_left (pow_succ_le_pow_add3 s).1 hnn
      _ ≤ 1 := (hζ s).2

/-- Pointwise bound on a single `γ_s` term inside the path expansion for `s_i ≤ t`. -/
lemma gamma_term_bound {A_i : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {ζ : ℕ → ℝ}
    {c_i : ℝ} {c_is : ℕ → ℝ} {γ : ℕ → ℂ} {u_norm x_norm SR_a : ℝ}
    {k i n a δ t s : ℕ}
    (hc_i0 : 0 ≤ c_i) (hc_is0 : 0 ≤ c_is s) (hu0 : 0 ≤ u_norm) (hx0 : 0 ≤ x_norm) (hSR0 : 0 ≤ SR_a)
    (hζpos : 0 < ζ s) (hR_sm0 : 0 ≤ barRatioConst A_i m (max (i + 1) (12 * (i + 1) ^ 2) + k + 1 + 12 * (i + 1) ^ 2))
    (hSR2 : i + 1 ≤ a → SR_a * barRatioConst A_i m (2 * a + k + 2) ≤ ((2 : ℝ)⁻¹) ^ a)
    (hζ_s1 : ((s : ℝ) + 1) ^ (s + 1) * ζ s ≤ ((2 : ℝ)⁻¹) ^ s)
    (hζ_s1_bar : ((s : ℝ) + 1) ^ (s + 1) * ζ s * barRatioConst A_i m (2 * s + 2 * k + 3) ≤ ((2 : ℝ)⁻¹) ^ s)
    (hγ_ge : 12 * (i + 1) ^ 2 ≤ s → ‖γ s‖ ≤ c_i * ((s : ℝ) + 1) ^ (s + 1) * ζ s * x_norm)
    (hγ_lt : 1 ≤ s → s < 12 * (i + 1) ^ 2 → ‖γ s‖ ≤ c_is s * x_norm)
    (hratio : ‖A_i ^ (t - s)‖ ≤ ratioConst A_i m (a + δ + s) * ‖A_i ^ m n‖)
    (hδk : δ ≤ k + 1) (hs1 : 1 ≤ s) :
    let s_i := 12 * (i + 1) ^ 2
    let R_sm := barRatioConst A_i m (max (i + 1) s_i + k + 1 + s_i)
    SR_a * (‖γ s‖ * ‖A_i ^ (t - s)‖ * u_norm) ≤
      ((if s < s_i then c_is s * (x_norm * u_norm) * (R_sm * SR_a + ((2 : ℝ)⁻¹) ^ a) else 0) +
       c_i * x_norm * u_norm * (SR_a + ((2 : ℝ)⁻¹) ^ a) * ((2 : ℝ)⁻¹) ^ s) * ‖A_i ^ m n‖ := by
  intro s_i R_sm
  have h2a0 : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ a := by positivity
  have h2s0 : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ s := by positivity
  have hAm0 : 0 ≤ ‖A_i ^ m n‖ := norm_nonneg _
  by_cases hss : s < s_i
  · simp only [hss, ↓reduceIte]
    have hSR_sm : SR_a * ratioConst A_i m (a + δ + s) ≤ R_sm * SR_a + ((2 : ℝ)⁻¹) ^ a := by
      by_cases ha : a < max (i + 1) s_i
      · have h1 : ratioConst A_i m (a + δ + s) ≤ R_sm :=
          ratioConst_le_barRatioConst _ _ (by omega)
        have h2 := mul_le_mul_of_nonneg_left h1 hSR0
        linarith
      · have ha1 : i + 1 ≤ a := le_trans (le_max_left _ _) (not_lt.mp ha)
        have ha2 : s_i ≤ a := le_trans (le_max_right _ _) (not_lt.mp ha)
        have h1 : ratioConst A_i m (a + δ + s) ≤ barRatioConst A_i m (2 * a + k + 2) :=
          ratioConst_le_barRatioConst _ _ (by omega)
        have h2 := (mul_le_mul_of_nonneg_left h1 hSR0).trans (hSR2 ha1)
        linarith [mul_nonneg hR_sm0 hSR0]
    have hγA : ‖γ s‖ * ‖A_i ^ (t - s)‖ ≤ (c_is s * x_norm) * (ratioConst A_i m (a + δ + s) * ‖A_i ^ m n‖) :=
      mul_le_mul (hγ_lt hs1 hss) hratio (norm_nonneg _) (mul_nonneg hc_is0 hx0)
    have h1 : SR_a * (‖γ s‖ * ‖A_i ^ (t - s)‖ * u_norm) ≤
        c_is s * (x_norm * u_norm) * (R_sm * SR_a + ((2 : ℝ)⁻¹) ^ a) * ‖A_i ^ m n‖ := by
      calc SR_a * (‖γ s‖ * ‖A_i ^ (t - s)‖ * u_norm)
          ≤ SR_a * (((c_is s * x_norm) * (ratioConst A_i m (a + δ + s) * ‖A_i ^ m n‖)) * u_norm) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγA hu0) hSR0
        _ = (c_is s * (x_norm * u_norm)) * (SR_a * ratioConst A_i m (a + δ + s)) * ‖A_i ^ m n‖ := by ring
        _ ≤ (c_is s * (x_norm * u_norm)) * (R_sm * SR_a + ((2 : ℝ)⁻¹) ^ a) * ‖A_i ^ m n‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hSR_sm (mul_nonneg hc_is0 (mul_nonneg hx0 hu0))) hAm0
    have h2 : 0 ≤ c_i * x_norm * u_norm * (SR_a + ((2 : ℝ)⁻¹) ^ a) * ((2 : ℝ)⁻¹) ^ s * ‖A_i ^ m n‖ := by
      have : 0 ≤ c_i * x_norm * u_norm * (SR_a + ((2 : ℝ)⁻¹) ^ a) :=
        mul_nonneg (mul_nonneg (mul_nonneg hc_i0 hx0) hu0) (add_nonneg hSR0 h2a0)
      exact mul_nonneg (mul_nonneg this h2s0) hAm0
    linarith
  · simp only [hss, ↓reduceIte, zero_add]
    have hsi_s : s_i ≤ s := not_lt.mp hss
    have hsζ0 : 0 ≤ ((s : ℝ) + 1) ^ (s + 1) * ζ s := mul_nonneg (by positivity) hζpos.le
    have hkey : SR_a * (((s : ℝ) + 1) ^ (s + 1) * ζ s * ratioConst A_i m (a + δ + s)) ≤
        (SR_a + ((2 : ℝ)⁻¹) ^ a) * ((2 : ℝ)⁻¹) ^ s := by
      by_cases has : a ≤ s + k
      · have h1 : ratioConst A_i m (a + δ + s) ≤ barRatioConst A_i m (2 * s + 2 * k + 3) :=
          ratioConst_le_barRatioConst _ _ (by omega)
        have h2 : ((s : ℝ) + 1) ^ (s + 1) * ζ s * ratioConst A_i m (a + δ + s) ≤ ((2 : ℝ)⁻¹) ^ s :=
          (mul_le_mul_of_nonneg_left h1 hsζ0).trans hζ_s1_bar
        calc SR_a * (((s : ℝ) + 1) ^ (s + 1) * ζ s * ratioConst A_i m (a + δ + s))
            ≤ SR_a * ((2 : ℝ)⁻¹) ^ s := mul_le_mul_of_nonneg_left h2 hSR0
          _ ≤ (SR_a + ((2 : ℝ)⁻¹) ^ a) * ((2 : ℝ)⁻¹) ^ s :=
              mul_le_mul_of_nonneg_right (by linarith) h2s0
      · have hsi_ge : i + 1 ≤ s_i := succ_le_twelve_mul_sq i
        have ha1 : i + 1 ≤ a := by omega
        have h1 : ratioConst A_i m (a + δ + s) ≤ barRatioConst A_i m (2 * a + k + 2) :=
          ratioConst_le_barRatioConst _ _ (by omega)
        have h2 : SR_a * ratioConst A_i m (a + δ + s) ≤ ((2 : ℝ)⁻¹) ^ a :=
          (mul_le_mul_of_nonneg_left h1 hSR0).trans (hSR2 ha1)
        calc SR_a * (((s : ℝ) + 1) ^ (s + 1) * ζ s * ratioConst A_i m (a + δ + s))
            = (SR_a * ratioConst A_i m (a + δ + s)) * (((s : ℝ) + 1) ^ (s + 1) * ζ s) := by ring
          _ ≤ ((2 : ℝ)⁻¹) ^ a * ((2 : ℝ)⁻¹) ^ s := mul_le_mul h2 hζ_s1 hsζ0 h2a0
          _ ≤ (SR_a + ((2 : ℝ)⁻¹) ^ a) * ((2 : ℝ)⁻¹) ^ s :=
              mul_le_mul_of_nonneg_right (by linarith) h2s0
    have hγA : ‖γ s‖ * ‖A_i ^ (t - s)‖ ≤
        (c_i * ((s : ℝ) + 1) ^ (s + 1) * ζ s * x_norm) * (ratioConst A_i m (a + δ + s) * ‖A_i ^ m n‖) :=
      mul_le_mul (hγ_ge hsi_s) hratio (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hc_i0 (by positivity)) hζpos.le) hx0)
    have hcxu0 : 0 ≤ c_i * x_norm * u_norm := mul_nonneg (mul_nonneg hc_i0 hx0) hu0
    calc SR_a * (‖γ s‖ * ‖A_i ^ (t - s)‖ * u_norm)
        ≤ SR_a * (((c_i * ((s : ℝ) + 1) ^ (s + 1) * ζ s * x_norm) *
            (ratioConst A_i m (a + δ + s) * ‖A_i ^ m n‖)) * u_norm) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγA hu0) hSR0
      _ = (c_i * x_norm * u_norm) *
            (SR_a * (((s : ℝ) + 1) ^ (s + 1) * ζ s * ratioConst A_i m (a + δ + s))) * ‖A_i ^ m n‖ := by
          ring
      _ ≤ (c_i * x_norm * u_norm) * ((SR_a + ((2 : ℝ)⁻¹) ^ a) * ((2 : ℝ)⁻¹) ^ s) * ‖A_i ^ m n‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey hcxu0) hAm0
      _ = c_i * x_norm * u_norm * (SR_a + ((2 : ℝ)⁻¹) ^ a) * ((2 : ℝ)⁻¹) ^ s * ‖A_i ^ m n‖ := by ring

/-! ### 2. Unified infinite-block sum bound for shifts `1 ≤ δ ≤ k + 1` -/

/-- Core bound for Lemma 11.6: for any shift `1 ≤ δ ≤ k + 1` and any sufficiently large `m_n`,
`∑_{a + δ ≤ m_n} ‖S_R^a‖ * ‖P_inf (T_V^{m_n - a - δ} x)‖ ≤ C * ‖A_i^{m_n}‖`, with `C`
independent of `n` and `δ`. -/
theorem unified_inf_sum_bound (hPath : stmt_wf_path)
    (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    {V R : Set ℕ} {k i : ℕ}
    (hV : ∀ a b c, a ∈ V → c ∈ V → d.ord.le a b → d.ord.le b c → b ∈ V)
    (hiV : i ∈ V) (hiκ : d.κ i = true)
    (hSR1 : ∀ b, i + 1 ≤ b →
      ‖(lpProjOn d.κ R ∘L d.op hB ∘L lpProjOn d.κ R) ^ b‖ ≤
        ((2 : ℝ)⁻¹) ^ b * ‖((d.β i : ℂ) • d.B i) ^ b‖)
    (hSR2 : ∀ b, i + 1 ≤ b →
      ‖(lpProjOn d.κ R ∘L d.op hB ∘L lpProjOn d.κ R) ^ b‖ *
        barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * b + k + 2) ≤ ((2 : ℝ)⁻¹) ^ b)
    (hζ : ∀ s, d.ζ i s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((d.β i : ℂ) • d.B i) ^ s‖ ∧
      d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * s + 2 * k + 3) *
        2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1)
    {x : CountSp d.κ} (hxV : ∀ q, q ∉ V → x q = 0)
    (hx0 : ∀ r q, d.wo.lt q i → d.κ q = true →
      ((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ r) x q = 0) :
    let T_V := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
    let S_R := lpProjOn d.κ R ∘L d.op hB ∘L lpProjOn d.κ R
    let A_i := (d.β i : ℂ) • d.B i
    let P_inf := lpProjOn d.κ {q | q ∈ V ∧ d.κ q = true}
    let s_i := 12 * (i + 1) ^ 2
    ∃ C_inf : ℝ, 0 ≤ C_inf ∧ ∀ (n δ : ℕ), 1 ≤ δ → δ ≤ k + 1 → s_i + k + i + 1 ≤ d.m i n →
      (∑ a ∈ Finset.range (d.m i n),
        if a + δ ≤ d.m i n then ‖S_R ^ a‖ * ‖P_inf ((T_V ^ (d.m i n - a - δ)) x)‖ else 0) ≤
        C_inf * ‖A_i ^ d.m i n‖ := by
  intro T_V S_R A_i P_inf s_i
  have hGood_i := hd.2.2.1 i hiκ
  have hTV_i : TVProps (d.B i) (d.u i) (d.m i) (d.ψ i) := hGood_i.2.2.2.1
  have hβ0 : 0 < d.β i := hGood_i.2.2.2.2.1
  have hβ1 : d.β i ≤ 1 := hGood_i.2.2.2.2.2
  have hAi_le1 : ‖A_i‖ ≤ 1 := by
    change ‖(d.β i : ℂ) • d.B i‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
    calc d.β i * ‖d.B i‖ ≤ 1 * 1 := mul_le_mul hβ1 hGood_i.2.1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hAi_pow_le1 : ∀ e, ‖A_i ^ e‖ ≤ 1 := norm_pow_le_one A_i hAi_le1
  have hζpos : ∀ s, 0 < d.ζ i s := (hd.2.2.2.2.1 i hiκ).2
  have hM_SR : ∀ m, ∑ a ∈ Finset.range m, ‖S_R ^ a‖ ≤
      (∑ a ∈ Finset.range (i + 1), ‖S_R ^ a‖) + 2 := by
    intro m
    have hpt : ∀ a, ‖S_R ^ a‖ ≤ (if a < i + 1 then ‖S_R ^ a‖ else 0) + ((2 : ℝ)⁻¹) ^ a := fun a => by
      by_cases ha : a < i + 1
      · simp only [ha, ↓reduceIte]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) a]
      · simp only [ha, ↓reduceIte, zero_add]
        calc ‖S_R ^ a‖ ≤ ((2 : ℝ)⁻¹) ^ a * ‖A_i ^ a‖ := hSR1 a (not_lt.mp ha)
          _ ≤ ((2 : ℝ)⁻¹) ^ a * 1 := mul_le_mul_of_nonneg_left (hAi_pow_le1 a) (by positivity)
          _ = ((2 : ℝ)⁻¹) ^ a := mul_one _
    calc ∑ a ∈ Finset.range m, ‖S_R ^ a‖
        ≤ ∑ a ∈ Finset.range m, ((if a < i + 1 then ‖S_R ^ a‖ else 0) + ((2 : ℝ)⁻¹) ^ a) :=
          Finset.sum_le_sum fun a _ => hpt a
      _ = (∑ a ∈ Finset.range m, if a < i + 1 then ‖S_R ^ a‖ else 0) +
            ∑ a ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ a := Finset.sum_add_distrib
      _ ≤ (∑ a ∈ Finset.range (i + 1), ‖S_R ^ a‖) + 2 := by
          refine add_le_add ?_ (sum_inv_two_pow_le m)
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
            (fun _ _ _ => norm_nonneg _)
  set M_SR : ℝ := (∑ a ∈ Finset.range (i + 1), ‖S_R ^ a‖) + 2
  have hM_SR_nn : 0 ≤ M_SR :=
    add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
  obtain ⟨c_i, c_is, hc_i0, hc_is0, hPathX⟩ := hPath d hB hd V hV i hiV hiκ
  obtain ⟨γ, hγ_ge, hγ_lt, hγ_eq⟩ := hPathX x hxV
  obtain ⟨hζ_t2, hζ_s1, hζ_s1_bar⟩ :=
    zeta_consequences hAi_pow_le1 hζpos (barRatioConst_nonneg hTV_i hβ0) hζ
  let B_t : ℝ := barRatioConst A_i (d.m i) (s_i + k) * (max 1 ‖T_V‖) ^ s_i * ‖x‖
  let B_ab : ℝ := (1 + c_i) * ‖x‖
  let R_ab : ℝ := barRatioConst A_i (d.m i) (i + k + 1)
  let C_sm : ℝ := ∑ s ∈ Finset.range s_i, c_is s
  let R_sm : ℝ := barRatioConst A_i (d.m i) (max (i + 1) s_i + k + 1 + s_i)
  let B_c : ℝ := C_sm * ‖x‖ * ‖d.u i‖
  let B_d : ℝ := 2 * c_i * ‖x‖ * ‖d.u i‖
  have hB_t0 : 0 ≤ B_t := mul_nonneg (mul_nonneg (barRatioConst_nonneg hTV_i hβ0 _) (by positivity))
    (norm_nonneg _)
  have hB_ab0 : 0 ≤ B_ab := mul_nonneg (by linarith) (norm_nonneg _)
  have hR_ab0 : 0 ≤ R_ab := barRatioConst_nonneg hTV_i hβ0 _
  have hC_sm0 : 0 ≤ C_sm := Finset.sum_nonneg fun s _ => hc_is0 s
  have hR_sm0 : 0 ≤ R_sm := barRatioConst_nonneg hTV_i hβ0 _
  have hB_c0 : 0 ≤ B_c := mul_nonneg (mul_nonneg hC_sm0 (norm_nonneg _)) (norm_nonneg _)
  have hB_d0 : 0 ≤ B_d := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc_i0) (norm_nonneg _))
    (norm_nonneg _)
  let K₁ : ℝ := B_ab * R_ab + B_c * R_sm + B_d
  let K₂ : ℝ := B_t + B_ab + B_c + B_d
  have hK₁0 : 0 ≤ K₁ := add_nonneg (add_nonneg (mul_nonneg hB_ab0 hR_ab0) (mul_nonneg hB_c0 hR_sm0)) hB_d0
  have hK₂0 : 0 ≤ K₂ := add_nonneg (add_nonneg (add_nonneg hB_t0 hB_ab0) hB_c0) hB_d0
  refine ⟨K₁ * M_SR + K₂ * 2, add_nonneg (mul_nonneg hK₁0 hM_SR_nn) (mul_nonneg hK₂0 (by norm_num)),
    fun n δ hδ1 hδk hmn => ?_⟩
  set m := d.m i n
  have hratio_le : ∀ r, r ≤ m → ‖A_i ^ (m - r)‖ ≤ ratioConst A_i (d.m i) r * ‖A_i ^ m‖ :=
    fun r hr => (norm_smul_pow_le_ratioConst hTV_i hβ0 r).2 n hr
  have hterm_bound : ∀ a ∈ Finset.range m,
      (if a + δ ≤ m then ‖S_R ^ a‖ * ‖P_inf ((T_V ^ (m - a - δ)) x)‖ else 0) ≤
        (K₁ * ‖S_R ^ a‖ + K₂ * ((2 : ℝ)⁻¹) ^ a) * ‖A_i ^ m‖ := by
    intro a ham
    have h2a0 : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ a := by positivity
    by_cases hδm : a + δ ≤ m
    · simp only [hδm, ↓reduceIte]
      set t := m - a - δ
      have hmt : m - (a + δ) = t := by omega
      by_cases hts : t < s_i
      · have ha_ge : i + 1 ≤ a := by omega
        have hSRa : ‖S_R ^ a‖ ≤ ((2 : ℝ)⁻¹) ^ a * ‖A_i ^ a‖ := hSR1 a ha_ge
        have htd_le : t + δ ≤ s_i + k := by omega
        have htd_m : t + δ ≤ m := by omega
        have ha_eq : a = m - (t + δ) := by omega
        have hAia : ‖A_i ^ a‖ ≤ barRatioConst A_i (d.m i) (s_i + k) * ‖A_i ^ m‖ := by
          rw [ha_eq]
          exact (hratio_le (t + δ) htd_m).trans
            (mul_le_mul_of_nonneg_right (ratioConst_le_barRatioConst _ _ htd_le) (norm_nonneg _))
        have hPinf_t : ‖P_inf ((T_V ^ t) x)‖ ≤ (max 1 ‖T_V‖) ^ s_i * ‖x‖ :=
          (CountOp.norm_lpProjOn_apply_le _ _ _).trans <|
            ((T_V ^ t).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (norm_pow_le_max_one_pow T_V hts.le) (norm_nonneg _))
        have h1 : ‖S_R ^ a‖ * ‖P_inf ((T_V ^ t) x)‖ ≤ B_t * ((2 : ℝ)⁻¹) ^ a * ‖A_i ^ m‖ := by
          have hSRa' : ‖S_R ^ a‖ ≤
              ((2 : ℝ)⁻¹) ^ a * (barRatioConst A_i (d.m i) (s_i + k) * ‖A_i ^ m‖) :=
            hSRa.trans (mul_le_mul_of_nonneg_left hAia h2a0)
          have hnn : 0 ≤ ((2 : ℝ)⁻¹) ^ a * (barRatioConst A_i (d.m i) (s_i + k) * ‖A_i ^ m‖) :=
            mul_nonneg h2a0 (mul_nonneg (barRatioConst_nonneg hTV_i hβ0 _) (norm_nonneg _))
          calc ‖S_R ^ a‖ * ‖P_inf ((T_V ^ t) x)‖
              ≤ (((2 : ℝ)⁻¹) ^ a * (barRatioConst A_i (d.m i) (s_i + k) * ‖A_i ^ m‖)) *
                  ((max 1 ‖T_V‖) ^ s_i * ‖x‖) := mul_le_mul hSRa' hPinf_t (norm_nonneg _) hnn
            _ = B_t * ((2 : ℝ)⁻¹) ^ a * ‖A_i ^ m‖ := by simp only [B_t]; ring
        have hleK : B_t * ((2 : ℝ)⁻¹) ^ a ≤ K₁ * ‖S_R ^ a‖ + K₂ * ((2 : ℝ)⁻¹) ^ a := by
          have h0 : 0 ≤ K₁ * ‖S_R ^ a‖ := mul_nonneg hK₁0 (norm_nonneg _)
          have h0' : B_t ≤ K₂ := by simp only [K₂]; linarith
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right hleK (norm_nonneg _))
      · have ht_ge : s_i ≤ t := not_lt.mp hts
        obtain ⟨hpath_i, hpath_hi⟩ := hγ_eq t (le_trans (two_le_twelve_mul_sq i) ht_ge)
        have hsplit := norm_P_inf_le d hiV hiκ ((T_V ^ t) x) (hx0 t)
        have hxi_le : ‖blockAsEll2 (d.κ i) (x i)‖ ≤ ‖x‖ := by
          rw [← norm_blockAsEll2_true (d.κ i) hiκ (x i)]; exact CountOp.norm_coord_le d.κ x i
        have hbi : ‖blockAsEll2 (d.κ i) ((T_V ^ t) x i)‖ ≤
            ‖A_i ^ t‖ * ‖x‖ + ∑ s ∈ Finset.Icc 1 t, ‖γ s‖ * ‖A_i ^ (t - s)‖ * ‖d.u i‖ := by
          rw [hpath_i]
          refine (norm_add_le _ _).trans (add_le_add
            (((A_i ^ t).le_opNorm _).trans (mul_le_mul_of_nonneg_left hxi_le (norm_nonneg _))) ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
          rw [norm_smul]
          calc ‖γ s‖ * ‖(A_i ^ (t - s)) (d.u i)‖
              ≤ ‖γ s‖ * (‖A_i ^ (t - s)‖ * ‖d.u i‖) :=
                mul_le_mul_of_nonneg_left ((A_i ^ (t - s)).le_opNorm _) (norm_nonneg _)
            _ = ‖γ s‖ * ‖A_i ^ (t - s)‖ * ‖d.u i‖ := by ring
        have hhi : ‖lpProjOn d.κ {q | d.wo.lt i q} ((T_V ^ t) x)‖ ≤ c_i * ‖A_i ^ t‖ * ‖x‖ := by
          calc ‖lpProjOn d.κ {q | d.wo.lt i q} ((T_V ^ t) x)‖
              ≤ c_i * ((t : ℝ) + 1) ^ (t + 2) * d.ζ i t * ‖x‖ := hpath_hi ht_ge
            _ = c_i * (((t : ℝ) + 1) ^ (t + 2) * d.ζ i t) * ‖x‖ := by ring
            _ ≤ c_i * ‖A_i ^ t‖ * ‖x‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hζ_t2 t) hc_i0) (norm_nonneg _)
        have hSR_ab : ‖S_R ^ a‖ * ratioConst A_i (d.m i) (a + δ) ≤
            R_ab * ‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a := by
          by_cases ha : a < i + 1
          · have h1 := mul_le_mul_of_nonneg_left
              (ratioConst_le_barRatioConst A_i (d.m i) (by omega : a + δ ≤ i + k + 1))
              (norm_nonneg (S_R ^ a))
            linarith
          · have h1 : ratioConst A_i (d.m i) (a + δ) ≤
                barRatioConst A_i (d.m i) (2 * a + k + 2) :=
              ratioConst_le_barRatioConst _ _ (by omega)
            have h2 := (mul_le_mul_of_nonneg_left h1 (norm_nonneg (S_R ^ a))).trans
              (hSR2 a (not_lt.mp ha))
            linarith [mul_nonneg hR_ab0 (norm_nonneg (S_R ^ a))]
        have hAB : ‖S_R ^ a‖ * (‖A_i ^ t‖ * ‖x‖ + c_i * ‖A_i ^ t‖ * ‖x‖) ≤
            (B_ab * R_ab * ‖S_R ^ a‖ + B_ab * ((2 : ℝ)⁻¹) ^ a) * ‖A_i ^ m‖ := by
          have hAt : ‖A_i ^ t‖ ≤ ratioConst A_i (d.m i) (a + δ) * ‖A_i ^ m‖ := by
            rw [← hmt]; exact hratio_le (a + δ) hδm
          calc ‖S_R ^ a‖ * (‖A_i ^ t‖ * ‖x‖ + c_i * ‖A_i ^ t‖ * ‖x‖)
              = B_ab * (‖S_R ^ a‖ * ‖A_i ^ t‖) := by simp only [B_ab]; ring
            _ ≤ B_ab * (‖S_R ^ a‖ * (ratioConst A_i (d.m i) (a + δ) * ‖A_i ^ m‖)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAt (norm_nonneg _)) hB_ab0
            _ = B_ab * (‖S_R ^ a‖ * ratioConst A_i (d.m i) (a + δ)) * ‖A_i ^ m‖ := by ring
            _ ≤ B_ab * (R_ab * ‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a) * ‖A_i ^ m‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSR_ab hB_ab0) (norm_nonneg _)
            _ = (B_ab * R_ab * ‖S_R ^ a‖ + B_ab * ((2 : ℝ)⁻¹) ^ a) * ‖A_i ^ m‖ := by ring
        have hCD_pt : ∀ s ∈ Finset.Icc 1 t,
            ‖S_R ^ a‖ * (‖γ s‖ * ‖A_i ^ (t - s)‖ * ‖d.u i‖) ≤
              ((if s < s_i then c_is s * (‖x‖ * ‖d.u i‖) * (R_sm * ‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a)
                else 0) +
               c_i * ‖x‖ * ‖d.u i‖ * (‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a) * ((2 : ℝ)⁻¹) ^ s) *
              ‖A_i ^ m‖ := by
          intro s hs
          rcases Finset.mem_Icc.mp hs with ⟨hs1, hst⟩
          have hts_eq : t - s = m - (a + δ + s) := by omega
          exact gamma_term_bound hc_i0 (hc_is0 s) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
            (hζpos s) hR_sm0 (hSR2 a) (hζ_s1 s) (hζ_s1_bar s) (hγ_ge s) (hγ_lt s)
            (by rw [hts_eq]; exact hratio_le (a + δ + s) (by omega)) hδk hs1
        have hCD : ‖S_R ^ a‖ * ∑ s ∈ Finset.Icc 1 t, ‖γ s‖ * ‖A_i ^ (t - s)‖ * ‖d.u i‖ ≤
            ((B_c * R_sm + B_d) * ‖S_R ^ a‖ + (B_c + B_d) * ((2 : ℝ)⁻¹) ^ a) * ‖A_i ^ m‖ := by
          rw [Finset.mul_sum]
          have hsum := Finset.sum_le_sum hCD_pt
          rw [← Finset.sum_mul, Finset.sum_add_distrib] at hsum
          refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          have hCsum : (∑ s ∈ Finset.Icc 1 t,
              if s < s_i then c_is s * (‖x‖ * ‖d.u i‖) * (R_sm * ‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a)
              else 0) ≤ B_c * (R_sm * ‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a) := by
            rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul]
            have hcle : ∑ s ∈ (Finset.Icc 1 t).filter (· < s_i), c_is s ≤ C_sm :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun s hs => Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
                (fun s _ _ => hc_is0 s)
            have hpos : 0 ≤ ‖x‖ * ‖d.u i‖ * (R_sm * ‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a) :=
              mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (add_nonneg (mul_nonneg hR_sm0 (norm_nonneg _)) h2a0)
            calc (∑ s ∈ (Finset.Icc 1 t).filter (· < s_i), c_is s) * (‖x‖ * ‖d.u i‖) *
                    (R_sm * ‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a)
                = (∑ s ∈ (Finset.Icc 1 t).filter (· < s_i), c_is s) *
                    (‖x‖ * ‖d.u i‖ * (R_sm * ‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a)) := by ring
              _ ≤ C_sm * (‖x‖ * ‖d.u i‖ * (R_sm * ‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a)) :=
                  mul_le_mul_of_nonneg_right hcle hpos
              _ = B_c * (R_sm * ‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a) := by simp only [B_c]; ring
          have hDsum : (∑ s ∈ Finset.Icc 1 t,
              c_i * ‖x‖ * ‖d.u i‖ * (‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a) * ((2 : ℝ)⁻¹) ^ s) ≤
              B_d * (‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a) := by
            rw [← Finset.mul_sum]
            have hsub : Finset.Icc 1 t ⊆ Finset.range m := fun s hs => by
              rcases Finset.mem_Icc.mp hs with ⟨_, hst⟩; exact Finset.mem_range.mpr (by omega)
            have hgeo : ∑ s ∈ Finset.Icc 1 t, ((2 : ℝ)⁻¹) ^ s ≤ 2 :=
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
                (sum_inv_two_pow_le m)
            have hnn : 0 ≤ c_i * ‖x‖ * ‖d.u i‖ * (‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a) :=
              mul_nonneg (mul_nonneg (mul_nonneg hc_i0 (norm_nonneg _)) (norm_nonneg _))
                (add_nonneg (norm_nonneg _) h2a0)
            calc c_i * ‖x‖ * ‖d.u i‖ * (‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a) *
                    ∑ s ∈ Finset.Icc 1 t, ((2 : ℝ)⁻¹) ^ s
                ≤ c_i * ‖x‖ * ‖d.u i‖ * (‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a) * 2 :=
                  mul_le_mul_of_nonneg_left hgeo hnn
              _ = B_d * (‖S_R ^ a‖ + ((2 : ℝ)⁻¹) ^ a) := by simp only [B_d]; ring
          linarith
        have hPinf_full : ‖P_inf ((T_V ^ t) x)‖ ≤
            (‖A_i ^ t‖ * ‖x‖ + c_i * ‖A_i ^ t‖ * ‖x‖) +
              ∑ s ∈ Finset.Icc 1 t, ‖γ s‖ * ‖A_i ^ (t - s)‖ * ‖d.u i‖ := by
          linarith [hsplit, hbi, hhi]
        calc ‖S_R ^ a‖ * ‖P_inf ((T_V ^ t) x)‖
            ≤ ‖S_R ^ a‖ * ((‖A_i ^ t‖ * ‖x‖ + c_i * ‖A_i ^ t‖ * ‖x‖) +
                ∑ s ∈ Finset.Icc 1 t, ‖γ s‖ * ‖A_i ^ (t - s)‖ * ‖d.u i‖) :=
              mul_le_mul_of_nonneg_left hPinf_full (norm_nonneg _)
          _ = ‖S_R ^ a‖ * (‖A_i ^ t‖ * ‖x‖ + c_i * ‖A_i ^ t‖ * ‖x‖) +
                ‖S_R ^ a‖ * ∑ s ∈ Finset.Icc 1 t, ‖γ s‖ * ‖A_i ^ (t - s)‖ * ‖d.u i‖ := mul_add _ _ _
          _ ≤ (B_ab * R_ab * ‖S_R ^ a‖ + B_ab * ((2 : ℝ)⁻¹) ^ a) * ‖A_i ^ m‖ +
                ((B_c * R_sm + B_d) * ‖S_R ^ a‖ + (B_c + B_d) * ((2 : ℝ)⁻¹) ^ a) * ‖A_i ^ m‖ :=
              add_le_add hAB hCD
          _ ≤ (K₁ * ‖S_R ^ a‖ + K₂ * ((2 : ℝ)⁻¹) ^ a) * ‖A_i ^ m‖ := by
              have h0 : 0 ≤ B_t * ((2 : ℝ)⁻¹) ^ a * ‖A_i ^ m‖ :=
                mul_nonneg (mul_nonneg hB_t0 h2a0) (norm_nonneg _)
              simp only [K₁, K₂]; linarith
    · simp only [hδm, ↓reduceIte]
      exact mul_nonneg (add_nonneg (mul_nonneg hK₁0 (norm_nonneg _)) (mul_nonneg hK₂0 h2a0))
        (norm_nonneg _)
  calc (∑ a ∈ Finset.range m,
          if a + δ ≤ m then ‖S_R ^ a‖ * ‖P_inf ((T_V ^ (m - a - δ)) x)‖ else 0)
      ≤ ∑ a ∈ Finset.range m, (K₁ * ‖S_R ^ a‖ + K₂ * ((2 : ℝ)⁻¹) ^ a) * ‖A_i ^ m‖ :=
        Finset.sum_le_sum hterm_bound
    _ = (K₁ * (∑ a ∈ Finset.range m, ‖S_R ^ a‖) +
          K₂ * (∑ a ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ a)) * ‖A_i ^ m‖ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (K₁ * M_SR + K₂ * 2) * ‖A_i ^ m‖ :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left (hM_SR m) hK₁0)
            (mul_le_mul_of_nonneg_left (sum_inv_two_pow_le m) hK₂0)) (norm_nonneg _)

end WFRcompProof
end ISP
