import ISP.WFFinAux

/-!
# Theorem 11.1 (finite `Ξ`): `ζ`-bounds and uniform orbit norm bound

Provides the `ζ^{(i)}` / `barRatioConst` cancellation lemmas under `WFBaseData.GoodFin N` and the
uniform `ℓ²` orbit norm bound `wf_exists_seq_norm_bound` for `‖A_i^{m_n}‖⁻¹ • (T_V^{m_n} x)`, via
`d.wo`-height induction on the finite set `Ξ_low = {k ∈ V | d.wo.lt k i ∧ d.κ k = false}`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFFinProof

open CountOp DistG57 CountReal

/-! ### `ζ` cancellation estimates under `GoodFin` -/

section ZetaEst

theorem succ_pow_add_one_le (s : ℕ) :
    ((s : ℝ) + 1) ^ (s + 1) ≤ ((s : ℝ) + 2) ^ (s + 3) :=
  succ_pow_succ_le_add_two_pow s

theorem succ_pow_add_two_le (t : ℕ) :
    ((t : ℝ) + 1) ^ (t + 2) ≤ ((t : ℝ) + 2) ^ (t + 3) := by
  have h1 : ((t : ℝ) + 1) ^ (t + 2) ≤ ((t : ℝ) + 2) ^ (t + 2) :=
    pow_le_pow_left₀ (by positivity) (by linarith) (t + 2)
  have h2 : ((t : ℝ) + 2) ^ (t + 2) ≤ ((t : ℝ) + 2) ^ (t + 3) :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (t : ℝ) + 2) (by omega)
  exact h1.trans h2

theorem wf_zeta_tail_le {d : WFBaseData} {N : ℕ} (hd : d.GoodFin N) {i : ℕ} (hi : d.κ i = true)
    (t : ℕ) :
    ((t : ℝ) + 1) ^ (t + 2) * d.ζ i t ≤ (2 ^ t : ℝ)⁻¹ * ‖((d.β i : ℂ) • d.B i) ^ t‖ := by
  have hζ := (gf_zeta hd i hi t).1
  have hζ0 : 0 < d.ζ i t := (gb_zeta d hd.1 i hi).2 t
  have hpow : ((t : ℝ) + 1) ^ (t + 2) * d.ζ i t * 2 ^ t ≤ ‖((d.β i : ℂ) • d.B i) ^ t‖ := by
    calc ((t : ℝ) + 1) ^ (t + 2) * d.ζ i t * 2 ^ t
        = d.ζ i t * 2 ^ t * ((t : ℝ) + 1) ^ (t + 2) := by ring
      _ ≤ d.ζ i t * 2 ^ t * ((t : ℝ) + 2) ^ (t + 3) :=
          mul_le_mul_of_nonneg_left (succ_pow_add_two_le t) (by positivity)
      _ ≤ ‖((d.β i : ℂ) • d.B i) ^ t‖ := hζ
  rw [← one_div, one_div_mul_eq_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) t)]
  exact hpow

theorem wf_zeta_ratio_le {d : WFBaseData} {N : ℕ} (hd : d.GoodFin N) {i : ℕ} (hi : d.κ i = true)
    {s r : ℕ} (hr : r ≤ s + N + 2) :
    ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r ≤
      (2 ^ s : ℝ)⁻¹ := by
  have hζ := (gf_zeta hd i hi s).2 0 (Or.inl rfl)
  have hζ0 : 0 < d.ζ i s := (gb_zeta d hd.1 i hi).2 s
  have hCr : ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r ≤
      barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + N + 2) :=
    ratioConst_le_barRatioConst _ _ hr
  have hpow : ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r *
      2 ^ s ≤ 1 := by
    calc ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r * 2 ^ s
        = (d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r) * (1 + 0) * 2 ^ s *
            ((s : ℝ) + 1) ^ (s + 1) := by ring
      _ ≤ (d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + N + 2)) * (1 + 0) * 2 ^ s *
            ((s : ℝ) + 2) ^ (s + 3) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCr hζ0.le) (by norm_num))
            (by positivity)) (succ_pow_add_one_le s) (by positivity)
            (mul_nonneg (mul_nonneg (mul_nonneg hζ0.le (barRatioConst_nonneg_wf d hd.1 hi _))
              (by norm_num)) (by positivity))
      _ = d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + N + 2) * (1 + 0) * 2 ^ s *
            ((s : ℝ) + 2) ^ (s + 3) := by ring
      _ ≤ 1 := hζ
  rw [← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)]
  exact hpow

theorem wf_zeta_ratio_psi_le {d : WFBaseData} {N : ℕ} (hd : d.GoodFin N) {i : ℕ} (hi : d.κ i = true)
    {s n : ℕ} (hn : 2 ≤ n) (hms : d.m i n ≤ s + 2) :
    ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s *
      ‖d.ψ i n 1‖ ≤ (2 ^ s : ℝ)⁻¹ := by
  have hζ := (gf_zeta hd i hi s).2 ‖d.ψ i n 1‖ (Or.inr ⟨n, hn, hms, rfl⟩)
  have hζ0 : 0 < d.ζ i s := (gb_zeta d hd.1 i hi).2 s
  have hC0 : 0 ≤ barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + N + 2) :=
    barRatioConst_nonneg_wf d hd.1 hi _
  have hCr : ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s ≤
      barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + N + 2) :=
    ratioConst_le_barRatioConst _ _ (by omega)
  have hpow : ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s *
      ‖d.ψ i n 1‖ * 2 ^ s ≤ 1 := by
    calc ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s *
            ‖d.ψ i n 1‖ * 2 ^ s
        = (d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s * ‖d.ψ i n 1‖) * 2 ^ s *
            ((s : ℝ) + 1) ^ (s + 1) := by ring
      _ ≤ (d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + N + 2) *
            (1 + ‖d.ψ i n 1‖)) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (succ_pow_add_one_le s) (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hCr hζ0.le) (by linarith)
            (norm_nonneg _) (mul_nonneg hζ0.le hC0)
      _ = d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + N + 2) *
            (1 + ‖d.ψ i n 1‖) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) := by ring
      _ ≤ 1 := hζ
  rw [← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)]
  exact hpow

end ZetaEst

/-! ### Uniform orbit norm bound -/

section OrbitBound

open Classical in
/-- Uniform `ℓ²` norm bound on `‖A_i^{m_n}‖⁻¹ • (T_V^{m_n} x)` for `n ≥ n₀`, via `d.wo`-height
induction on the finite set `Ξ_low = {k ∈ V | d.wo.lt k i ∧ d.κ k = false}`. -/
theorem wf_exists_seq_norm_bound {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} {N : ℕ}
    (hd : d.GoodFin N) {V : Set ℕ} {L : Submodule ℂ (CountSp d.κ)}
    (hL_supp : ∀ x ∈ L, ∀ q ∉ V, x q = 0)
    (hL_inv : ∀ x ∈ L, (lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) x ∈ L)
    {i : ℕ} (hi : d.κ i = true)
    (hIH : ∀ i' ∈ V, d.wo.lt i' i → d.κ i' = true → ∀ x ∈ L, x i' = 0)
    {x : CountSp d.κ} (hx : x ∈ L) {c_i : ℝ} {c_is : ℕ → ℝ} (hci0 : 0 ≤ c_i)
    (hcis0 : ∀ s, 0 ≤ c_is s) {γ : ℕ → ℂ}
    (hγ_hi : ∀ s, 12 * (i + 1) ^ 2 ≤ s → ‖γ s‖ ≤ c_i * ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ‖x‖)
    (hγ_lo : ∀ s, 1 ≤ s → s < 12 * (i + 1) ^ 2 → ‖γ s‖ ≤ c_is s * ‖x‖)
    (hrow_i : ∀ m : ℕ, 2 ≤ m →
      blockAsEll2 (d.κ i) (((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ m) x i) =
        (((d.β i : ℂ) • d.B i) ^ m) (blockAsEll2 (d.κ i) (x i)) +
          ∑ s ∈ Finset.Icc 1 m, γ s • ((((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i)))
    (hhigh : ∀ m : ℕ, 2 ≤ m → 12 * (i + 1) ^ 2 ≤ m →
      ‖lpProjOn d.κ {q | d.wo.lt i q} (((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ m) x)‖ ≤
        c_i * ((m : ℝ) + 1) ^ (m + 2) * d.ζ i m * ‖x‖) :
    ∃ (n₀ : ℕ) (R : ℝ), 0 ≤ R ∧ (∀ n, n₀ ≤ n → 12 * (i + 1) ^ 2 + N + 2 ≤ d.m i n) ∧
      ∀ n, n₀ ≤ n →
        ‖((‖((d.β i : ℂ) • d.B i) ^ d.m i n‖⁻¹ : ℝ) : ℂ) •
          (((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ d.m i n) x)‖ ≤ R := by
  set T' := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
  set A := (d.β i : ℂ) • d.B i
  set s_i : ℕ := 12 * (i + 1) ^ 2
  have hinf := gb_inf d hd.1 i hi
  have htv := hinf.2.2.2.1
  have hβ := hinf.2.2.2.2.1
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  have hApos : ∀ n, 0 < ‖A ^ d.m i n‖ := fun n => norm_smul_pow_pos hβ (hBpos n).1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (htv.1.eventually_ge_atTop (s_i + N + 2))
  set S2 : ℝ := ∑' s : ℕ, (2 ^ s : ℝ)⁻¹
  have hS2 : 0 ≤ S2 := tsum_nonneg fun _ => by positivity
  set S4 : ℝ := ∑' j : ℕ, ((4 : ℝ)⁻¹) ^ j
  have hS4_ge : 1 ≤ S4 := one_le_tsum_inv_four_pow
  have hS4 : 0 ≤ S4 := zero_le_one.trans hS4_ge
  set C_N : ℝ := barRatioConst A (d.m i) N
  have hCN : 0 ≤ C_N := barRatioConst_nonneg_wf d hd.1 hi N
  set C_sm : ℝ := barRatioConst A (d.m i) (s_i + N)
  have hCsm : 0 ≤ C_sm := barRatioConst_nonneg_wf d hd.1 hi (s_i + N)
  set F_sm : ℝ := (∑ s ∈ Finset.range s_i, c_is s) * ‖x‖ * C_sm
  have hFsm : 0 ≤ F_sm := mul_nonneg (mul_nonneg (Finset.sum_nonneg fun s _ => hcis0 s)
    (norm_nonneg _)) hCsm
  set B_base : ℝ := C_N * ‖x i‖ + ‖d.u i‖ * (F_sm + c_i * ‖x‖ * S2) + c_i * ‖x‖ * C_N
  have hBbase : 0 ≤ B_base := by positivity
  have hcoord_i : ∀ n, n₀ ≤ n → ∀ r, r ≤ N →
      ‖(T' ^ (d.m i n - r)) x i‖ / ‖A ^ d.m i n‖ ≤ B_base := by
    intro n hn r hr
    have hm : s_i + N + 2 ≤ d.m i n := hn₀ n hn
    have h2 : 2 ≤ d.m i n - r := by omega
    have hnorm_eq :
        ‖(T' ^ (d.m i n - r)) x i‖ = ‖blockAsEll2 (d.κ i) ((T' ^ (d.m i n - r)) x i)‖ := by
      rw [blockAsEll2_eq_toEll2 hi, (toEll2 hi).norm_map]
    rw [hnorm_eq, hrow_i (d.m i n - r) h2]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) (hApos n).le).trans ?_
    rw [add_div]
    have h1 : ‖(A ^ (d.m i n - r)) (blockAsEll2 (d.κ i) (x i))‖ / ‖A ^ d.m i n‖ ≤ C_N * ‖x i‖ := by
      have hxnorm : ‖blockAsEll2 (d.κ i) (x i)‖ = ‖x i‖ := by
        rw [blockAsEll2_eq_toEll2 hi, (toEll2 hi).norm_map]
      calc ‖(A ^ (d.m i n - r)) (blockAsEll2 (d.κ i) (x i))‖ / ‖A ^ d.m i n‖
          ≤ (‖A ^ (d.m i n - r)‖ * ‖x i‖) / ‖A ^ d.m i n‖ :=
            div_le_div_of_nonneg_right (hxnorm ▸ (A ^ (d.m i n - r)).le_opNorm _) (hApos n).le
        _ = (‖A ^ (d.m i n - r)‖ / ‖A ^ d.m i n‖) * ‖x i‖ := mul_div_right_comm _ _ _
        _ ≤ ratioConst A (d.m i) r * ‖x i‖ :=
            mul_le_mul_of_nonneg_right
              (norm_pow_sub_div_le_ratioConst hβ htv.2.2.1 (by omega)) (norm_nonneg _)
        _ ≤ C_N * ‖x i‖ :=
            mul_le_mul_of_nonneg_right (ratioConst_le_barRatioConst A (d.m i) hr) (norm_nonneg _)
    have hsum : ‖∑ s ∈ Finset.Icc 1 (d.m i n - r), γ s • ((A ^ (d.m i n - r - s)) (d.u i))‖ /
        ‖A ^ d.m i n‖ ≤ ‖d.u i‖ * (F_sm + c_i * ‖x‖ * S2) := by
      let term_bd : ℕ → ℝ := fun s =>
        if s < s_i then c_is s * ‖x‖ * C_sm else c_i * ‖x‖ * (2 ^ s : ℝ)⁻¹
      have hterm : ∀ s ∈ Finset.Icc 1 (d.m i n - r),
          ‖γ s • ((A ^ (d.m i n - r - s)) (d.u i))‖ / ‖A ^ d.m i n‖ ≤ ‖d.u i‖ * term_bd s := by
        intro s hs
        have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
        have hsr : s + r ≤ d.m i n := by have := (Finset.mem_Icc.1 hs).2; omega
        have hsub : d.m i n - r - s = d.m i n - (s + r) := by omega
        rw [norm_smul, hsub]
        have hbase : ‖γ s‖ * ‖(A ^ (d.m i n - (s + r))) (d.u i)‖ / ‖A ^ d.m i n‖ ≤
            ‖d.u i‖ * (‖γ s‖ * ratioConst A (d.m i) (s + r)) := by
          calc ‖γ s‖ * ‖(A ^ (d.m i n - (s + r))) (d.u i)‖ / ‖A ^ d.m i n‖
              ≤ ‖γ s‖ * (‖A ^ (d.m i n - (s + r))‖ * ‖d.u i‖) / ‖A ^ d.m i n‖ :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ((A ^ (d.m i n - (s + r))).le_opNorm _)
                    (norm_nonneg _))
                  (hApos n).le
            _ = ‖d.u i‖ * (‖γ s‖ * (‖A ^ (d.m i n - (s + r))‖ / ‖A ^ d.m i n‖)) := by ring
            _ ≤ ‖d.u i‖ * (‖γ s‖ * ratioConst A (d.m i) (s + r)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (norm_pow_sub_div_le_ratioConst hβ htv.2.2.1 hsr) (norm_nonneg _))
                  (norm_nonneg _)
        refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        dsimp only [term_bd]
        split_ifs with hlt
        · exact mul_le_mul (hγ_lo s hs1 hlt)
            (ratioConst_le_barRatioConst A (d.m i) (by omega))
            (ratioConst_nonneg_wf d hd.1 hi _) (mul_nonneg (hcis0 s) (norm_nonneg _))
        · have hge : s_i ≤ s := not_lt.1 hlt
          have hζs : 0 < d.ζ i s := (gb_zeta d hd.1 i hi).2 s
          calc ‖γ s‖ * ratioConst A (d.m i) (s + r)
              ≤ (c_i * ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ‖x‖) * ratioConst A (d.m i) (s + r) :=
                mul_le_mul_of_nonneg_right (hγ_hi s hge) (ratioConst_nonneg_wf d hd.1 hi _)
            _ = c_i * ‖x‖ * (((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst A (d.m i) (s + r)) := by
                ring
            _ ≤ c_i * ‖x‖ * (2 ^ s : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left (wf_zeta_ratio_le hd hi (by omega)) (by positivity)
      calc ‖∑ s ∈ Finset.Icc 1 (d.m i n - r), γ s • ((A ^ (d.m i n - r - s)) (d.u i))‖ /
              ‖A ^ d.m i n‖
          ≤ (∑ s ∈ Finset.Icc 1 (d.m i n - r), ‖γ s • ((A ^ (d.m i n - r - s)) (d.u i))‖) /
              ‖A ^ d.m i n‖ :=
            div_le_div_of_nonneg_right (norm_sum_le _ _) (hApos n).le
        _ = ∑ s ∈ Finset.Icc 1 (d.m i n - r),
              ‖γ s • ((A ^ (d.m i n - r - s)) (d.u i))‖ / ‖A ^ d.m i n‖ := Finset.sum_div _ _ _
        _ ≤ ∑ s ∈ Finset.Icc 1 (d.m i n - r), ‖d.u i‖ * term_bd s := Finset.sum_le_sum hterm
        _ = ‖d.u i‖ * ∑ s ∈ Finset.Icc 1 (d.m i n - r), term_bd s := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖d.u i‖ * (F_sm + c_i * ‖x‖ * S2) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hle_add : ∀ s, term_bd s ≤
                (if s < s_i then c_is s * ‖x‖ * C_sm else 0) + c_i * ‖x‖ * (2 ^ s : ℝ)⁻¹ :=
              fun s => by
                dsimp only [term_bd]
                split_ifs
                · exact le_add_of_nonneg_right (by positivity)
                · rw [zero_add]
            refine (Finset.sum_le_sum fun s _ => hle_add s).trans ?_
            rw [Finset.sum_add_distrib]
            refine add_le_add ?_ ?_
            · have hsub : (Finset.Icc 1 (d.m i n - r)).filter (· < s_i) ⊆ Finset.range s_i :=
                fun s hs => Finset.mem_range.2 (Finset.mem_filter.1 hs).2
              rw [← Finset.sum_filter]
              calc ∑ s ∈ (Finset.Icc 1 (d.m i n - r)).filter (· < s_i), c_is s * ‖x‖ * C_sm
                  ≤ ∑ s ∈ Finset.range s_i, c_is s * ‖x‖ * C_sm :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ =>
                      mul_nonneg (mul_nonneg (hcis0 s) (norm_nonneg _)) hCsm
                _ = F_sm := by dsimp only [F_sm]; rw [Finset.sum_mul, Finset.sum_mul]
            · rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left
                (summable_inv_two_pow.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
    have h3 : (0 : ℝ) ≤ c_i * ‖x‖ * C_N := by positivity
    dsimp only [B_base]
    linarith
  have htail_bd : ∀ n, n₀ ≤ n → ∀ r, r ≤ N →
      ‖lpProjOn d.κ {q | d.wo.lt i q} ((T' ^ (d.m i n - r)) x)‖ / ‖A ^ d.m i n‖ ≤ B_base := by
    intro n hn r hr
    have hm : s_i + N + 2 ≤ d.m i n := hn₀ n hn
    have h2 : 2 ≤ d.m i n - r := by omega
    have hsi : s_i ≤ d.m i n - r := by omega
    have hinv : (2 ^ (d.m i n - r) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    calc ‖lpProjOn d.κ {q | d.wo.lt i q} ((T' ^ (d.m i n - r)) x)‖ / ‖A ^ d.m i n‖
        ≤ (c_i * (((d.m i n - r : ℕ) : ℝ) + 1) ^ (d.m i n - r + 2) * d.ζ i (d.m i n - r) * ‖x‖) /
            ‖A ^ d.m i n‖ :=
          div_le_div_of_nonneg_right (hhigh (d.m i n - r) h2 hsi) (hApos n).le
      _ = c_i * ‖x‖ *
            (((((d.m i n - r : ℕ) : ℝ) + 1) ^ (d.m i n - r + 2) * d.ζ i (d.m i n - r)) /
              ‖A ^ d.m i n‖) := by ring
      _ ≤ c_i * ‖x‖ * (((2 ^ (d.m i n - r) : ℝ)⁻¹ * ‖A ^ (d.m i n - r)‖) / ‖A ^ d.m i n‖) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (wf_zeta_tail_le hd hi (d.m i n - r)) (hApos n).le)
            (by positivity)
      _ = c_i * ‖x‖ * ((2 ^ (d.m i n - r) : ℝ)⁻¹ * (‖A ^ (d.m i n - r)‖ / ‖A ^ d.m i n‖)) := by ring
      _ ≤ c_i * ‖x‖ * (1 * ratioConst A (d.m i) r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hinv (norm_pow_sub_div_le_ratioConst hβ htv.2.2.1 (by omega))
              (div_nonneg (norm_nonneg _) (hApos n).le) zero_le_one)
            (by positivity)
      _ ≤ c_i * ‖x‖ * C_N := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (ratioConst_le_barRatioConst A (d.m i) hr) (by positivity)
      _ ≤ B_base := by
          have ha : 0 ≤ C_N * ‖x i‖ := by positivity
          have hb : 0 ≤ ‖d.u i‖ * (F_sm + c_i * ‖x‖ * S2) := by positivity
          dsimp only [B_base]; linarith
  set Ξ_low : Set ℕ := {k : ℕ | k ∈ V ∧ d.wo.lt k i ∧ d.κ k = false}
  have hΞ_fin : Ξ_low.Finite := (gf_xi_fin hd).subset fun k hk => hk.2.2
  have hΞ_card : hΞ_fin.toFinset.card ≤ N := by
    rw [← Set.ncard_eq_toFinset_card Ξ_low hΞ_fin]
    exact (Set.ncard_le_ncard (fun k hk => hk.2.2) (gf_xi_fin hd)).trans (gf_xi_card hd)
  let ht : ℕ → ℕ := fun k => (hΞ_fin.toFinset.filter fun k' => d.wo.lt k k').card
  have hht_lt : ∀ k ∈ Ξ_low, ht k < N := fun k hk => by
    have hsub : hΞ_fin.toFinset.filter (fun k' => d.wo.lt k k') ⊂ hΞ_fin.toFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : k ∈ hΞ_fin.toFinset.filter (fun k' => d.wo.lt k k') := by
        rw [heq]; exact hΞ_fin.mem_toFinset.2 hk
      exact @lt_irrefl ℕ d.wo.toPreorder k (Finset.mem_filter.1 hmem).2
    exact (Finset.card_lt_card hsub).trans_le hΞ_card
  have hht_mono : ∀ {k q}, k ∈ Ξ_low → q ∈ Ξ_low → d.wo.lt k q → ht q < ht k := by
    intro k q _ hq hkq
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun r hr => ?_, fun heq => ?_⟩
    · obtain ⟨hr1, hr2⟩ := Finset.mem_filter.1 hr
      exact Finset.mem_filter.2 ⟨hr1, @lt_trans ℕ d.wo.toPreorder _ _ _ hkq hr2⟩
    · have hmem : q ∈ hΞ_fin.toFinset.filter (fun k' => d.wo.lt q k') := by
        rw [heq]; exact Finset.mem_filter.2 ⟨hΞ_fin.mem_toFinset.2 hq, hkq⟩
      exact @lt_irrefl ℕ d.wo.toPreorder q (Finset.mem_filter.1 hmem).2
  have hind : ∀ d' : ℕ, d' ≤ N → ∀ n, n₀ ≤ n → ∀ r, r + d' ≤ N →
      ∀ k, (k ∉ Ξ_low ∨ ht k < d') →
        ‖(T' ^ (d.m i n - r)) x k‖ / ‖A ^ d.m i n‖ ≤ S4 ^ d' * B_base := by
    intro d'
    induction d' with
    | zero =>
      intro _ n hn r hr k hk
      rw [pow_zero, one_mul]
      have hk_not : k ∉ Ξ_low := hk.resolve_right (Nat.not_lt_zero _)
      have hmem : (T' ^ (d.m i n - r)) x ∈ L := pow_apply_mem T' hL_inv _ x hx
      by_cases hkV : k ∈ V
      · rcases @lt_trichotomy ℕ d.wo k i with hlt | rfl | hgt
        · have hktrue : d.κ k = true := by
            cases hκ : d.κ k with
            | true => rfl
            | false => exact absurd ⟨hkV, hlt, hκ⟩ hk_not
          rw [hIH k hkV hlt hktrue _ hmem, norm_zero, zero_div]
          exact hBbase
        · exact hcoord_i n hn r (by omega)
        · have hle : ‖(T' ^ (d.m i n - r)) x k‖ ≤
              ‖lpProjOn d.κ {q | d.wo.lt i q} ((T' ^ (d.m i n - r)) x)‖ := by
            rw [← lpProjOn_apply_mem d.κ (V := {q | d.wo.lt i q}) hgt]
            exact norm_coord_le d.κ _ k
          exact (div_le_div_of_nonneg_right hle (hApos n).le).trans (htail_bd n hn r (by omega))
      · rw [hL_supp _ hmem k hkV, norm_zero, zero_div]
        exact hBbase
    | succ d' ih =>
      intro hd' n hn r hr k hk
      by_cases hk' : k ∉ Ξ_low ∨ ht k < d'
      · calc ‖(T' ^ (d.m i n - r)) x k‖ / ‖A ^ d.m i n‖
            ≤ S4 ^ d' * B_base := ih (by omega) n hn r (by omega) k hk'
          _ = S4 ^ d' * 1 * B_base := by ring
          _ ≤ S4 ^ d' * S4 * B_base :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS4_ge (by positivity)) hBbase
          _ = S4 ^ (d' + 1) * B_base := by rw [pow_succ]
      · push Not at hk'
        obtain ⟨hkΞ, hht_ge⟩ := hk'
        have hht_eq : ht k = d' := by
          have := hk.resolve_left (not_not.2 hkΞ)
          omega
        have hm : s_i + N + 2 ≤ d.m i n := hn₀ n hn
        have hstep_exp : d.m i n - r = (d.m i n - (r + 1)) + 1 := by omega
        have hmem_prev : (T' ^ (d.m i n - (r + 1))) x ∈ L := pow_apply_mem T' hL_inv _ x hx
        have hproj_prev : lpProjOn d.κ V ((T' ^ (d.m i n - (r + 1))) x) =
            (T' ^ (d.m i n - (r + 1))) x :=
          (lpProjOn_eq_self_iff_mem_closedSumSub d.κ V _).2
            (mem_closedSumSub_iff.2 (hL_supp _ hmem_prev))
        have hrow_k : (T' ^ (d.m i n - r)) x k =
            ∑' q : ℕ, if d.ord.lt k q then
              d.coup k q (((T' ^ (d.m i n - (r + 1))) x) q) else 0 := by
          rw [hstep_exp, pow_succ', mul_apply_eq_comp]
          change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V ((T' ^ (d.m i n - (r + 1))) x))) k = _
          rw [lpProjOn_apply_mem d.κ hkΞ.1, hproj_prev, wf_op_apply d hB hd.1]
          have hdiag0 : d.diag k (((T' ^ (d.m i n - (r + 1))) x) k) = 0 := by
            apply (toComplex hkΞ.2.2).injective
            rw [WFBaseData.diag, toComplex_diagOp hkΞ.2.2, map_zero]
          rw [hdiag0, zero_add]
        rw [div_le_iff₀ (hApos n), hrow_k]
        have hbound_sum : Summable fun q : ℕ =>
            ((4 : ℝ)⁻¹) ^ q * (S4 ^ d' * B_base * ‖A ^ d.m i n‖) :=
          summable_inv_four_pow.mul_right _
        have hts : ‖∑' q : ℕ, if d.ord.lt k q then
              d.coup k q (((T' ^ (d.m i n - (r + 1))) x) q) else 0‖ ≤
            ∑' q : ℕ, ((4 : ℝ)⁻¹) ^ q * (S4 ^ d' * B_base * ‖A ^ d.m i n‖) := by
          refine tsum_of_norm_bounded hbound_sum.hasSum fun q => ?_
          split_ifs with hkq
          · have hq_cond : q ∉ Ξ_low ∨ ht q < d' := by
              by_cases hqΞ : q ∈ Ξ_low
              · exact Or.inr (hht_eq ▸ hht_mono hkΞ hqΞ (gb_lt d hd.1 k q hkq))
              · exact Or.inl hqΞ
            have hq_bd : ‖(T' ^ (d.m i n - (r + 1))) x q‖ ≤
                S4 ^ d' * B_base * ‖A ^ d.m i n‖ := by
              have h := ih (by omega) n hn (r + 1) (by omega) q hq_cond
              rwa [div_le_iff₀ (hApos n)] at h
            have hcoup : ‖d.coup k q‖ ≤ ((4 : ℝ)⁻¹) ^ q := by
              have h1 := (gb_coup d hd.1 k q hkq).1
              have h2 : ((2 : ℝ)⁻¹) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
              have h3 : ((4 : ℝ)⁻¹) ^ (q + 1) ≤ ((4 : ℝ)⁻¹) ^ q :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ q)
              calc ‖d.coup k q‖ ≤ ((4 : ℝ)⁻¹) ^ (q + 1) * ((2 : ℝ)⁻¹) ^ (k + 1) := h1
                _ ≤ ((4 : ℝ)⁻¹) ^ (q + 1) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
                _ = ((4 : ℝ)⁻¹) ^ (q + 1) := mul_one _
                _ ≤ ((4 : ℝ)⁻¹) ^ q := h3
            calc ‖d.coup k q (((T' ^ (d.m i n - (r + 1))) x) q)‖
                ≤ ‖d.coup k q‖ * ‖(T' ^ (d.m i n - (r + 1))) x q‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ ((4 : ℝ)⁻¹) ^ q * (S4 ^ d' * B_base * ‖A ^ d.m i n‖) :=
                  mul_le_mul hcoup hq_bd (norm_nonneg _) (by positivity)
          · rw [norm_zero]
            positivity
        rw [tsum_mul_right] at hts
        calc ‖∑' q : ℕ, if d.ord.lt k q then
                d.coup k q (((T' ^ (d.m i n - (r + 1))) x) q) else 0‖
            ≤ S4 * (S4 ^ d' * B_base * ‖A ^ d.m i n‖) := hts
          _ = S4 ^ (d' + 1) * B_base * ‖A ^ d.m i n‖ := by rw [pow_succ]; ring
  set R : ℝ := Real.sqrt ((N : ℝ) * (S4 ^ N * B_base) ^ 2) + B_base + B_base
  refine ⟨n₀, R, by positivity, hn₀, fun n hn => ?_⟩
  set seq_n : CountSp d.κ := ((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x)
  have hmem_n : (T' ^ d.m i n) x ∈ L := pow_apply_mem T' hL_inv _ x hx
  have hsplit : seq_n = lpProjOn d.κ Ξ_low seq_n + lpIncl d.κ i (seq_n i) +
      lpProjOn d.κ {q | d.wo.lt i q} seq_n := by
    refine lp.ext (funext fun q => ?_)
    change seq_n q = lpProjOn d.κ Ξ_low seq_n q + lpIncl d.κ i (seq_n i) q +
      lpProjOn d.κ {r | d.wo.lt i r} seq_n q
    rcases @lt_trichotomy ℕ d.wo q i with hlt | rfl | hgt
    · rw [lpIncl_apply_ne d.κ (@ne_of_lt ℕ d.wo.toPreorder _ _ hlt),
        lpProjOn_apply_notMem d.κ (V := {r | d.wo.lt i r}) (@not_lt_of_gt ℕ d.wo.toPreorder _ _ hlt),
        add_zero, add_zero]
      by_cases hqΞ : q ∈ Ξ_low
      · exact (lpProjOn_apply_mem d.κ hqΞ seq_n).symm
      · rw [lpProjOn_apply_notMem d.κ hqΞ]
        change ((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x q) = 0
        by_cases hqV : q ∈ V
        · have hqtrue : d.κ q = true := by
            cases hκ : d.κ q with
            | true => rfl
            | false => exact absurd ⟨hqV, hlt, hκ⟩ hqΞ
          rw [hIH q hqV hlt hqtrue _ hmem_n, smul_zero]
        · rw [hL_supp _ hmem_n q hqV, smul_zero]
    · rw [lpProjOn_apply_notMem d.κ
            (show q ∉ Ξ_low from fun h => @lt_irrefl ℕ d.wo.toPreorder q h.2.1),
        lpIncl_apply_self,
        lpProjOn_apply_notMem d.κ (V := {r | d.wo.lt q r}) (@lt_irrefl ℕ d.wo.toPreorder q),
        zero_add, add_zero]
    · rw [lpProjOn_apply_notMem d.κ (show q ∉ Ξ_low from fun h =>
            @not_lt_of_gt ℕ d.wo.toPreorder _ _ hgt h.2.1),
        lpIncl_apply_ne d.κ (@ne_of_gt ℕ d.wo.toPreorder _ _ hgt),
        lpProjOn_apply_mem d.κ (V := {r | d.wo.lt i r}) hgt, zero_add, zero_add]
  have hcoord_eq : ∀ k, ‖seq_n k‖ = ‖(T' ^ d.m i n) x k‖ / ‖A ^ d.m i n‖ := fun k => by
    change ‖((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x k)‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hApos n).le),
      inv_mul_eq_div]
  have hpart1 : ‖lpProjOn d.κ Ξ_low seq_n‖ ≤ Real.sqrt ((N : ℝ) * (S4 ^ N * B_base) ^ 2) := by
    have hsq : ‖lpProjOn d.κ Ξ_low seq_n‖ ^ 2 ≤ (N : ℝ) * (S4 ^ N * B_base) ^ 2 := by
      rw [norm_sq_eq_tsum, tsum_eq_sum (s := hΞ_fin.toFinset)]
      · calc ∑ k ∈ hΞ_fin.toFinset, ‖lpProjOn d.κ Ξ_low seq_n k‖ ^ 2
            ≤ ∑ _k ∈ hΞ_fin.toFinset, (S4 ^ N * B_base) ^ 2 := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkΞ : k ∈ Ξ_low := hΞ_fin.mem_toFinset.1 hk
              rw [lpProjOn_apply_mem d.κ hkΞ, hcoord_eq]
              have hbd := hind N le_rfl n hn 0 (by omega) k (Or.inr (hht_lt k hkΞ))
              rw [Nat.sub_zero] at hbd
              exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hApos n).le) hbd 2
          _ = (hΞ_fin.toFinset.card : ℝ) * (S4 ^ N * B_base) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * (S4 ^ N * B_base) ^ 2 :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 hΞ_card) (sq_nonneg _)
      · intro k hk
        rw [lpProjOn_apply_notMem d.κ (fun h => hk (hΞ_fin.mem_toFinset.2 h)), norm_zero,
          zero_pow two_ne_zero]
    calc ‖lpProjOn d.κ Ξ_low seq_n‖ = Real.sqrt (‖lpProjOn d.κ Ξ_low seq_n‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((N : ℝ) * (S4 ^ N * B_base) ^ 2) := Real.sqrt_le_sqrt hsq
  have hpart2 : ‖lpIncl d.κ i (seq_n i)‖ ≤ B_base := by
    rw [norm_lpIncl, hcoord_eq]
    simpa only [Nat.sub_zero] using hcoord_i n hn 0 (Nat.zero_le N)
  have hpart3 : ‖lpProjOn d.κ {q | d.wo.lt i q} seq_n‖ ≤ B_base := by
    change ‖lpProjOn d.κ {q | d.wo.lt i q} (((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x))‖ ≤ _
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hApos n).le),
      inv_mul_eq_div]
    simpa only [Nat.sub_zero] using htail_bd n hn 0 (Nat.zero_le N)
  rw [hsplit]
  calc ‖lpProjOn d.κ Ξ_low seq_n + lpIncl d.κ i (seq_n i) + lpProjOn d.κ {q | d.wo.lt i q} seq_n‖
      ≤ ‖lpProjOn d.κ Ξ_low seq_n + lpIncl d.κ i (seq_n i)‖ +
          ‖lpProjOn d.κ {q | d.wo.lt i q} seq_n‖ := norm_add_le _ _
    _ ≤ (‖lpProjOn d.κ Ξ_low seq_n‖ + ‖lpIncl d.κ i (seq_n i)‖) +
          ‖lpProjOn d.κ {q | d.wo.lt i q} seq_n‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ R := by dsimp only [R]; linarith

end OrbitBound

end WFFinProof

end ISP
