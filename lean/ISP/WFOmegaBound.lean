import ISP.WFOmegaZeta

/-!
# Theorem 11.1 (`ω + k` case): uniform orbit norm bound

Proves `omega_exists_seq_norm_bound`: uniform `ℓ²` norm bound on `‖A_i^{m_n}‖⁻¹ (T_V^{m_n} x)`
using `stmt_wf_path`, `stmt_wf_Rcomp` on `ctx.R ∩ V`, and `d.wo`-height induction on the finite
set `F_low = {q ∈ ctx.F ∩ V | d.wo.lt q i}`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFOmegaProof

open CountOp DistG57 CountReal WFFinProof

/-! ### Uniform orbit norm bound using `stmt_wf_Rcomp` and `F_low`-height induction -/

section OmegaOrbitBound

open Classical in
theorem omega_exists_seq_norm_bound (hRc : stmt_wf_Rcomp) {ctx : WFOmegaCtx} {d : WFBaseData}
    {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hd : ctx.GoodOmega d) {V : Set ℕ}
    (hV_conv : ∀ a b c, a ∈ V → c ∈ V → d.ord.le a b → d.ord.le b c → b ∈ V)
    {L : Submodule ℂ (CountSp d.κ)} (hL_supp : ∀ x ∈ L, ∀ q ∉ V, x q = 0)
    (hL_inv : ∀ x ∈ L, (lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) x ∈ L)
    {i : ℕ} (hiV : i ∈ V) (hi : d.κ i = true)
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
    ∃ (n₀ : ℕ) (R_bd : ℝ), 0 ≤ R_bd ∧ (∀ n, n₀ ≤ n → 12 * (i + 1) ^ 2 + ctx.k + 2 ≤ d.m i n) ∧
      ∀ n, n₀ ≤ n →
        ‖((‖((d.β i : ℂ) • d.B i) ^ d.m i n‖⁻¹ : ℝ) : ℂ) •
          (((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ d.m i n) x)‖ ≤ R_bd := by
  set T' := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
  set A := (d.β i : ℂ) • d.B i
  set s_i : ℕ := 12 * (i + 1) ^ 2
  have hinf := gb_inf d hd.base i hi
  have htv := hinf.2.2.2.1
  have hβ := hinf.2.2.2.2.1
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  have hApos : ∀ n, 0 < ‖A ^ d.m i n‖ := fun n => norm_smul_pow_pos hβ (hBpos n).1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (htv.1.eventually_ge_atTop (s_i + ctx.k + 2))
  -- Apply `hRc` (`stmt_wf_Rcomp`) to `R' = ctx.R ∩ V` and `F' = ctx.F ∩ V`.
  set R' : Set ℕ := ctx.R ∩ V
  set F' : Set ℕ := ctx.F ∩ V
  have hR'_sub : R' ⊆ V := Set.inter_subset_right
  have hF'_sub : F' ⊆ V := Set.inter_subset_right
  have hR'_disj : Disjoint R' F' :=
    ctx.disjoint_R_F.mono Set.inter_subset_left Set.inter_subset_left
  have hR'_false : ∀ q ∈ R', d.κ q = false := fun q hq => by
    obtain ⟨j, rfl⟩ := hq.1; exact hd.κ_eq ▸ ctx.κ_r j
  have hF'_false : ∀ q ∈ F', d.κ q = false := fun q hq => by
    obtain ⟨a, rfl⟩ := hq.1; exact hd.κ_eq ▸ ctx.κ_f a
  have hF'_fin : F'.Finite := ctx.finite_F.subset Set.inter_subset_left
  have hF'_card : F'.ncard ≤ ctx.k :=
    (Set.ncard_le_ncard Set.inter_subset_left ctx.finite_F).trans ctx.ncard_F_le
  have hR'_src : ∀ q ∈ R', ∀ p ∈ V, d.ord.lt q p → d.coup q p ≠ 0 → p ∈ R' ∨ p ∈ F' ∨ d.κ p = true := by
    intro _ _ p hpV _ _
    cases hp : d.κ p with
    | true => exact Or.inr (Or.inr rfl)
    | false =>
      rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ hp) with hpR | hpF
      · exact Or.inl ⟨hpR, hpV⟩
      · exact Or.inr (Or.inl ⟨hpF, hpV⟩)
  have hF'_src : ∀ q ∈ F', ∀ p ∈ V, d.ord.lt q p → d.coup q p ≠ 0 → p ∈ F' ∨ d.κ p = true := by
    intro q hq p hpV hqp _
    cases hp : d.κ p with
    | true => exact Or.inr rfl
    | false =>
      rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ hp) with ⟨j, rfl⟩ | hpF
      · obtain ⟨a, rfl⟩ := hq.1
        have h1 : ctx.ord.lt (ctx.f a) (ctx.r j) := hd.ord_eq ▸ hqp
        exact absurd (@lt_trans ℕ ctx.ord.toPreorder _ _ _ (ctx.hrf j a) h1)
          (@lt_irrefl ℕ ctx.ord.toPreorder _)
      · exact Or.inl ⟨hpF, hpV⟩
  have hF'_chain : ∀ a b, a ∈ F' → b ∈ F' → d.ord.le a b ∨ d.ord.le b a := fun a b ha hb =>
    hd.ord_eq ▸ ctx.chain_false a b (hd.κ_eq ▸ hF'_false a ha) (hd.κ_eq ▸ hF'_false b hb)
  have hSR_A : ∀ b, i + 1 ≤ b →
      ‖(lpProjOn d.κ R' ∘L d.op hB ∘L lpProjOn d.κ R') ^ b‖ ≤ ((2 : ℝ)⁻¹) ^ b * ‖A ^ b‖ := fun b hb =>
    (SR_subset_pow_le hd hB Set.inter_subset_left (by omega)).trans (hd.w_pow_A i hi b hb)
  have hSR_rat : ∀ b, i + 1 ≤ b →
      ‖(lpProjOn d.κ R' ∘L d.op hB ∘L lpProjOn d.κ R') ^ b‖ *
        barRatioConst A (d.m i) (2 * b + ctx.k + 2) ≤ ((2 : ℝ)⁻¹) ^ b := fun b hb =>
    (mul_le_mul_of_nonneg_right (SR_subset_pow_le hd hB Set.inter_subset_left (by omega))
      (barRatioConst_nonneg_wf d hd.base hi _)).trans (hd.w_pow_ratio i hi b hb).1
  have hζ_rc : ∀ s, d.ζ i s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖A ^ s‖ ∧
      d.ζ i s * barRatioConst A (d.m i) (2 * s + 2 * ctx.k + 3) * 2 ^ s *
        ((s : ℝ) + 2) ^ (s + 3) ≤ 1 := fun s =>
    ⟨(hd.zeta_bd i hi s).1, by
      have h := (hd.zeta_bd i hi s).2 0 (Or.inl rfl)
      simpa only [add_zero, mul_one] using h⟩
  have hx_inf0 : ∀ r q, d.wo.lt q i → d.κ q = true → (T' ^ r) x q = 0 := fun r q hqi hqκ => by
    have hmem : (T' ^ r) x ∈ L := pow_apply_mem T' hL_inv r x hx
    by_cases hqV : q ∈ V
    · exact hIH q hqV hqi hqκ _ hmem
    · exact hL_supp _ hmem q hqV
  obtain ⟨C_R, hCR0, hCR⟩ := hRc d hB hd.base V R' F' ctx.k hV_conv hR'_sub hF'_sub hR'_disj
    hR'_false hF'_false hF'_fin hF'_card hR'_src hF'_src hF'_chain i hiV hi hSR_A hSR_rat hζ_rc
    x (hL_supp x hx) hx_inf0
  -- Row-`i` and `≻ i` uniform bounds for shifts `r ≤ ctx.k`.
  set S2 : ℝ := ∑' s : ℕ, (2 ^ s : ℝ)⁻¹
  have hS2 : 0 ≤ S2 := tsum_nonneg fun _ => by positivity
  set S4 : ℝ := ∑' j : ℕ, ((4 : ℝ)⁻¹) ^ j
  have hS4_ge : 1 ≤ S4 := one_le_tsum_inv_four_pow
  have hS4 : 0 ≤ S4 := zero_le_one.trans hS4_ge
  set C_k : ℝ := barRatioConst A (d.m i) ctx.k
  have hCk : 0 ≤ C_k := barRatioConst_nonneg_wf d hd.base hi ctx.k
  set C_sm : ℝ := barRatioConst A (d.m i) (s_i + ctx.k)
  have hCsm : 0 ≤ C_sm := barRatioConst_nonneg_wf d hd.base hi (s_i + ctx.k)
  set F_sm : ℝ := (∑ s ∈ Finset.range s_i, c_is s) * ‖x‖ * C_sm
  have hFsm : 0 ≤ F_sm := mul_nonneg (mul_nonneg (Finset.sum_nonneg fun s _ => hcis0 s)
    (norm_nonneg _)) hCsm
  set B_base : ℝ := C_k * ‖x i‖ + ‖d.u i‖ * (F_sm + c_i * ‖x‖ * S2) + c_i * ‖x‖ * C_k
  have hBbase : 0 ≤ B_base := by positivity
  have hcoord_i : ∀ n, n₀ ≤ n → ∀ r, r ≤ ctx.k →
      ‖(T' ^ (d.m i n - r)) x i‖ / ‖A ^ d.m i n‖ ≤ B_base := by
    intro n hn r hr
    have hm : s_i + ctx.k + 2 ≤ d.m i n := hn₀ n hn
    have h2 : 2 ≤ d.m i n - r := by omega
    have hnorm_eq :
        ‖(T' ^ (d.m i n - r)) x i‖ = ‖blockAsEll2 (d.κ i) ((T' ^ (d.m i n - r)) x i)‖ := by
      rw [blockAsEll2_eq_toEll2 hi, (toEll2 hi).norm_map]
    rw [hnorm_eq, hrow_i (d.m i n - r) h2]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) (hApos n).le).trans ?_
    rw [add_div]
    have h1 : ‖(A ^ (d.m i n - r)) (blockAsEll2 (d.κ i) (x i))‖ / ‖A ^ d.m i n‖ ≤ C_k * ‖x i‖ := by
      have hxnorm : ‖blockAsEll2 (d.κ i) (x i)‖ = ‖x i‖ := by
        rw [blockAsEll2_eq_toEll2 hi, (toEll2 hi).norm_map]
      calc ‖(A ^ (d.m i n - r)) (blockAsEll2 (d.κ i) (x i))‖ / ‖A ^ d.m i n‖
          ≤ (‖A ^ (d.m i n - r)‖ * ‖x i‖) / ‖A ^ d.m i n‖ :=
            div_le_div_of_nonneg_right (hxnorm ▸ (A ^ (d.m i n - r)).le_opNorm _) (hApos n).le
        _ = (‖A ^ (d.m i n - r)‖ / ‖A ^ d.m i n‖) * ‖x i‖ := mul_div_right_comm _ _ _
        _ ≤ ratioConst A (d.m i) r * ‖x i‖ :=
            mul_le_mul_of_nonneg_right
              (norm_pow_sub_div_le_ratioConst hβ htv.2.2.1 (by omega)) (norm_nonneg _)
        _ ≤ C_k * ‖x i‖ :=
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
            (ratioConst_nonneg_wf d hd.base hi _) (mul_nonneg (hcis0 s) (norm_nonneg _))
        · have hge : s_i ≤ s := not_lt.1 hlt
          have hζs : 0 < d.ζ i s := (gb_zeta d hd.base i hi).2 s
          calc ‖γ s‖ * ratioConst A (d.m i) (s + r)
              ≤ (c_i * ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ‖x‖) * ratioConst A (d.m i) (s + r) :=
                mul_le_mul_of_nonneg_right (hγ_hi s hge) (ratioConst_nonneg_wf d hd.base hi _)
            _ = c_i * ‖x‖ * (((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst A (d.m i) (s + r)) := by
                ring
            _ ≤ c_i * ‖x‖ * (2 ^ s : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left (omega_zeta_ratio_le hd hi (by omega)) (by positivity)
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
    have h3 : (0 : ℝ) ≤ c_i * ‖x‖ * C_k := by positivity
    dsimp only [B_base]; linarith
  have htail_bd : ∀ n, n₀ ≤ n → ∀ r, r ≤ ctx.k →
      ‖lpProjOn d.κ {q | d.wo.lt i q} ((T' ^ (d.m i n - r)) x)‖ / ‖A ^ d.m i n‖ ≤ B_base := by
    intro n hn r hr
    have hm : s_i + ctx.k + 2 ≤ d.m i n := hn₀ n hn
    have hinv : (2 ^ (d.m i n - r) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    calc ‖lpProjOn d.κ {q | d.wo.lt i q} ((T' ^ (d.m i n - r)) x)‖ / ‖A ^ d.m i n‖
        ≤ (c_i * (((d.m i n - r : ℕ) : ℝ) + 1) ^ (d.m i n - r + 2) * d.ζ i (d.m i n - r) * ‖x‖) /
            ‖A ^ d.m i n‖ :=
          div_le_div_of_nonneg_right (hhigh (d.m i n - r) (by omega) (by omega)) (hApos n).le
      _ = c_i * ‖x‖ *
            (((((d.m i n - r : ℕ) : ℝ) + 1) ^ (d.m i n - r + 2) * d.ζ i (d.m i n - r)) /
              ‖A ^ d.m i n‖) := by ring
      _ ≤ c_i * ‖x‖ * (((2 ^ (d.m i n - r) : ℝ)⁻¹ * ‖A ^ (d.m i n - r)‖) / ‖A ^ d.m i n‖) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (omega_zeta_tail_le hd hi (d.m i n - r)) (hApos n).le)
            (by positivity)
      _ = c_i * ‖x‖ * ((2 ^ (d.m i n - r) : ℝ)⁻¹ * (‖A ^ (d.m i n - r)‖ / ‖A ^ d.m i n‖)) := by ring
      _ ≤ c_i * ‖x‖ * (1 * ratioConst A (d.m i) r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hinv (norm_pow_sub_div_le_ratioConst hβ htv.2.2.1 (by omega))
              (div_nonneg (norm_nonneg _) (hApos n).le) zero_le_one)
            (by positivity)
      _ ≤ c_i * ‖x‖ * C_k := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (ratioConst_le_barRatioConst A (d.m i) hr) (by positivity)
      _ ≤ B_base := by
          have ha : 0 ≤ C_k * ‖x i‖ := by positivity
          have hb : 0 ≤ ‖d.u i‖ * (F_sm + c_i * ‖x‖ * S2) := by positivity
          dsimp only [B_base]; linarith
  -- Height induction on `F_low = {k ∈ F' | d.wo.lt k i}` (`|F_low| ≤ ctx.k`, no sources in `R`).
  set F_low : Set ℕ := {k : ℕ | k ∈ F' ∧ d.wo.lt k i}
  have hFlow_fin : F_low.Finite := hF'_fin.subset fun _ h => h.1
  have hFlow_card : hFlow_fin.toFinset.card ≤ ctx.k := by
    rw [← Set.ncard_eq_toFinset_card F_low hFlow_fin]
    exact (Set.ncard_le_ncard (fun _ h => h.1) hF'_fin).trans hF'_card
  let ht : ℕ → ℕ := fun k => (hFlow_fin.toFinset.filter fun k' => d.wo.lt k k').card
  have hht_lt : ∀ k ∈ F_low, ht k < ctx.k := fun k hk => by
    have hsub : hFlow_fin.toFinset.filter (fun k' => d.wo.lt k k') ⊂ hFlow_fin.toFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hmem : k ∈ hFlow_fin.toFinset.filter (fun k' => d.wo.lt k k') := by
        rw [heq]; exact hFlow_fin.mem_toFinset.2 hk
      exact @lt_irrefl ℕ d.wo.toPreorder k (Finset.mem_filter.1 hmem).2
    exact (Finset.card_lt_card hsub).trans_le hFlow_card
  have hht_mono : ∀ {k q}, k ∈ F_low → q ∈ F_low → d.wo.lt k q → ht q < ht k := by
    intro k q _ hq hkq
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun r hr => ?_, fun heq => ?_⟩
    · obtain ⟨hr1, hr2⟩ := Finset.mem_filter.1 hr
      exact Finset.mem_filter.2 ⟨hr1, @lt_trans ℕ d.wo.toPreorder _ _ _ hkq hr2⟩
    · have hmem : q ∈ hFlow_fin.toFinset.filter (fun k' => d.wo.lt q k') := by
        rw [heq]; exact Finset.mem_filter.2 ⟨hFlow_fin.mem_toFinset.2 hq, hkq⟩
      exact @lt_irrefl ℕ d.wo.toPreorder q (Finset.mem_filter.1 hmem).2
  have hind : ∀ d' : ℕ, d' ≤ ctx.k → ∀ n, n₀ ≤ n → ∀ r, r + d' ≤ ctx.k →
      ∀ k, k ∉ R' → (k ∉ F_low ∨ ht k < d') →
        ‖(T' ^ (d.m i n - r)) x k‖ / ‖A ^ d.m i n‖ ≤ S4 ^ d' * B_base := by
    intro d'
    induction d' with
    | zero =>
      intro _ n hn r hr k hkR hkF
      rw [pow_zero, one_mul]
      have hk_not : k ∉ F_low := hkF.resolve_right (Nat.not_lt_zero _)
      have hmem : (T' ^ (d.m i n - r)) x ∈ L := pow_apply_mem T' hL_inv _ x hx
      by_cases hkV : k ∈ V
      · rcases @lt_trichotomy ℕ d.wo k i with hlt | rfl | hgt
        · have hktrue : d.κ k = true := by
            cases hκ : d.κ k with
            | true => rfl
            | false =>
              rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ hκ) with hkR' | hkF'
              · exact absurd ⟨hkR', hkV⟩ hkR
              · exact absurd ⟨⟨hkF', hkV⟩, hlt⟩ hk_not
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
      intro hd' n hn r hr k hkR hkF
      by_cases hk' : k ∉ F_low ∨ ht k < d'
      · calc ‖(T' ^ (d.m i n - r)) x k‖ / ‖A ^ d.m i n‖
            ≤ S4 ^ d' * B_base := ih (by omega) n hn r (by omega) k hkR hk'
          _ = S4 ^ d' * 1 * B_base := by ring
          _ ≤ S4 ^ d' * S4 * B_base :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS4_ge (by positivity)) hBbase
          _ = S4 ^ (d' + 1) * B_base := by rw [pow_succ]
      · push Not at hk'
        obtain ⟨hkFl, hht_ge⟩ := hk'
        have hht_eq : ht k = d' := by have := hkF.resolve_left (not_not.2 hkFl); omega
        have hm : s_i + ctx.k + 2 ≤ d.m i n := hn₀ n hn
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
          rw [lpProjOn_apply_mem d.κ hkFl.1.2, hproj_prev, wf_op_apply d hB hd.base]
          have hdiag0 : d.diag k (((T' ^ (d.m i n - (r + 1))) x) k) = 0 := by
            have hkf := hF'_false k hkFl.1
            apply (toComplex hkf).injective
            rw [WFBaseData.diag, toComplex_diagOp hkf, map_zero]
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
          · have hqR : q ∉ R' := by
              rintro ⟨⟨j, rfl⟩, -⟩
              obtain ⟨a, ha⟩ := hkFl.1.1
              have h1 : ctx.ord.lt (ctx.f a) (ctx.r j) := ha ▸ (hd.ord_eq ▸ hkq)
              exact @lt_irrefl ℕ ctx.ord.toPreorder _
                (@lt_trans ℕ ctx.ord.toPreorder _ _ _ (ctx.hrf j a) h1)
            have hq_cond : q ∉ F_low ∨ ht q < d' := by
              by_cases hqFl : q ∈ F_low
              · exact Or.inr (hht_eq ▸ hht_mono hkFl hqFl (gb_lt d hd.base k q hkq))
              · exact Or.inl hqFl
            have hq_bd : ‖(T' ^ (d.m i n - (r + 1))) x q‖ ≤
                S4 ^ d' * B_base * ‖A ^ d.m i n‖ := by
              have h := ih (by omega) n hn (r + 1) (by omega) q hqR hq_cond
              rwa [div_le_iff₀ (hApos n)] at h
            have hcoup : ‖d.coup k q‖ ≤ ((4 : ℝ)⁻¹) ^ q := by
              have h1 := (gb_coup d hd.base k q hkq).1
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
          · rw [norm_zero]; positivity
        rw [tsum_mul_right] at hts
        calc ‖∑' q : ℕ, if d.ord.lt k q then
                d.coup k q (((T' ^ (d.m i n - (r + 1))) x) q) else 0‖
            ≤ S4 * (S4 ^ d' * B_base * ‖A ^ d.m i n‖) := hts
          _ = S4 ^ (d' + 1) * B_base * ‖A ^ d.m i n‖ := by rw [pow_succ]; ring
  -- 4-way split into `R_low`, `F_low`, `{i}`, `{q | d.wo.lt i q}`.
  set R_low : Set ℕ := {q : ℕ | q ∈ R' ∧ d.wo.lt q i}
  set R_bd : ℝ := C_R + Real.sqrt ((ctx.k : ℝ) * (S4 ^ ctx.k * B_base) ^ 2) + B_base + B_base
  refine ⟨n₀, R_bd, by positivity, hn₀, fun n hn => ?_⟩
  set seq_n : CountSp d.κ := ((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x)
  have hmem_n : (T' ^ d.m i n) x ∈ L := pow_apply_mem T' hL_inv _ x hx
  have hsplit : seq_n = lpProjOn d.κ R_low seq_n + lpProjOn d.κ F_low seq_n +
      lpIncl d.κ i (seq_n i) + lpProjOn d.κ {q | d.wo.lt i q} seq_n := by
    refine lp.ext (funext fun q => ?_)
    change seq_n q = lpProjOn d.κ R_low seq_n q + lpProjOn d.κ F_low seq_n q +
      lpIncl d.κ i (seq_n i) q + lpProjOn d.κ {r | d.wo.lt i r} seq_n q
    rcases @lt_trichotomy ℕ d.wo q i with hlt | rfl | hgt
    · rw [lpIncl_apply_ne d.κ (@ne_of_lt ℕ d.wo.toPreorder _ _ hlt),
        lpProjOn_apply_notMem d.κ (V := {r | d.wo.lt i r}) (@not_lt_of_gt ℕ d.wo.toPreorder _ _ hlt),
        add_zero, add_zero]
      by_cases hqR : q ∈ R_low
      · have hqF : q ∉ F_low := fun h => Set.disjoint_left.1 hR'_disj hqR.1 h.1
        rw [lpProjOn_apply_mem d.κ hqR, lpProjOn_apply_notMem d.κ hqF, add_zero]
      · rw [lpProjOn_apply_notMem d.κ hqR, zero_add]
        by_cases hqF : q ∈ F_low
        · exact (lpProjOn_apply_mem d.κ hqF seq_n).symm
        · rw [lpProjOn_apply_notMem d.κ hqF]
          change ((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x q) = 0
          by_cases hqV : q ∈ V
          · have hqtrue : d.κ q = true := by
              cases hκ : d.κ q with
              | true => rfl
              | false =>
                rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ hκ) with hR | hF
                · exact absurd ⟨⟨hR, hqV⟩, hlt⟩ hqR
                · exact absurd ⟨⟨hF, hqV⟩, hlt⟩ hqF
            rw [hIH q hqV hlt hqtrue _ hmem_n, smul_zero]
          · rw [hL_supp _ hmem_n q hqV, smul_zero]
    · rw [lpProjOn_apply_notMem d.κ (show q ∉ R_low from fun h => @lt_irrefl ℕ d.wo.toPreorder q h.2),
        lpProjOn_apply_notMem d.κ (show q ∉ F_low from fun h => @lt_irrefl ℕ d.wo.toPreorder q h.2),
        lpIncl_apply_self,
        lpProjOn_apply_notMem d.κ (V := {r | d.wo.lt q r}) (@lt_irrefl ℕ d.wo.toPreorder q),
        zero_add, zero_add, add_zero]
    · rw [lpProjOn_apply_notMem d.κ (show q ∉ R_low from fun h =>
            @not_lt_of_gt ℕ d.wo.toPreorder _ _ hgt h.2),
        lpProjOn_apply_notMem d.κ (show q ∉ F_low from fun h =>
            @not_lt_of_gt ℕ d.wo.toPreorder _ _ hgt h.2),
        lpIncl_apply_ne d.κ (@ne_of_gt ℕ d.wo.toPreorder _ _ hgt),
        lpProjOn_apply_mem d.κ (V := {r | d.wo.lt i r}) hgt, zero_add, zero_add, zero_add]
  have hcoord_eq : ∀ k, ‖seq_n k‖ = ‖(T' ^ d.m i n) x k‖ / ‖A ^ d.m i n‖ := fun k => by
    change ‖((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x k)‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hApos n).le),
      inv_mul_eq_div]
  have hpart1 : ‖lpProjOn d.κ R_low seq_n‖ ≤ C_R := by
    have hsub : R_low = R_low ∩ R' := (Set.inter_eq_left.2 fun _ h => h.1).symm
    have hproj : lpProjOn d.κ R_low seq_n = lpProjOn d.κ R_low (lpProjOn d.κ R' seq_n) := by
      rw [lpProjOn_lpProjOn_apply, ← hsub]
    rw [hproj]
    refine (norm_lpProjOn_apply_le d.κ R_low _).trans ?_
    change ‖lpProjOn d.κ R' (((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x))‖ ≤ C_R
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hApos n).le),
      inv_mul_eq_div, div_le_iff₀ (hApos n)]
    exact hCR n
  have hpart2 : ‖lpProjOn d.κ F_low seq_n‖ ≤ Real.sqrt ((ctx.k : ℝ) * (S4 ^ ctx.k * B_base) ^ 2) := by
    have hsq : ‖lpProjOn d.κ F_low seq_n‖ ^ 2 ≤ (ctx.k : ℝ) * (S4 ^ ctx.k * B_base) ^ 2 := by
      rw [norm_sq_eq_tsum, tsum_eq_sum (s := hFlow_fin.toFinset)]
      · calc ∑ k ∈ hFlow_fin.toFinset, ‖lpProjOn d.κ F_low seq_n k‖ ^ 2
            ≤ ∑ _k ∈ hFlow_fin.toFinset, (S4 ^ ctx.k * B_base) ^ 2 := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkFl : k ∈ F_low := hFlow_fin.mem_toFinset.1 hk
              have hkR : k ∉ R' := fun h => Set.disjoint_left.1 hR'_disj h hkFl.1
              rw [lpProjOn_apply_mem d.κ hkFl, hcoord_eq]
              have hbd := hind ctx.k le_rfl n hn 0 (by omega) k hkR (Or.inr (hht_lt k hkFl))
              rw [Nat.sub_zero] at hbd
              exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hApos n).le) hbd 2
          _ = (hFlow_fin.toFinset.card : ℝ) * (S4 ^ ctx.k * B_base) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (ctx.k : ℝ) * (S4 ^ ctx.k * B_base) ^ 2 :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 hFlow_card) (sq_nonneg _)
      · intro k hk
        rw [lpProjOn_apply_notMem d.κ (fun h => hk (hFlow_fin.mem_toFinset.2 h)), norm_zero,
          zero_pow two_ne_zero]
    calc ‖lpProjOn d.κ F_low seq_n‖ = Real.sqrt (‖lpProjOn d.κ F_low seq_n‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((ctx.k : ℝ) * (S4 ^ ctx.k * B_base) ^ 2) := Real.sqrt_le_sqrt hsq
  have hpart3 : ‖lpIncl d.κ i (seq_n i)‖ ≤ B_base := by
    rw [norm_lpIncl, hcoord_eq]
    simpa only [Nat.sub_zero] using hcoord_i n hn 0 (Nat.zero_le ctx.k)
  have hpart4 : ‖lpProjOn d.κ {q | d.wo.lt i q} seq_n‖ ≤ B_base := by
    change ‖lpProjOn d.κ {q | d.wo.lt i q} (((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x))‖ ≤ _
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hApos n).le),
      inv_mul_eq_div]
    simpa only [Nat.sub_zero] using htail_bd n hn 0 (Nat.zero_le ctx.k)
  rw [hsplit]
  calc ‖lpProjOn d.κ R_low seq_n + lpProjOn d.κ F_low seq_n + lpIncl d.κ i (seq_n i) +
          lpProjOn d.κ {q | d.wo.lt i q} seq_n‖
      ≤ ‖lpProjOn d.κ R_low seq_n + lpProjOn d.κ F_low seq_n + lpIncl d.κ i (seq_n i)‖ +
          ‖lpProjOn d.κ {q | d.wo.lt i q} seq_n‖ := norm_add_le _ _
    _ ≤ (‖lpProjOn d.κ R_low seq_n + lpProjOn d.κ F_low seq_n‖ + ‖lpIncl d.κ i (seq_n i)‖) +
          ‖lpProjOn d.κ {q | d.wo.lt i q} seq_n‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖lpProjOn d.κ R_low seq_n‖ + ‖lpProjOn d.κ F_low seq_n‖) + ‖lpIncl d.κ i (seq_n i)‖) +
          ‖lpProjOn d.κ {q | d.wo.lt i q} seq_n‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ R_bd := by dsimp only [R_bd]; linarith

end OmegaOrbitBound

end WFOmegaProof

end ISP
