import ISP.WFOmegaData
import ISP.WFFinBound

/-!
# Theorem 11.1 (`ω + k` case): `R'`-shift bound and `ζ`-cancellation estimates

Provides:
* `SR_subset_pow_le`: for any `R' ⊆ ctx.R` and `b ≥ 1`, `‖(P_{R'} T P_{R'})^b‖ ≤ w (b - 1)`;
* `omega_zeta_tail_le`, `omega_zeta_ratio_le`, `omega_zeta_ratio_psi_le`: `ζ`/`barRatioConst`
  cancellation estimates under `ctx.GoodOmega d`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFOmegaProof

open CountOp DistG57 CountReal WFFinProof

theorem SR_subset_pow_le {ctx : WFOmegaCtx} {d : WFBaseData} (hd : ctx.GoodOmega d)
    (hB : ∀ p, ‖d.diag p‖ ≤ 1) {R' : Set ℕ} (hR' : R' ⊆ ctx.R) {b : ℕ} (hb : 1 ≤ b) :
    ‖(lpProjOn d.κ R' ∘L d.op hB ∘L lpProjOn d.κ R') ^ b‖ ≤ hd.w (b - 1) := by
  classical
  have hκr : ∀ j, d.κ (ctx.r j) = false := fun j => hd.κ_eq ▸ ctx.κ_r j
  set SR := lpProjOn d.κ R' ∘L d.op hB ∘L lpProjOn d.κ R'
  have hSR_out : ∀ x q, q ∉ R' → SR x q = 0 := fun x q hq => lpProjOn_apply_notMem d.κ hq _
  have hSR_r : ∀ x j, ‖SR x (ctx.r j)‖ ≤ hd.w j * ‖x (ctx.r (j + 1))‖ := by
    intro x j
    by_cases hj : ctx.r j ∈ R'
    · change ‖lpProjOn d.κ R' (d.op hB (lpProjOn d.κ R' x)) (ctx.r j)‖ ≤ _
      rw [lpProjOn_apply_mem d.κ hj, wf_op_apply d hB hd.base]
      have hdiag : d.diag (ctx.r j) (lpProjOn d.κ R' x (ctx.r j)) = 0 := by
        apply (toComplex (hκr j)).injective
        rw [WFBaseData.diag, toComplex_diagOp (hκr j), map_zero]
      rw [hdiag, zero_add]
      have hts : (∑' p : ℕ, if d.ord.lt (ctx.r j) p then
          d.coup (ctx.r j) p (lpProjOn d.κ R' x p) else 0) =
          d.coup (ctx.r j) (ctx.r (j + 1)) (lpProjOn d.κ R' x (ctx.r (j + 1))) := by
        rw [tsum_eq_single (ctx.r (j + 1))]
        · have hlt : d.ord.lt (ctx.r j) (ctx.r (j + 1)) :=
            hd.ord_eq ▸ ctx.hr j (j + 1) (Nat.lt_succ_self j)
          rw [ite_eq_left hlt]
        · intro p hpne
          split_ifs
          · by_cases hpR : p ∈ R'
            · obtain ⟨l, rfl⟩ := hR' hpR
              have hnotG : ctx.r j ∉ ctx.G (ctx.r l) := by
                intro hG
                rcases (ctx.mem_G_of_mem_R_oneDim (ctx.κ_r l)).1 hG with h1 | ⟨_, hk, h2⟩
                · exact hpne h1
                · exact Set.disjoint_left.1 ctx.disjoint_R_F ⟨l, rfl⟩ ⟨⟨0, hk⟩, h2.symm⟩
              rw [hd.coup_zero_of_notMem _ _ hnotG, zero_apply]
            · rw [lpProjOn_apply_notMem d.κ hpR, map_zero]
          · rfl
      rw [hts, ← (toComplex (hκr j)).norm_map, ← blockAsC_eq_toComplex (hκr j), hd.coup_R_step j,
        blockAsC_eq_toComplex (hκr (j + 1)), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hd.w_pos j).le, (toComplex (hκr (j + 1))).norm_map]
      by_cases hj1 : ctx.r (j + 1) ∈ R'
      · rw [lpProjOn_apply_mem d.κ hj1]
      · rw [lpProjOn_apply_notMem d.κ hj1, norm_zero, mul_zero]
        exact mul_nonneg (hd.w_pos j).le (norm_nonneg _)
    · rw [hSR_out x _ hj, norm_zero]
      exact mul_nonneg (hd.w_pos j).le (norm_nonneg _)
  have hpow_coord : ∀ m x, (1 ≤ m → ∀ q ∉ R', (SR ^ m) x q = 0) ∧
      ∀ j, ‖(SR ^ m) x (ctx.r j)‖ ≤
        (∏ t ∈ Finset.range m, hd.w (j + t)) * ‖x (ctx.r (j + m))‖ := by
    intro m
    induction m with
    | zero =>
      intro x
      exact ⟨fun h => absurd h (by omega), fun j => by
        rw [pow_zero, one_apply_eq_self, Finset.prod_range_zero, one_mul, Nat.add_zero]⟩
    | succ m ih =>
      intro x
      refine ⟨fun _ q hq => by rw [pow_succ', mul_apply_eq_comp]; exact hSR_out _ q hq, fun j => ?_⟩
      rw [pow_succ', mul_apply_eq_comp]
      have hidx : j + 1 + m = j + (m + 1) := by omega
      have hprod : ∏ t ∈ Finset.range m, hd.w (j + 1 + t) =
          ∏ t ∈ Finset.range m, hd.w (j + (t + 1)) :=
        Finset.prod_congr rfl fun t _ => by congr 1; omega
      calc ‖SR ((SR ^ m) x) (ctx.r j)‖ ≤ hd.w j * ‖(SR ^ m) x (ctx.r (j + 1))‖ := hSR_r _ j
        _ ≤ hd.w j * ((∏ t ∈ Finset.range m, hd.w (j + 1 + t)) * ‖x (ctx.r (j + 1 + m))‖) :=
            mul_le_mul_of_nonneg_left ((ih x).2 (j + 1)) (hd.w_pos j).le
        _ = (∏ t ∈ Finset.range (m + 1), hd.w (j + t)) * ‖x (ctx.r (j + (m + 1)))‖ := by
            rw [Finset.prod_range_succ', hidx, hprod, Nat.add_zero j]; ring
  have hprod_le : ∀ j, ∏ t ∈ Finset.range b, hd.w (j + t) ≤ hd.w (b - 1) := fun j => by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel, Finset.prod_range_succ]
    have h1 : ∀ n, ∏ t ∈ Finset.range n, hd.w (j + t) ≤ 1 := fun n => by
      induction n with
      | zero => rw [Finset.prod_range_zero]
      | succ n ih =>
        rw [Finset.prod_range_succ]
        calc (∏ t ∈ Finset.range n, hd.w (j + t)) * hd.w (j + n) ≤ 1 * 1 :=
              mul_le_mul ih (hd.w_le_one _) (hd.w_pos _).le zero_le_one
          _ = 1 := one_mul 1
    calc (∏ t ∈ Finset.range m, hd.w (j + t)) * hd.w (j + m) ≤ 1 * hd.w m :=
          mul_le_mul (h1 m) (hd.w_anti (Nat.le_add_left m j)) (hd.w_pos _).le zero_le_one
      _ = hd.w m := one_mul _
  refine ContinuousLinearMap.opNorm_le_bound _ (hd.w_pos (b - 1)).le fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hd.w_pos (b - 1)).le (norm_nonneg x)),
    mul_pow, norm_sq_eq_tsum, norm_sq_eq_tsum]
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hsum_lhs : Summable fun q => ‖(SR ^ b) x q‖ ^ 2 := by
    have := (memℓp_gen_iff hp).mp (lp.memℓp ((SR ^ b) x)); simp only [h2] at this
    exact this.congr fun q => Real.rpow_two _
  have hsum_rhs : Summable fun q => ‖x q‖ ^ 2 := by
    have := (memℓp_gen_iff hp).mp (lp.memℓp x); simp only [h2] at this
    exact this.congr fun q => Real.rpow_two _
  refine le_of_tendsto hsum_lhs.hasSum.tendsto_sum_nat (Eventually.of_forall fun M => ?_)
  have hfilter : ∑ q ∈ Finset.range M, ‖(SR ^ b) x q‖ ^ 2 =
      ∑ q ∈ (Finset.range M).filter (· ∈ R'), ‖(SR ^ b) x q‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hqR
    · rfl
    · rw [(hpow_coord b x).1 hb q hqR, norm_zero, zero_pow two_ne_zero]
  let gR : ℕ → ℕ := fun q => if h : ∃ j, q = ctx.r j then ctx.r (Classical.choose h + b) else q
  have hgR_inj : Set.InjOn gR ((Finset.range M).filter (· ∈ R') : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨j₁, rfl⟩ := hR' (Finset.mem_filter.1 hq₁).2
    obtain ⟨j₂, rfl⟩ := hR' (Finset.mem_filter.1 hq₂).2
    have h1 : ∃ j, ctx.r j₁ = ctx.r j := ⟨j₁, rfl⟩
    have h2 : ∃ j, ctx.r j₂ = ctx.r j := ⟨j₂, rfl⟩
    dsimp only [gR] at heq
    rw [dite_eq_left h1, dite_eq_left h2] at heq
    have hc1 : Classical.choose h1 = j₁ := (ctx.r_injective (Classical.choose_spec h1)).symm
    have hc2 : Classical.choose h2 = j₂ := (ctx.r_injective (Classical.choose_spec h2)).symm
    rw [hc1, hc2] at heq
    exact congrArg ctx.r (by have := ctx.r_injective heq; omega)
  rw [hfilter]
  calc ∑ q ∈ (Finset.range M).filter (· ∈ R'), ‖(SR ^ b) x q‖ ^ 2
      ≤ ∑ q ∈ (Finset.range M).filter (· ∈ R'), (hd.w (b - 1)) ^ 2 * ‖x (gR q)‖ ^ 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨j, rfl⟩ := hR' (Finset.mem_filter.1 hq).2
        have h1 : ∃ l, ctx.r j = ctx.r l := ⟨j, rfl⟩
        have hc1 : Classical.choose h1 = j := (ctx.r_injective (Classical.choose_spec h1)).symm
        have hgeq : gR (ctx.r j) = ctx.r (j + b) := by
          dsimp only [gR]; rw [dite_eq_left h1, hc1]
        rw [hgeq, ← mul_pow]
        have hbd : ‖(SR ^ b) x (ctx.r j)‖ ≤ hd.w (b - 1) * ‖x (ctx.r (j + b))‖ :=
          ((hpow_coord b x).2 j).trans (mul_le_mul_of_nonneg_right (hprod_le j) (norm_nonneg _))
        exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    _ = (hd.w (b - 1)) ^ 2 * ∑ q ∈ (Finset.range M).filter (· ∈ R'), ‖x (gR q)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (hd.w (b - 1)) ^ 2 * ∑ q ∈ ((Finset.range M).filter (· ∈ R')).image gR, ‖x q‖ ^ 2 := by
        rw [Finset.sum_image (f := fun q => ‖x q‖ ^ 2) hgR_inj]
    _ ≤ (hd.w (b - 1)) ^ 2 * ∑' q, ‖x q‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hsum_rhs.sum_le_tsum _ fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem omega_zeta_tail_le {ctx : WFOmegaCtx} {d : WFBaseData} (hd : ctx.GoodOmega d)
    {i : ℕ} (hi : d.κ i = true) (t : ℕ) :
    ((t : ℝ) + 1) ^ (t + 2) * d.ζ i t ≤ (2 ^ t : ℝ)⁻¹ * ‖((d.β i : ℂ) • d.B i) ^ t‖ := by
  have hζ := (hd.zeta_bd i hi t).1
  have hζ0 : 0 < d.ζ i t := (gb_zeta d hd.base i hi).2 t
  have hpow : ((t : ℝ) + 1) ^ (t + 2) * d.ζ i t * 2 ^ t ≤ ‖((d.β i : ℂ) • d.B i) ^ t‖ := by
    calc ((t : ℝ) + 1) ^ (t + 2) * d.ζ i t * 2 ^ t
        = d.ζ i t * 2 ^ t * ((t : ℝ) + 1) ^ (t + 2) := by ring
      _ ≤ d.ζ i t * 2 ^ t * ((t : ℝ) + 2) ^ (t + 3) :=
          mul_le_mul_of_nonneg_left (succ_pow_add_two_le t) (by positivity)
      _ ≤ ‖((d.β i : ℂ) • d.B i) ^ t‖ := hζ
  rw [← one_div, one_div_mul_eq_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) t)]
  exact hpow

theorem omega_zeta_ratio_le {ctx : WFOmegaCtx} {d : WFBaseData} (hd : ctx.GoodOmega d)
    {i : ℕ} (hi : d.κ i = true) {s r : ℕ} (hr : r ≤ 2 * s + 2 * ctx.k + 3) :
    ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r ≤
      (2 ^ s : ℝ)⁻¹ := by
  have hζ := (hd.zeta_bd i hi s).2 0 (Or.inl rfl)
  have hζ0 : 0 < d.ζ i s := (gb_zeta d hd.base i hi).2 s
  have hCr : ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r ≤
      barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * s + 2 * ctx.k + 3) :=
    ratioConst_le_barRatioConst _ _ hr
  have hpow : ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r *
      2 ^ s ≤ 1 := by
    calc ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r * 2 ^ s
        = (d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r) * (1 + 0) * 2 ^ s *
            ((s : ℝ) + 1) ^ (s + 1) := by ring
      _ ≤ (d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * s + 2 * ctx.k + 3)) *
            (1 + 0) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCr hζ0.le) (by norm_num))
            (by positivity)) (succ_pow_add_one_le s) (by positivity)
            (mul_nonneg (mul_nonneg (mul_nonneg hζ0.le (barRatioConst_nonneg_wf d hd.base hi _))
              (by norm_num)) (by positivity))
      _ = d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * s + 2 * ctx.k + 3) *
            (1 + 0) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) := by ring
      _ ≤ 1 := hζ
  rw [← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)]
  exact hpow

theorem omega_zeta_ratio_psi_le {ctx : WFOmegaCtx} {d : WFBaseData} (hd : ctx.GoodOmega d)
    {i : ℕ} (hi : d.κ i = true) {s n : ℕ} (hn : 2 ≤ n) (hms : d.m i n ≤ s + 2) :
    ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s *
      ‖d.ψ i n 1‖ ≤ (2 ^ s : ℝ)⁻¹ := by
  have hζ := (hd.zeta_bd i hi s).2 ‖d.ψ i n 1‖ (Or.inr ⟨n, hn, hms, rfl⟩)
  have hζ0 : 0 < d.ζ i s := (gb_zeta d hd.base i hi).2 s
  have hC0 : 0 ≤ barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * s + 2 * ctx.k + 3) :=
    barRatioConst_nonneg_wf d hd.base hi _
  have hCr : ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s ≤
      barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * s + 2 * ctx.k + 3) :=
    ratioConst_le_barRatioConst _ _ (by omega)
  have hpow : ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s *
      ‖d.ψ i n 1‖ * 2 ^ s ≤ 1 := by
    calc ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s *
            ‖d.ψ i n 1‖ * 2 ^ s
        = (d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s * ‖d.ψ i n 1‖) * 2 ^ s *
            ((s : ℝ) + 1) ^ (s + 1) := by ring
      _ ≤ (d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * s + 2 * ctx.k + 3) *
            (1 + ‖d.ψ i n 1‖)) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (succ_pow_add_one_le s) (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hCr hζ0.le) (by linarith)
            (norm_nonneg _) (mul_nonneg hζ0.le hC0)
      _ = d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * s + 2 * ctx.k + 3) *
            (1 + ‖d.ψ i n 1‖) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) := by ring
      _ ≤ 1 := hζ
  rw [← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)]
  exact hpow

end WFOmegaProof

end ISP
