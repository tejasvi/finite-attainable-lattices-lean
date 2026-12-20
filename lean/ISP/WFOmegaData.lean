import ISP.WFOmegaBlocks

/-!
# Theorem 11.1 (`ω + k` case): construction of `WFBaseData` satisfying `GoodOmega`

Given `ctx : WFOmegaCtx` and `hDualSup : stmt_tv_dual_supply`, constructs `d : WFBaseData` with
`∀ p, ‖d.diag p‖ ≤ 1` and `Nonempty (ctx.GoodOmega d)` (`main.tex` l.2017–2046):
* universal coupling scale `coupScale q p > 0` enforcing `(eq:wf2)`;
* positive weights `χ j` (for `f 0 → r j` in case `(C2)`) and antitone `w = runMin w₀` (for
  `r (j + 1) → r j`) satisfying (iii) (`w_le_χ`, `w_pow_A`, `w_pow_ratio`, `w_sq`);
* power bound `‖(lpProjOn R ∘ d.op ∘ lpProjOn R) ^ b‖ ≤ w (b - 1)` for `b ≥ 1`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter

namespace WFOmegaProof

open CountOp DistG57 CountReal WFFinProof

/-! ### Power bound for the weighted backward shift on `R` -/

section ShiftPow

theorem SR_pow_le_of_step (ctx : WFOmegaCtx) {d : WFBaseData} (hord : d.ord = ctx.ord)
    (hκ : d.κ = ctx.κ) (hGoodBase : d.GoodBase)
    (hcoup_notG : ∀ q p, q ∉ ctx.G p → d.coup q p = 0)
    {w : ℕ → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_anti : Antitone w) (hw_le_one : ∀ j, w j ≤ 1)
    (hcoup_R : ∀ j (x : BlockSp (d.κ (ctx.r (j + 1)))),
      blockAsC (d.κ (ctx.r j)) (d.coup (ctx.r j) (ctx.r (j + 1)) x) =
        (w j : ℂ) * blockAsC (d.κ (ctx.r (j + 1))) x)
    (hB' : ∀ p, ‖d.diag p‖ ≤ 1) {b : ℕ} (hb : 1 ≤ b) :
    ‖(lpProjOn d.κ ctx.R ∘L d.op hB' ∘L lpProjOn d.κ ctx.R) ^ b‖ ≤ w (b - 1) := by
  classical
  have hκr : ∀ j, d.κ (ctx.r j) = false := fun j => hκ ▸ ctx.κ_r j
  set SR := lpProjOn d.κ ctx.R ∘L d.op hB' ∘L lpProjOn d.κ ctx.R
  have hSR_out : ∀ x q, q ∉ ctx.R → SR x q = 0 := fun x q hq => lpProjOn_apply_notMem d.κ hq _
  have hSR_r : ∀ x j, toComplex (hκr j) (SR x (ctx.r j)) =
      (w j : ℂ) * toComplex (hκr (j + 1)) (x (ctx.r (j + 1))) := by
    intro x j
    change toComplex (hκr j) (lpProjOn d.κ ctx.R (d.op hB' (lpProjOn d.κ ctx.R x)) (ctx.r j)) = _
    rw [lpProjOn_apply_mem d.κ (show ctx.r j ∈ ctx.R from ⟨j, rfl⟩), wf_op_apply d hB' hGoodBase]
    have hdiag : d.diag (ctx.r j) (lpProjOn d.κ ctx.R x (ctx.r j)) = 0 := by
      apply (toComplex (hκr j)).injective
      rw [WFBaseData.diag, toComplex_diagOp (hκr j), map_zero]
    rw [hdiag, zero_add]
    have hts : (∑' p : ℕ, if d.ord.lt (ctx.r j) p then
        d.coup (ctx.r j) p (lpProjOn d.κ ctx.R x p) else 0) =
        d.coup (ctx.r j) (ctx.r (j + 1)) (x (ctx.r (j + 1))) := by
      rw [tsum_eq_single (ctx.r (j + 1))]
      · have hlt : d.ord.lt (ctx.r j) (ctx.r (j + 1)) :=
          hord ▸ ctx.hr j (j + 1) (Nat.lt_succ_self j)
        rw [ite_eq_left hlt, lpProjOn_apply_mem d.κ (show ctx.r (j + 1) ∈ ctx.R from ⟨j + 1, rfl⟩)]
      · intro p hpne
        split_ifs
        · by_cases hpR : p ∈ ctx.R
          · obtain ⟨l, rfl⟩ := hpR
            have hnotG : ctx.r j ∉ ctx.G (ctx.r l) := by
              intro hG
              rcases (ctx.mem_G_of_mem_R_oneDim (ctx.κ_r l)).1 hG with h1 | ⟨_, hk, h2⟩
              · exact hpne h1
              · exact Set.disjoint_left.1 ctx.disjoint_R_F ⟨l, rfl⟩ ⟨⟨0, hk⟩, h2.symm⟩
            rw [hcoup_notG _ _ hnotG, zero_apply]
          · rw [lpProjOn_apply_notMem d.κ hpR, map_zero]
        · rfl
    rw [hts, ← blockAsC_eq_toComplex (hκr j), hcoup_R j, blockAsC_eq_toComplex (hκr (j + 1))]
  have hpow_coord : ∀ m x, (1 ≤ m → ∀ q ∉ ctx.R, (SR ^ m) x q = 0) ∧
      ∀ j, ‖(SR ^ m) x (ctx.r j)‖ =
        (∏ t ∈ Finset.range m, w (j + t)) * ‖x (ctx.r (j + m))‖ := by
    intro m
    induction m with
    | zero =>
      intro x
      exact ⟨fun h => absurd h (by omega), fun j => by
        rw [pow_zero, one_apply_eq_self, Finset.prod_range_zero, one_mul, Nat.add_zero]⟩
    | succ m ih =>
      intro x
      refine ⟨fun _ q hq => by rw [pow_succ', mul_apply_eq_comp]; exact hSR_out _ q hq, fun j => ?_⟩
      rw [pow_succ', mul_apply_eq_comp, ← (toComplex (hκr j)).norm_map, hSR_r, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (hw_pos j).le, (toComplex (hκr (j + 1))).norm_map,
        (ih x).2 (j + 1), Finset.prod_range_succ']
      have hidx : j + 1 + m = j + (m + 1) := by omega
      have hprod : ∏ t ∈ Finset.range m, w (j + 1 + t) = ∏ t ∈ Finset.range m, w (j + (t + 1)) :=
        Finset.prod_congr rfl fun t _ => by congr 1; omega
      rw [hidx, hprod, Nat.add_zero j]
      ring
  have hprod_le : ∀ j, ∏ t ∈ Finset.range b, w (j + t) ≤ w (b - 1) := fun j => by
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel, Finset.prod_range_succ]
    have h1 : ∀ n, ∏ t ∈ Finset.range n, w (j + t) ≤ 1 := fun n => by
      induction n with
      | zero => rw [Finset.prod_range_zero]
      | succ n ih =>
        rw [Finset.prod_range_succ]
        calc (∏ t ∈ Finset.range n, w (j + t)) * w (j + n) ≤ 1 * 1 :=
              mul_le_mul ih (hw_le_one _) (hw_pos _).le zero_le_one
          _ = 1 := one_mul 1
    have h2 : w (j + m) ≤ w m := hw_anti (Nat.le_add_left m j)
    calc (∏ t ∈ Finset.range m, w (j + t)) * w (j + m) ≤ 1 * w m :=
          mul_le_mul (h1 m) h2 (hw_pos _).le zero_le_one
      _ = w m := one_mul _
  refine ContinuousLinearMap.opNorm_le_bound _ (hw_pos (b - 1)).le fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hw_pos (b - 1)).le (norm_nonneg x)),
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
      ∑ q ∈ (Finset.range M).filter (· ∈ ctx.R), ‖(SR ^ b) x q‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hqR
    · rfl
    · rw [(hpow_coord b x).1 hb q hqR, norm_zero, zero_pow two_ne_zero]
  let gR : ℕ → ℕ := fun q => if h : ∃ j, q = ctx.r j then ctx.r (Classical.choose h + b) else q
  have hgR_inj : Set.InjOn gR ((Finset.range M).filter (· ∈ ctx.R) : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨j₁, rfl⟩ := (Finset.mem_filter.1 hq₁).2
    obtain ⟨j₂, rfl⟩ := (Finset.mem_filter.1 hq₂).2
    have h1 : ∃ j, ctx.r j₁ = ctx.r j := ⟨j₁, rfl⟩
    have h2 : ∃ j, ctx.r j₂ = ctx.r j := ⟨j₂, rfl⟩
    dsimp only [gR] at heq
    rw [dite_eq_left h1, dite_eq_left h2] at heq
    have hc1 : Classical.choose h1 = j₁ := (ctx.r_injective (Classical.choose_spec h1)).symm
    have hc2 : Classical.choose h2 = j₂ := (ctx.r_injective (Classical.choose_spec h2)).symm
    rw [hc1, hc2] at heq
    have := ctx.r_injective heq
    exact congrArg ctx.r (by omega)
  rw [hfilter]
  calc ∑ q ∈ (Finset.range M).filter (· ∈ ctx.R), ‖(SR ^ b) x q‖ ^ 2
      ≤ ∑ q ∈ (Finset.range M).filter (· ∈ ctx.R), (w (b - 1)) ^ 2 * ‖x (gR q)‖ ^ 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨j, rfl⟩ := (Finset.mem_filter.1 hq).2
        have h1 : ∃ l, ctx.r j = ctx.r l := ⟨j, rfl⟩
        have hc1 : Classical.choose h1 = j := (ctx.r_injective (Classical.choose_spec h1)).symm
        have hgeq : gR (ctx.r j) = ctx.r (j + b) := by
          dsimp only [gR]; rw [dite_eq_left h1, hc1]
        rw [hgeq, (hpow_coord b x).2 j, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => (hw_pos _).le) (hprod_le j) 2)
          (sq_nonneg _)
    _ = (w (b - 1)) ^ 2 * ∑ q ∈ (Finset.range M).filter (· ∈ ctx.R), ‖x (gR q)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (w (b - 1)) ^ 2 * ∑ q ∈ ((Finset.range M).filter (· ∈ ctx.R)).image gR, ‖x q‖ ^ 2 := by
        rw [Finset.sum_image (f := fun q => ‖x q‖ ^ 2) hgR_inj]
    _ ≤ (w (b - 1)) ^ 2 * ∑' q, ‖x q‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hsum_rhs.sum_le_tsum _ fun _ _ => sq_nonneg _) (sq_nonneg _)

end ShiftPow

/-! ### Existence of `WFBaseData` satisfying `ctx.GoodOmega` -/

section BuildData

/-- Existence of `WFBaseData` satisfying `ctx.GoodOmega` from `stmt_tv_dual_supply`. -/
theorem exists_goodOmega (ctx : WFOmegaCtx) (hDualSup : stmt_tv_dual_supply) :
    ∃ d : WFBaseData, (∀ p, ‖d.diag p‖ ≤ 1) ∧ Nonempty (ctx.GoodOmega d) := by
  classical
  let blk : ℕ → WFBlockChoice := fun p => (buildBlocks ctx hDualSup p).1
  have hblk : ∀ p, WFBlockValid ctx p (fun i _ => blk i) (blk p) :=
    buildBlocks_valid ctx hDualSup
  have hζ_pos : ∀ p s, 0 < (blk p).ζ s := fun p => (hblk p).2.2.2.2.2.2.2.2.1
  let invZ : ℕ → ℝ := fun p =>
    ∑ i ∈ Finset.range p, if ctx.wo.lt i p ∧ ctx.κ i = true then ((blk i).ζ (4 * (p + 1)))⁻¹ else 0
  have hinvZ_nn : ∀ p, 0 ≤ invZ p := fun p => Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact inv_nonneg.2 (hζ_pos i _).le
    · exact le_rfl
  let coupScale : ℕ → ℕ → ℝ := fun q p =>
    ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * (1 / (1 + invZ p))
  have hcS_pos : ∀ q p, 0 < coupScale q p := fun q p => by
    have : 0 ≤ invZ p := hinvZ_nn p
    positivity
  have hcS_le1 : ∀ q p, coupScale q p ≤ ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) :=
    fun q p => by
      have h1 : 1 / (1 + invZ p) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [hinvZ_nn p]) (by linarith [hinvZ_nn p])
      calc coupScale q p ≤ ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := mul_one _
  have hcS_le2 : ∀ q p i, ctx.wo.lt i p → ctx.κ i = true → i < p →
      coupScale q p ≤ ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * (blk i).ζ (4 * (p + 1)) := by
    intro q p i hip hiκ ilt
    have hterm : ((blk i).ζ (4 * (p + 1)))⁻¹ ≤ invZ p := by
      have h1 := Finset.single_le_sum
        (f := fun j => if ctx.wo.lt j p ∧ ctx.κ j = true then ((blk j).ζ (4 * (p + 1)))⁻¹ else 0)
        (fun j _ => by
          split_ifs
          · exact inv_nonneg.2 (hζ_pos j _).le
          · exact le_rfl)
        (Finset.mem_range.2 ilt)
      rwa [ite_eq_left ⟨hip, hiκ⟩] at h1
    have hζp : 0 < (blk i).ζ (4 * (p + 1)) := hζ_pos i _
    have hrec : 1 / (1 + invZ p) ≤ (blk i).ζ (4 * (p + 1)) := by
      rw [div_le_iff₀ (by linarith [hinvZ_nn p])]
      have hmul : ((blk i).ζ (4 * (p + 1)))⁻¹ * (blk i).ζ (4 * (p + 1)) = 1 :=
        inv_mul_cancel₀ hζp.ne'
      nlinarith
    exact mul_le_mul_of_nonneg_left hrec (by positivity)
  let χ : ℕ → ℝ := fun j => if hk : 0 < ctx.k then coupScale (ctx.r j) (ctx.f ⟨0, hk⟩) else 1
  have hχ_pos : ∀ j, 0 < χ j := fun j => by
    dsimp only [χ]
    split_ifs with hk
    · exact hcS_pos _ _
    · exact zero_lt_one
  have hKφ : ∀ q b : ℕ, ∃ K : ℕ, ∀ n, K ≤ n → b + ctx.k + 3 < (blk q).m n := fun q b =>
    eventually_atTop.1 ((hblk q).2.2.2.1.1.eventually (eventually_gt_atTop (b + ctx.k + 3)))
  choose Kφ hKφ using hKφ
  let Mφ : ℕ → ℕ → ℝ := fun q b => ∑ n ∈ Finset.range (Kφ q b), ‖(blk q).φ n 1‖
  have hMφ_nn : ∀ q b, 0 ≤ Mφ q b := fun q b => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMφ_ge : ∀ q b n, (blk q).m n ≤ b + ctx.k + 3 → ‖(blk q).φ n 1‖ ≤ Mφ q b := fun q b n hmn =>
    Finset.single_le_sum (f := fun j => ‖(blk q).φ j 1‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by by_contra h; exact absurd (hKφ q b n (not_lt.1 h)) (not_lt.2 hmn)))
  have hApos : ∀ q b, 0 < ‖(((blk q).β : ℂ) • (blk q).B) ^ b‖ := fun q b => by
    have hζb := ((hblk q).2.2.2.2.2.2.2.2.2.1 b).1
    have hζ0 := hζ_pos q b
    have hpos : 0 < (blk q).ζ b * 2 ^ b * ((b : ℝ) + 2) ^ (b + 3) := by positivity
    exact lt_of_lt_of_le hpos hζb
  let barC : ℕ → ℕ → ℝ := fun q b =>
    barRatioConst (((blk q).β : ℂ) • (blk q).B) (blk q).m (2 * b + ctx.k + 2)
  let qDen : ℕ → ℕ → ℝ := fun q b =>
    (2 : ℝ) ^ b * (‖(((blk q).β : ℂ) • (blk q).B) ^ b‖)⁻¹ +
      (2 : ℝ) ^ b * (1 + max 0 (barC q b)) * (1 + Mφ q b)
  have hqDen_nn : ∀ q b, 0 ≤ qDen q b := fun q b => by
    have h1 := hApos q b
    have h2 : 0 ≤ 1 + max 0 (barC q b) := by linarith [le_max_left (0 : ℝ) (barC q b)]
    have h3 := hMφ_nn q b
    dsimp only [qDen]; positivity
  let w₀ : ℕ → ℝ := fun j =>
    min (min (((4 : ℝ)⁻¹) ^ (j + 1)) (coupScale (ctx.r j) (ctx.r (j + 1))))
      (min (χ j / ((j : ℝ) + 1)) (1 / (1 + ∑ q ∈ Finset.range (j + 1), qDen q (j + 1))))
  have hw₀_pos : ∀ j, 0 < w₀ j := fun j => by
    have hsum : 0 ≤ ∑ q ∈ Finset.range (j + 1), qDen q (j + 1) :=
      Finset.sum_nonneg fun q _ => hqDen_nn q (j + 1)
    have h1 : 0 < χ j := hχ_pos j
    have h2 : 0 < coupScale (ctx.r j) (ctx.r (j + 1)) := hcS_pos _ _
    exact lt_min (lt_min (by positivity) h2)
      (lt_min (div_pos h1 (by positivity)) (div_pos zero_lt_one (by linarith)))
  let w : ℕ → ℝ := runMin w₀
  have hw_pos : ∀ j, 0 < w j := runMin_pos hw₀_pos
  have hw_anti : Antitone w := runMin_antitone w₀
  have hw_le_four : ∀ j, w j ≤ ((4 : ℝ)⁻¹) ^ (j + 1) := fun j =>
    (runMin_le w₀ j).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw_le_one : ∀ j, w j ≤ 1 := fun j =>
    (hw_le_four j).trans (pow_le_one₀ (by positivity) (by norm_num))
  have hw_le_cS : ∀ j, w j ≤ coupScale (ctx.r j) (ctx.r (j + 1)) := fun j =>
    (runMin_le w₀ j).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hw_le_χ : ∀ j, w j ≤ χ j / ((j : ℝ) + 1) := fun j =>
    (runMin_le w₀ j).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw_le_qDen : ∀ q b, q + 1 ≤ b → w (b - 1) * qDen q b ≤ 1 := by
    intro q b hqb
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have h1 : w j ≤ 1 / (1 + ∑ q' ∈ Finset.range (j + 1), qDen q' (j + 1)) :=
      (runMin_le w₀ j).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsum_nn : 0 ≤ ∑ q' ∈ Finset.range (j + 1), qDen q' (j + 1) :=
      Finset.sum_nonneg fun q' _ => hqDen_nn q' (j + 1)
    have hq_le : qDen q (j + 1) ≤ 1 + ∑ q' ∈ Finset.range (j + 1), qDen q' (j + 1) := by
      have := Finset.single_le_sum (fun q' _ => hqDen_nn q' (j + 1))
        (Finset.mem_range.2 (by omega : q < j + 1))
      linarith
    have hmul : w j * (1 + ∑ q' ∈ Finset.range (j + 1), qDen q' (j + 1)) ≤ 1 :=
      (le_div_iff₀ (by linarith)).1 h1
    exact (mul_le_mul_of_nonneg_left hq_le (hw_pos j).le).trans hmul
  have h_eq_true : ∀ {b : Bool}, b ≠ false → b = true := fun {b} h => by
    cases b
    · exact absurd rfl h
    · rfl
  let coup : ∀ q p : ℕ, BlockSp (ctx.κ p) →L[ℂ] BlockSp (ctx.κ q) := fun q p =>
    if _ : q ∈ ctx.G p then
      if hq : ctx.κ q = false then
        if hp : ctx.κ p = false then
          if hR : ∃ j, q = ctx.r j ∧ p = ctx.r (j + 1) then
            scalarCoup hq hp (w (Classical.choose hR))
          else if hC2 : ctx.IsC2 ∧ ∃ (hk : 0 < ctx.k) (j : ℕ), q = ctx.r j ∧ p = ctx.f ⟨0, hk⟩ then
            scalarCoup hq hp (χ (Classical.choose hC2.2.choose_spec))
          else scalarCoup hq hp (coupScale q p)
        else
          falseTrueCoup hq (h_eq_true hp)
            (coupScale q p / (1 + ‖(blk p).v‖)) (blk p).v
      else
        if hp : ctx.κ p = false then
          trueFalseCoup (h_eq_true hq) hp
            (coupScale q p / (1 + ‖(blk q).u‖)) (blk q).u
        else
          trueTrueCoup (h_eq_true hq) (h_eq_true hp)
            (coupScale q p / (1 + ‖(blk q).u‖)) (blk q).u
    else 0
  let d : WFBaseData :=
    { ord := ctx.ord
      wo := ctx.wo
      κ := ctx.κ
      B := fun p => (blk p).B
      β := fun p => (blk p).β
      u := fun p => (blk p).u
      m := fun p => (blk p).m
      ψ := fun p => (blk p).ψ
      coup := coup
      ζ := fun p => (blk p).ζ }
  have hB : ∀ p, ‖d.diag p‖ ≤ 1 := fun p => by
    have haux : ∀ (b : Bool) (A : ell2 →L[ℂ] ell2), (b = true → ‖A‖ ≤ 1) → ‖diagOp b A‖ ≤ 1
      | false, _, _ => by change ‖(0 : ℂ →L[ℂ] ℂ)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
      | true, _, h => h rfl
    refine haux (ctx.κ p) (((blk p).β : ℂ) • (blk p).B) fun _ => ?_
    have h1 := ((hblk p).2.2.2.2.2.2.2.2.2.2 1 le_rfl).1
    rw [pow_one, mul_one] at h1
    exact h1.trans (pow_le_one₀ (by positivity) (by norm_num))
  have hcoup_norm : ∀ q p, ‖coup q p‖ ≤ coupScale q p := by
    intro q p
    have hcS0 : 0 ≤ coupScale q p := (hcS_pos q p).le
    dsimp only [coup]
    by_cases hG : q ∈ ctx.G p
    · rw [dite_eq_left hG]
      by_cases hq : ctx.κ q = false
      · rw [dite_eq_left hq]
        by_cases hp : ctx.κ p = false
        · rw [dite_eq_left hp]
          split_ifs with hR hC2
          · refine (norm_scalarCoup hq hp (hw_pos _).le).trans ?_
            obtain ⟨h1, h2⟩ := Classical.choose_spec hR
            have h := hw_le_cS (Classical.choose hR)
            rwa [← h1, ← h2] at h
          · refine (norm_scalarCoup hq hp (hχ_pos _).le).trans ?_
            obtain ⟨h1, h2⟩ := Classical.choose_spec hC2.2.choose_spec
            have h : χ (Classical.choose hC2.2.choose_spec) = coupScale q p := by
              dsimp only [χ]; rw [dite_eq_left hC2.2.choose, ← h1, ← h2]
            exact le_of_eq h
          · exact norm_scalarCoup hq hp hcS0
        · rw [dite_eq_right hp]
          refine (norm_falseTrueCoup hq (h_eq_true hp) (div_nonneg hcS0 (by positivity))
            (blk p).v).trans ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (blk p).v]
      · rw [dite_eq_right hq]
        by_cases hp : ctx.κ p = false
        · rw [dite_eq_left hp]
          refine (norm_trueFalseCoup (h_eq_true hq) hp (div_nonneg hcS0 (by positivity))
            (blk q).u).trans ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (blk q).u]
        · rw [dite_eq_right hp]
          refine (norm_trueTrueCoup (h_eq_true hq) (h_eq_true hp)
            (div_nonneg hcS0 (by positivity)) (blk q).u).trans ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg (blk q).u]
    · rw [dite_eq_right hG, norm_zero]; exact hcS0
  have hGoodBase : d.GoodBase := by
    refine ⟨ctx.wo_wf, fun _ _ h => ctx.wo_extends h,
      fun p _ => ⟨(hblk p).1, (hblk p).2.1, (hblk p).2.2.1, (hblk p).2.2.2.1,
        (hblk p).2.2.2.2.2.1, (hblk p).2.2.2.2.2.2.1⟩,
      fun q p _ hq => ?_,
      fun i _ => ⟨(hblk i).2.2.2.2.2.2.2.1, (hblk i).2.2.2.2.2.2.2.2.1⟩,
      fun p _ e he => ⟨((hblk p).2.2.2.2.2.2.2.2.2.2 e he).1,
        fun i hip hiκ hie => ((hblk p).2.2.2.2.2.2.2.2.2.2 e he).2 i hip hiκ hie⟩,
      fun q p _ => ⟨(hcoup_norm q p).trans (hcS_le1 q p),
        fun i hip hiκ ilt => (hcoup_norm q p).trans (hcS_le2 q p i hip hiκ ilt)⟩⟩
    change ctx.κ q = true at hq
    dsimp only [d, coup]
    have hqnf : ¬ ctx.κ q = false := by rw [hq]; exact Bool.noConfusion
    by_cases hG : q ∈ ctx.G p
    · rw [dite_eq_left hG, dite_eq_right hqnf]
      by_cases hp : ctx.κ p = false
      · rw [dite_eq_left hp]
        refine ⟨((coupScale q p / (1 + ‖(blk q).u‖) : ℝ) : ℂ) •
          (toComplex hp).toContinuousLinearEquiv.toContinuousLinearMap, fun x => ?_⟩
        rw [blockAsEll2_eq_toEll2 hq]
        change toEll2 hq (((coupScale q p / (1 + ‖(blk q).u‖) : ℝ) : ℂ) •
          (toEll2 hq).symm (toComplex hp x • (blk q).u)) = _
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]; rfl
      · rw [dite_eq_right hp]
        refine ⟨((coupScale q p / (1 + ‖(blk q).u‖) : ℝ) : ℂ) •
          (innerSL ℂ (lp.single 2 (0 : ℕ) (1 : ℂ)) ∘L
            (toEll2 (h_eq_true hp)).toContinuousLinearEquiv.toContinuousLinearMap),
          fun x => ?_⟩
        rw [blockAsEll2_eq_toEll2 hq]
        change toEll2 hq (((coupScale q p / (1 + ‖(blk q).u‖) : ℝ) : ℂ) •
          (toEll2 hq).symm (⟪lp.single 2 (0 : ℕ) (1 : ℂ),
            toEll2 (h_eq_true hp) x⟫_ℂ • (blk q).u)) = _
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]; rfl
    · rw [dite_eq_right hG]
      exact ⟨0, fun x => by rw [zero_apply, blockAsEll2_eq_toEll2 hq, map_zero, zero_apply, zero_smul]⟩
  have hcoup_notG : ∀ q p, q ∉ ctx.G p → d.coup q p = 0 := fun q p hnot => by
    dsimp only [d, coup]; rw [dite_eq_right hnot]
  have hcoup_R : ∀ j (x : BlockSp (d.κ (ctx.r (j + 1)))),
      blockAsC (d.κ (ctx.r j)) (d.coup (ctx.r j) (ctx.r (j + 1)) x) =
        (w j : ℂ) * blockAsC (d.κ (ctx.r (j + 1))) x := by
    intro j x
    have hG : ctx.r j ∈ ctx.G (ctx.r (j + 1)) := by rw [ctx.G_r_succ]; exact Or.inl rfl
    have hR : ∃ l, ctx.r j = ctx.r l ∧ ctx.r (j + 1) = ctx.r (l + 1) := ⟨j, rfl, rfl⟩
    have hc : Classical.choose hR = j := (ctx.r_injective (Classical.choose_spec hR).1).symm
    dsimp only [d, coup]
    rw [dite_eq_left hG, dite_eq_left (ctx.κ_r j), dite_eq_left (ctx.κ_r (j + 1)), dite_eq_left hR,
      hc, blockAsC_eq_toComplex (ctx.κ_r j), blockAsC_eq_toComplex (ctx.κ_r (j + 1))]
    change toComplex (ctx.κ_r j) ((w j : ℂ) • (toComplex (ctx.κ_r j)).symm
      (toComplex (ctx.κ_r (j + 1)) x)) = _
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul]
  have hcoup_f0 : ctx.IsC2 → ∀ (hk : 0 < ctx.k) (j : ℕ) (x : BlockSp (d.κ (ctx.f ⟨0, hk⟩))),
      blockAsC (d.κ (ctx.r j)) (d.coup (ctx.r j) (ctx.f ⟨0, hk⟩) x) =
        (χ j : ℂ) * blockAsC (d.κ (ctx.f ⟨0, hk⟩)) x := by
    intro hc2 hk j x
    have hG : ctx.r j ∈ ctx.G (ctx.f ⟨0, hk⟩) := by
      rw [ctx.G_f_zero hk, ite_eq_left hc2]; exact Or.inr ⟨j, rfl⟩
    have hR : ¬ ∃ l, ctx.r j = ctx.r l ∧ ctx.f ⟨0, hk⟩ = ctx.r (l + 1) := fun ⟨l, _, h2⟩ =>
      Set.disjoint_left.1 ctx.disjoint_R_F ⟨l + 1, h2.symm⟩ ⟨⟨0, hk⟩, rfl⟩
    have hC2 : ctx.IsC2 ∧ ∃ (hk' : 0 < ctx.k) (l : ℕ),
        ctx.r j = ctx.r l ∧ ctx.f ⟨0, hk⟩ = ctx.f ⟨0, hk'⟩ := ⟨hc2, hk, j, rfl, rfl⟩
    have hc : Classical.choose hC2.2.choose_spec = j :=
      (ctx.r_injective (Classical.choose_spec hC2.2.choose_spec).1).symm
    dsimp only [d, coup]
    rw [dite_eq_left hG, dite_eq_left (ctx.κ_r j), dite_eq_left (ctx.κ_f ⟨0, hk⟩), dite_eq_right hR,
      dite_eq_left hC2, hc, blockAsC_eq_toComplex (ctx.κ_r j),
      blockAsC_eq_toComplex (ctx.κ_f ⟨0, hk⟩)]
    change toComplex (ctx.κ_r j) ((χ j : ℂ) • (toComplex (ctx.κ_r j)).symm
      (toComplex (ctx.κ_f ⟨0, hk⟩) x)) = _
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul]
  refine ⟨d, hB, ⟨⟨rfl, rfl, rfl, hGoodBase, fun p => (blk p).v, fun p => (blk p).φ,
    fun p _ => (hblk p).2.2.2.2.1, fun i _ => (hblk i).2.2.2.2.2.2.2.2.2.1,
    hcoup_notG, fun q p hG => ?_, fun q p hG hq hp => ?_, w, hw_pos, hw_anti, hw_le_one, ?_,
    hcoup_R, χ, hχ_pos, hcoup_f0, fun _ => hw_le_χ, fun q _ b hqb => ?_, fun q _ b hqb => ?_,
    fun hB' b hb => SR_pow_le_of_step ctx rfl rfl hGoodBase hcoup_notG hw_pos hw_anti hw_le_one
      hcoup_R hB' hb⟩⟩⟩
  · -- `d.coup q p ≠ 0` when `q ∈ ctx.G p`
    dsimp only [d, coup]
    rw [dite_eq_left hG]
    by_cases hq : ctx.κ q = false
    · rw [dite_eq_left hq]
      by_cases hp : ctx.κ p = false
      · rw [dite_eq_left hp]
        split_ifs with hR hC2
        · exact scalarCoup_ne_zero hq hp (hw_pos _)
        · exact scalarCoup_ne_zero hq hp (hχ_pos _)
        · exact scalarCoup_ne_zero hq hp (hcS_pos q p)
      · rw [dite_eq_right hp]
        intro h0
        have hvne : (blk p).v ≠ 0 := fun hv0 => (hblk p).2.2.2.2.1.1 ⟨0, by rw [map_zero, hv0]⟩
        have h1 := congrArg (fun f => toComplex hq (f ((toEll2 (h_eq_true hp)).symm (blk p).v))) h0
        change toComplex hq (((coupScale q p / (1 + ‖(blk p).v‖) : ℝ) : ℂ) •
          (toComplex hq).symm ⟪(blk p).v, toEll2 (h_eq_true hp)
            ((toEll2 (h_eq_true hp)).symm (blk p).v)⟫_ℂ) = toComplex hq 0 at h1
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
          map_zero, smul_eq_mul] at h1
        have hcpos : 0 < coupScale q p / (1 + ‖(blk p).v‖) :=
          div_pos (hcS_pos q p) (by positivity)
        exact hvne (inner_self_eq_zero.1
          ((mul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 hcpos.ne')))
    · rw [dite_eq_right hq]
      by_cases hp : ctx.κ p = false
      · rw [dite_eq_left hp]
        intro h0
        have hune : (blk q).u ≠ 0 := u_ne_zero_of_tvProps (hblk q).2.2.2.1
        have h1 := congrArg (fun f => toEll2 (h_eq_true hq) (f ((toComplex hp).symm 1))) h0
        change toEll2 (h_eq_true hq) (((coupScale q p / (1 + ‖(blk q).u‖) : ℝ) : ℂ) •
          (toEll2 (h_eq_true hq)).symm
            (toComplex hp ((toComplex hp).symm 1) • (blk q).u)) =
          toEll2 (h_eq_true hq) 0 at h1
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
          one_smul, map_zero] at h1
        have hcpos : 0 < coupScale q p / (1 + ‖(blk q).u‖) :=
          div_pos (hcS_pos q p) (by positivity)
        exact hune ((smul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 hcpos.ne'))
      · rw [dite_eq_right hp]
        intro h0
        have hune : (blk q).u ≠ 0 := u_ne_zero_of_tvProps (hblk q).2.2.2.1
        let e₀ : ell2 := lp.single 2 (0 : ℕ) (1 : ℂ)
        have he0 : ⟪e₀, e₀⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K]
          have : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
          rw [this]; norm_num
        have h1 := congrArg (fun f => toEll2 (h_eq_true hq)
          (f ((toEll2 (h_eq_true hp)).symm e₀))) h0
        change toEll2 (h_eq_true hq) (((coupScale q p / (1 + ‖(blk q).u‖) : ℝ) : ℂ) •
          (toEll2 (h_eq_true hq)).symm (⟪e₀, toEll2 (h_eq_true hp)
            ((toEll2 (h_eq_true hp)).symm e₀)⟫_ℂ • (blk q).u)) =
          toEll2 (h_eq_true hq) 0 at h1
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
          he0, one_smul, map_zero] at h1
        have hcpos : 0 < coupScale q p / (1 + ‖(blk q).u‖) :=
          div_pos (hcS_pos q p) (by positivity)
        exact hune ((smul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 hcpos.ne'))
  · -- `coup_false_true`
    change ctx.κ q = false at hq
    change ctx.κ p = true at hp
    dsimp only [d, coup]
    have hpnf : ¬ ctx.κ p = false := by rw [hp]; exact Bool.noConfusion
    rw [dite_eq_left hG, dite_eq_left hq, dite_eq_right hpnf]
    refine ⟨coupScale q p / (1 + ‖(blk p).v‖), div_pos (hcS_pos q p) (by positivity), fun x => ?_⟩
    rw [blockAsC_eq_toComplex hq, blockAsEll2_eq_toEll2 hp]
    change toComplex hq (((coupScale q p / (1 + ‖(blk p).v‖) : ℝ) : ℂ) •
      (toComplex hq).symm ⟪(blk p).v, toEll2 hp x⟫_ℂ) = _
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul]
  · -- `w_sq`
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) summable_inv_four_pow
    have h1 : ((4 : ℝ)⁻¹) ^ (j + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    calc w j ^ 2 ≤ (((4 : ℝ)⁻¹) ^ (j + 1)) ^ 2 := pow_le_pow_left₀ (hw_pos j).le (hw_le_four j) 2
      _ = ((4 : ℝ)⁻¹) ^ (j + 1) * ((4 : ℝ)⁻¹) ^ (j + 1) := sq _
      _ ≤ ((4 : ℝ)⁻¹) ^ (j + 1) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((4 : ℝ)⁻¹) ^ (j + 1) := mul_one _
      _ ≤ ((4 : ℝ)⁻¹) ^ j := pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ j)
  · -- `w_pow_A`
    have hqd := hw_le_qDen q b hqb
    have hbar_nn : 0 ≤ 1 + max 0 (barC q b) := by linarith [le_max_left (0 : ℝ) (barC q b)]
    have hMnn := hMφ_nn q b
    have hterm : (2 : ℝ) ^ b * (‖(((blk q).β : ℂ) • (blk q).B) ^ b‖)⁻¹ ≤ qDen q b := by
      dsimp only [qDen]
      have hnn : 0 ≤ (2 : ℝ) ^ b * (1 + max 0 (barC q b)) * (1 + Mφ q b) := by positivity
      linarith
    have h1 : w (b - 1) * ((2 : ℝ) ^ b * (‖(((blk q).β : ℂ) • (blk q).B) ^ b‖)⁻¹) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hterm (hw_pos _).le).trans hqd
    have hAp := hApos q b
    rw [inv_pow]
    have hmul : w (b - 1) * ((2 : ℝ) ^ b * (‖(((blk q).β : ℂ) • (blk q).B) ^ b‖)⁻¹) *
        ((2 ^ b : ℝ)⁻¹ * ‖(((blk q).β : ℂ) • (blk q).B) ^ b‖) ≤
        1 * ((2 ^ b : ℝ)⁻¹ * ‖(((blk q).β : ℂ) • (blk q).B) ^ b‖) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have hsimp : w (b - 1) * ((2 : ℝ) ^ b * (‖(((blk q).β : ℂ) • (blk q).B) ^ b‖)⁻¹) *
        ((2 ^ b : ℝ)⁻¹ * ‖(((blk q).β : ℂ) • (blk q).B) ^ b‖) = w (b - 1) := by
      have h2ne : ((2 : ℝ) ^ b) ≠ 0 := by positivity
      field_simp [h2ne, hAp.ne']
    rw [hsimp, one_mul] at hmul
    exact hmul
  · -- `w_pow_ratio`
    have hqd := hw_le_qDen q b hqb
    have hAp := hApos q b
    have hterm : (2 : ℝ) ^ b * (1 + max 0 (barC q b)) * (1 + Mφ q b) ≤ qDen q b := by
      dsimp only [qDen]
      have hnn : 0 ≤ (2 : ℝ) ^ b * (‖(((blk q).β : ℂ) • (blk q).B) ^ b‖)⁻¹ := by positivity
      linarith
    have hmain : w (b - 1) * ((2 : ℝ) ^ b * (1 + max 0 (barC q b)) * (1 + Mφ q b)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hterm (hw_pos _).le).trans hqd
    have hbar_le : barC q b ≤ 1 + max 0 (barC q b) := by linarith [le_max_right (0 : ℝ) (barC q b)]
    have hbar_nn : 0 ≤ 1 + max 0 (barC q b) := by linarith [le_max_left (0 : ℝ) (barC q b)]
    have hMnn := hMφ_nn q b
    have hw_nn : 0 ≤ w (b - 1) := (hw_pos _).le
    constructor
    · have h1 : w (b - 1) * barC q b * (2 : ℝ) ^ b ≤ 1 := by
        calc w (b - 1) * barC q b * (2 : ℝ) ^ b
            ≤ w (b - 1) * (1 + max 0 (barC q b)) * (2 : ℝ) ^ b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbar_le hw_nn) (by positivity)
          _ ≤ w (b - 1) * (1 + max 0 (barC q b)) * (2 : ℝ) ^ b * (1 + Mφ q b) :=
              le_mul_of_one_le_right (by positivity) (by linarith)
          _ = w (b - 1) * ((2 : ℝ) ^ b * (1 + max 0 (barC q b)) * (1 + Mφ q b)) := by ring
          _ ≤ 1 := hmain
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) b)]
      exact h1
    · intro n _ hmn
      have hφle : ‖(blk q).φ n 1‖ ≤ 1 + Mφ q b := by linarith [hMφ_ge q b n hmn]
      have h1 : w (b - 1) * barC q b * ‖(blk q).φ n 1‖ * (2 : ℝ) ^ b ≤ 1 := by
        calc w (b - 1) * barC q b * ‖(blk q).φ n 1‖ * (2 : ℝ) ^ b
            ≤ w (b - 1) * (1 + max 0 (barC q b)) * (1 + Mφ q b) * (2 : ℝ) ^ b := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hbar_le hw_nn) hφle
                (norm_nonneg _) (by positivity)
          _ = w (b - 1) * ((2 : ℝ) ^ b * (1 + max 0 (barC q b)) * (1 + Mφ q b)) := by ring
          _ ≤ 1 := hmain
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) b)]
      exact h1

end BuildData

end WFOmegaProof

end ISP
