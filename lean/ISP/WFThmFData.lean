import ISP.WFThmFBlocks

/-!
# Theorem 11.7: assembly of `WFThmFGood` from `stmt_runblock` and `stmt_tv_dual_supply`

Constructs `d : WFBaseData` and `WFThmFGood d hB` for any well-founded partial order `ord` on `ℕ`
whose one-dimensional set `Ξ = {q | κ q = false}` is an infinite `ord`-chain, applying
`stmt_runblock` on `α = {q // κ q = false}` and verifying `GoodBase`, `hW_conj`, the `W` decay
bounds for `stmt_wf_Rcomp` and `stmt_wf_Aprime`, and the coupling nondegeneracy conditions.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace WFThmFProof

open CountOp DistG57 WFFinProof

/-- Existence of `d : WFBaseData` with `WFThmFGood` for any well-founded `ord` on `ℕ` whose
`1`-dim indices form an infinite `ord`-chain. -/
theorem exists_wfThmFData (hRun : stmt_runblock) (hDualSup : stmt_tv_dual_supply)
    (ord : PartialOrder ℕ) (κ : ℕ → Bool) (hwf : WellFounded ord.lt)
    (hXi_inf : Set.Infinite {q : ℕ | κ q = false})
    (hchain : ∀ a b, κ a = false → κ b = false → ord.le a b ∨ ord.le b a) :
    ∃ (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1),
      d.ord = ord ∧ d.κ = κ ∧ Nonempty (WFThmFGood d hB) := by
  classical
  set blk := dualBlockSeq hDualSup ord hwf κ
  have hblk := dualBlockSeq_spec hDualSup ord hwf κ
  have hα_ne : Nonempty {q : ℕ // κ q = false} :=
    let ⟨q, hq⟩ := hXi_inf.nonempty; ⟨⟨q, hq⟩⟩
  let κ_α : {q : ℕ // κ q = false} → ℝ := fun γ =>
    (((8 : ℝ)⁻¹) ^ (γ.1 + 1) * wfWeight (woOfOrd ord hwf).lt κ blk γ.1) ^ 2
  have hκ_α_pos : ∀ γ, 0 < κ_α γ := fun γ =>
    pow_pos (mul_pos (by positivity) (wfWeight_pos (woOfOrd ord hwf).lt κ blk γ.1)) 2
  have hKφ : ∀ i, κ i = true → ∀ b : ℕ, ∃ K : ℕ, ∀ n, K ≤ n → b + 2 < (blk i).m n := fun i hi b =>
    eventually_atTop.1 ((hblk i hi).1.2.2.2.2.1.1.eventually (eventually_gt_atTop (b + 2)))
  let Mφ : ℕ → ℕ → ℝ := fun i b =>
    if hi : κ i = true then
      1 + ∑ n ∈ Finset.range (Classical.choose (hKφ i hi b)), ‖(blk i).φ n 1‖
    else 1
  have hMφ_ge_one : ∀ i b, 1 ≤ Mφ i b := fun i b => by
    dsimp only [Mφ]
    split_ifs
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    · exact le_rfl
  have hMφ_ge : ∀ i (hi : κ i = true) b n, (blk i).m n ≤ b + 2 → ‖(blk i).φ n 1‖ ≤ Mφ i b :=
    fun i hi b n hmn => by
      dsimp only [Mφ]; rw [dite_eq_left hi]
      have hspec := Classical.choose_spec (hKφ i hi b)
      have hnlt : n < Classical.choose (hKφ i hi b) := by
        by_contra h
        exact absurd (hspec n (Nat.le_of_not_lt h)) (Nat.not_lt.2 hmn)
      have hs := Finset.single_le_sum (f := fun k => ‖(blk i).φ k 1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.2 hnlt)
      linarith
  let ρ_W : ℕ → ℝ := fun b =>
    ((2 : ℝ)⁻¹) ^ b *
      (1 + ∑ i ∈ (Finset.range b).filter (fun i => κ i = true),
        (max 0 ‖(((blk i).β : ℂ) • (blk i).B) ^ b‖⁻¹ +
          max 0 (barRatioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (2 * b + 2)) * Mφ i b))⁻¹
  have hρ_W_pos : ∀ b, 1 ≤ b → 0 < ρ_W b := fun b _ =>
    mul_pos (by positivity) (inv_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun i _ => add_nonneg (le_max_left _ _)
        (mul_nonneg (le_max_left _ _) (le_trans zero_le_one (hMφ_ge_one i b))))))
  obtain ⟨mW, θW, W, hmW, -, -, -, hW1_eq, hW2_raw, hW3⟩ :=
    @hRun {q : ℕ // κ q = false} (xiLinearOrder ord κ hchain) inferInstance hα_ne
      (xiLinearOrder_wf ord κ hchain hwf) κ_α ρ_W hκ_α_pos hρ_W_pos
  have hW1_eAlpha : ∀ γ γ' : {q : ℕ // κ q = false},
      W (eAlpha γ) γ' =
        if ord.lt γ'.1 γ.1 then
          ((Real.sqrt (mW γ' * mW γ) * Real.sin (θW γ - θW γ') : ℝ) : ℂ)
        else 0 := fun γ γ' => by
    rw [@eAlpha_eq_single _ (xiLinearOrder ord κ hchain).toDecidableEq γ]
    convert hW1_eq γ γ'
  have hW_entry_le : ∀ (q p : ℕ) (hq : κ q = false) (hp : κ p = false), ord.lt q p →
      ‖W (eAlpha ⟨p, hp⟩) ⟨q, hq⟩‖ ≤
        ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p := by
    intro q p hq hp hqp
    rw [hW1_eAlpha ⟨p, hp⟩ ⟨q, hq⟩, ite_eq_left hqp, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hsin : |Real.sin (θW ⟨p, hp⟩ - θW ⟨q, hq⟩)| ≤ 1 := Real.abs_sin_le_one _
    have hsq_le : |Real.sqrt (mW ⟨q, hq⟩ * mW ⟨p, hp⟩)| ≤
        ((8 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk q *
          (((8 : ℝ)⁻¹) ^ (p + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have hm1 := hmW ⟨q, hq⟩; have hm2 := hmW ⟨p, hp⟩
      calc Real.sqrt (mW ⟨q, hq⟩ * mW ⟨p, hp⟩)
          ≤ Real.sqrt (κ_α ⟨q, hq⟩ * κ_α ⟨p, hp⟩) :=
            Real.sqrt_le_sqrt (mul_le_mul hm1.2 hm2.2 hm2.1.le (hκ_α_pos _).le)
        _ = Real.sqrt ((((8 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk q *
              (((8 : ℝ)⁻¹) ^ (p + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p)) ^ 2) := by
            dsimp only [κ_α]; ring_nf
        _ = ((8 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk q *
              (((8 : ℝ)⁻¹) ^ (p + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p) :=
            Real.sqrt_sq (mul_nonneg (mul_nonneg (by positivity) (wfWeight_pos _ _ _ _).le)
              (mul_nonneg (by positivity) (wfWeight_pos _ _ _ _).le))
    have h8_2 : ((8 : ℝ)⁻¹) ^ (q + 1) ≤ ((2 : ℝ)⁻¹) ^ (q + 1) :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _
    have h8_4 : ((8 : ℝ)⁻¹) ^ (p + 1) ≤ ((4 : ℝ)⁻¹) ^ (p + 1) :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _
    have h1 : |Real.sqrt (mW ⟨q, hq⟩ * mW ⟨p, hp⟩)| * |Real.sin (θW ⟨p, hp⟩ - θW ⟨q, hq⟩)| ≤
        ((8 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk q *
          (((8 : ℝ)⁻¹) ^ (p + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p) :=
      ((mul_le_mul_of_nonneg_left hsin (abs_nonneg _)).trans (le_of_eq (mul_one _))).trans hsq_le
    refine h1.trans ?_
    have hq_le : ((8 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk q ≤
        ((2 : ℝ)⁻¹) ^ (q + 1) * 1 :=
      mul_le_mul h8_2 (wfWeight_le_one (woOfOrd ord hwf).lt κ blk q)
        (wfWeight_pos _ _ _ _).le (by positivity)
    have hp_le : ((8 : ℝ)⁻¹) ^ (p + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p ≤
        ((4 : ℝ)⁻¹) ^ (p + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p :=
      mul_le_mul_of_nonneg_right h8_4 (wfWeight_pos _ _ _ _).le
    calc ((8 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk q *
            (((8 : ℝ)⁻¹) ^ (p + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p)
        ≤ (((2 : ℝ)⁻¹) ^ (q + 1) * 1) *
            (((4 : ℝ)⁻¹) ^ (p + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p) :=
          mul_le_mul hq_le hp_le
            (mul_nonneg (by positivity) (wfWeight_pos _ _ _ _).le) (by positivity)
      _ = ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p := by
          ring
  let d : WFBaseData :=
    { ord := ord
      wo := woOfOrd ord hwf
      κ := κ
      B := fun p => (blk p).B
      β := fun p => (blk p).β
      u := fun p => (blk p).u
      m := fun p => (blk p).m
      ψ := fun p => (blk p).ψ
      coup := wfThmFCoup ord hwf κ blk W
      ζ := fun p => (blk p).ζ }
  have hB : ∀ p, ‖d.diag p‖ ≤ 1 := fun p => by
    change ‖diagOp (κ p) (((blk p).β : ℂ) • (blk p).B)‖ ≤ 1
    cases hκp : κ p
    · rw [show diagOp false (((blk p).β : ℂ) • (blk p).B) = 0 from rfl, norm_zero]; exact zero_le_one
    · change ‖((blk p).β : ℂ) • (blk p).B‖ ≤ 1
      have hg := (hblk p hκp).1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hg.2.2.2.2.2.2.1.le]
      calc (blk p).β * ‖(blk p).B‖ ≤ 1 * 1 :=
            mul_le_mul hg.2.2.2.2.2.2.2.1 hg.2.1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hcoup_le := norm_wfThmFCoup_le ord hwf κ blk W hW_entry_le
  have hGB : d.GoodBase := by
    refine ⟨woOfOrd_wf ord hwf, fun q p hlt => woOfOrd_lt_of_ord_lt ord hwf hlt,
      fun p hp => let g := (hblk p hp).1;
        ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.2.1, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1⟩,
      fun q p hlt hqt => ?_,
      fun i hi => let g := (hblk i hi).1; ⟨g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.1⟩,
      fun p hp e he => (hblk p hp).2 e he,
      fun q p hlt => ⟨(hcoup_le q p hlt).trans (mul_le_of_le_one_right (by positivity)
        (wfWeight_le_one (woOfOrd ord hwf).lt κ blk p)), fun i hi_wo hi_t hi_lt =>
          (hcoup_le q p hlt).trans (mul_le_mul_of_nonneg_left
            (wfWeight_le_zeta (woOfOrd ord hwf).lt κ blk hi_lt hi_wo hi_t
              ((hblk i hi_t).1.2.2.2.2.2.2.2.2.2.1 _))
            (by positivity))⟩⟩
    change κ q = true at hqt
    have hqf : ¬ κ q = false := by rw [hqt]; decide
    change ∃ f : BlockSp (κ p) →L[ℂ] ℂ, ∀ x,
      blockAsEll2 (κ q) (wfThmFCoup ord hwf κ blk W q p x) = f x • (blk q).u
    unfold wfThmFCoup; dsimp only; rw [dite_eq_left hlt, dite_eq_right hqf]
    by_cases hp : κ p = false
    · rw [dite_eq_left hp]
      split_ifs
      · refine ⟨((((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) *
            wfWeight (woOfOrd ord hwf).lt κ blk p / (1 + ‖(blk q).u‖) : ℝ) : ℂ) •
            (toComplex hp).toContinuousLinearEquiv.toContinuousLinearMap, fun x => ?_⟩
        rw [CountReal.blockAsEll2_eq_toEll2 hqt, smul_apply, map_smul,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        change _ • toEll2 hqt ((toEll2 hqt).symm ((toComplex hp x) • (blk q).u)) = _
        rw [LinearIsometryEquiv.apply_symm_apply, smul_apply, smul_smul, smul_eq_mul]; rfl
      · exact ⟨0, fun x => by simp [CountReal.blockAsEll2_eq_toEll2 hqt]⟩
    · rw [dite_eq_right hp]
      refine ⟨((((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) *
          wfWeight (woOfOrd ord hwf).lt κ blk p / (1 + ‖(blk q).u‖) : ℝ) : ℂ) •
          (innerSL ℂ (lp.single 2 (0 : ℕ) (1 : ℂ) : ell2) ∘L
            (toEll2 (Bool.eq_true_of_not_eq_false hp)).toContinuousLinearEquiv.toContinuousLinearMap),
        fun x => ?_⟩
      rw [CountReal.blockAsEll2_eq_toEll2 hqt, smul_apply, map_smul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change _ • toEll2 hqt ((toEll2 hqt).symm
        (⟪(lp.single 2 (0 : ℕ) (1 : ℂ) : ell2),
          toEll2 (Bool.eq_true_of_not_eq_false hp) x⟫_ℂ • (blk q).u)) = _
      rw [LinearIsometryEquiv.apply_symm_apply, smul_apply, smul_smul, smul_eq_mul]; rfl
  -- Unitary conjugation `xiToLp κ (d.op hB (lpToXi κ y)) = W y`.
  have hW_conj : ∀ y : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2,
      xiToLp κ (d.op hB (lpToXi κ y)) = W y := by
    intro y
    have hact_single : ∀ γ : {q : ℕ // κ q = false},
        xiToLp κ (d.op hB (lpToXi κ (eAlpha γ))) = W (eAlpha γ) := fun γ => by
      refine lp.ext (funext fun γ' => ?_)
      rw [xiToLp_apply, lpToXi_single, blockAsC_eq_toComplex γ'.2]
      by_cases heq : γ'.1 = γ.1
      · have hγγ : γ' = γ := Subtype.ext heq
        subst hγγ
        rw [wf_op_apply d hB hGB, lpIncl_apply_self]
        have hdiag_false : ∀ (b : Bool) (_ : b = false) (B : ell2 →L[ℂ] ell2) (v : BlockSp b),
            diagOp b B v = 0 := by rintro _ rfl _ _; rfl
        have hdiag0 : d.diag γ'.1 ((toComplex γ'.2).symm 1) = 0 :=
          hdiag_false (κ γ'.1) γ'.2 _ _
        rw [hdiag0, zero_add]
        have hts0 : (∑' p : ℕ, if ord.lt γ'.1 p then
            d.coup γ'.1 p (lpIncl κ γ'.1 ((toComplex γ'.2).symm 1) p) else 0) = 0 := by
          refine (tsum_congr fun p => ?_).trans tsum_zero
          split_ifs with hlt
          · have hne : p ≠ γ'.1 := fun h => @lt_irrefl ℕ ord.toPreorder γ'.1 (h ▸ hlt)
            rw [lpIncl_apply_ne κ hne, map_zero]
          · rfl
        rw [hts0, map_zero, hW1_eAlpha γ' γ', ite_eq_right (@lt_irrefl ℕ ord.toPreorder γ'.1)]
      · rw [wf_op_lpIncl_of_ne d hB hGB heq]
        by_cases hlt : ord.lt γ'.1 γ.1
        · rw [ite_eq_left hlt]
          change toComplex γ'.2 (wfThmFCoup ord hwf κ blk W γ'.1 γ.1 ((toComplex γ.2).symm 1)) = _
          unfold wfThmFCoup; dsimp only
          rw [dite_eq_left hlt, dite_eq_left γ'.2, dite_eq_left γ.2, smul_apply, map_smul,
            ContinuousLinearMap.comp_apply]
          change (W (eAlpha γ) γ') •
            toComplex γ'.2 ((toComplex γ'.2).symm (toComplex γ.2 ((toComplex γ.2).symm 1))) = _
          rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
            smul_eq_mul, mul_one]
        · rw [ite_eq_right hlt, map_zero, hW1_eAlpha γ γ', ite_eq_right hlt]
    let S₁ : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2 →L[ℂ]
        lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2 := xiToLp κ ∘L d.op hB ∘L lpToXi κ
    have hker : ell2Sub Set.univ ≤ LinearMap.ker (S₁ - W).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun γ _ =>
        (Submodule.span_singleton_le_iff_mem _ _).2 ?_) (S₁ - W).isClosed_ker
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, sub_eq_zero]
      exact hact_single γ
    have hy_mem : y ∈ ell2Sub Set.univ := mem_ell2Sub_iff.2 fun γ h => (h (Set.mem_univ γ)).elim
    exact sub_eq_zero.1 (hker hy_mem)
  -- `W` decay bounds for `stmt_wf_Rcomp` and `stmt_wf_Aprime`.
  have hW_decay_R : ∀ i, κ i = true → ∀ b, i + 1 ≤ b →
      ‖W ^ b‖ ≤ ((2 : ℝ)⁻¹) ^ b * ‖(((blk i).β : ℂ) • (blk i).B) ^ b‖ ∧
      ‖W ^ b‖ * barRatioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (2 * b + 2) ≤ ((2 : ℝ)⁻¹) ^ b := by
    intro i hi b hb
    have hb1 : 1 ≤ b := by omega
    have hWb : ‖W ^ b‖ ≤ ρ_W b := (hW3 Set.univ (fun _ _ _ _ _ _ _ => Set.mem_univ _) b hb1).2
    have himem : i ∈ (Finset.range b).filter (fun j => κ j = true) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩
    set den : ℝ := 1 + ∑ j ∈ (Finset.range b).filter (fun j => κ j = true),
        (max 0 ‖(((blk j).β : ℂ) • (blk j).B) ^ b‖⁻¹ +
          max 0 (barRatioConst (((blk j).β : ℂ) • (blk j).B) (blk j).m (2 * b + 2)) * Mφ j b)
    have hden_pos : 0 < den :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ =>
        add_nonneg (le_max_left _ _) (mul_nonneg (le_max_left _ _) (le_trans zero_le_one (hMφ_ge_one j b))))
    have hsingle := Finset.single_le_sum
      (f := fun j => max 0 ‖(((blk j).β : ℂ) • (blk j).B) ^ b‖⁻¹ +
        max 0 (barRatioConst (((blk j).β : ℂ) • (blk j).B) (blk j).m (2 * b + 2)) * Mφ j b)
      (fun j _ => add_nonneg (le_max_left _ _)
        (mul_nonneg (le_max_left _ _) (le_trans zero_le_one (hMφ_ge_one j b)))) himem
    have hApos : 0 < ‖(((blk i).β : ℂ) • (blk i).B) ^ b‖ :=
      norm_smul_pow_pos_of_tv (hblk i hi).1.2.2.2.2.1 (hblk i hi).1.2.2.2.2.2.2.1 b
    constructor
    · have h1 : ‖(((blk i).β : ℂ) • (blk i).B) ^ b‖⁻¹ ≤ den := by
        have h2 := le_max_right (0 : ℝ) ‖(((blk i).β : ℂ) • (blk i).B) ^ b‖⁻¹
        have h3 : 0 ≤ max 0 (barRatioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (2 * b + 2)) * Mφ i b :=
          mul_nonneg (le_max_left _ _) (le_trans zero_le_one (hMφ_ge_one i b))
        linarith
      have hinv := inv_anti₀ (inv_pos.2 hApos) h1
      rw [inv_inv] at hinv
      exact hWb.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    · have hC0 := barRatioConst_nonneg_wf d hGB hi (2 * b + 2)
      have h1 : barRatioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (2 * b + 2) ≤ den := by
        have h2 : barRatioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (2 * b + 2) ≤
            max 0 (barRatioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (2 * b + 2)) * Mφ i b :=
          calc _ = barRatioConst _ _ _ * 1 := (mul_one _).symm
            _ ≤ max 0 (barRatioConst _ _ _) * Mφ i b :=
                mul_le_mul (le_max_right _ _) (hMφ_ge_one i b) zero_le_one (le_max_left _ _)
        have h3 : 0 ≤ max 0 ‖(((blk i).β : ℂ) • (blk i).B) ^ b‖⁻¹ := le_max_left _ _
        linarith
      calc ‖W ^ b‖ * barRatioConst _ _ _
          ≤ ρ_W b * barRatioConst _ _ _ := mul_le_mul_of_nonneg_right hWb hC0
        _ = ((2 : ℝ)⁻¹) ^ b * (barRatioConst _ _ _ / den) := by
            dsimp only [ρ_W]; rw [div_eq_mul_inv]; ring
        _ ≤ ((2 : ℝ)⁻¹) ^ b * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden_pos).2 h1) (by positivity)
        _ = ((2 : ℝ)⁻¹) ^ b := mul_one _
  have hW_decay_Ap : ∀ i, κ i = true →
      Tendsto (fun n => ∑' a : ℕ, if (blk i).m n ≤ a + 2 then
        ratioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (a + 1) * ‖(blk i).φ n 1‖ * ‖W ^ a‖ else 0)
        atTop (𝓝 0) := by
    intro i hi
    have htv := (hblk i hi).1.2.2.2.2.1
    have htail : Tendsto (fun n : ℕ => ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (j + ((blk i).m n - 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (j + k)) atTop (𝓝 0) :=
        tendsto_sum_nat_add fun j : ℕ => ((2 : ℝ)⁻¹) ^ j
      exact h1.comp (tendsto_atTop_atTop.2 fun b => by
        obtain ⟨N, hN⟩ := eventually_atTop.1 (htv.1.eventually_ge_atTop (b + 2))
        exact ⟨N, fun n hn => by have := hN n hn; change b + 2 ≤ (blk i).m n at this; omega⟩)
    refine squeeze_zero' (Eventually.of_forall fun n => tsum_nonneg fun a => by
      by_cases hma : (blk i).m n ≤ a + 2
      · rw [ite_eq_left hma]
        exact mul_nonneg (mul_nonneg (ratioConst_nonneg_wf d hGB hi (a + 1)) (norm_nonneg _)) (norm_nonneg _)
      · rw [ite_eq_right hma]) ?_ htail
    filter_upwards [htv.1.eventually_ge_atTop (i + 3)] with n hmn
    change i + 3 ≤ (blk i).m n at hmn
    have hsum2 : Summable fun a : ℕ => if (blk i).m n ≤ a + 2 then ((2 : ℝ)⁻¹) ^ a else 0 :=
      Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity)
        (fun a => by split_ifs <;> [exact le_rfl; positivity])
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hpt : ∀ a : ℕ, (if (blk i).m n ≤ a + 2 then
        ratioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (a + 1) * ‖(blk i).φ n 1‖ * ‖W ^ a‖ else 0) ≤
        if (blk i).m n ≤ a + 2 then ((2 : ℝ)⁻¹) ^ a else 0 := fun a => by
      by_cases hma : (blk i).m n ≤ a + 2
      · rw [ite_eq_left hma, ite_eq_left hma]
        have ha : i + 1 ≤ a := by omega
        have ha1 : 1 ≤ a := by omega
        have hWa : ‖W ^ a‖ ≤ ρ_W a := (hW3 Set.univ (fun _ _ _ _ _ _ _ => Set.mem_univ _) a ha1).2
        have himem : i ∈ (Finset.range a).filter (fun j => κ j = true) :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩
        set den : ℝ := 1 + ∑ j ∈ (Finset.range a).filter (fun j => κ j = true),
            (max 0 ‖(((blk j).β : ℂ) • (blk j).B) ^ a‖⁻¹ +
              max 0 (barRatioConst (((blk j).β : ℂ) • (blk j).B) (blk j).m (2 * a + 2)) * Mφ j a)
        have hden_pos : 0 < den :=
          add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ =>
            add_nonneg (le_max_left _ _) (mul_nonneg (le_max_left _ _) (le_trans zero_le_one (hMφ_ge_one j a))))
        have hsingle := Finset.single_le_sum
          (f := fun j => max 0 ‖(((blk j).β : ℂ) • (blk j).B) ^ a‖⁻¹ +
            max 0 (barRatioConst (((blk j).β : ℂ) • (blk j).B) (blk j).m (2 * a + 2)) * Mφ j a)
          (fun j _ => add_nonneg (le_max_left _ _)
            (mul_nonneg (le_max_left _ _) (le_trans zero_le_one (hMφ_ge_one j a)))) himem
        have hCr : ratioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (a + 1) ≤
            barRatioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (2 * a + 2) :=
          ratioConst_le_barRatioConst _ _ (by omega)
        have hC0 := ratioConst_nonneg_wf d hGB hi (a + 1)
        have hprod_le : ratioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (a + 1) * ‖(blk i).φ n 1‖ ≤ den := by
          have h1 : ratioConst _ _ (a + 1) * ‖(blk i).φ n 1‖ ≤
              max 0 (barRatioConst _ _ (2 * a + 2)) * Mφ i a :=
            mul_le_mul (hCr.trans (le_max_right _ _)) (hMφ_ge i hi a n hma) (norm_nonneg _) (le_max_left _ _)
          have h2 : 0 ≤ max 0 ‖(((blk i).β : ℂ) • (blk i).B) ^ a‖⁻¹ := le_max_left _ _
          linarith
        calc ratioConst _ _ (a + 1) * ‖(blk i).φ n 1‖ * ‖W ^ a‖
            ≤ (ratioConst _ _ (a + 1) * ‖(blk i).φ n 1‖) * ρ_W a :=
              mul_le_mul_of_nonneg_left hWa (mul_nonneg hC0 (norm_nonneg _))
          _ = ((2 : ℝ)⁻¹) ^ a * ((ratioConst _ _ (a + 1) * ‖(blk i).φ n 1‖) / den) := by
              dsimp only [ρ_W]; rw [div_eq_mul_inv]; ring
          _ ≤ ((2 : ℝ)⁻¹) ^ a * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one hden_pos).2 hprod_le) (by positivity)
          _ = ((2 : ℝ)⁻¹) ^ a := mul_one _
      · rw [ite_eq_right hma, ite_eq_right hma]
    have hsum1 : Summable fun a : ℕ => if (blk i).m n ≤ a + 2 then
        ratioConst (((blk i).β : ℂ) • (blk i).B) (blk i).m (a + 1) * ‖(blk i).φ n 1‖ * ‖W ^ a‖ else 0 :=
      Summable.of_nonneg_of_le (fun a => by
        by_cases hma : (blk i).m n ≤ a + 2
        · rw [ite_eq_left hma]
          exact mul_nonneg (mul_nonneg (ratioConst_nonneg_wf d hGB hi (a + 1)) (norm_nonneg _)) (norm_nonneg _)
        · rw [ite_eq_right hma]) hpt hsum2
    have hts_eq : (∑' a : ℕ, if (blk i).m n ≤ a + 2 then ((2 : ℝ)⁻¹) ^ a else 0) =
        ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (j + ((blk i).m n - 2)) := by
      have hsp := hsum2.sum_add_tsum_nat_add ((blk i).m n - 2)
      rw [Finset.sum_eq_zero (fun a ha => ite_eq_right (by have := Finset.mem_range.1 ha; omega)),
        zero_add] at hsp
      rw [← hsp]
      exact tsum_congr fun j => ite_eq_left (by omega)
    rw [← hts_eq]
    exact Summable.tsum_le_tsum hpt hsum1 hsum2
  refine ⟨d, hB, rfl, rfl, ⟨{
    goodBase := hGB
    hchain := hchain
    vInf := fun p => (blk p).v
    φ := fun p => (blk p).φ
    hDualTV := fun p hp => (hblk p hp).1.2.2.2.2.2.1
    hZeta := fun i hi => (hblk i hi).1.2.2.2.2.2.2.2.2.2.2
    W := W
    hW1 := fun γ γ' hnot => by rw [hW1_eAlpha γ γ', ite_eq_right hnot]
    hW2 := by
      rw [hW2_raw]; ext M; constructor <;>
        (rintro ⟨I, hI, rfl⟩; refine ⟨I, hI, ?_⟩; unfold ell2Sub
         congr 1; exact iSup_congr fun γ => iSup_congr fun _ => by
           rw [@eAlpha_eq_single _ (xiLinearOrder ord κ hchain).toDecidableEq γ])
    hW_conj := hW_conj
    hW_int_norm := fun Y hY b hb => (hW3 Y hY b hb).1
    hW_decay_R := hW_decay_R
    hW_decay_Aprime := hW_decay_Ap
    hInf_inf_ne := fun q p hlt hqt hpt hzero => by
      change κ q = true at hqt; change κ p = true at hpt
      have hqf : ¬ κ q = false := by rw [hqt]; decide
      have hpf : ¬ κ p = false := by rw [hpt]; decide
      let e0 : ell2 := lp.single 2 (0 : ℕ) (1 : ℂ)
      have he0 : ‖e0‖ = 1 := by simp [e0, lp.norm_single]
      have hv := congrArg (fun F : BlockSp (κ p) →L[ℂ] BlockSp (κ q) =>
        toEll2 hqt (F ((toEll2 hpt).symm e0))) hzero
      rw [zero_apply, map_zero] at hv
      change toEll2 hqt (wfThmFCoup ord hwf κ blk W q p ((toEll2 hpt).symm e0)) = 0 at hv
      unfold wfThmFCoup at hv; dsimp only at hv
      rw [dite_eq_left hlt, dite_eq_right hqf, dite_eq_right hpf, smul_apply, map_smul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hv
      change _ • toEll2 hqt ((toEll2 hqt).symm
        (⟪e0, toEll2 hpt ((toEll2 hpt).symm e0)⟫_ℂ • (blk q).u)) = 0 at hv
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
        inner_self_eq_norm_sq_to_K, he0] at hv
      simp only [map_one, one_pow, one_smul] at hv
      have hu0 : (blk q).u ≠ 0 := fun h => wf_u_notMem_range d hGB hqt ⟨0, by rw [map_zero]; exact h.symm⟩
      have heps : ((((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) *
          wfWeight (woOfOrd ord hwf).lt κ blk p / (1 + ‖(blk q).u‖) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2
          (div_pos (mul_pos (by positivity) (wfWeight_pos (woOfOrd ord hwf).lt κ blk p)) (by positivity)).ne'
      exact hu0 ((smul_eq_zero.1 hv).resolve_left heps)
    hInf_xi_rankOne := fun p hp => by
      change κ p = true at hp
      have hpf : ¬ κ p = false := by rw [hp]; decide
      let needsXi : ℕ → Prop := fun r =>
        ¬ ∀ q, κ q = false → ord.lt q r → ∃ s, ord.lt s r ∧ κ s = true ∧ ord.le q s
      let epsXi : ℕ → ℕ → ℝ := fun q r =>
        ((4 : ℝ)⁻¹) ^ (r + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk r /
          (1 + ‖(blk r).v‖)
      let f_c : ∀ q : ℕ, BlockSp (κ q) := fun q =>
        if hq : κ q = false then
          if ord.lt q p ∧ needsXi p then (toComplex hq).symm (epsXi q p : ℂ) else 0
        else 0
      have hmem_c : Memℓp f_c 2 := by
        have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        have h2 : (2 : ENNReal).toReal = 2 := by norm_num
        rw [memℓp_gen_iff hp2]; simp only [h2]
        have hsum4 : Summable fun q : ℕ => ((2 : ℝ)⁻¹ ^ (q + 1)) ^ (2 : ℝ) := by
          have hs := (summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp_injective
            Nat.succ_injective
          refine hs.congr fun q => ?_
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm, pow_mul]
          norm_num
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun q => ?_) hsum4
        dsimp only [f_c]
        split_ifs with hq hcond
        · rw [LinearIsometryEquiv.norm_map, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (mul_nonneg (by positivity) (wfWeight_pos _ _ _ _).le) (by positivity))]
          refine Real.rpow_le_rpow (div_nonneg (mul_nonneg (by positivity) (wfWeight_pos _ _ _ _).le) (by positivity))
            ?_ (by norm_num)
          calc epsXi q p
              ≤ ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p :=
                div_le_self (mul_nonneg (by positivity) (wfWeight_pos _ _ _ _).le)
                  (by linarith [norm_nonneg (blk p).v])
            _ ≤ (1 * ((2 : ℝ)⁻¹) ^ (q + 1)) * 1 :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by norm_num)) (by positivity))
                  (wfWeight_le_one (woOfOrd ord hwf).lt κ blk p) (wfWeight_pos _ _ _ _).le (by positivity)
            _ = ((2 : ℝ)⁻¹) ^ (q + 1) := by ring
        · rw [norm_zero, Real.zero_rpow (by norm_num)]; positivity
        · rw [norm_zero, Real.zero_rpow (by norm_num)]; positivity
      let c_vec : CountSp κ := ⟨f_c, hmem_c⟩
      refine ⟨c_vec, fun q hqt => by
          change κ q = true at hqt
          change f_c q = 0; dsimp only [f_c]; rw [dite_eq_right (by rw [hqt]; decide)],
        fun q hnot => by
          change f_c q = 0; dsimp only [f_c]; split_ifs with hq hcond
          · exact (hnot hcond.1).elim
          · rfl
          · rfl,
        fun h => lp.ext (funext fun q => ?_), ?_⟩
      · by_cases hq : κ q = false
        · rw [lpProjOn_apply_mem κ hq]
          have hqp : q ≠ p := fun heq => hpf (heq ▸ hq)
          rw [wf_op_lpIncl_of_ne d hB hGB hqp]
          change (if ord.lt q p then wfThmFCoup ord hwf κ blk W q p ((toEll2 hp).symm h) else 0) =
            ⟪(blk p).v, h⟫_ℂ • f_c q
          unfold wfThmFCoup; dsimp only [f_c]
          by_cases hlt : ord.lt q p
          · rw [ite_eq_left hlt, dite_eq_left hlt, dite_eq_left hq, dite_eq_right hpf, dite_eq_left hq]
            by_cases hnx : needsXi p
            · rw [ite_eq_left hnx, ite_eq_left ⟨hlt, hnx⟩, smul_apply,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
              change (epsXi q p : ℂ) • (toComplex hq).symm (⟪(blk p).v, toEll2 hp ((toEll2 hp).symm h)⟫_ℂ) =
                ⟪(blk p).v, h⟫_ℂ • (toComplex hq).symm (epsXi q p : ℂ)
              rw [LinearIsometryEquiv.apply_symm_apply, ← map_smul, ← map_smul,
                smul_eq_mul, smul_eq_mul, mul_comm]
            · rw [ite_eq_right hnx, ite_eq_right (fun h => hnx h.2), zero_apply, smul_zero]
          · rw [ite_eq_right hlt, dite_eq_left hq, ite_eq_right (fun h => hlt h.1), smul_zero]
        · rw [lpProjOn_apply_notMem κ hq]
          change (0 : BlockSp (κ q)) = ⟪(blk p).v, h⟫_ℂ • f_c q
          dsimp only [f_c]; rw [dite_eq_right hq, smul_zero]
      · by_cases hnx : needsXi p
        · right; intro q hq hlt h0
          change κ q = false at hq
          have h1 : f_c q = 0 := h0
          dsimp only [f_c] at h1
          rw [dite_eq_left hq, ite_eq_left ⟨hlt, hnx⟩] at h1
          have h2 : (epsXi q p : ℂ) = 0 := (toComplex hq).symm.map_eq_zero_iff.1 h1
          exact (div_pos (mul_pos (by positivity) (wfWeight_pos (woOfOrd ord hwf).lt κ blk p))
            (by positivity)).ne' (Complex.ofReal_eq_zero.1 h2)
        · left; exact not_not.1 hnx
    hXi_inf_Nq := fun q p hlt hqt hp hNq hzero => by
      change κ q = true at hqt; change κ p = false at hp
      have hqf : ¬ κ q = false := by rw [hqt]; decide
      have hv := congrArg (fun F : BlockSp (κ p) →L[ℂ] BlockSp (κ q) =>
        toEll2 hqt (F ((toComplex hp).symm 1))) hzero
      rw [zero_apply, map_zero] at hv
      change toEll2 hqt (wfThmFCoup ord hwf κ blk W q p ((toComplex hp).symm 1)) = 0 at hv
      unfold wfThmFCoup at hv; dsimp only at hv
      rw [dite_eq_left hlt, dite_eq_right hqf, dite_eq_left hp, ite_eq_left hNq, smul_apply,
        map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hv
      change _ • toEll2 hqt ((toEll2 hqt).symm
        ((toComplex hp ((toComplex hp).symm 1)) • (blk q).u)) = 0 at hv
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
        one_smul] at hv
      have hu0 : (blk q).u ≠ 0 := fun h => wf_u_notMem_range d hGB hqt ⟨0, by rw [map_zero]; exact h.symm⟩
      have heps : ((((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) *
          wfWeight (woOfOrd ord hwf).lt κ blk p / (1 + ‖(blk q).u‖) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2
          (div_pos (mul_pos (by positivity) (wfWeight_pos (woOfOrd ord hwf).lt κ blk p)) (by positivity)).ne'
      exact hu0 ((smul_eq_zero.1 hv).resolve_left heps)
    hXi_inf_disj := fun q p hlt hqt hp hne => by
      change κ q = true at hqt; change κ p = false at hp
      have hqf : ¬ κ q = false := by rw [hqt]; decide
      change wfThmFCoup ord hwf κ blk W q p ≠ 0 at hne
      unfold wfThmFCoup at hne; dsimp only at hne
      rw [dite_eq_left hlt, dite_eq_right hqf, dite_eq_left hp] at hne
      by_contra hnot
      rw [ite_eq_right hnot] at hne
      exact hne rfl }⟩⟩

theorem xi_comp_eq {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hg : WFThmFGood d hB)
    {S : Set ℕ} (hS : S ⊆ {q : ℕ | d.κ q = false}) :
    lpProjOn d.κ S ∘L d.op hB ∘L lpProjOn d.κ S =
      lpToXi d.κ ∘L
        (ell2ProjOn {γ : {q : ℕ // d.κ q = false} | γ.1 ∈ S} ∘L hg.W ∘L
          ell2ProjOn {γ : {q : ℕ // d.κ q = false} | γ.1 ∈ S}) ∘L
        xiToLp d.κ := by
  have hS_eq : lpProjOn d.κ S = lpToXi d.κ ∘L
      ell2ProjOn {γ : {q : ℕ // d.κ q = false} | γ.1 ∈ S} ∘L xiToLp d.κ := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun q => ?_)
    change lpProjOn d.κ S x q =
      lpToXi d.κ (ell2ProjOn {γ : {r : ℕ // d.κ r = false} | γ.1 ∈ S} (xiToLp d.κ x)) q
    by_cases hq : q ∈ S
    · have hκq : d.κ q = false := hS hq
      rw [lpProjOn_apply_mem d.κ hq, lpToXi_apply_mem d.κ _ hκq,
        ell2ProjOn_apply_mem (show (⟨q, hκq⟩ : {r // d.κ r = false}) ∈ {γ | γ.1 ∈ S} from hq),
        xiToLp_apply, blockAsC_eq_toComplex hκq, LinearIsometryEquiv.symm_apply_apply]
    · rw [lpProjOn_apply_notMem d.κ hq]
      by_cases hκq : d.κ q = false
      · rw [lpToXi_apply_mem d.κ _ hκq,
          ell2ProjOn_apply_notMem (show (⟨q, hκq⟩ : {r // d.κ r = false}) ∉ {γ | γ.1 ∈ S} from hq),
          map_zero]
      · exact (lpToXi_apply_notMem d.κ _ hκq).symm
  refine ContinuousLinearMap.ext fun x => ?_
  change lpProjOn d.κ S (d.op hB (lpProjOn d.κ S x)) =
    lpToXi d.κ (ell2ProjOn _ (hg.W (ell2ProjOn _ (xiToLp d.κ x))))
  conv_lhs => rw [hS_eq]
  change lpToXi d.κ (ell2ProjOn _ (xiToLp d.κ (d.op hB (lpToXi d.κ (ell2ProjOn _ (xiToLp d.κ x)))))) = _
  rw [hg.hW_conj]

theorem norm_xi_comp_pow_le {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hg : WFThmFGood d hB)
    {S : Set ℕ} (hS : S ⊆ {q : ℕ | d.κ q = false})
    (hS_conv : ∀ a b c, a ∈ S → c ∈ S → d.κ b = false → d.ord.le a b → d.ord.le b c → b ∈ S)
    {b : ℕ} (hb : 1 ≤ b) :
    ‖(lpProjOn d.κ S ∘L d.op hB ∘L lpProjOn d.κ S) ^ b‖ ≤ ‖hg.W ^ b‖ := by
  set Y : Set {q : ℕ // d.κ q = false} := {γ | γ.1 ∈ S}
  have hY : ∀ a b c, a ∈ Y → c ∈ Y → d.ord.le a.1 b.1 → d.ord.le b.1 c.1 → b ∈ Y :=
    fun a b c ha hc hab hbc => hS_conv a.1 b.1 c.1 ha hc b.2 hab hbc
  rw [xi_comp_eq hg hS, lpToXi_comp_pow d.κ _ b hb]
  exact (norm_lpToXi_comp_le d.κ _).trans (hg.hW_int_norm Y hY b hb)

end WFThmFProof

end ISP
