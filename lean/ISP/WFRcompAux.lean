import ISP.Spec22
import ISP.CountOpAux
import ISP.DistDataExists

/-!
# Auxiliary operator, nilpotence, unrolling, and ratio bounds for Lemma 11.6 (`lem:Rcomp`)

This file establishes the operator identities and analytic helpers used in `ISP/WFRcomp.lean`:
1. Absolute summability of the off-diagonal coupling sum in `WFBaseData.op`, coordinate evaluation,
   and row decompositions on `R` and `F` (`lpProjOn_R_TV`, `lpProjOn_F_TV`).
2. Nilpotence `(S_F ^ k) (P_F y) = 0` on a finite chain `F` of cardinality `≤ k` with zero diagonal.
3. Abstract unrolling `unroll_proj` for `P (T^m x)` and norm splitting `norm_P_inf_le` on infinite
   blocks when coordinates `≺ i` vanish.
4. `ratioConst`, `barRatioConst`, and geometric sum bounds for `A_i = (β_i : ℂ) • B_i`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter

namespace WFRcompProof

/-! ### 1. Off-diagonal summability and coordinate evaluation of `WFBaseData.op` -/

/-- A single off-diagonal coupling term of `d.op hB` indexed by `(q, p) : ℕ × ℕ`. -/
noncomputable def wfOffTerm (d : WFBaseData) (qp : ℕ × ℕ) : CountSp d.κ →L[ℂ] CountSp d.κ := by
  classical
  exact if d.ord.lt qp.1 qp.2 then
    lpIncl d.κ qp.1 ∘L d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2 else 0

lemma norm_wfOffTerm_le (d : WFBaseData) (hd : d.GoodBase) (qp : ℕ × ℕ) :
    ‖wfOffTerm d qp‖ ≤ ((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1) := by
  unfold wfOffTerm
  split_ifs with hlt
  · calc ‖lpIncl d.κ qp.1 ∘L d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2‖
        ≤ ‖lpIncl d.κ qp.1‖ * ‖d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖d.coup qp.1 qp.2‖ * ‖lpProj d.κ qp.2‖) :=
          mul_le_mul (CountOp.norm_lpIncl_le d.κ qp.1)
            (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
      _ ≤ 1 * ((((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1)) * 1) := by
          gcongr
          · exact (hd.2.2.2.2.2.2 qp.1 qp.2 hlt).1
          · exact CountOp.norm_lpProj_le d.κ qp.2
      _ = ((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1) := by ring
  · rw [norm_zero]; positivity

lemma summable_wfOffTerm (d : WFBaseData) (hd : d.GoodBase) : Summable (wfOffTerm d) := by
  have h2 : Summable (fun q : ℕ => ((2 : ℝ)⁻¹) ^ (q + 1)) := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_left
      ((2 : ℝ)⁻¹)
    simpa [pow_succ'] using h
  have h4 : Summable (fun p : ℕ => ((4 : ℝ)⁻¹) ^ (p + 1)) := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num)).mul_left
      ((4 : ℝ)⁻¹)
    simpa [pow_succ'] using h
  have hprod : Summable (fun qp : ℕ × ℕ => ((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1)) := by
    classical
    refine summable_of_sum_le (c := (∑' q : ℕ, ((2 : ℝ)⁻¹) ^ (q + 1)) *
        (∑' p : ℕ, ((4 : ℝ)⁻¹) ^ (p + 1))) (fun _ => by positivity) fun s => ?_
    have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun qp hqp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hqp, Finset.mem_image_of_mem _ hqp⟩
    calc ∑ qp ∈ s, ((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1)
        ≤ ∑ qp ∈ s.image Prod.fst ×ˢ s.image Prod.snd,
            ((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ q ∈ s.image Prod.fst, ((2 : ℝ)⁻¹) ^ (q + 1)) *
            (∑ p ∈ s.image Prod.snd, ((4 : ℝ)⁻¹) ^ (p + 1)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => mul_comm _ _
      _ ≤ (∑' q : ℕ, ((2 : ℝ)⁻¹) ^ (q + 1)) * (∑' p : ℕ, ((4 : ℝ)⁻¹) ^ (p + 1)) :=
          mul_le_mul (h2.sum_le_tsum _ fun _ _ => by positivity)
            (h4.sum_le_tsum _ fun _ _ => by positivity)
            (Finset.sum_nonneg fun _ _ => by positivity)
            (tsum_nonneg fun _ => by positivity)
  exact Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_wfOffTerm_le d hd) hprod

lemma wfOp_apply_coord (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (y : CountSp d.κ) (q : ℕ) :
    d.op hB y q = d.diag q (y q) + ∑' qp : ℕ × ℕ, wfOffTerm d qp y q := by
  have hsum : Summable (wfOffTerm d) := summable_wfOffTerm d hd
  have hsum_y : Summable (fun qp : ℕ × ℕ => wfOffTerm d qp y) :=
    hsum.hasSum.map (ContinuousLinearMap.apply ℂ (CountSp d.κ) y)
      (ContinuousLinearMap.apply ℂ (CountSp d.κ) y).continuous |>.summable
  have htsum_y : (∑' qp : ℕ × ℕ, wfOffTerm d qp) y = ∑' qp : ℕ × ℕ, wfOffTerm d qp y :=
    (ContinuousLinearMap.apply ℂ (CountSp d.κ) y).map_tsum hsum
  have hcoord : (∑' qp : ℕ × ℕ, wfOffTerm d qp y) q = ∑' qp : ℕ × ℕ, wfOffTerm d qp y q :=
    (lpProj d.κ q).map_tsum hsum_y
  change (lpDiagCLM d.κ d.diag hB + ∑' qp : ℕ × ℕ, wfOffTerm d qp) y q = _
  rw [FunLike.coe_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply, htsum_y, hcoord]
  rfl

lemma wfOffTerm_apply_coord_of (d : WFBaseData) (qp : ℕ × ℕ) (y : CountSp d.κ) (q : ℕ)
    (hq : qp.1 = q) (hlt : d.ord.lt qp.1 qp.2) :
    wfOffTerm d qp y q = hq ▸ d.coup qp.1 qp.2 (y qp.2) := by
  subst hq
  unfold wfOffTerm
  simp only [hlt, ↓reduceIte, ContinuousLinearMap.comp_apply, CountOp.lpProj_apply,
    CountOp.lpIncl_apply_self]

lemma wfOffTerm_apply_coord_eq_zero (d : WFBaseData) (qp : ℕ × ℕ) (y : CountSp d.κ) (q : ℕ)
    (h : ¬ (qp.1 = q ∧ d.ord.lt qp.1 qp.2)) : wfOffTerm d qp y q = 0 := by
  unfold wfOffTerm
  by_cases hlt : d.ord.lt qp.1 qp.2
  · have hne : q ≠ qp.1 := fun heq => h ⟨heq.symm, hlt⟩
    simp only [hlt, ↓reduceIte, ContinuousLinearMap.comp_apply, CountOp.lpProj_apply,
      CountOp.lpIncl_apply_ne d.κ hne]
  · simp [hlt]

lemma diagOp_false_apply (b : Bool) (hb : b = false) (A : ell2 →L[ℂ] ell2) (v : BlockSp b) :
    diagOp b A v = 0 := by
  subst hb; rfl

lemma norm_blockAsEll2_true (b : Bool) (hb : b = true) (v : BlockSp b) :
    ‖v‖ = ‖blockAsEll2 b v‖ := by
  subst hb; rfl

/-! ### 2. Row decompositions on `R` and `F`, and nilpotence on `F` -/

lemma lpProjOn_subset_comp (κ : ℕ → Bool) {A B : Set ℕ} (hAB : A ⊆ B) :
    lpProjOn κ B ∘L lpProjOn κ A = lpProjOn κ A := by
  ext y q
  by_cases hq : q ∈ A
  · simp [CountOp.lpProjOn_apply_mem κ hq, CountOp.lpProjOn_apply_mem κ (hAB hq)]
  · by_cases hqB : q ∈ B
    · simp [CountOp.lpProjOn_apply_mem κ hqB, CountOp.lpProjOn_apply_notMem κ hq]
    · simp [CountOp.lpProjOn_apply_notMem κ hqB, CountOp.lpProjOn_apply_notMem κ hq]

lemma lpProjOn_subset_comp_left (κ : ℕ → Bool) {A B : Set ℕ} (hAB : A ⊆ B) :
    lpProjOn κ A ∘L lpProjOn κ B = lpProjOn κ A := by
  ext y q
  by_cases hq : q ∈ A
  · simp [CountOp.lpProjOn_apply_mem κ hq, CountOp.lpProjOn_apply_mem κ (hAB hq)]
  · simp [CountOp.lpProjOn_apply_notMem κ hq]

/-- Row decomposition of `P_R (T_V y)` into `S_R (P_R y)`, couplings from `F`, and couplings from
infinite blocks in `V`. -/
theorem lpProjOn_R_TV (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    {V R F : Set ℕ} (hRV : R ⊆ V) (hdisj : Disjoint R F)
    (hRκ : ∀ q ∈ R, d.κ q = false) (hFκ : ∀ q ∈ F, d.κ q = false)
    (hRsrc : ∀ q ∈ R, ∀ p ∈ V, d.ord.lt q p → d.coup q p ≠ 0 → p ∈ R ∨ p ∈ F ∨ d.κ p = true)
    (y : CountSp d.κ) :
    let T_V := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
    let S_R := lpProjOn d.κ R ∘L d.op hB ∘L lpProjOn d.κ R
    let P_inf := lpProjOn d.κ {p | p ∈ V ∧ d.κ p = true}
    lpProjOn d.κ R (T_V y) =
      S_R (lpProjOn d.κ R y) + lpProjOn d.κ R (T_V (lpProjOn d.κ F y)) +
        lpProjOn d.κ R (T_V (P_inf y)) := by
  intro T_V S_R P_inf
  have hSR_eq : S_R (lpProjOn d.κ R y) = lpProjOn d.κ R (T_V (lpProjOn d.κ R y)) := by
    have h1 : lpProjOn d.κ R ∘L lpProjOn d.κ V = lpProjOn d.κ R := lpProjOn_subset_comp_left d.κ hRV
    have h2 : lpProjOn d.κ V ∘L lpProjOn d.κ R = lpProjOn d.κ R := lpProjOn_subset_comp d.κ hRV
    calc S_R (lpProjOn d.κ R y)
        = (lpProjOn d.κ R ∘L d.op hB ∘L lpProjOn d.κ R) (lpProjOn d.κ R y) := rfl
      _ = lpProjOn d.κ R (d.op hB ((lpProjOn d.κ R ∘L lpProjOn d.κ R) y)) := rfl
      _ = lpProjOn d.κ R (d.op hB (lpProjOn d.κ R y)) := by rw [CountOp.lpProjOn_idem]
      _ = (lpProjOn d.κ R ∘L lpProjOn d.κ V) (d.op hB ((lpProjOn d.κ V ∘L lpProjOn d.κ R) y)) := by
          rw [h1, h2]
      _ = lpProjOn d.κ R (T_V (lpProjOn d.κ R y)) := rfl
  rw [hSR_eq, ← map_add, ← map_add, ← map_add, ← map_add]
  let z : CountSp d.κ := y - (lpProjOn d.κ R y + lpProjOn d.κ F y + P_inf y)
  suffices hzero : lpProjOn d.κ R (T_V z) = 0 by
    have hsub : lpProjOn d.κ R (T_V y) -
        lpProjOn d.κ R (T_V (lpProjOn d.κ R y + lpProjOn d.κ F y + P_inf y)) = 0 := by
      simpa [z] using hzero
    exact sub_eq_zero.mp hsub
  ext q
  by_cases hqR : q ∈ R
  · rw [CountOp.lpProjOn_apply_mem d.κ hqR]
    change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V z)) q = 0
    rw [CountOp.lpProjOn_apply_mem d.κ (hRV hqR), wfOp_apply_coord d hB hd]
    have hdiag0 : d.diag q (lpProjOn d.κ V z q) = 0 :=
      diagOp_false_apply (d.κ q) (hRκ q hqR) _ _
    rw [hdiag0, zero_add]
    have hterm0 : ∀ qp : ℕ × ℕ, wfOffTerm d qp (lpProjOn d.κ V z) q = 0 := by
      intro qp
      by_cases hcond : qp.1 = q ∧ d.ord.lt qp.1 qp.2
      · rcases hcond with ⟨hq1, hlt⟩
        rw [wfOffTerm_apply_coord_of d qp _ q hq1 hlt]
        subst hq1
        by_cases hpV : qp.2 ∈ V
        · by_cases hc0 : d.coup qp.1 qp.2 = 0
          · simp [hc0]
          · rw [CountOp.lpProjOn_apply_mem d.κ hpV]
            have hzp : z qp.2 = 0 := by
              have hdisj' : ¬ (qp.2 ∈ R ∧ qp.2 ∈ F) := fun ⟨h1, h2⟩ =>
                Set.disjoint_left.mp hdisj h1 h2
              rcases hRsrc qp.1 hqR qp.2 hpV hlt hc0 with hpR | hpF | hpT
              · have hpNF : qp.2 ∉ F := fun h => hdisj' ⟨hpR, h⟩
                have hpNT : qp.2 ∉ {p | p ∈ V ∧ d.κ p = true} := fun h =>
                  Bool.false_ne_true ((hRκ qp.2 hpR).symm.trans h.2)
                simp [z, P_inf, CountOp.lpProjOn_apply_mem d.κ hpR,
                  CountOp.lpProjOn_apply_notMem d.κ hpNF, CountOp.lpProjOn_apply_notMem d.κ hpNT]
              · have hpNR : qp.2 ∉ R := fun h => hdisj' ⟨h, hpF⟩
                have hpNT : qp.2 ∉ {p | p ∈ V ∧ d.κ p = true} := fun h =>
                  Bool.false_ne_true ((hFκ qp.2 hpF).symm.trans h.2)
                simp [z, P_inf, CountOp.lpProjOn_apply_notMem d.κ hpNR,
                  CountOp.lpProjOn_apply_mem d.κ hpF, CountOp.lpProjOn_apply_notMem d.κ hpNT]
              · have hpNR : qp.2 ∉ R := fun h => Bool.false_ne_true ((hRκ qp.2 h).symm.trans hpT)
                have hpNF : qp.2 ∉ F := fun h => Bool.false_ne_true ((hFκ qp.2 h).symm.trans hpT)
                have hpMem : qp.2 ∈ {p | p ∈ V ∧ d.κ p = true} := ⟨hpV, hpT⟩
                simp [z, P_inf, CountOp.lpProjOn_apply_notMem d.κ hpNR,
                  CountOp.lpProjOn_apply_notMem d.κ hpNF, CountOp.lpProjOn_apply_mem d.κ hpMem]
            rw [hzp, map_zero]
        · rw [CountOp.lpProjOn_apply_notMem d.κ hpV, map_zero]
      · exact wfOffTerm_apply_coord_eq_zero d qp _ q hcond
    rw [show (fun qp : ℕ × ℕ => wfOffTerm d qp (lpProjOn d.κ V z) q) = fun _ => 0 from
      funext hterm0, tsum_zero]
  · rw [CountOp.lpProjOn_apply_notMem d.κ hqR]; rfl

/-- Row decomposition of `P_F (T_V y)` into `S_F (P_F y)` and couplings from infinite blocks. -/
theorem lpProjOn_F_TV (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    {V F : Set ℕ} (hFV : F ⊆ V) (hFκ : ∀ q ∈ F, d.κ q = false)
    (hFsrc : ∀ q ∈ F, ∀ p ∈ V, d.ord.lt q p → d.coup q p ≠ 0 → p ∈ F ∨ d.κ p = true)
    (y : CountSp d.κ) :
    let T_V := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
    let S_F := lpProjOn d.κ F ∘L d.op hB ∘L lpProjOn d.κ F
    let P_inf := lpProjOn d.κ {p | p ∈ V ∧ d.κ p = true}
    lpProjOn d.κ F (T_V y) = S_F (lpProjOn d.κ F y) + lpProjOn d.κ F (T_V (P_inf y)) := by
  intro T_V S_F P_inf
  have hSF_eq : S_F (lpProjOn d.κ F y) = lpProjOn d.κ F (T_V (lpProjOn d.κ F y)) := by
    have h1 : lpProjOn d.κ F ∘L lpProjOn d.κ V = lpProjOn d.κ F := lpProjOn_subset_comp_left d.κ hFV
    have h2 : lpProjOn d.κ V ∘L lpProjOn d.κ F = lpProjOn d.κ F := lpProjOn_subset_comp d.κ hFV
    calc S_F (lpProjOn d.κ F y)
        = lpProjOn d.κ F (d.op hB ((lpProjOn d.κ F ∘L lpProjOn d.κ F) y)) := rfl
      _ = lpProjOn d.κ F (d.op hB (lpProjOn d.κ F y)) := by rw [CountOp.lpProjOn_idem]
      _ = (lpProjOn d.κ F ∘L lpProjOn d.κ V) (d.op hB ((lpProjOn d.κ V ∘L lpProjOn d.κ F) y)) := by
          rw [h1, h2]
      _ = lpProjOn d.κ F (T_V (lpProjOn d.κ F y)) := rfl
  rw [hSF_eq, ← map_add, ← map_add]
  let z : CountSp d.κ := y - (lpProjOn d.κ F y + P_inf y)
  suffices hzero : lpProjOn d.κ F (T_V z) = 0 by
    have hsub : lpProjOn d.κ F (T_V y) - lpProjOn d.κ F (T_V (lpProjOn d.κ F y + P_inf y)) = 0 := by
      simpa [z] using hzero
    exact sub_eq_zero.mp hsub
  ext q
  by_cases hqF : q ∈ F
  · rw [CountOp.lpProjOn_apply_mem d.κ hqF]
    change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V z)) q = 0
    rw [CountOp.lpProjOn_apply_mem d.κ (hFV hqF), wfOp_apply_coord d hB hd]
    have hdiag0 : d.diag q (lpProjOn d.κ V z q) = 0 :=
      diagOp_false_apply (d.κ q) (hFκ q hqF) _ _
    rw [hdiag0, zero_add]
    have hterm0 : ∀ qp : ℕ × ℕ, wfOffTerm d qp (lpProjOn d.κ V z) q = 0 := by
      intro qp
      by_cases hcond : qp.1 = q ∧ d.ord.lt qp.1 qp.2
      · rcases hcond with ⟨hq1, hlt⟩
        rw [wfOffTerm_apply_coord_of d qp _ q hq1 hlt]
        subst hq1
        by_cases hpV : qp.2 ∈ V
        · by_cases hc0 : d.coup qp.1 qp.2 = 0
          · simp [hc0]
          · rw [CountOp.lpProjOn_apply_mem d.κ hpV]
            have hzp : z qp.2 = 0 := by
              rcases hFsrc qp.1 hqF qp.2 hpV hlt hc0 with hpF | hpT
              · have hpNT : qp.2 ∉ {p | p ∈ V ∧ d.κ p = true} := fun h =>
                  Bool.false_ne_true ((hFκ qp.2 hpF).symm.trans h.2)
                simp [z, P_inf, CountOp.lpProjOn_apply_mem d.κ hpF,
                  CountOp.lpProjOn_apply_notMem d.κ hpNT]
              · have hpNF : qp.2 ∉ F := fun h => Bool.false_ne_true ((hFκ qp.2 h).symm.trans hpT)
                have hpMem : qp.2 ∈ {p | p ∈ V ∧ d.κ p = true} := ⟨hpV, hpT⟩
                simp [z, P_inf, CountOp.lpProjOn_apply_notMem d.κ hpNF,
                  CountOp.lpProjOn_apply_mem d.κ hpMem]
            rw [hzp, map_zero]
        · rw [CountOp.lpProjOn_apply_notMem d.κ hpV, map_zero]
      · exact wfOffTerm_apply_coord_eq_zero d qp _ q hcond
    rw [show (fun qp : ℕ × ℕ => wfOffTerm d qp (lpProjOn d.κ V z) q) = fun _ => 0 from
      funext hterm0, tsum_zero]
  · rw [CountOp.lpProjOn_apply_notMem d.κ hqF]; rfl

/-- Nilpotence of `S_F` on `P_F y`: for a finite `F` of size `≤ k` with zero diagonal,
`(S_F ^ j) (P_F y) = 0` for all `j ≥ k`. -/
theorem SF_pow_proj_eq_zero (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    {F : Set ℕ} {k : ℕ} (hFκ : ∀ q ∈ F, d.κ q = false) (hFfin : Set.Finite F)
    (hFcard : F.ncard ≤ k) :
    let S_F := lpProjOn d.κ F ∘L d.op hB ∘L lpProjOn d.κ F
    ∀ j, k ≤ j → ∀ y : CountSp d.κ, (S_F ^ j) (lpProjOn d.κ F y) = 0 := by
  classical
  intro S_F
  let Ffin : Finset ℕ := hFfin.toFinset
  have hmemF : ∀ q, q ∈ Ffin ↔ q ∈ F := fun q => hFfin.mem_toFinset
  have hcard_eq : Ffin.card = F.ncard := by
    rw [Set.ncard_eq_toFinset_card F hFfin]
  have hstep : ∀ j (y : CountSp d.κ) (q : ℕ),
      ((S_F ^ j) (lpProjOn d.κ F y)) q ≠ 0 →
      q ∈ F ∧ j ≤ (Ffin.filter (fun p => d.ord.lt q p)).card := by
    intro j
    induction j with
    | zero =>
      intro y q hne
      have hqF : q ∈ F := by
        by_contra h
        exact hne (by simpa [pow_zero] using CountOp.lpProjOn_apply_notMem d.κ h y)
      exact ⟨hqF, Nat.zero_le _⟩
    | succ j ih =>
      intro y q hne
      have hpow : (S_F ^ (j + 1)) (lpProjOn d.κ F y) = S_F ((S_F ^ j) (lpProjOn d.κ F y)) := by
        rw [pow_succ']; rfl
      rw [hpow] at hne
      have hqF : q ∈ F := by
        by_contra h
        exact hne (CountOp.lpProjOn_apply_notMem d.κ h _)
      rw [show S_F ((S_F ^ j) (lpProjOn d.κ F y)) q =
            d.op hB (lpProjOn d.κ F ((S_F ^ j) (lpProjOn d.κ F y))) q from
            CountOp.lpProjOn_apply_mem d.κ hqF _,
          wfOp_apply_coord d hB hd] at hne
      have hdiag0 : d.diag q (lpProjOn d.κ F ((S_F ^ j) (lpProjOn d.κ F y)) q) = 0 :=
        diagOp_false_apply (d.κ q) (hFκ q hqF) _ _
      rw [hdiag0, zero_add] at hne
      have hex : ∃ qp : ℕ × ℕ,
          wfOffTerm d qp (lpProjOn d.κ F ((S_F ^ j) (lpProjOn d.κ F y))) q ≠ 0 := by
        by_contra h
        have hz : (fun qp : ℕ × ℕ => wfOffTerm d qp (lpProjOn d.κ F ((S_F ^ j) (lpProjOn d.κ F y))) q) =
            fun _ => 0 := funext fun qp => by by_contra hqp; exact h ⟨qp, hqp⟩
        exact hne (by rw [hz, tsum_zero])
      obtain ⟨qp, hqp⟩ := hex
      have hcond : qp.1 = q ∧ d.ord.lt qp.1 qp.2 := by
        by_contra h; exact hqp (wfOffTerm_apply_coord_eq_zero d qp _ q h)
      rcases hcond with ⟨hq1, hlt⟩
      rw [wfOffTerm_apply_coord_of d qp _ q hq1 hlt] at hqp
      subst hq1
      have hpF : qp.2 ∈ F := by
        by_contra h
        exact hqp (by rw [CountOp.lpProjOn_apply_notMem d.κ h, map_zero])
      rw [CountOp.lpProjOn_apply_mem d.κ hpF] at hqp
      have hne_p : ((S_F ^ j) (lpProjOn d.κ F y)) qp.2 ≠ 0 := fun h0 => hqp (by rw [h0, map_zero])
      obtain ⟨_, hcard_p⟩ := ih y qp.2 hne_p
      have hss : Ffin.filter (fun r => d.ord.lt qp.2 r) ⊂ Ffin.filter (fun r => d.ord.lt qp.1 r) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨qp.2, Finset.mem_filter.mpr ⟨(hmemF _).mpr hpF, hlt⟩, fun hm => ?_⟩
          exact @lt_irrefl ℕ d.ord.toPreorder _ (Finset.mem_filter.mp hm).2
        · intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrF, hpr⟩
          exact Finset.mem_filter.mpr ⟨hrF, @lt_trans ℕ d.ord.toPreorder _ _ _ hlt hpr⟩
      have hlt_card := Finset.card_lt_card hss
      exact ⟨hqF, by omega⟩
  have hk_zero : ∀ y : CountSp d.κ, (S_F ^ k) (lpProjOn d.κ F y) = 0 := by
    intro y; ext q
    by_contra hne
    obtain ⟨hqF, hle⟩ := hstep k y q hne
    have hss : Ffin.filter (fun p => d.ord.lt q p) ⊂ Ffin := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨q, (hmemF q).mpr hqF, fun hm => @lt_irrefl ℕ d.ord.toPreorder _ (Finset.mem_filter.mp hm).2⟩
    have hlt_card := Finset.card_lt_card hss
    omega
  intro j hj y
  have hsub : j = (j - k) + k := by omega
  rw [hsub, pow_add]
  change (S_F ^ (j - k)) ((S_F ^ k) (lpProjOn d.κ F y)) = 0
  rw [hk_zero y, map_zero]

/-! ### 3. Abstract unrolling, coordinate splitting, and analytic bounds -/

/-- Unrolling identity for a projected iterate `P (T^m x)`. -/
theorem unroll_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T P S : E →L[ℂ] E) (x : E) (η : ℕ → E)
    (hstep : ∀ r, P ((T ^ (r + 1)) x) = S (P ((T ^ r) x)) + η r) :
    ∀ m, P ((T ^ m) x) = (S ^ m) (P x) + ∑ a ∈ Finset.range m, (S ^ a) (η (m - 1 - a)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hpowS : ∀ j z, S ((S ^ j) z) = (S ^ (j + 1)) z := fun j z => by
      rw [pow_succ']; rfl
    rw [hstep m, ih, map_add, map_sum, hpowS]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ' (fun a => (S ^ a) (η (m - a))) m]
    simp only [Nat.sub_zero, pow_zero]
    have h1 : (1 : E →L[ℂ] E) (η m) = η m := rfl
    rw [h1]
    have hsum : ∑ k ∈ Finset.range m, S ((S ^ k) (η (m - 1 - k))) =
        ∑ k ∈ Finset.range m, (S ^ (k + 1)) (η (m - (k + 1))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hpowS, show m - (k + 1) = m - 1 - k by omega]
    rw [hsum, add_assoc]

/-- Norm bound on infinite-block coordinates when all infinite blocks `≺ i` vanish. -/
theorem norm_P_inf_le (d : WFBaseData) {V : Set ℕ} {i : ℕ} (hiV : i ∈ V) (hiκ : d.κ i = true)
    (y : CountSp d.κ) (hy0 : ∀ q, d.wo.lt q i → d.κ q = true → y q = 0) :
    ‖lpProjOn d.κ {q | q ∈ V ∧ d.κ q = true} y‖ ≤
      ‖blockAsEll2 (d.κ i) (y i)‖ + ‖lpProjOn d.κ {q | d.wo.lt i q} y‖ := by
  let S₁ : Set ℕ := {q | q ∈ V ∧ d.κ q = true}
  let S₂ : Set ℕ := {q | q ∈ V ∧ d.κ q = true ∧ d.wo.lt i q}
  have heq : lpProjOn d.κ S₁ y = lpIncl d.κ i (y i) + lpProjOn d.κ S₂ y := by
    ext q
    rw [lp.coeFn_add, Pi.add_apply]
    by_cases hqi : q = i
    · subst q
      have h1 : i ∈ S₁ := ⟨hiV, hiκ⟩
      have h2 : i ∉ S₂ := fun h => @lt_irrefl ℕ d.wo.toPreorder _ h.2.2
      rw [CountOp.lpProjOn_apply_mem d.κ h1, CountOp.lpIncl_apply_self,
        CountOp.lpProjOn_apply_notMem d.κ h2, add_zero]
    · rw [CountOp.lpIncl_apply_ne d.κ hqi, zero_add]
      rcases @lt_trichotomy ℕ d.wo q i with hlt | heq' | hgt
      · have h2 : q ∉ S₂ := fun h => @lt_asymm ℕ d.wo.toPreorder _ _ hlt h.2.2
        rw [CountOp.lpProjOn_apply_notMem d.κ h2]
        by_cases h1 : q ∈ S₁
        · rw [CountOp.lpProjOn_apply_mem d.κ h1]; exact hy0 q hlt h1.2
        · exact CountOp.lpProjOn_apply_notMem d.κ h1 y
      · exact absurd heq' hqi
      · by_cases h1 : q ∈ S₁
        · have h2 : q ∈ S₂ := ⟨h1.1, h1.2, hgt⟩
          rw [CountOp.lpProjOn_apply_mem d.κ h1, CountOp.lpProjOn_apply_mem d.κ h2]
        · have h2 : q ∉ S₂ := fun h => h1 ⟨h.1, h.2.1⟩
          rw [CountOp.lpProjOn_apply_notMem d.κ h1, CountOp.lpProjOn_apply_notMem d.κ h2]
  have h1 : ‖lpIncl d.κ i (y i)‖ = ‖blockAsEll2 (d.κ i) (y i)‖ := by
    rw [CountOp.norm_lpIncl]
    exact norm_blockAsEll2_true (d.κ i) hiκ (y i)
  have h2 : ‖lpProjOn d.κ S₂ y‖ ≤ ‖lpProjOn d.κ {q | d.wo.lt i q} y‖ := by
    simpa only [one_mul] using
      CountOp.norm_le_of_coord_le d.κ zero_le_one (lpProjOn d.κ {q | d.wo.lt i q} y)
        (lpProjOn d.κ S₂ y) fun q => by
      rw [one_mul]
      by_cases hq : q ∈ S₂
      · have hq' : q ∈ {r | d.wo.lt i r} := hq.2.2
        rw [CountOp.lpProjOn_apply_mem d.κ hq, CountOp.lpProjOn_apply_mem d.κ hq']
      · rw [CountOp.lpProjOn_apply_notMem d.κ hq, norm_zero]; exact norm_nonneg _
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add h1.le h2)

/-- Geometric sum bound `∑_{a < m} 2^{-a} ≤ 2`. -/
lemma sum_inv_two_pow_le (m : ℕ) : ∑ a ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ a ≤ 2 := by
  have heq : ∀ n, ∑ a ∈ Finset.range n, ((2 : ℝ)⁻¹) ^ a = 2 - 2 * ((2 : ℝ)⁻¹) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq m]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) m]

/-- Ratio bound for the scaled operator `A = (β : ℂ) • B` under `TVProps B u m ψ` and `0 < β`. -/
lemma norm_smul_pow_le_ratioConst {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ}
    {ψ : ℕ → ℕ → ell2} {β : ℝ} (hTV : TVProps B u m ψ) (hβ : 0 < β) (r : ℕ) :
    0 ≤ ratioConst ((β : ℂ) • B) m r ∧
    ∀ n, r ≤ m n → ‖(((β : ℂ) • B) ^ (m n - r))‖ ≤
      ratioConst ((β : ℂ) • B) m r * ‖(((β : ℂ) • B) ^ m n)‖ := by
  let A : ell2 →L[ℂ] ell2 := (β : ℂ) • B
  have hnormA : ∀ k, ‖A ^ k‖ = β ^ k * ‖B ^ k‖ := fun k => by
    rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  have hratio : ∀ n, r ≤ m n → ‖A ^ (m n - r)‖ / ‖A ^ m n‖ =
      (β ^ r)⁻¹ * (‖B ^ (m n - r)‖ / ‖B ^ m n‖) := fun n hr => by
    rw [hnormA, hnormA]
    have hβpow : β ^ m n = β ^ r * β ^ (m n - r) := by rw [← pow_add, Nat.add_sub_of_le hr]
    have hβne : β ^ (m n - r) ≠ 0 := (pow_pos hβ _).ne'
    have hβrne : β ^ r ≠ 0 := (pow_pos hβ _).ne'
    rw [hβpow]; field_simp [hβne, hβrne]
  have hbdd : BddAbove {y : ℝ | ∃ n, r ≤ m n ∧ y = ‖A ^ (m n - r)‖ / ‖A ^ m n‖} := by
    obtain ⟨M, hM⟩ := hTV.2.2.1 r
    refine ⟨(β ^ r)⁻¹ * M, ?_⟩
    rintro y ⟨n, hr, rfl⟩
    rw [hratio n hr]
    exact mul_le_mul_of_nonneg_left (hM ⟨n, hr, rfl⟩) (inv_nonneg.mpr (pow_nonneg hβ.le _))
  have hle : ∀ n, r ≤ m n → ‖A ^ (m n - r)‖ / ‖A ^ m n‖ ≤ ratioConst A m r := fun n hr =>
    le_csSup hbdd ⟨n, hr, rfl⟩
  have hnonneg : 0 ≤ ratioConst A m r := by
    obtain ⟨n, hn⟩ := (hTV.1.eventually (Filter.eventually_ge_atTop r)).exists
    exact (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hle n hn)
  refine ⟨hnonneg, fun n hr => ?_⟩
  exact (div_le_iff₀ (DistG8.norm_smul_pow_pos hTV hβ (m n))).mp (hle n hr)

lemma ratioConst_le_barRatioConst (A : ell2 →L[ℂ] ell2) (m : ℕ → ℕ) {r N : ℕ} (hr : r ≤ N) :
    ratioConst A m r ≤ barRatioConst A m N :=
  Finset.le_sup' (f := fun j => ratioConst A m j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

lemma barRatioConst_nonneg {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ}
    {ψ : ℕ → ℕ → ell2} {β : ℝ} (hTV : TVProps B u m ψ) (hβ : 0 < β) (N : ℕ) :
    0 ≤ barRatioConst ((β : ℂ) • B) m N :=
  (norm_smul_pow_le_ratioConst hTV hβ 0).1.trans (ratioConst_le_barRatioConst _ m (Nat.zero_le N))

end WFRcompProof
end ISP
