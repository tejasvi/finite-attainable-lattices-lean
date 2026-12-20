import ISP.WFThmFSuccInf

/-!
# Successor step of the transfinite induction: one-dimensional block and combined step

Given `d : WFBaseData` with `WFThmFGood d hB`, `p : ℕ`, and `RealizesOn d hB (ltSet d p)`:
* Case `d.κ p = false` (`succ_one_block`): `M' = ℂ ∙ z` with `T_V z = 0`; infinite rows force
  `z q = 0` on infinite blocks (since `u_q ∉ ran A_q`), and `runblock_interval_min` on
  `Y = {γ ∈ Ξ | γ ∈ insert p U}` forces `Ξ ∩ U = ∅`, hence `countBlockSub d.κ p ≤ M` and
  `M = H_{insert p S}`.
* Combined successor step (`realizesOn_leSet_of_ltSet`): merges the `d.κ p = false` and
  `d.κ p = true` cases with the trivial `x p = 0` case to obtain `RealizesOn d hB (leSet d p)`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFThmFProof

open CountOp DistG57 CountReal WFFinProof

/-! ### Case B: one-dimensional successor block (`d.κ p = false`) -/

section SuccOne

theorem succ_one_block {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hg : WFThmFGood d hB)
    {p : ℕ} (hp : d.κ p = false) {S : Set ℕ} (hS : @IsLowerSet ℕ d.ord.toLE S)
    (hS_sub : S ⊆ ltSet d p) {M : Submodule ℂ (CountSp d.κ)} (hM : M ∈ Lat (d.op hB))
    (hMI : M ≤ closedSumSub (countBlockSub d.κ) (leSet d p))
    (hinter : M ⊓ closedSumSub (countBlockSub d.κ) (ltSet d p) = closedSumSub (countBlockSub d.κ) S)
    (hex : ∃ x ∈ M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ, x p ≠ 0) :
    @IsLowerSet ℕ d.ord.toLE (insert p S) ∧ M = closedSumSub (countBlockSub d.κ) (insert p S) := by
  classical
  set M' : Submodule ℂ (CountSp d.κ) := M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ
  set V : Set ℕ := leSet d p \ S
  set U : Set ℕ := ltSet d p \ S
  have hSM : closedSumSub (countBlockSub d.κ) S ≤ M := by rw [← hinter]; exact inf_le_left
  have hpS : p ∉ S := fun h => @lt_irrefl ℕ d.wo.toPreorder p (hS_sub h)
  have hpV : p ∈ V := ⟨d.wo.le_refl p, hpS⟩
  obtain ⟨_, hM'_supp, hM'_inv⟩ :=
    comp_inv_of_sub_closedSumSub hg.goodBase (isWoInit_leSet d p) hM hMI hSM
  have hzero_p : ∀ y ∈ M', y p = 0 → y = 0 := fun y hy hyp => by
    have hlt : y ∈ closedSumSub (countBlockSub d.κ) (ltSet d p) := by
      rw [mem_closedSumSub_iff]
      intro q hq
      by_cases hqp : q = p
      · exact hqp ▸ hyp
      · have hqle : q ∉ leSet d p := fun hle => by
          rw [leSet_eq_insert_ltSet] at hle; exact hq (hle.resolve_left hqp)
        exact hM'_supp y hy q fun h => hqle h.1
    have hyS : y ∈ closedSumSub (countBlockSub d.κ) S := by rw [← hinter]; exact ⟨hy.1, hlt⟩
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hyS hy.2)
  obtain ⟨z₀, hz₀M', hz₀p⟩ := hex
  have hα_ne : toComplex hp (z₀ p) ≠ 0 := fun h => hz₀p ((toComplex hp).map_eq_zero_iff.1 h)
  set z : CountSp d.κ := (toComplex hp (z₀ p))⁻¹ • z₀
  have hzM' : z ∈ M' := M'.smul_mem _ hz₀M'
  have hzp : toComplex hp (z p) = 1 := by
    change toComplex hp ((toComplex hp (z₀ p))⁻¹ • z₀ p) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hα_ne]
  have hzp_eq : z p = (toComplex hp).symm 1 := by
    rw [← hzp, LinearIsometryEquiv.symm_apply_apply]
  -- `T_V z = 0`.
  have hproj_z : lpProjOn d.κ V z = z :=
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ V z).2 (mem_closedSumSub_iff.2 (hM'_supp z hzM'))
  have hTz_zero : lpProjOn d.κ V (d.op hB z) = 0 := by
    have h1 : lpProjOn d.κ V (d.op hB z) ∈ M' := by
      have := hM'_inv z hzM'; change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V z)) ∈ M' at this
      rwa [hproj_z] at this
    refine hzero_p _ h1 ?_
    rw [lpProjOn_apply_mem d.κ hpV, op_coord_max hg (fun q hq =>
      hM'_supp z hzM' q fun hqV => @lt_irrefl ℕ d.wo.toPreorder p
        (@lt_of_lt_of_le ℕ d.wo.toPreorder _ _ _ hq hqV.1)), diag_false_eq_zero hp]
  -- Every infinite coordinate `z q` (`q ∈ U`) vanishes because `d.u q ∉ ran A_q`.
  have hz_inf : ∀ q ∈ U, d.κ q = true → z q = 0 := by
    intro q hqU hκq
    have hqV : q ∈ V := ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hqU.1, hqU.2⟩
    have hrow0 : d.op hB z q = 0 := by
      have := congrArg (fun w : CountSp d.κ => w q) hTz_zero
      rwa [lpProjOn_apply_mem d.κ hqV] at this
    rw [wf_op_apply d hB hg.goodBase] at hrow0
    have hts_mem : toEll2 hκq (∑' r : ℕ, if d.ord.lt q r then d.coup q r (z r) else 0) ∈
        ℂ ∙ d.u q := by
      have hrow_sum := wf_hasSum_row d hg.goodBase z q
      have hts_eq : (∑' r : ℕ, if d.ord.lt q r then d.coup q r (z r) else 0) =
          (∑' qp : ℕ × ℕ, wfOffTerm d qp) z q := by
        simp only [← hrow_sum.tsum_eq]
      rw [hts_eq]
      have hhas := hrow_sum.mapL (toEll2 hκq).toContinuousLinearEquiv.toContinuousLinearMap
      have hsp_closed : IsClosed ((ℂ ∙ d.u q : Submodule ℂ ell2) : Set ell2) :=
        Submodule.closed_of_finiteDimensional _
      have hterm : ∀ r : ℕ, toEll2 hκq (if d.ord.lt q r then d.coup q r (z r) else 0) ∈ ℂ ∙ d.u q := by
        intro r
        by_cases hlt : d.ord.lt q r
        · rw [ite_eq_left hlt]
          obtain ⟨f, hf⟩ := gb_coup_u d hg.goodBase q r hlt hκq
          have h1 := hf (z r)
          rw [blockAsEll2_eq_toEll2 hκq] at h1
          rw [h1]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
        · rw [ite_eq_right hlt, map_zero]; exact Submodule.zero_mem _
      exact hsp_closed.mem_of_tendsto hhas.tendsto_sum_nat (Eventually.of_forall fun N =>
        Submodule.sum_mem _ fun r _ => hterm r)
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 hts_mem
    have hA_eq : ((d.β q : ℂ) • d.B q) (toEll2 hκq (z q)) + α • d.u q = 0 := by
      have h1 := congrArg (toEll2 hκq) hrow0
      rw [map_add, map_zero, diag_eq_smul_B hκq, ← hα] at h1
      exact h1
    have hα0 : α = 0 := by
      by_contra hαne
      apply wf_u_notMem_range d hg.goodBase hκq
      refine ⟨-(α⁻¹ • toEll2 hκq (z q)), ?_⟩
      rw [map_neg, map_smul]
      have hneg : ((d.β q : ℂ) • d.B q) (toEll2 hκq (z q)) = -(α • d.u q) :=
        eq_neg_of_add_eq_zero_left hA_eq
      rw [hneg, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hαne, one_smul]
    rw [hα0, zero_smul, add_zero] at hA_eq
    have hinf_q := gb_inf d hg.goodBase q hκq
    have hB_ne : d.B q ≠ 0 := fun h0 => by
      obtain ⟨_, _, _, _, hpers⟩ := hinf_q.2.2.2.1.2.1
      obtain ⟨n, hn1⟩ := (hinf_q.2.2.2.1.1.eventually_ge_atTop 1).exists
      have hp0 := (hpers n).1
      rw [h0, zero_pow (by omega), norm_zero] at hp0
      exact lt_irrefl 0 hp0
    have hB_inj := injective_of_transitive_pos_pow hinf_q.1 hB_ne
    have hBq0 : d.B q (toEll2 hκq (z q)) = 0 :=
      (smul_eq_zero.1 hA_eq).resolve_left (Complex.ofReal_ne_zero.2 hinf_q.2.2.2.2.1.ne')
    exact (toEll2 hκq).injective (hB_inj (hBq0.trans (map_zero (d.B q)).symm) |>.trans
      (map_zero (toEll2 hκq)).symm)
  -- On `Ξ`, `W_Y y = 0` for `Y = {γ ∈ Ξ | γ ∈ insert p U}` forces `Ξ ∩ U = ∅`.
  let instXi : LinearOrder {q : ℕ // d.κ q = false} := xiLinearOrder d.ord d.κ hg.hchain
  have hα_wf : WellFounded instXi.lt :=
    xiLinearOrder_wf d.ord d.κ hg.hchain (Subrelation.wf (fun h => gb_lt d hg.goodBase _ _ h) hg.goodBase.1)
  set Y : Set {q : ℕ // d.κ q = false} := {γ | γ.1 ∈ V}
  have hY_int : ∀ a b c : {q : ℕ // d.κ q = false},
      a ∈ Y → c ∈ Y → instXi.le a b → instXi.le b c → b ∈ Y :=
    fun a b c ha hc hab hbc =>
      isConvex_of_isWoInit_diff d hg.goodBase (isWoInit_leSet d p) hS a.1 b.1 c.1 ha hc hab hbc
  have hYne : Y.Nonempty := ⟨⟨p, hp⟩, hpV⟩
  set y : lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 := xiToLp d.κ z
  have hz_eq_lp : z = lpToXi d.κ y := by
    refine lp.ext (funext fun q => ?_)
    rw [lpToXi_xiToLp]
    by_cases hκq : d.κ q = false
    · exact (lpProjOn_apply_mem d.κ hκq z).symm
    · rw [lpProjOn_apply_notMem d.κ hκq]
      by_cases hqV : q ∈ V
      · have hqp : q ≠ p := fun h => hκq (h ▸ hp)
        have hqU : q ∈ U := ⟨by
          have hle := hqV.1; rw [leSet_eq_insert_ltSet] at hle; exact hle.resolve_left hqp, hqV.2⟩
        exact hz_inf q hqU (Bool.eq_true_of_not_eq_false hκq)
      · exact hM'_supp z hzM' q hqV
  have hy_Y : y ∈ ell2Sub Y := mem_ell2Sub_iff.2 fun γ hγ => by
    rw [xiToLp_apply, blockAsC_eq_toComplex γ.2, hM'_supp z hzM' γ.1 hγ, map_zero]
  have hy_p : y ⟨p, hp⟩ = 1 := by rw [xiToLp_apply, blockAsC_eq_toComplex hp, hzp]
  have hy_ne : y ≠ 0 := fun h => one_ne_zero (by rw [← hy_p, h]; rfl)
  have hWy0 : (ell2ProjOn Y ∘L hg.W ∘L ell2ProjOn Y) y = 0 := by
    change ell2ProjOn Y (hg.W (ell2ProjOn Y y)) = 0
    rw [ell2ProjOn_eq_self_of_mem hy_Y, ← hg.hW_conj y, ← hz_eq_lp]
    refine lp.ext (funext fun γ => ?_)
    by_cases hγ : γ ∈ Y
    · rw [ell2ProjOn_apply_mem hγ, xiToLp_apply, blockAsC_eq_toComplex γ.2]
      have h0 : d.op hB z γ.1 = 0 := by
        have h1 := congrArg (fun w : CountSp d.κ => w γ.1) hTz_zero
        rwa [lpProjOn_apply_mem d.κ hγ] at h1
      rw [h0, map_zero]; rfl
    · rw [ell2ProjOn_apply_notMem hγ]; rfl
  have hmin_mem := @runblock_interval_min _ instXi hα_wf hg.W hg.hW2 Y hY_int hYne
    (ℂ ∙ y) (Submodule.closed_of_finiteDimensional _)
    ((Submodule.span_singleton_le_iff_mem _ _).2 hy_Y)
    (fun h => hy_ne ((Submodule.mem_bot ℂ).1 (h ▸ Submodule.mem_span_singleton_self y)))
    (fun w hw => by
      obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul, hWy0, smul_zero]; exact Submodule.zero_mem _)
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 hmin_mem
  have hmin_eq : hα_wf.min Y hYne = ⟨p, hp⟩ := by
    by_contra hne
    have h0 : α = 0 := by
      have h1 := congrArg (fun w : lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 => w ⟨p, hp⟩) hα
      change α * y ⟨p, hp⟩ = eAlpha (hα_wf.min Y hYne) ⟨p, hp⟩ at h1
      rw [hy_p, mul_one, eAlpha_apply_ne (Ne.symm hne)] at h1
      exact h1
    rw [h0, zero_smul] at hα
    have h1 := congrArg (fun w : lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 =>
      w (hα_wf.min Y hYne)) hα
    rw [eAlpha_apply_self] at h1
    exact one_ne_zero h1.symm
  -- Hence `U ∩ Ξ = ∅`.
  have hU_xi_empty : ∀ q ∈ U, d.κ q ≠ false := by
    intro q hqU hκq
    have hqY : (⟨q, hκq⟩ : {r // d.κ r = false}) ∈ Y :=
      ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hqU.1, hqU.2⟩
    have hnot_lt : ¬ d.ord.lt q p := fun hlt =>
      hα_wf.not_lt_min Y hqY (hmin_eq.symm ▸ hlt)
    rcases hg.hchain q p hκq hp with hle | hle
    · rcases @eq_or_lt_of_le ℕ d.ord _ _ hle with rfl | hlt
      · exact @lt_irrefl ℕ d.wo.toPreorder q hqU.1
      · exact hnot_lt hlt
    · exact @lt_irrefl ℕ d.wo.toPreorder p
        (@lt_of_le_of_lt ℕ d.wo.toPreorder _ _ _ (gb_le d hg.goodBase hle) hqU.1)
  -- Therefore `z = lpIncl p ((toComplex hp).symm 1) ∈ M`, so `countBlockSub d.κ p ≤ M`.
  have hz_single : z = lpIncl d.κ p ((toComplex hp).symm 1) := by
    refine lp.ext (funext fun q => ?_)
    by_cases hqp : q = p
    · subst hqp; rw [lpIncl_apply_self, hzp_eq]
    · rw [lpIncl_apply_ne d.κ hqp]
      by_cases hqV : q ∈ V
      · have hqU : q ∈ U := ⟨by
          have hle := hqV.1; rw [leSet_eq_insert_ltSet] at hle; exact hle.resolve_left hqp, hqV.2⟩
        exact hz_inf q hqU (Bool.eq_true_of_not_eq_false (hU_xi_empty q hqU))
      · exact hM'_supp z hzM' q hqV
  have hpM : countBlockSub d.κ p ≤ M := by
    rintro x ⟨v, rfl⟩
    have hv : lpIncl d.κ p v = toComplex hp v • z := by
      rw [hz_single, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
        LinearIsometryEquiv.symm_apply_apply]
    change lpIncl d.κ p v ∈ M
    rw [hv]; exact M.smul_mem _ hzM'.1
  -- Deduce `∀ q, d.ord.lt q p → q ∈ S`.
  have hbelow_xi : ∀ q, d.ord.lt q p → d.κ q = false → q ∈ S := by
    intro q hqp hκq
    by_contra hqS
    exact hU_xi_empty q ⟨gb_lt d hg.goodBase q p hqp, hqS⟩ hκq
  have hbelow : ∀ q, d.ord.lt q p → q ∈ S := by
    intro q hqp
    cases hκq : d.κ q
    · exact hbelow_xi q hqp hκq
    · by_contra hqS
      by_cases hex' : ∃ q', d.κ q' = false ∧ d.ord.lt q' p ∧ d.ord.le q q'
      · obtain ⟨q', hκq', hq'p, hqq'⟩ := hex'
        exact hqS (hS hqq' (hbelow_xi q' hq'p hκq'))
      · push Not at hex'
        have hqV : q ∈ V := ⟨@le_of_lt ℕ d.wo.toPreorder _ _ (gb_lt d hg.goodBase q p hqp), hqS⟩
        have h0 : d.op hB z q = 0 := by
          have := congrArg (fun w : CountSp d.κ => w q) hTz_zero
          rwa [lpProjOn_apply_mem d.κ hqV] at this
        have hqp_ne : q ≠ p := fun h => @lt_irrefl ℕ d.ord.toPreorder p (h ▸ hqp)
        rw [hz_single, wf_op_lpIncl_of_ne d hB hg.goodBase hqp_ne, ite_eq_left hqp] at h0
        apply hg.hXi_inf_Nq q p hqp hκq hp hex'
        refine ContinuousLinearMap.ext fun v => ?_
        have hv : v = toComplex hp v • (toComplex hp).symm 1 := by
          rw [← map_smul, smul_eq_mul, mul_one, LinearIsometryEquiv.symm_apply_apply]
        rw [hv, map_smul, h0, smul_zero, zero_apply]
  exact ⟨isLowerSet_insert_of_lt_mem hS hbelow,
    eq_closedSumSub_insert_of_block_le hM.1 hMI hinter hpM⟩

end SuccOne

/-! ### Combined successor step -/

/-- Successor step of the `d.wo`-induction: `RealizesOn d hB (ltSet d p) → RealizesOn d hB (leSet d p)`. -/
theorem realizesOn_leSet_of_ltSet (hPath : stmt_wf_path) (hAp : stmt_wf_Aprime.{0}) (hRc : stmt_wf_Rcomp)
    {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hg : WFThmFGood d hB)
    {p : ℕ} (hprev : RealizesOn d hB (ltSet d p)) : RealizesOn d hB (leSet d p) := by
  intro M hM hMI
  have hinter_lat : M ⊓ closedSumSub (countBlockSub d.κ) (ltSet d p) ∈ Lat (d.op hB) :=
    ⟨hM.1.inter (isClosed_closedSumSub d.κ _), fun x hx =>
      ⟨hM.2 x hx.1, wf_op_mem_closedSumSub_of_isLowerSet d hB hg.goodBase
        (isLowerSet_of_isWoInit d hg.goodBase (isWoInit_ltSet d p)) hx.2⟩⟩
  obtain ⟨S, hS, hS_sub, hinter⟩ := hprev _ hinter_lat inf_le_right
  set M' : Submodule ℂ (CountSp d.κ) := M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ
  by_cases hex : ∃ x ∈ M', x p ≠ 0
  · cases hp : d.κ p
    · obtain ⟨hins, hMeq⟩ := succ_one_block hg hp hS hS_sub hM hMI hinter hex
      exact ⟨insert p S, hins, Set.insert_subset (d.wo.le_refl p)
        (hS_sub.trans fun _ h => @le_of_lt ℕ d.wo.toPreorder _ _ h), hMeq⟩
    · obtain ⟨hins, hMeq⟩ := succ_inf_block hPath hAp hRc hg hp hS hS_sub hM hMI hinter hex
      exact ⟨insert p S, hins, Set.insert_subset (d.wo.le_refl p)
        (hS_sub.trans fun _ h => @le_of_lt ℕ d.wo.toPreorder _ _ h), hMeq⟩
  · push Not at hex
    have hM'_bot : M' = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
      have hlt : y ∈ closedSumSub (countBlockSub d.κ) (ltSet d p) := by
        rw [mem_closedSumSub_iff]
        intro q hq
        by_cases hqp : q = p
        · exact hqp ▸ hex y hy
        · have hqle : q ∉ leSet d p := fun hle => by
            rw [leSet_eq_insert_ltSet] at hle; exact hq (hle.resolve_left hqp)
          exact mem_closedSumSub_iff.1 (hMI hy.1) q hqle
      have hyS : y ∈ closedSumSub (countBlockSub d.κ) S := by rw [← hinter]; exact ⟨hy.1, hlt⟩
      exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hyS hy.2)
    have hSM : closedSumSub (countBlockSub d.κ) S ≤ M := by rw [← hinter]; exact inf_le_left
    have : CompleteSpace ↥(closedSumSub (countBlockSub d.κ) S) :=
      (isClosed_closedSumSub d.κ S).completeSpace_coe
    have hdec : closedSumSub (countBlockSub d.κ) S ⊔ M' = M := by
      rw [show M' = (closedSumSub (countBlockSub d.κ) S)ᗮ ⊓ M from inf_comm _ _]
      exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hSM
    rw [hM'_bot, sup_bot_eq] at hdec
    exact ⟨S, hS, hS_sub.trans fun _ h => @le_of_lt ℕ d.wo.toPreorder _ _ h, hdec.symm⟩

end WFThmFProof

end ISP
