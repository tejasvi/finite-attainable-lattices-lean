import ISP.WFOmegaStep1

/-!
# Theorem 11.1 (`ω + k` case): successor step for 1-dimensional `p` (`d.κ p = false`)

Proves `omega_succ_one` (`main.tex` l.2136–2143): in the successor step at a 1-dimensional block
`p`, either `L = ⊥`, or `L = countBlockSub d.κ p` and `↓° p ⊆ S`.

* Every infinite row `q ∈ U` forces `A_q (w q) ∈ ℂ u_q`, hence `w q = 0` since `u_q ∉ ran A_q` and
  `A_q` is injective.
* If `p ≠ f 0` or `¬ ctx.IsC2`, every `q ∈ G p ∩ U` has `p` as its unique 1-dimensional source in
  `leSet d p`, so row `q` gives `d.coup q p (w p) = 0`, contradicting `d.coup q p ≠ 0`. Hence
  `G p ∩ U = ∅`, `↓° p ⊆ S`, `Ξ ∩ U = ∅`, and `w = lpIncl p (w p)`.
* If `p = f 0` in case `(C2)`, the same argument eliminates all infinite `q ∈ G p ∩ U` (`N'_{f_0}
  ∩ U = ∅`). If `R ∩ U ≠ ∅`, then `R ∩ U` is a final segment `{r j | j₀ ≤ j}` and row `r j` reads
  `w_j * w(r (j+1)) + χ_j = 0`, forcing `‖w (r (j+1))‖ = χ_j / w_j ≥ j + 1` for all `j ≥ j₀`,
  contradicting `‖w (r (j+1))‖ ≤ ‖w‖`. Hence `R ∩ U = ∅`, `↓° p ⊆ S`, and `w = lpIncl p (w p)`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFOmegaProof

open CountOp DistG57 CountReal WFFinProof

theorem omega_succ_one {ctx : WFOmegaCtx} {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1}
    (hd : ctx.GoodOmega d) {p : ℕ} (hp : d.κ p = false) {S : Set ℕ}
    (hS_low : @IsLowerSet ℕ d.ord.toLE S) (hS_sub : S ⊆ ltSet d p)
    {L : Submodule ℂ (CountSp d.κ)}
    (hL_supp : ∀ x ∈ L, ∀ q ∉ leSet d p \ S, x q = 0)
    (hL_inv : ∀ x ∈ L,
      (lpProjOn d.κ (leSet d p \ S) ∘L d.op hB ∘L lpProjOn d.κ (leSet d p \ S)) x ∈ L)
    (hL_inj : ∀ x ∈ L, x p = 0 → x = 0) :
    L = ⊥ ∨ (L = countBlockSub d.κ p ∧ ∀ q, d.ord.lt q p → q ∈ S) := by
  classical
  by_cases hbot : L = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x₀, hx₀, hx₀0⟩ := (Submodule.ne_bot_iff L).1 hbot
  have hx₀p : x₀ p ≠ 0 := fun h => hx₀0 (hL_inj x₀ hx₀ h)
  set c₀ : ℂ := toComplex hp (x₀ p)
  have hc₀ : c₀ ≠ 0 := fun h => hx₀p ((toComplex hp).injective (by rwa [map_zero]))
  set w : CountSp d.κ := c₀⁻¹ • x₀
  have hw : w ∈ L := L.smul_mem c₀⁻¹ hx₀
  have hwp : toComplex hp (w p) = 1 := by
    change toComplex hp (c₀⁻¹ • x₀ p) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hc₀]
  have hL_span : ∀ x ∈ L, x = toComplex hp (x p) • w := fun x hx => by
    have hdiff : x - toComplex hp (x p) • w ∈ L := L.sub_mem hx (L.smul_mem _ hw)
    have hdp : (x - toComplex hp (x p) • w) p = 0 := by
      apply (toComplex hp).injective
      change toComplex hp (x p - toComplex hp (x p) • w p) = toComplex hp 0
      rw [map_sub, map_smul, map_zero, hwp, smul_eq_mul, mul_one, sub_self]
    exact sub_eq_zero.1 (hL_inj _ hdiff hdp)
  set V : Set ℕ := leSet d p \ S
  set U : Set ℕ := ltSet d p \ S
  have hpS : p ∉ S := fun h => @lt_irrefl ℕ d.wo.toPreorder p (hS_sub h)
  have hpV : p ∈ V := ⟨d.wo.le_refl p, hpS⟩
  have hproj_w : lpProjOn d.κ V w = w :=
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ V w).2 (mem_closedSumSub_iff.2 (hL_supp w hw))
  have hCw0 : lpProjOn d.κ V (d.op hB w) = 0 := by
    have hmem : lpProjOn d.κ V (d.op hB w) ∈ L := by
      have h := hL_inv w hw
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V w)) ∈ L at h
      rwa [hproj_w] at h
    refine hL_inj _ hmem ?_
    rw [lpProjOn_apply_mem d.κ hpV, wf_op_apply d hB hd.base]
    have hdiag : d.diag p (w p) = 0 := by
      apply (toComplex hp).injective
      rw [WFBaseData.diag, toComplex_diagOp hp, map_zero]
    rw [hdiag, zero_add]
    refine (tsum_congr fun r => ?_).trans tsum_zero
    split_ifs with hlt
    · have hrV : r ∉ V := fun hr =>
        @not_le_of_gt ℕ d.wo.toPreorder _ _ (gb_lt d hd.base p r hlt) hr.1
      rw [hL_supp w hw r hrV, map_zero]
    · rfl
  have hrow0 : ∀ q ∈ U, d.op hB w q = 0 := fun q hq => by
    have hqV : q ∈ V := ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hq.1, hq.2⟩
    have h := congrArg (fun z : CountSp d.κ => z q) hCw0
    rwa [lpProjOn_apply_mem d.κ hqV] at h
  -- Step 1: every infinite block `q ∈ U` has `w q = 0`.
  have hw_inf : ∀ q ∈ U, d.κ q = true → w q = 0 := by
    intro q hqU hqκ
    have h0 := hrow0 q hqU
    rw [wf_op_apply d hB hd.base] at h0
    have hhas : HasSum (fun r : ℕ => toEll2 hqκ (if d.ord.lt q r then d.coup q r (w r) else 0))
        (toEll2 hqκ (∑' r : ℕ, if d.ord.lt q r then d.coup q r (w r) else 0)) :=
      ((wf_hasSum_row d hd.base w q).summable.hasSum).mapL
        (toEll2 hqκ).toContinuousLinearEquiv.toContinuousLinearMap
    have hspan_mem : ∀ r : ℕ,
        toEll2 hqκ (if d.ord.lt q r then d.coup q r (w r) else 0) ∈ (ℂ ∙ d.u q) := fun r => by
      split_ifs with hlt
      · obtain ⟨f, hf⟩ := gb_coup_u d hd.base q r hlt hqκ
        rw [← blockAsEll2_eq_toEll2 hqκ, hf (w r)]
        exact Submodule.mem_span_singleton.2 ⟨f (w r), rfl⟩
      · rw [map_zero]; exact Submodule.zero_mem _
    have hsum_mem :
        toEll2 hqκ (∑' r : ℕ, if d.ord.lt q r then d.coup q r (w r) else 0) ∈ (ℂ ∙ d.u q) :=
      (Submodule.closed_of_finiteDimensional (ℂ ∙ d.u q)).mem_of_tendsto hhas
        (Eventually.of_forall fun s => Submodule.sum_mem _ fun r _ => hspan_mem r)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hsum_mem
    have h1 := congrArg (toEll2 hqκ) h0
    rw [map_add, map_zero, WFBaseData.diag, toEll2_diagOp hqκ, ← hc] at h1
    have hc0 : c = 0 := by
      by_contra hcne
      have hmem : d.u q ∈ Set.range ((d.β q : ℂ) • d.B q) :=
        ⟨-(c⁻¹ • toEll2 hqκ (w q)), by
          rw [map_neg, map_smul]
          have h2 : ((d.β q : ℂ) • d.B q) (toEll2 hqκ (w q)) = -(c • d.u q) :=
            eq_neg_of_add_eq_zero_left h1
          rw [h2, smul_neg, neg_neg, inv_smul_smul₀ hcne]⟩
      exact wf_u_notMem_range d hd.base hqκ hmem
    rw [hc0, zero_smul, add_zero] at h1
    obtain ⟨hBq, -, -, -, hβq, -⟩ := gb_inf d hd.base q hqκ
    exact (toEll2 hqκ).injective
      ((injective_smul_of_transitive hBq hβq (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
  -- Helper: if `q ∈ ctx.G p ∩ U` has `p` as its unique 1-dim source in `G ·`, contradiction.
  have hkill_unique : ∀ q ∈ U, q ∈ ctx.G p →
      (∀ r, d.κ r = false → q ∈ ctx.G r → r = p) → False := by
    intro q hqU hqGp huniq
    have h0 := hrow0 q hqU
    rw [wf_op_apply d hB hd.base] at h0
    have hdiag0 : d.diag q (w q) = 0 := by
      by_cases hqκ : d.κ q = true
      · rw [hw_inf q hqU hqκ, map_zero]
      · have hqf : d.κ q = false := Bool.eq_false_iff.2 hqκ
        apply (toComplex hqf).injective
        rw [WFBaseData.diag, toComplex_diagOp hqf, map_zero]
    rw [hdiag0, zero_add] at h0
    have hts : (∑' r : ℕ, if d.ord.lt q r then d.coup q r (w r) else 0) = d.coup q p (w p) := by
      rw [tsum_eq_single p]
      · rw [ite_eq_left (hd.ord_eq ▸ ctx.ord_lt_of_mem_G hqGp)]
      · intro r hrp
        split_ifs
        · by_cases hwr : w r = 0
          · rw [hwr, map_zero]
          · by_cases hGr : q ∈ ctx.G r
            · have hrV : r ∈ V := by by_contra h; exact hwr (hL_supp w hw r h)
              have hrU : r ∈ U :=
                ⟨@lt_of_le_of_ne ℕ d.wo.toPartialOrder _ _ hrV.1 hrp, hrV.2⟩
              have hrκ : d.κ r = false := by
                cases h : d.κ r with
                | false => rfl
                | true => exact absurd (hw_inf r hrU h) hwr
              exact absurd (huniq r hrκ hGr) hrp
            · rw [hd.coup_zero_of_notMem q r hGr, zero_apply]
        · rfl
    rw [hts] at h0
    apply hd.coup_ne_zero_of_mem q p hqGp
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = toComplex hp v • w p := by
      apply (toComplex hp).injective
      rw [map_smul, hwp, smul_eq_mul, mul_one]
    rw [hv, map_smul, h0, smul_zero, zero_apply]
  -- Step 2: `ctx.G p ∩ U = ∅`.
  have hGp_disj : ∀ q ∈ U, q ∉ ctx.G p := by
    intro q hqU hqGp
    by_cases hqκ : d.κ q = true
    · exact hkill_unique q hqU hqGp fun r hrκ hqr =>
        ctx.unique_oneDim_source_of_inf (hd.κ_eq ▸ hqκ) (hd.κ_eq ▸ hrκ) (hd.κ_eq ▸ hp) hqr hqGp
    · have hqf : ctx.κ q = false := hd.κ_eq ▸ (Bool.eq_false_iff.2 hqκ)
      rcases ctx.mem_R_or_F_of_false hqf with ⟨j, rfl⟩ | ⟨a, rfl⟩
      · rcases (ctx.mem_G_of_mem_R_oneDim (hd.κ_eq ▸ hp)).1 hqGp with hp_eq | ⟨hc2, hk, hp_eq⟩
        · -- `p = ctx.r (j + 1)`: any other 1-dim source `r'` would have `r' = f 0`, impossible in `leSet d p`!
          have h0 := hrow0 (ctx.r j) hqU
          rw [wf_op_apply d hB hd.base] at h0
          have hdiag0 : d.diag (ctx.r j) (w (ctx.r j)) = 0 := by
            apply (toComplex (Bool.eq_false_iff.2 hqκ)).injective
            rw [WFBaseData.diag, toComplex_diagOp _, map_zero]
          rw [hdiag0, zero_add] at h0
          have hts : (∑' r : ℕ, if d.ord.lt (ctx.r j) r then d.coup (ctx.r j) r (w r) else 0) =
              d.coup (ctx.r j) p (w p) := by
            rw [tsum_eq_single p]
            · rw [ite_eq_left (hd.ord_eq ▸ ctx.ord_lt_of_mem_G hqGp)]
            · intro r hrp
              split_ifs
              · by_cases hwr : w r = 0
                · rw [hwr, map_zero]
                · by_cases hGr : ctx.r j ∈ ctx.G r
                  · have hrV : r ∈ V := by by_contra h; exact hwr (hL_supp w hw r h)
                    have hrU : r ∈ U :=
                      ⟨@lt_of_le_of_ne ℕ d.wo.toPartialOrder _ _ hrV.1 hrp, hrV.2⟩
                    have hrκ : d.κ r = false := by
                      cases h : d.κ r with
                      | false => rfl
                      | true => exact absurd (hw_inf r hrU h) hwr
                    rcases (ctx.mem_G_of_mem_R_oneDim (hd.κ_eq ▸ hrκ)).1 hGr with rfl | ⟨_, hk, rfl⟩
                    · exact absurd hp_eq.symm hrp
                    · have hlt : d.wo.lt p (ctx.f ⟨0, hk⟩) :=
                        hp_eq ▸ gb_lt d hd.base _ _ (hd.ord_eq ▸ ctx.hrf (j + 1) ⟨0, hk⟩)
                      exact absurd hrU.1 (@lt_asymm ℕ d.wo.toPreorder _ _ hlt)
                  · rw [hd.coup_zero_of_notMem _ r hGr, zero_apply]
              · rfl
          rw [hts] at h0
          apply hd.coup_ne_zero_of_mem (ctx.r j) p hqGp
          refine ContinuousLinearMap.ext fun v => ?_
          have hv : v = toComplex hp v • w p := by
            apply (toComplex hp).injective; rw [map_smul, hwp, smul_eq_mul, mul_one]
          rw [hv, map_smul, h0, smul_zero, zero_apply]
        · -- Case `(C2)` and `p = ctx.f ⟨0, hk⟩`: `‖w (r (l + 1))‖ ≥ l + 1` for all `l ≥ j`!
          have hfin_seg : ∀ l, j ≤ l → ctx.r l ∈ U := fun l hjl => by
            have hlt_ord : d.ord.lt (ctx.r l) p := hp_eq ▸ (hd.ord_eq ▸ ctx.hrf l ⟨0, hk⟩)
            refine ⟨gb_lt d hd.base _ _ hlt_ord, fun hlS => hqU.2 ?_⟩
            exact hS_low (hd.ord_eq ▸ ctx.hr_le hjl) hlS
          have hbig : ∀ l, j ≤ l → ((l : ℝ) + 1) ≤ ‖w‖ := by
            intro l hjl
            have hlU : ctx.r l ∈ U := hfin_seg l hjl
            have h0 := hrow0 (ctx.r l) hlU
            rw [wf_op_apply d hB hd.base] at h0
            have hκl : d.κ (ctx.r l) = false := hd.κ_eq ▸ ctx.κ_r l
            have hκl1 : d.κ (ctx.r (l + 1)) = false := hd.κ_eq ▸ ctx.κ_r (l + 1)
            have hdiag0 : d.diag (ctx.r l) (w (ctx.r l)) = 0 := by
              apply (toComplex hκl).injective
              rw [WFBaseData.diag, toComplex_diagOp hκl, map_zero]
            rw [hdiag0, zero_add] at h0
            have hne_rp : ctx.r (l + 1) ≠ p :=
              hp_eq ▸ fun h => Set.disjoint_left.1 ctx.disjoint_R_F ⟨l + 1, rfl⟩ ⟨⟨0, hk⟩, h.symm⟩
            have hts : (∑' r : ℕ, if d.ord.lt (ctx.r l) r then d.coup (ctx.r l) r (w r) else 0) =
                d.coup (ctx.r l) (ctx.r (l + 1)) (w (ctx.r (l + 1))) + d.coup (ctx.r l) p (w p) := by
              have hfin : (∑' r : ℕ, if d.ord.lt (ctx.r l) r then d.coup (ctx.r l) r (w r) else 0) =
                  ∑ r ∈ ({ctx.r (l + 1), p} : Finset ℕ),
                    if d.ord.lt (ctx.r l) r then d.coup (ctx.r l) r (w r) else 0 := by
                refine tsum_eq_sum fun r hr => ?_
                have hr1 : r ≠ ctx.r (l + 1) := fun h => hr (Finset.mem_insert.2 (Or.inl h))
                have hr2 : r ≠ p := fun h => hr (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))
                split_ifs
                · by_cases hwr : w r = 0
                  · rw [hwr, map_zero]
                  · by_cases hGr : ctx.r l ∈ ctx.G r
                    · have hrV : r ∈ V := by by_contra h; exact hwr (hL_supp w hw r h)
                      have hrU : r ∈ U :=
                        ⟨@lt_of_le_of_ne ℕ d.wo.toPartialOrder _ _ hrV.1 hr2, hrV.2⟩
                      have hrκ : d.κ r = false := by
                        cases h : d.κ r with
                        | false => rfl
                        | true => exact absurd (hw_inf r hrU h) hwr
                      rcases (ctx.mem_G_of_mem_R_oneDim (hd.κ_eq ▸ hrκ)).1 hGr with h1 | ⟨_, hk', h2⟩
                      · exact absurd h1 hr1
                      · exact absurd (h2.trans hp_eq.symm) hr2
                    · rw [hd.coup_zero_of_notMem _ r hGr, zero_apply]
                · rfl
              rw [hfin, Finset.sum_pair hne_rp,
                ite_eq_left (hd.ord_eq ▸ ctx.hr l (l + 1) (Nat.lt_succ_self l)),
                ite_eq_left (hp_eq ▸ (hd.ord_eq ▸ ctx.hrf l ⟨0, hk⟩))]
            rw [hts] at h0
            have h1 := congrArg (toComplex hκl) h0
            rw [map_add, map_zero, ← blockAsC_eq_toComplex hκl, hd.coup_R_step l,
              blockAsC_eq_toComplex hκl1] at h1
            have h2 : toComplex hκl (d.coup (ctx.r l) p (w p)) = (hd.χ l : ℂ) := by
              subst hp_eq
              rw [← blockAsC_eq_toComplex hκl, hd.coup_f0_R hc2 hk l (w (ctx.f ⟨0, hk⟩)),
                blockAsC_eq_toComplex hp, hwp, mul_one]
            rw [h2] at h1
            have heq : (hd.w l : ℂ) * toComplex hκl1 (w (ctx.r (l + 1))) = -(hd.χ l : ℂ) :=
              eq_neg_of_add_eq_zero_left h1
            have hnorm_eq : hd.w l * ‖w (ctx.r (l + 1))‖ = hd.χ l := by
              have h := congrArg norm heq
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd.w_pos l).le,
                (toComplex hκl1).norm_map, norm_neg, Complex.norm_real,
                Real.norm_of_nonneg (hd.χ_pos l).le] at h
              exact h
            have hwχ : hd.w l * ((l : ℝ) + 1) ≤ hd.χ l :=
              (le_div_iff₀ (by positivity : (0 : ℝ) < (l : ℝ) + 1)).1 (hd.w_le_χ hc2 l)
            have hge : ((l : ℝ) + 1) ≤ ‖w (ctx.r (l + 1))‖ :=
              le_of_mul_le_mul_left (by linarith) (hd.w_pos l)
            exact hge.trans (norm_coord_le d.κ w (ctx.r (l + 1)))
          obtain ⟨M, hM⟩ := exists_nat_gt ‖w‖
          have h := hbig (max j M) (le_max_left j M)
          have hMle : (M : ℝ) ≤ ((max j M : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right j M)
          linarith
      · -- `q = ctx.f a`: unique 1-dim source in `G ·` is `ctx.f (a + 1)`!
        exact hkill_unique (ctx.f a) hqU hqGp fun r hrκ hqr => by
          obtain ⟨ha1, rfl⟩ := (ctx.mem_G_of_mem_F_oneDim (hd.κ_eq ▸ hrκ)).1 hqr
          obtain ⟨ha2, hp_eq⟩ := (ctx.mem_G_of_mem_F_oneDim (hd.κ_eq ▸ hp)).1 hqGp
          rw [hp_eq]
  -- Step 3: `↓° p ⊆ S`, `Ξ ∩ U = ∅`, and `L = countBlockSub d.κ p`.
  have hbelow : ∀ q, d.ord.lt q p → q ∈ S := by
    intro q hqp
    obtain ⟨g, hgG, hqg⟩ := ctx.G_generates (hd.ord_eq ▸ hqp)
    have hgp : d.ord.lt g p := hd.ord_eq ▸ ctx.ord_lt_of_mem_G hgG
    have hgS : g ∈ S := by
      by_contra hgnot
      exact hGp_disj g ⟨gb_lt d hd.base g p hgp, hgnot⟩ hgG
    exact hS_low (hd.ord_eq ▸ hqg) hgS
  have hno_one : ∀ k ∈ U, d.κ k ≠ false := fun k hkU hkκ => by
    rcases ctx.chain_false k p (hd.κ_eq ▸ hkκ) (hd.κ_eq ▸ hp) with hkp | hpk
    · have hklt : d.ord.lt k p :=
        @lt_of_le_of_ne ℕ d.ord _ _ (hd.ord_eq ▸ hkp) (@ne_of_lt ℕ d.wo.toPreorder _ _ hkU.1)
      exact hkU.2 (hbelow k hklt)
    · exact @not_le_of_gt ℕ d.wo.toPreorder _ _ hkU.1 (gb_le d hd.base (hd.ord_eq ▸ hpk))
  have hw_incl : w = lpIncl d.κ p (w p) := by
    refine lp.ext (funext fun q => ?_)
    by_cases hqp : q = p
    · subst hqp; rw [lpIncl_apply_self]
    · rw [lpIncl_apply_ne d.κ hqp]
      by_cases hqV : q ∈ V
      · have hqU : q ∈ U := ⟨@lt_of_le_of_ne ℕ d.wo.toPartialOrder _ _ hqV.1 hqp, hqV.2⟩
        by_cases hqκ : d.κ q = true
        · exact hw_inf q hqU hqκ
        · exact absurd (Bool.eq_false_iff.2 hqκ) (hno_one q hqU)
      · exact hL_supp w hw q hqV
  refine ⟨?_, hbelow⟩
  ext x
  constructor
  · intro hx
    rw [hL_span x hx, hw_incl, ← map_smul]
    exact lpIncl_mem_countBlockSub d.κ p _
  · rintro ⟨v, rfl⟩
    have hv : v = toComplex hp v • w p := by
      apply (toComplex hp).injective; rw [map_smul, hwp, smul_eq_mul, mul_one]
    have hxeq : lpIncl d.κ p v = toComplex hp v • w := by
      calc lpIncl d.κ p v = lpIncl d.κ p (toComplex hp v • w p) := congrArg _ hv
        _ = toComplex hp v • lpIncl d.κ p (w p) := map_smul _ _ _
        _ = toComplex hp v • w := by rw [← hw_incl]
    change lpIncl d.κ p v ∈ L
    rw [hxeq]
    exact L.smul_mem _ hw

end WFOmegaProof

end ISP
