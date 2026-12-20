import ISP.WFFinStep1

/-!
# Theorem 11.1 (finite `Ξ`): successor step Case 1 (`δ(p) = 1`) and Case 2 Step 2 (`δ(p) = ∞`)

Proves the two remaining components of the successor step (`main.tex` l.1966–1970, l.1994–1998):
* `wf_case_one` (`d.κ p = false`): every infinite row `q ∈ U` forces `A_q g_q ∈ ℂ u_q`, hence
  `g_q = 0` since `u_q ∉ ran A_q` and `A_q` is injective; condition `(†)` then rules out any
  nonzero coupling `c_{qp}` with `q ∈ U`, so the generating property gives `↓° p ⊆ S`, the chain
  property forces `Ξ ∩ U = ∅`, and `M' = countBlockSub d.κ p`.
* `wf_case_inf_step2` (`d.κ p = true`, all infinite blocks in `U` vanish): compactness on the
  finite-dimensional space `H_{Ξ ∩ U}` yields bounded functionals `⟪g_k, ·⟫` satisfying the
  adjoint recurrence `A_p^* g_k = ∑_{j ∈ U₁, k < j} ᾱ_{kj} g_j + [c_{kp} ≠ 0] v_{kp}`;
  `d.wo`-height induction down the finite set `U₁ = Ξ ∩ U` uses `v_{kp} ∉ ran A_p^*` and
  injectivity of `A_p^*` to force `g_k = 0`, hence `M' = countBlockSub d.κ p`, `c_{qp} = 0` for
  all `q ∈ U`, and `↓° p ⊆ S`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFFinProof

open CountOp DistG57 CountReal

/-! ### Successor step, Case 1 (`d.κ p = false`) -/

section CaseOne

theorem wf_case_one {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} {N : ℕ} (hd : d.GoodFin N)
    {p : ℕ} (hp : d.κ p = false) {S : Set ℕ} (hS_low : @IsLowerSet ℕ d.ord.toLE S)
    (hS_sub : S ⊆ ltSet d p) {L : Submodule ℂ (CountSp d.κ)}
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
  have hL_span : ∀ x ∈ L, x = toComplex hp (x p) • w := by
    intro x hx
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
    rw [lpProjOn_apply_mem d.κ hpV, wf_op_apply d hB hd.1]
    have hdiag : d.diag p (w p) = 0 := by
      apply (toComplex hp).injective
      rw [WFBaseData.diag, toComplex_diagOp hp, map_zero]
    rw [hdiag, zero_add]
    refine (tsum_congr fun r => ?_).trans tsum_zero
    split_ifs with hlt
    · have hrV : r ∉ V := fun hr => @not_le_of_gt ℕ d.wo.toPreorder _ _ (gb_lt d hd.1 p r hlt) hr.1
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
    rw [wf_op_apply d hB hd.1] at h0
    have hhas : HasSum (fun r : ℕ => toEll2 hqκ (if d.ord.lt q r then d.coup q r (w r) else 0))
        (toEll2 hqκ (∑' r : ℕ, if d.ord.lt q r then d.coup q r (w r) else 0)) :=
      ((wf_hasSum_row d hd.1 w q).summable.hasSum).mapL
        (toEll2 hqκ).toContinuousLinearEquiv.toContinuousLinearMap
    have hspan_mem : ∀ r : ℕ,
        toEll2 hqκ (if d.ord.lt q r then d.coup q r (w r) else 0) ∈ (ℂ ∙ d.u q) := fun r => by
      split_ifs with hlt
      · obtain ⟨f, hf⟩ := gb_coup_u d hd.1 q r hlt hqκ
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
      exact wf_u_notMem_range d hd.1 hqκ hmem
    rw [hc0, zero_smul, add_zero] at h1
    obtain ⟨hBq, -, -, -, hβq, -⟩ := gb_inf d hd.1 q hqκ
    have hinj := injective_smul_of_transitive hBq hβq
    exact (toEll2 hqκ).injective ((hinj (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
  -- Step 2: no `q ∈ U` with `d.ord.lt q p` has `d.coup q p ≠ 0`.
  have hcoup_zero : ∀ q ∈ U, d.ord.lt q p → d.coup q p = 0 := by
    intro q hqU hqp
    by_contra hcne
    have h0 := hrow0 q hqU
    rw [wf_op_apply d hB hd.1] at h0
    have hdiag0 : d.diag q (w q) = 0 := by
      by_cases hqκ : d.κ q = true
      · rw [hw_inf q hqU hqκ, map_zero]
      · have hqf : d.κ q = false := Bool.eq_false_iff.2 hqκ
        apply (toComplex hqf).injective
        rw [WFBaseData.diag, toComplex_diagOp hqf, map_zero]
    rw [hdiag0, zero_add] at h0
    have hts : (∑' r : ℕ, if d.ord.lt q r then d.coup q r (w r) else 0) = d.coup q p (w p) := by
      rw [tsum_eq_single p]
      · rw [ite_eq_left hqp]
      · intro r hrp
        split_ifs with hqr
        · by_cases hwr : w r = 0
          · rw [hwr, map_zero]
          · by_cases hcr : d.coup q r = 0
            · rw [hcr, zero_apply]
            · have hrV : r ∈ V := by by_contra h; exact hwr (hL_supp w hw r h)
              have hrU : r ∈ U :=
                ⟨@lt_of_le_of_ne ℕ d.wo.toPartialOrder _ _ hrV.1 hrp, hrV.2⟩
              have hrκ : d.κ r = false := by
                cases h : d.κ r with
                | false => rfl
                | true => exact absurd (hw_inf r hrU h) hwr
              exact absurd (gf_dag hd q r p hqr hqp hrκ hp hcr hcne) hrp
        · rfl
    rw [hts] at h0
    apply hcne
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = toComplex hp v • w p := by
      apply (toComplex hp).injective
      rw [map_smul, hwp, smul_eq_mul, mul_one]
    rw [hv, map_smul, h0, smul_zero, zero_apply]
  -- Step 3: `↓° p ⊆ S`.
  have hbelow : ∀ q, d.ord.lt q p → q ∈ S := by
    intro q hqp
    obtain ⟨g, hqg, hgp, hcgp⟩ := gf_gen hd p q hqp
    have hgS : g ∈ S := by
      by_contra hgnot
      exact hcgp (hcoup_zero g ⟨gb_lt d hd.1 g p hgp, hgnot⟩ hgp)
    exact hS_low hqg hgS
  -- Step 4: `Ξ ∩ U = ∅`, hence `w = lpIncl p (w p)`.
  have hno_one : ∀ k ∈ U, d.κ k ≠ false := by
    intro k hkU hkκ
    rcases gf_chain hd k p hkκ hp with hkp | hpk
    · have hklt : d.ord.lt k p :=
        @lt_of_le_of_ne ℕ d.ord _ _ hkp (@ne_of_lt ℕ d.wo.toPreorder _ _ hkU.1)
      exact hkU.2 (hbelow k hklt)
    · exact @not_le_of_gt ℕ d.wo.toPreorder _ _ hkU.1 (gb_le d hd.1 hpk)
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
      apply (toComplex hp).injective
      rw [map_smul, hwp, smul_eq_mul, mul_one]
    have hxeq : lpIncl d.κ p v = toComplex hp v • w := by
      calc lpIncl d.κ p v = lpIncl d.κ p (toComplex hp v • w p) := congrArg _ hv
        _ = toComplex hp v • lpIncl d.κ p (w p) := map_smul _ _ _
        _ = toComplex hp v • w := by rw [← hw_incl]
    change lpIncl d.κ p v ∈ L
    rw [hxeq]
    exact L.smul_mem _ hw

end CaseOne

/-! ### Successor step, Case 2 Step 2 (`d.κ p = true`, all infinite blocks in `U` vanish) -/

section CaseInfStep2

theorem finiteDimensional_closedSumSub_fin_false (κ : ℕ → Bool) {U₁ : Set ℕ}
    (hU₁_fin : U₁.Finite) (hU₁ : ∀ q ∈ U₁, κ q = false) :
    FiniteDimensional ℂ ↥(closedSumSub (countBlockSub κ) U₁) := by
  classical
  let Φ : ↥(closedSumSub (countBlockSub κ) U₁) →ₗ[ℂ] (hU₁_fin.toFinset → ℂ) :=
    { toFun := fun x q => toComplex (hU₁ q.1 (hU₁_fin.mem_toFinset.1 q.2)) (x.1 q.1)
      map_add' := fun x y => funext fun q =>
        map_add (toComplex (hU₁ q.1 (hU₁_fin.mem_toFinset.1 q.2))) (x.1 q.1) (y.1 q.1)
      map_smul' := fun c x => funext fun q =>
        map_smul (toComplex (hU₁ q.1 (hU₁_fin.mem_toFinset.1 q.2))) c (x.1 q.1) }
  have hΦinj : Function.Injective Φ := by
    intro x y hxy
    refine Subtype.ext (lp.ext (funext fun q => ?_))
    by_cases hq : q ∈ U₁
    · exact (toComplex (hU₁ q hq)).injective (congrFun hxy ⟨q, hU₁_fin.mem_toFinset.2 hq⟩)
    · rw [mem_closedSumSub_iff.1 x.2 q hq, mem_closedSumSub_iff.1 y.2 q hq]
  exact FiniteDimensional.of_injective Φ hΦinj

theorem exists_bound_on_oneDim_wf {κ : ℕ → Bool} {p : ℕ} (hp : κ p = true)
    {U₁ : Set ℕ} (hU₁_fin : U₁.Finite) (hU₁ : ∀ q ∈ U₁, κ q = false)
    {L : Submodule ℂ (CountSp κ)} (hL_cl : IsClosed (L : Set (CountSp κ)))
    (hsplit : ∀ x ∈ L, x = lpProjOn κ U₁ x + lpIncl κ p (x p))
    (hinj : ∀ x ∈ L, x p = 0 → x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ L, ‖lpProjOn κ U₁ x‖ ≤ C * ‖toEll2 hp (x p)‖ := by
  by_contra hnb
  have hex : ∀ n : ℕ, ∃ x ∈ L, ((n : ℝ) + 1) * ‖toEll2 hp (x p)‖ < ‖lpProjOn κ U₁ x‖ := by
    intro n; by_contra h; push Not at h; exact hnb ⟨(n : ℝ) + 1, by positivity, h⟩
  choose x hxL hxlt using hex
  have hpos : ∀ n, 0 < ‖lpProjOn κ U₁ (x n)‖ := fun n =>
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hxlt n)
  let z : ℕ → CountSp κ := fun n => ((‖lpProjOn κ U₁ (x n)‖ : ℂ)⁻¹) • x n
  have hzL : ∀ n, z n ∈ L := fun n => L.smul_mem _ (hxL n)
  have hz_proj : ∀ n, ‖lpProjOn κ U₁ (z n)‖ = 1 := fun n => by
    change ‖lpProjOn κ U₁ (((‖lpProjOn κ U₁ (x n)‖ : ℂ)⁻¹) • x n)‖ = 1
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hpos n).le,
      inv_mul_cancel₀ (hpos n).ne']
  have hz_p : ∀ n, ‖lpIncl κ p (z n p)‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    rw [norm_lpIncl, ← (toEll2 hp).norm_map]
    change ‖toEll2 hp (((‖lpProjOn κ U₁ (x n)‖ : ℂ)⁻¹) • x n p)‖ ≤ 1 / ((n : ℝ) + 1)
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hpos n).le,
      le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_assoc,
      inv_mul_le_iff₀ (hpos n), mul_one, mul_comm]
    exact (hxlt n).le
  have hz_p_lim : Tendsto (fun n => lpIncl κ p (z n p)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) hz_p tendsto_one_div_add_atTop_nhds_zero_nat)
  set H₁ : Submodule ℂ (CountSp κ) := closedSumSub (countBlockSub κ) U₁
  have : FiniteDimensional ℂ ↥H₁ := finiteDimensional_closedSumSub_fin_false κ hU₁_fin hU₁
  have : ProperSpace ↥H₁ := FiniteDimensional.proper ℂ ↥H₁
  let y : ℕ → ↥H₁ := fun n => ⟨lpProjOn κ U₁ (z n), lpProjOn_mem_closedSumSub κ U₁ (z n)⟩
  have hy_sph : ∀ n, y n ∈ Metric.sphere (0 : ↥H₁) 1 := fun n => by
    rw [Metric.mem_sphere, dist_zero_right, ← Submodule.norm_coe]; exact hz_proj n
  obtain ⟨y₀, hy₀_sph, φ, hφ_mono, hφ_lim⟩ := (isCompact_sphere (0 : ↥H₁) 1).tendsto_subseq hy_sph
  have hy_lim : Tendsto (fun n => lpProjOn κ U₁ (z (φ n))) atTop (𝓝 (y₀ : CountSp κ)) :=
    (continuous_subtype_val.tendsto y₀).comp hφ_lim
  have hp_lim : Tendsto (fun n => lpIncl κ p (z (φ n) p)) atTop (𝓝 0) :=
    hz_p_lim.comp hφ_mono.tendsto_atTop
  have hz_lim : Tendsto (fun n => z (φ n)) atTop (𝓝 (y₀ : CountSp κ)) := by
    have hsum := hy_lim.add hp_lim
    rw [add_zero] at hsum
    exact hsum.congr fun n => (hsplit (z (φ n)) (hzL (φ n))).symm
  have hy₀L : (y₀ : CountSp κ) ∈ L :=
    hL_cl.mem_of_tendsto hz_lim (Eventually.of_forall fun n => hzL (φ n))
  have hpU₁ : p ∉ U₁ := fun h => Bool.false_ne_true ((hU₁ p h).symm.trans hp)
  have hy₀p : (y₀ : CountSp κ) p = 0 := mem_closedSumSub_iff.1 y₀.2 p hpU₁
  have hy₀0 : (y₀ : CountSp κ) = 0 := hinj _ hy₀L hy₀p
  rw [Metric.mem_sphere, dist_zero_right, ← Submodule.norm_coe, hy₀0, norm_zero] at hy₀_sph
  exact zero_ne_one hy₀_sph

theorem wf_case_inf_step2 {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} {N : ℕ} (hd : d.GoodFin N)
    {p : ℕ} (hp : d.κ p = true) {S : Set ℕ} (hS_low : @IsLowerSet ℕ d.ord.toLE S)
    (hS_sub : S ⊆ ltSet d p) {L : Submodule ℂ (CountSp d.κ)}
    (hL_cl : IsClosed (L : Set (CountSp d.κ)))
    (hL_supp : ∀ x ∈ L, ∀ q ∉ leSet d p \ S, x q = 0)
    (hL_inv : ∀ x ∈ L,
      (lpProjOn d.κ (leSet d p \ S) ∘L d.op hB ∘L lpProjOn d.κ (leSet d p \ S)) x ∈ L)
    (hL_inj : ∀ x ∈ L, x p = 0 → x = 0)
    (hinf0 : ∀ i ∈ ltSet d p \ S, d.κ i = true → ∀ x ∈ L, x i = 0) :
    L = ⊥ ∨ (L = countBlockSub d.κ p ∧ ∀ q, d.ord.lt q p → q ∈ S) := by
  classical
  by_cases hbot : L = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨hBp, -, -, -, hβp, -⟩ := gb_inf d hd.1 p hp
  set A_p : ell2 →L[ℂ] ell2 := (d.β p : ℂ) • d.B p
  set V : Set ℕ := leSet d p \ S
  set U : Set ℕ := ltSet d p \ S
  set U₁ : Set ℕ := {q : ℕ | q ∈ U ∧ d.κ q = false}
  have hpS : p ∉ S := fun h => @lt_irrefl ℕ d.wo.toPreorder p (hS_sub h)
  have hpV : p ∈ V := ⟨d.wo.le_refl p, hpS⟩
  have hpU₁ : p ∉ U₁ := fun h => @lt_irrefl ℕ d.wo.toPreorder p h.1.1
  have hU₁_fin : U₁.Finite := (gf_xi_fin hd).subset fun q hq => hq.2
  have hL_proj : ∀ x ∈ L, lpProjOn d.κ V x = x := fun x hx =>
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ V x).2 (mem_closedSumSub_iff.2 (hL_supp x hx))
  let π_p : CountSp d.κ →L[ℂ] ell2 :=
    (toEll2 hp).toContinuousLinearEquiv.toContinuousLinearMap ∘L lpProj d.κ p
  have hπ_p : ∀ x : CountSp d.κ, π_p x = toEll2 hp (x p) := fun _ => rfl
  have hsplit : ∀ x ∈ L, x = lpProjOn d.κ U₁ x + lpIncl d.κ p (x p) := by
    intro x hx
    refine lp.ext (funext fun q => ?_)
    change x q = lpProjOn d.κ U₁ x q + lpIncl d.κ p (x p) q
    by_cases hqp : q = p
    · subst hqp
      rw [lpProjOn_apply_notMem d.κ hpU₁, lpIncl_apply_self, zero_add]
    · rw [lpIncl_apply_ne d.κ hqp, add_zero]
      by_cases hqU₁ : q ∈ U₁
      · exact (lpProjOn_apply_mem d.κ hqU₁ x).symm
      · rw [lpProjOn_apply_notMem d.κ hqU₁]
        by_cases hqV : q ∈ V
        · have hqU : q ∈ U := ⟨@lt_of_le_of_ne ℕ d.wo.toPartialOrder _ _ hqV.1 hqp, hqV.2⟩
          by_cases hqκ : d.κ q = true
          · exact hinf0 q hqU hqκ x hx
          · exact absurd ⟨hqU, Bool.eq_false_iff.2 hqκ⟩ hqU₁
        · exact hL_supp x hx q hqV
  have hC_p : ∀ x ∈ L, π_p (lpProjOn d.κ V (d.op hB x)) = A_p (π_p x) := by
    intro x hx
    rw [hπ_p, hπ_p, lpProjOn_apply_mem d.κ hpV, wf_op_apply d hB hd.1]
    have hsum : (∑' r : ℕ, if d.ord.lt p r then d.coup p r (x r) else 0) = 0 := by
      refine (tsum_congr fun r => ?_).trans tsum_zero
      split_ifs with hlt
      · have hrV : r ∉ V := fun hr => @not_le_of_gt ℕ d.wo.toPreorder _ _ (gb_lt d hd.1 p r hlt) hr.1
        rw [hL_supp x hx r hrV, map_zero]
      · rfl
    rw [hsum, add_zero, WFBaseData.diag, toEll2_diagOp hp]
  obtain ⟨C, hC0, hCbound⟩ :=
    exists_bound_on_oneDim_wf hp hU₁_fin (fun _ h => h.2) hL_cl hsplit hL_inj
  have hnorm_le : ∀ x ∈ L, ‖x‖ ≤ (C + 1) * ‖π_p x‖ := fun x hx => by
    calc ‖x‖ = ‖lpProjOn d.κ U₁ x + lpIncl d.κ p (x p)‖ := by rw [← hsplit x hx]
      _ ≤ ‖lpProjOn d.κ U₁ x‖ + ‖lpIncl d.κ p (x p)‖ := norm_add_le _ _
      _ ≤ C * ‖π_p x‖ + ‖π_p x‖ := by
          rw [norm_lpIncl, ← (toEll2 hp).norm_map]
          exact add_le_add (hCbound x hx) le_rfl
      _ = (C + 1) * ‖π_p x‖ := by ring
  let D : Submodule ℂ ell2 := L.map (π_p : CountSp d.κ →ₗ[ℂ] ell2)
  have hD_ne : D ≠ ⊥ := by
    obtain ⟨x₀, hx₀, hx₀0⟩ := (Submodule.ne_bot_iff L).1 hbot
    have hx₀p : x₀ p ≠ 0 := fun h => hx₀0 (hL_inj x₀ hx₀ h)
    have hπ0 : π_p x₀ ≠ 0 := fun h => hx₀p ((toEll2 hp).injective (by rwa [map_zero]))
    exact (Submodule.ne_bot_iff D).2 ⟨π_p x₀, ⟨x₀, hx₀, rfl⟩, hπ0⟩
  have hD_inv : ∀ h ∈ D, A_p h ∈ D := by
    rintro h ⟨x, hx, rfl⟩
    have hinv : lpProjOn d.κ V (d.op hB x) ∈ L := by
      have h' := hL_inv x hx
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V x)) ∈ L at h'
      rwa [hL_proj x hx] at h'
    exact ⟨lpProjOn d.κ V (d.op hB x), hinv, hC_p x hx⟩
  have hD_top : D.topologicalClosure = ⊤ := by
    have hD_lat : D.topologicalClosure ∈ Lat A_p := by
      refine ⟨D.isClosed_topologicalClosure, ?_⟩
      have h1 : D ≤ D.topologicalClosure.comap (A_p : ell2 →ₗ[ℂ] ell2) := fun h hh =>
        D.le_topologicalClosure (hD_inv h hh)
      have h2 : IsClosed
          ((D.topologicalClosure.comap (A_p : ell2 →ₗ[ℂ] ell2) : Submodule ℂ ell2) : Set ell2) :=
        D.isClosed_topologicalClosure.preimage A_p.continuous
      exact fun h hh => D.topologicalClosure_minimal h1 h2 hh
    have hAp_tr : IsTransitive A_p := isTransitive_smul hBp (Complex.ofReal_ne_zero.2 hβp.ne')
    have hmem : D.topologicalClosure ∈ ({⊥, ⊤} : Set (Submodule ℂ ell2)) := hAp_tr ▸ hD_lat
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem :
        D.topologicalClosure = ⊥ ∨ D.topologicalClosure = ⊤) with h | h
    · exact absurd (le_antisymm (D.le_topologicalClosure.trans h.le) bot_le) hD_ne
    · exact h
  have hsurj : ∀ h : ell2, ∃ x ∈ L, π_p x = h := by
    intro h
    have hcl : h ∈ closure (D : Set ell2) := by
      rw [← Submodule.topologicalClosure_coe, hD_top]; trivial
    obtain ⟨hseq, hhseq_mem, hhseq_lim⟩ := mem_closure_iff_seq_limit.1 hcl
    have hex_x : ∀ n, ∃ x ∈ L, π_p x = hseq n := fun n => hhseq_mem n
    choose xseq hxseq_mem hxseq_p using hex_x
    have hC1 : (0 : ℝ) < C + 1 := by linarith
    have hxcauchy : CauchySeq xseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hhseq_lim.cauchySeq (ε / (C + 1)) (div_pos hε hC1)
      refine ⟨M, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hdiff : xseq m - xseq n ∈ L := L.sub_mem (hxseq_mem m) (hxseq_mem n)
      calc ‖xseq m - xseq n‖ ≤ (C + 1) * ‖π_p (xseq m - xseq n)‖ := hnorm_le _ hdiff
        _ = (C + 1) * dist (hseq m) (hseq n) := by rw [map_sub, hxseq_p m, hxseq_p n, dist_eq_norm]
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hM m hm n hn) hC1
        _ = ε := mul_div_cancel₀ ε hC1.ne'
    obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hxcauchy
    have hxL : x ∈ L := hL_cl.mem_of_tendsto hx_lim (Eventually.of_forall hxseq_mem)
    have hxπ : π_p x = h := tendsto_nhds_unique ((π_p.continuous.tendsto x).comp hx_lim)
      (hhseq_lim.congr fun n => (hxseq_p n).symm)
    exact ⟨x, hxL, hxπ⟩
  choose lift hlift_mem hlift_p using hsurj
  have hlift_uniq : ∀ x ∈ L, ∀ h : ell2, π_p x = h → x = lift h := fun x hx h hπ => by
    refine sub_eq_zero.1 (hL_inj _ (L.sub_mem hx (hlift_mem h)) ?_)
    apply (toEll2 hp).injective
    change toEll2 hp (x p - lift h p) = toEll2 hp 0
    rw [map_sub, map_zero, ← hπ_p, ← hπ_p, hπ, hlift_p, sub_self]
  have hlift_add : ∀ h₁ h₂, lift (h₁ + h₂) = lift h₁ + lift h₂ := fun h₁ h₂ =>
    (hlift_uniq _ (L.add_mem (hlift_mem h₁) (hlift_mem h₂)) _
      (by rw [map_add, hlift_p, hlift_p])).symm
  have hlift_smul : ∀ (a : ℂ) (h : ell2), lift (a • h) = a • lift h := fun a h =>
    (hlift_uniq _ (L.smul_mem a (hlift_mem h)) _ (by rw [map_smul, hlift_p])).symm
  have hlift_C : ∀ h, lpProjOn d.κ V (d.op hB (lift h)) = lift (A_p h) := fun h => by
    have hinv : lpProjOn d.κ V (d.op hB (lift h)) ∈ L := by
      have h' := hL_inv _ (hlift_mem h)
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V (lift h))) ∈ L at h'
      rwa [hL_proj _ (hlift_mem h)] at h'
    exact hlift_uniq _ hinv _ (by rw [hC_p _ (hlift_mem h), hlift_p])
  let fLin : ∀ k ∈ U₁, ell2 →L[ℂ] ℂ := fun k hk =>
    LinearMap.mkContinuous
      { toFun := fun h => toComplex hk.2 (lift h k)
        map_add' := fun h₁ h₂ => by
          change toComplex hk.2 (lift (h₁ + h₂) k) = _
          rw [hlift_add]; exact map_add (toComplex hk.2) _ _
        map_smul' := fun a h => by
          change toComplex hk.2 (lift (a • h) k) = _
          rw [hlift_smul]; exact map_smul (toComplex hk.2) a _ }
      C fun h => by
        change ‖toComplex hk.2 (lift h k)‖ ≤ C * ‖h‖
        rw [(toComplex hk.2).norm_map, ← lpProjOn_apply_mem d.κ hk (lift h)]
        calc ‖lpProjOn d.κ U₁ (lift h) k‖ ≤ ‖lpProjOn d.κ U₁ (lift h)‖ := norm_coord_le d.κ _ k
          _ ≤ C * ‖toEll2 hp (lift h p)‖ := hCbound _ (hlift_mem h)
          _ = C * ‖h‖ := by rw [← hπ_p, hlift_p]
  let g : ℕ → ell2 := fun k =>
    if hk : k ∈ U₁ then (InnerProductSpace.toDual ℂ ell2).symm (fLin k hk) else 0
  have hg_spec : ∀ (k : ℕ) (hk : k ∈ U₁) (h : ell2),
      toComplex hk.2 (lift h k) = ⟪g k, h⟫_ℂ := fun k hk h => by
    simp only [g, dite_eq_left hk, InnerProductSpace.toDual_symm_apply]
    rfl
  let α : ℕ → ℕ → ℂ := fun k j =>
    if hk : k ∈ U₁ then if hj : j ∈ U₁ then
      toComplex hk.2 (d.coup k j ((toComplex hj.2).symm 1)) else 0 else 0
  let vp : ℕ → ell2 := fun k =>
    if hk : k ∈ U₁ then
      if hkp : d.ord.lt k p ∧ d.coup k p ≠ 0 then
        Classical.choose (gf_coup_v hd k p hkp.1 hk.2 hp hkp.2)
      else 0
    else 0
  have hrec : ∀ k ∈ U₁, ContinuousLinearMap.adjoint A_p (g k) =
      (∑ j ∈ hU₁_fin.toFinset, if d.ord.lt k j then (starRingEnd ℂ (α k j)) • g j else 0) +
        vp k := by
    intro k hk
    have hkV : k ∈ V := ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hk.1.1, hk.1.2⟩
    refine ext_inner_right ℂ fun h => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← hg_spec k hk (A_p h), ← hlift_C h,
      lpProjOn_apply_mem d.κ hkV, wf_op_apply d hB hd.1, map_add, WFBaseData.diag,
      toComplex_diagOp hk.2, zero_add]
    have hts : (∑' j : ℕ, if d.ord.lt k j then d.coup k j (lift h j) else 0) =
        (∑ j ∈ hU₁_fin.toFinset, if d.ord.lt k j then d.coup k j (lift h j) else 0) +
          (if d.ord.lt k p then d.coup k p (lift h p) else 0) := by
      have hfin : (∑' j : ℕ, if d.ord.lt k j then d.coup k j (lift h j) else 0) =
          ∑ j ∈ insert p hU₁_fin.toFinset, if d.ord.lt k j then d.coup k j (lift h j) else 0 := by
        refine tsum_eq_sum fun j hj => ?_
        have hjp : j ≠ p := fun h => hj (by subst h; exact Finset.mem_insert_self j _)
        have hjU₁ : j ∉ U₁ := fun h => hj (Finset.mem_insert_of_mem (hU₁_fin.mem_toFinset.2 h))
        split_ifs
        · have h0 : lift h j = 0 := by
            rw [hsplit _ (hlift_mem h)]
            change lpProjOn d.κ U₁ (lift h) j + lpIncl d.κ p (lift h p) j = 0
            rw [lpProjOn_apply_notMem d.κ hjU₁, lpIncl_apply_ne d.κ hjp, add_zero]
          rw [h0, map_zero]
        · rfl
      rw [hfin, Finset.sum_insert (fun h => hpU₁ (hU₁_fin.mem_toFinset.1 h)), add_comm]
    rw [hts, map_add, map_sum, inner_add_left, sum_inner]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjU₁ : j ∈ U₁ := hU₁_fin.mem_toFinset.1 hj
      split_ifs with hlt
      · have hv_eq : lift h j = toComplex hjU₁.2 (lift h j) • (toComplex hjU₁.2).symm 1 := by
          apply (toComplex hjU₁.2).injective
          rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, mul_one]
        conv_lhs => rw [hv_eq]
        rw [map_smul, map_smul, smul_eq_mul, hg_spec j hjU₁ h, inner_smul_left,
          RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
        simp only [α, dite_eq_left hk, dite_eq_left hjU₁]
      · rw [map_zero, inner_zero_left]
    · by_cases hkp : d.ord.lt k p ∧ d.coup k p ≠ 0
      · rw [ite_eq_left hkp.1]
        have hspec := Classical.choose_spec (gf_coup_v hd k p hkp.1 hk.2 hp hkp.2)
        have hvpeq : vp k = Classical.choose (gf_coup_v hd k p hkp.1 hk.2 hp hkp.2) := by
          simp only [vp, dite_eq_left hk, dite_eq_left hkp]
        rw [hvpeq, ← blockAsC_eq_toComplex hk.2, hspec.2 (lift h p),
          blockAsEll2_eq_toEll2 hp, ← hπ_p, hlift_p]
      · have hvp0 : vp k = 0 := by simp only [vp, dite_eq_left hk, dite_eq_right hkp]
        rw [hvp0, inner_zero_left]
        split_ifs with hlt
        · have hc0 : d.coup k p = 0 := by by_contra h; exact hkp ⟨hlt, h⟩
          rw [hc0, zero_apply, map_zero]
        · rw [map_zero]
  -- Downward induction on `ht k` over `U₁`: `g k = 0` for every `k ∈ U₁`.
  let ht : ℕ → ℕ := fun k => (hU₁_fin.toFinset.filter fun j => d.wo.lt k j).card
  have hg_zero : ∀ r : ℕ, ∀ k ∈ U₁, ht k < r → g k = 0 := by
    intro r
    induction r with
    | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro k hk hkr
      have hsum0 : (∑ j ∈ hU₁_fin.toFinset,
          if d.ord.lt k j then (starRingEnd ℂ (α k j)) • g j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjU₁ : j ∈ U₁ := hU₁_fin.mem_toFinset.1 hj
        split_ifs with hkj
        · have hlt : ht j < ht k := by
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun q hq => ?_, fun heq => ?_⟩
            · obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
              exact Finset.mem_filter.2 ⟨hq1, @lt_trans ℕ d.wo.toPreorder _ _ _
                (gb_lt d hd.1 k j hkj) hq2⟩
            · have hmem : j ∈ hU₁_fin.toFinset.filter (fun q => d.wo.lt j q) := by
                rw [heq]; exact Finset.mem_filter.2 ⟨hj, gb_lt d hd.1 k j hkj⟩
              exact @lt_irrefl ℕ d.wo.toPreorder j (Finset.mem_filter.1 hmem).2
          rw [ih j hjU₁ (by omega), smul_zero]
        · rfl
      have hadj : ContinuousLinearMap.adjoint A_p (g k) = vp k := by
        rw [hrec k hk, hsum0, zero_add]
      have hncp : ¬ (d.ord.lt k p ∧ d.coup k p ≠ 0) := by
        intro hkp
        have hspec := Classical.choose_spec (gf_coup_v hd k p hkp.1 hk.2 hp hkp.2)
        have hvpeq : vp k = Classical.choose (gf_coup_v hd k p hkp.1 hk.2 hp hkp.2) := by
          simp only [vp, dite_eq_left hk, dite_eq_left hkp]
        exact hspec.1 ⟨g k, hadj.trans hvpeq⟩
      have hvp0 : vp k = 0 := by simp only [vp, dite_eq_left hk, dite_eq_right hncp]
      rw [hvp0] at hadj
      exact adjoint_injective_smul_of_transitive hBp hβp (hadj.trans (map_zero _).symm)
  have hL_eq : L = countBlockSub d.κ p := by
    have hle : L ≤ countBlockSub d.κ p := by
      intro x hx
      rw [mem_countBlockSub_iff]
      intro q hqp
      have hx_eq : x = lift (π_p x) := hlift_uniq x hx _ rfl
      rw [hsplit x hx]
      change lpProjOn d.κ U₁ x q + lpIncl d.κ p (x p) q = 0
      rw [lpIncl_apply_ne d.κ hqp, add_zero]
      by_cases hqU₁ : q ∈ U₁
      · rw [lpProjOn_apply_mem d.κ hqU₁]
        apply (toComplex hqU₁.2).injective
        rw [hx_eq, hg_spec q hqU₁, hg_zero (ht q + 1) q hqU₁ (Nat.lt_succ_self _),
          inner_zero_left, map_zero]
      · exact lpProjOn_apply_notMem d.κ hqU₁ x
    refine le_antisymm hle ?_
    rintro _ ⟨v, rfl⟩
    let x := lift (toEll2 hp v)
    have hx_eq : x = lpIncl d.κ p v := by
      refine lp.ext (funext fun q => ?_)
      by_cases hqp : q = p
      · subst hqp
        rw [lpIncl_apply_self]
        exact (toEll2 hp).injective (hlift_p (toEll2 hp v))
      · rw [lpIncl_apply_ne d.κ hqp]
        exact mem_countBlockSub_iff.1 (hle (hlift_mem (toEll2 hp v))) q hqp
    change lpIncl d.κ p v ∈ L
    rw [← hx_eq]
    exact hlift_mem (toEll2 hp v)
  -- Since `L = countBlockSub d.κ p`, `d.coup q p = 0` for all `q ∈ U` with `d.ord.lt q p`.
  have hcoup_zero : ∀ q ∈ U, d.ord.lt q p → d.coup q p = 0 := by
    intro q hqU hqp
    refine ContinuousLinearMap.ext fun v₀ => ?_
    let x : CountSp d.κ := lpIncl d.κ p v₀
    have hxL : x ∈ L := hL_eq ▸ lpIncl_mem_countBlockSub d.κ p v₀
    have hyL : lpProjOn d.κ V (d.op hB x) ∈ countBlockSub d.κ p := by
      have h' := hL_inv x hxL
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V x)) ∈ L at h'
      rw [hL_proj x hxL, hL_eq] at h'
      exact h'
    have hqne : q ≠ p := @ne_of_lt ℕ d.wo.toPreorder _ _ hqU.1
    have hqV : q ∈ V := ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hqU.1, hqU.2⟩
    have hyq : lpProjOn d.κ V (d.op hB x) q = 0 := mem_countBlockSub_iff.1 hyL q hqne
    rw [lpProjOn_apply_mem d.κ hqV, wf_op_lpIncl_of_ne d hB hd.1 hqne, ite_eq_left hqp] at hyq
    exact hyq
  refine ⟨hL_eq, fun q hqp => ?_⟩
  obtain ⟨g', hqg', hg'p, hcg'p⟩ := gf_gen hd p q hqp
  have hg'S : g' ∈ S := by
    by_contra hg'not
    exact hcg'p (hcoup_zero g' ⟨gb_lt d hd.1 g' p hg'p, hg'not⟩ hg'p)
  exact hS_low hqg' hg'S

end CaseInfStep2

end WFFinProof

end ISP
