import ISP.RunBlockNest

/-!
# Lemma 11.8: unitary identification `𝔚 ≅ -𝒱*|_{𝒦_L}` and lattice characterization `(W2)`

Completes the lattice characterization of the run-block operator `W` on `ℓ²(α)`:
* `mem_Ksub_iff_inner_phiVec`: characterizes `u ∈ Ksub m s` (`u ∈ Ksub m L`, `s ∈ runSigma m`)
  by vanishing of `⟪φ_γ, u⟫_ℂ` for `¬ (c(γ) + m_γ ≤ s)`;
* `phiBasis`: orthonormal basis `{φ_γ}` of `↥(Ksub m L)` via `HilbertBasis.mkOfOrthogonalEqBot`;
* `inner_phiVec_neg_adjoint_V`: computes
  `⟪φ_{γ'}, (-𝒱*) φ_γ⟫_ℂ = √(m_{γ'} m_γ) sin(θ_γ - θ_{γ'})` for `γ' < γ` and `0` otherwise;
* `ISP.runblock_lat : stmt_runblock_lat` and `ISP.lem_runblock_of`.
-/

namespace ISP

open scoped InnerProductSpace MeasureTheory
open Filter Topology MeasureTheory

namespace RunBlockLatProof

private theorem mul_inv_sqrt {r : ℝ} (hr : 0 < r) : r * (Real.sqrt r)⁻¹ = Real.sqrt r :=
  calc r * (Real.sqrt r)⁻¹
      = (Real.sqrt r * Real.sqrt r) * (Real.sqrt r)⁻¹ := by rw [Real.mul_self_sqrt hr.le]
    _ = Real.sqrt r := by rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hr).ne', mul_one]

/-! ### Characterization of `Ksub m s` via `{φ_γ}` and orthonormal basis of `Ksub m L` -/

/-- For `u ∈ runKSpace m`, if `u = c` a.e. on `singInterval m γ`, then
`⟪phiVec γ, u⟫_ℂ = √(m γ) * c`. -/
theorem inner_phiVec_eq_sqrt_mul {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    {γ : α} {u : ↥(runKSpace m)} {c : ℂ}
    (hc : ∀ᵐ t ∂((runMeas (∑' a, m a)).restrict (singInterval m γ)), (u.1 : ℝ → ℂ) t = c) :
    ⟪phiVec hm hsum hdisj γ, u⟫_ℂ = ((Real.sqrt (m γ) : ℝ) : ℂ) * c := by
  set L : ℝ := ∑' a, m a
  set μL := runMeas L
  change ⟪(phiVec hm hsum hdisj γ).1, u.1⟫_ℂ = _
  rw [L2.inner_def]
  have hc_all : ∀ᵐ t ∂μL, t ∈ singInterval m γ → (u.1 : ℝ → ℂ) t = c :=
    (ae_restrict_iff' (measurableSet_singInterval m γ)).1 hc
  have hae : (fun t => ⟪(phiVec hm hsum hdisj γ).1 t, (u.1 : ℝ → ℂ) t⟫_ℂ) =ᵐ[μL]
      (singInterval m γ).indicator (fun _ => (((Real.sqrt (m γ))⁻¹ : ℝ) : ℂ) * c) := by
    filter_upwards [phiVec_coeFn hm hsum hdisj γ, hc_all] with t hphi htc
    rw [hphi]
    by_cases hmem : t ∈ singInterval m γ
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, htc hmem, RCLike.inner_apply,
        Complex.conj_ofReal, mul_comm]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, inner_zero_left]
  rw [integral_congr_ae hae, integral_indicator (measurableSet_singInterval m γ), setIntegral_const,
    Measure.real, runMeas_singInterval hm hsum γ, ENNReal.toReal_ofReal (hm γ).le,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_sqrt (hm γ)]

/-- For `u ∈ Ksub m L` and `s ∈ runSigma m`, `u ∈ Ksub m s` iff `⟪φ_γ, u⟫_ℂ = 0` for all `γ`
with `¬ (c(γ) + m_γ ≤ s)`. -/
theorem mem_Ksub_iff_inner_phiVec {α : Type} [LinearOrder α] [Countable α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    (hnull : volume (Set.Ioo (0 : ℝ) (∑' a, m a) \ ⋃ γ, singInterval m γ) = 0)
    {s : ℝ} (hs : s ∈ runSigma m) {u : ↥(runKSpace m)} (huL : u ∈ Ksub m (∑' a, m a)) :
    u ∈ Ksub m s ↔ ∀ γ : α, ¬ (cumMass m γ + m γ ≤ s) → ⟪phiVec hm hsum hdisj γ, u⟫_ℂ = 0 := by
  set L : ℝ := ∑' a, m a
  set μL := runMeas L
  constructor
  · intro hus γ hnot
    have hs_le : s ≤ cumMass m γ := by
      by_contra hlt
      exact hs.2 γ ⟨not_le.1 hlt, not_le.1 hnot⟩
    have hI_sub : singInterval m γ ⊆ Set.Ioo s (L + 1) := fun t ht =>
      ⟨lt_of_le_of_lt hs_le ht.1,
        lt_of_lt_of_le ht.2 (by linarith [cumMass_add_le_total hm hsum γ])⟩
    have hu0 : ∀ᵐ t ∂(μL.restrict (singInterval m γ)), (u.1 : ℝ → ℂ) t = 0 :=
      ae_restrict_of_ae_restrict_of_subset hI_sub hus
    rw [inner_phiVec_eq_sqrt_mul hm hsum hdisj hu0, mul_zero]
  · intro horth
    have hγ0 : ∀ γ : α, ¬ (cumMass m γ + m γ ≤ s) →
        ∀ᵐ t ∂μL, t ∈ singInterval m γ → (u.1 : ℝ → ℂ) t = 0 := by
      intro γ hnot
      obtain ⟨c, hc⟩ := u.2 γ
      have hprod : ((Real.sqrt (m γ) : ℝ) : ℂ) * c = 0 := by
        rw [← inner_phiVec_eq_sqrt_mul hm hsum hdisj hc]; exact horth γ hnot
      have hc0 : c = 0 := (mul_eq_zero.1 hprod).resolve_left
        (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hm γ)).ne')
      rw [hc0] at hc
      exact (ae_restrict_iff' (measurableSet_singInterval m γ)).1 hc
    have hall_γ : ∀ᵐ t ∂μL, ∀ γ : α, ¬ (cumMass m γ + m γ ≤ s) →
        t ∈ singInterval m γ → (u.1 : ℝ → ℂ) t = 0 :=
      ae_all_iff.2 fun γ => by
        by_cases hnot : ¬ (cumMass m γ + m γ ≤ s)
        · filter_upwards [hγ0 γ hnot] with t ht _ hmem; exact ht hmem
        · exact Eventually.of_forall fun _ h => absurd h hnot
    have huL_all : ∀ᵐ t ∂μL, t ∈ Set.Ioo L (L + 1) → (u.1 : ℝ → ℂ) t = 0 :=
      (ae_restrict_iff' measurableSet_Ioo).1 huL
    have hptL : ∀ᵐ t ∂μL, t ≠ L := by
      rw [ae_iff]
      have hset : {t : ℝ | ¬ t ≠ L} = {L} := by ext t; simp
      rw [hset]
      exact runMeas_singleton_zero L L
    have hnull_ae : ∀ᵐ t ∂μL, t ∉ Set.Ioo (0 : ℝ) L \ ⋃ γ, singInterval m γ := by
      rw [ae_iff]
      have hset : {t : ℝ | ¬ t ∉ Set.Ioo (0 : ℝ) L \ ⋃ γ, singInterval m γ} =
          Set.Ioo (0 : ℝ) L \ ⋃ γ, singInterval m γ := by ext t; exact not_not
      rw [hset]
      exact le_antisymm ((Measure.restrict_le_self _).trans_eq hnull) bot_le
    have hmem0 : ∀ᵐ t ∂μL, t ∈ Set.Ioo (0 : ℝ) (L + 1) :=
      ae_restrict_mem (μ := volume) measurableSet_Ioo
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    filter_upwards [hall_γ, huL_all, hptL, hnull_ae, hmem0] with t htγ htL hneL hcov ht0 hts
    rcases lt_trichotomy t L with hltL | rfl | hgtL
    · have htIoo : t ∈ Set.Ioo (0 : ℝ) L := ⟨ht0.1, hltL⟩
      have hmemU : t ∈ ⋃ γ, singInterval m γ := by
        by_contra hnot
        exact hcov ⟨htIoo, hnot⟩
      obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hmemU
      have hnot : ¬ (cumMass m γ + m γ ≤ s) := fun hle => not_lt_of_ge (hle.trans hts.1.le) hγ.2
      exact htγ γ hnot hγ
    · exact absurd rfl hneL
    · exact htL ⟨hgtL, hts.2⟩

/-- The singular-interval vector `φ_γ` viewed as an element of `↥(Ksub m L)`. -/
noncomputable def phiL {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    (γ : α) : ↥(Ksub m (∑' a, m a)) :=
  ⟨phiVec hm hsum hdisj γ, phiVec_mem_Ksub hm hsum hdisj (cumMass_add_le_total hm hsum γ)⟩

/-- `{phiL γ}` is an orthonormal basis of `↥(Ksub m L)`. -/
noncomputable def phiBasis {α : Type} [LinearOrder α] [Countable α] {m : α → ℝ}
    [CompleteSpace ↥(Ksub m (∑' a, m a))]
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    (hnull : volume (Set.Ioo (0 : ℝ) (∑' a, m a) \ ⋃ γ, singInterval m γ) = 0) :
    HilbertBasis α ℂ ↥(Ksub m (∑' a, m a)) := by
  have hortho : Orthonormal ℂ (phiL hm hsum hdisj) := by
    rw [orthonormal_iff_ite]
    intro γ₁ γ₂
    by_cases h : γ₁ = γ₂
    · subst h; rw [ite_eq_left rfl]; exact inner_phiVec_self hm hsum hdisj γ₁
    · rw [ite_eq_right h]; exact inner_phiVec_ne hm hsum hdisj h
  have hspan : (Submodule.span ℂ (Set.range (phiL hm hsum hdisj)))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext ?_
    have hu0 : u.1 ∈ Ksub m 0 := (mem_Ksub_iff_inner_phiVec hm hsum hdisj hnull
      (zero_mem_runSigma hm) u.2).2 fun γ _ =>
        (Submodule.mem_orthogonal _ _).1 hu (phiL hm hsum hdisj γ)
          (Submodule.subset_span ⟨γ, rfl⟩)
    rwa [Ksub_zero, Submodule.mem_bot] at hu0
  exact HilbertBasis.mkOfOrthogonalEqBot hortho hspan

theorem phiBasis_apply {α : Type} [LinearOrder α] [Countable α] {m : α → ℝ}
    [CompleteSpace ↥(Ksub m (∑' a, m a))]
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    (hnull : volume (Set.Ioo (0 : ℝ) (∑' a, m a) \ ⋃ γ, singInterval m γ) = 0) (γ : α) :
    phiBasis hm hsum hdisj hnull γ = phiL hm hsum hdisj γ := by
  unfold phiBasis
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) γ

/-! ### Matrix entries of `-adjoint V` on `{φ_γ}` -/

/-- Exact matrix entries of `-adjoint V` on `{φ_γ}`:
`⟪φ_{γ'}, -𝒱* φ_γ⟫_ℂ = √(m_{γ'} m_γ) sin(θ_γ - θ_{γ'})` for `γ' < γ` and `0` otherwise. -/
theorem inner_phiVec_neg_adjoint_V {α : Type} [LinearOrder α] {m : α → ℝ}
    [CompleteSpace ↥(runKSpace m)]
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    (V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m))
    (hadj : ∀ u : ↥(runKSpace m),
      ∀ᵐ r ∂(runMeas (∑' a, m a)),
        ((ContinuousLinearMap.adjoint V u : Lp ℂ 2 (runMeas (∑' a, m a))) : ℝ → ℂ) r =
          -∫ t in Set.Ioo r ((∑' a, m a) + 1),
            ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) *
              ((u : Lp ℂ 2 (runMeas (∑' a, m a))) : ℝ → ℂ) t)
    (γ' γ : α) :
    ⟪phiVec hm hsum hdisj γ', -ContinuousLinearMap.adjoint V (phiVec hm hsum hdisj γ)⟫_ℂ =
      if γ' < γ then
        ((Real.sqrt (m γ' * m γ) * Real.sin (runThetaVal m γ - runThetaVal m γ') : ℝ) : ℂ)
      else 0 := by
  set L : ℝ := ∑' a, m a
  set μL := runMeas L
  rw [inner_neg_right]
  change -⟪(phiVec hm hsum hdisj γ').1,
    (ContinuousLinearMap.adjoint V (phiVec hm hsum hdisj γ)).1⟫_ℂ = _
  rw [L2.inner_def]
  have hinner_val : ∀ r ∈ singInterval m γ',
      ∫ t in Set.Ioo r (L + 1),
        ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) *
          ((phiVec hm hsum hdisj γ).1 : ℝ → ℂ) t =
      if γ' < γ then
        ((Real.sqrt (m γ) * Real.sin (runThetaVal m γ - runThetaVal m γ') : ℝ) : ℂ)
      else 0 := by
    intro r hr
    have hr0 : 0 < r := lt_of_le_of_lt (cumMass_nonneg hm γ') hr.1
    have hsub0 : Set.Ioo r (L + 1) ⊆ Set.Ioo (0 : ℝ) (L + 1) := Set.Ioo_subset_Ioo_left hr0.le
    have hmeas_eq : volume.restrict (Set.Ioo r (L + 1)) = μL.restrict (Set.Ioo r (L + 1)) := by
      unfold μL runMeas
      rw [Measure.restrict_restrict_of_subset hsub0]
    have hphi_ae : ((phiVec hm hsum hdisj γ).1 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo r (L + 1))]
        (singInterval m γ).indicator (fun _ => (((Real.sqrt (m γ))⁻¹ : ℝ) : ℂ)) := by
      rw [hmeas_eq]
      exact ae_restrict_of_ae (phiVec_coeFn hm hsum hdisj γ)
    have hθr : runTheta m r = runThetaVal m γ' := runTheta_eq_of_mem_singInterval hdisj hr
    have hcongr : ∫ t in Set.Ioo r (L + 1),
        ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) *
          ((phiVec hm hsum hdisj γ).1 : ℝ → ℂ) t =
      ∫ t in Set.Ioo r (L + 1),
        ((Real.sin (runTheta m t - runThetaVal m γ') : ℝ) : ℂ) *
          (singInterval m γ).indicator (fun _ => (((Real.sqrt (m γ))⁻¹ : ℝ) : ℂ)) t := by
      refine integral_congr_ae ?_
      filter_upwards [hphi_ae] with t ht
      rw [ht, hθr]
    rw [hcongr]
    rcases lt_trichotomy γ' γ with hlt | rfl | hgt
    · rw [ite_eq_left hlt]
      have hI_sub : singInterval m γ ⊆ Set.Ioo r (L + 1) := fun t ht =>
        ⟨lt_of_lt_of_le hr.2 ((cumMass_add_le_of_lt hm hsum hlt).trans ht.1.le),
          lt_of_lt_of_le ht.2 (by linarith [cumMass_add_le_total hm hsum γ])⟩
      have hfn_eq : ∀ t,
          ((Real.sin (runTheta m t - runThetaVal m γ') : ℝ) : ℂ) *
            (singInterval m γ).indicator (fun _ => (((Real.sqrt (m γ))⁻¹ : ℝ) : ℂ)) t =
          (singInterval m γ).indicator
            (fun _ => ((Real.sin (runThetaVal m γ - runThetaVal m γ') *
              (Real.sqrt (m γ))⁻¹ : ℝ) : ℂ)) t := fun t => by
        by_cases hmem : t ∈ singInterval m γ
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
            runTheta_eq_of_mem_singInterval hdisj hmem, Complex.ofReal_mul]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
      simp_rw [hfn_eq]
      rw [integral_indicator (measurableSet_singInterval m γ),
        Measure.restrict_restrict_of_subset hI_sub, setIntegral_const, Measure.real,
        singInterval, Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal (hm γ).le,
        Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      calc m γ * (Real.sin (runThetaVal m γ - runThetaVal m γ') * (Real.sqrt (m γ))⁻¹)
          = (m γ * (Real.sqrt (m γ))⁻¹) * Real.sin (runThetaVal m γ - runThetaVal m γ') := by ring
        _ = Real.sqrt (m γ) * Real.sin (runThetaVal m γ - runThetaVal m γ') := by
          rw [mul_inv_sqrt (hm γ)]
    · rw [ite_eq_right (lt_irrefl γ')]
      refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero ℝ ℂ)
      by_cases hmem : t ∈ singInterval m γ'
      · rw [runTheta_eq_of_mem_singInterval hdisj hmem, sub_self, Real.sin_zero,
          Complex.ofReal_zero, zero_mul]
      · rw [Set.indicator_of_notMem hmem, mul_zero]
    · rw [ite_eq_right (not_lt_of_gt hgt)]
      refine (integral_congr_ae ?_).trans (integral_zero ℝ ℂ)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      have hnot : t ∉ singInterval m γ := fun hI =>
        not_lt_of_ge ((cumMass_add_le_of_lt hm hsum hgt).trans (hr.1.le.trans ht.1.le)) hI.2
      rw [Set.indicator_of_notMem hnot, mul_zero]
  have hae : (fun r => ⟪(phiVec hm hsum hdisj γ').1 r,
        (ContinuousLinearMap.adjoint V (phiVec hm hsum hdisj γ)).1 r⟫_ℂ) =ᵐ[μL]
      (singInterval m γ').indicator (fun _ =>
        -(((Real.sqrt (m γ'))⁻¹ : ℝ) : ℂ) *
          (if γ' < γ then
            ((Real.sqrt (m γ) * Real.sin (runThetaVal m γ - runThetaVal m γ') : ℝ) : ℂ)
          else 0)) := by
    filter_upwards [phiVec_coeFn hm hsum hdisj γ', hadj (phiVec hm hsum hdisj γ)] with r hphi hV
    rw [hphi, hV]
    by_cases hr : r ∈ singInterval m γ'
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, hinner_val r hr, RCLike.inner_apply,
        Complex.conj_ofReal]
      ring
    · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr, inner_zero_left]
  rw [integral_congr_ae hae, integral_indicator (measurableSet_singInterval m γ'), setIntegral_const,
    Measure.real, runMeas_singInterval hm hsum γ', ENNReal.toReal_ofReal (hm γ').le,
    Complex.real_smul]
  split_ifs with hlt
  · rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    congr 1
    rw [neg_mul, mul_neg, neg_neg, ← mul_assoc, mul_inv_sqrt (hm γ'), ← mul_assoc,
      ← Real.sqrt_mul (hm γ').le]
  · simp

/-! ### Closed span of coordinate vectors in `ℓ²(α)` and unitary transport -/

private theorem mem_closedSpan_single_iff {α : Type} [DecidableEq α] (I : Set α)
    (x : lp (fun _ : α => ℂ) 2)
    (hsum_x : HasSum (fun γ : α => x γ • lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) x) :
    x ∈ (⨆ γ ∈ I, Submodule.span ℂ {lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)}).topologicalClosure ↔
      ∀ γ ∉ I, x γ = 0 := by
  let Z : Submodule ℂ (lp (fun _ : α => ℂ) 2) :=
    { carrier := {y | ∀ γ ∉ I, y γ = 0}
      add_mem' := fun {a b} ha hb γ hγ => by
        change a γ + b γ = 0; rw [ha γ hγ, hb γ hγ, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c {a} ha γ hγ => by
        change c * a γ = 0; rw [ha γ hγ, mul_zero] }
  have hZ_cl : IsClosed (Z : Set (lp (fun _ : α => ℂ) 2)) := by
    have heval : ∀ γ : α, Continuous (fun y : lp (fun _ : α => ℂ) 2 => y γ) := fun γ =>
      LipschitzWith.continuous (K := 1) fun y₁ y₂ => by
        rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal (by
          simpa only [lp.coeFn_sub, Pi.sub_apply] using
            lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (y₁ - y₂) γ)
    have heq : (Z : Set (lp (fun _ : α => ℂ) 2)) =
        ⋂ γ : α, ⋂ (_ : γ ∉ I), (fun y : lp (fun _ : α => ℂ) 2 => y γ) ⁻¹' {0} := by
      ext y
      change (∀ γ ∉ I, y γ = 0) ↔ _
      simp
    rw [heq]
    exact isClosed_iInter fun γ => isClosed_iInter fun _ => isClosed_singleton.preimage (heval γ)
  constructor
  · intro hx
    have hle : (⨆ γ ∈ I, Submodule.span ℂ
        {lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)}).topologicalClosure ≤ Z := by
      refine Submodule.topologicalClosure_minimal _ ?_ hZ_cl
      refine iSup₂_le fun γ hγ => Submodule.span_le.2 (Set.singleton_subset_iff.2 fun γ' hγ' => ?_)
      have hne : γ' ≠ γ := fun h => hγ' (h ▸ hγ)
      exact lp.single_apply_ne (E := fun _ : α => ℂ) 2 γ (1 : ℂ) hne
    exact hle hx
  · intro hx
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hsum_x
      (Eventually.of_forall fun s => ?_)
    refine Submodule.sum_mem _ fun γ _ => ?_
    by_cases hγ : γ ∈ I
    · exact Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem γ (Submodule.mem_iSup_of_mem hγ
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl))))
    · rw [hx γ hγ, zero_smul]; exact Submodule.zero_mem _

/-- Coordinate expansion `∑' γ, x γ • e_γ = x` in `ℓ²(α)` via any Hilbert basis indexed by `α`. -/
private theorem hasSum_lp_single_of_basis {α H : Type*} [DecidableEq α] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis α ℂ H)
    (x : lp (fun _ : α => ℂ) 2) :
    HasSum (fun γ : α => x γ • lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) x := by
  have hsum_U : HasSum (fun γ : α => x γ • b γ) (b.repr.symm x) := by
    refine (b.hasSum_repr (b.repr.symm x)).congr_fun fun γ => ?_
    rw [b.repr.apply_symm_apply]
  have h := hsum_U.map b.repr.toLinearMap b.repr.continuous
  change HasSum (fun γ => b.repr (x γ • b γ)) (b.repr (b.repr.symm x)) at h
  rw [b.repr.apply_symm_apply] at h
  refine h.congr_fun fun γ => ?_
  rw [map_smul, b.repr_self]

/-- Two continuous linear maps from `ℓ²(α)` agreeing on every `lp.single 2 γ 1` are equal. -/
private theorem clm_eq_of_eq_on_single {α H : Type*} [DecidableEq α] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (F₁ F₂ : lp (fun _ : α => ℂ) 2 →L[ℂ] H)
    (hhasSum : ∀ x, HasSum (fun γ => x γ • lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) x)
    (hsingle : ∀ γ, F₁ (lp.single 2 γ (1 : ℂ)) = F₂ (lp.single 2 γ (1 : ℂ)))
    (x : lp (fun _ : α => ℂ) 2) : F₁ x = F₂ x := by
  have h1 := (hhasSum x).map F₁.toLinearMap.toAddMonoidHom F₁.continuous
  have h2 := (hhasSum x).map F₂.toLinearMap.toAddMonoidHom F₂.continuous
  refine (h1.congr_fun fun γ => ?_).unique h2
  show F₂ (x γ • lp.single 2 γ (1 : ℂ)) = F₁ (x γ • lp.single 2 γ (1 : ℂ))
  rw [map_smul, map_smul, hsingle γ]

/-- Intertwining `adjoint V ((b.repr.symm x).1) = -(b.repr.symm (W x)).1` for any Hilbert basis `b`
of `↥(Ksub m L)` with `b γ = phiL γ`. -/
private theorem adjoint_intertwines_W {α : Type} [LinearOrder α] {m : α → ℝ}
    [CompleteSpace ↥(runKSpace m)] [CompleteSpace ↥(Ksub m (∑' a, m a))]
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    (V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m))
    (hKL_inv : ∀ u ∈ Ksub m (∑' a, m a), ContinuousLinearMap.adjoint V u ∈ Ksub m (∑' a, m a))
    (hmat : ∀ γ' γ,
      ⟪phiVec hm hsum hdisj γ', -ContinuousLinearMap.adjoint V (phiVec hm hsum hdisj γ)⟫_ℂ =
        if γ' < γ then
          ((Real.sqrt (m γ' * m γ) * Real.sin (runThetaVal m γ - runThetaVal m γ') : ℝ) : ℂ)
        else 0)
    (b : HilbertBasis α ℂ ↥(Ksub m (∑' a, m a)))
    (hb : ∀ γ, b γ = phiL hm hsum hdisj γ)
    (W : lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2)
    (hW1 : ∀ γ γ', W (lp.single 2 γ (1 : ℂ)) γ' =
      if γ' < γ then
        ((Real.sqrt (m γ' * m γ) * Real.sin (runThetaVal m γ - runThetaVal m γ') : ℝ) : ℂ)
      else 0) :
    ∀ x : lp (fun _ : α => ℂ) 2,
      ContinuousLinearMap.adjoint V (b.repr.symm x).1 = -(b.repr.symm (W x)).1 := by
  let Lsub := Ksub m (∑' a, m a)
  let ι : ↥Lsub →L[ℂ] ↥(runKSpace m) := Lsub.subtypeL
  let U : lp (fun _ : α => ℂ) 2 →L[ℂ] ↥Lsub := b.repr.symm.toLinearIsometry.toContinuousLinearMap
  have hU_apply : ∀ x, U x = b.repr.symm x := fun _ => rfl
  have hU_single : ∀ γ, b.repr.symm (lp.single 2 γ (1 : ℂ)) = phiL hm hsum hdisj γ := fun γ => by
    apply b.repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← hb γ, b.repr_self]
  let F₁ : lp (fun _ : α => ℂ) 2 →L[ℂ] ↥(runKSpace m) :=
    ContinuousLinearMap.adjoint V ∘L (ι ∘L U)
  let F₂ : lp (fun _ : α => ℂ) 2 →L[ℂ] ↥(runKSpace m) := -((ι ∘L U) ∘L W)
  have hF₁ : ∀ x, F₁ x = ContinuousLinearMap.adjoint V (b.repr.symm x).1 := fun x => by
    simp only [F₁, ContinuousLinearMap.comp_apply, ι, Submodule.subtypeL_apply, hU_apply]
  have hF₂ : ∀ x, F₂ x = -(b.repr.symm (W x)).1 := fun x => by
    simp only [F₂, neg_apply, ContinuousLinearMap.comp_apply, ι,
      Submodule.subtypeL_apply, hU_apply]
  have hsingle : ∀ γ, F₁ (lp.single 2 γ (1 : ℂ)) = F₂ (lp.single 2 γ (1 : ℂ)) := by
    intro γ
    rw [hF₁, hF₂]
    have hmem : -ContinuousLinearMap.adjoint V (phiVec hm hsum hdisj γ) ∈ Lsub :=
      Lsub.neg_mem (hKL_inv _ (phiL hm hsum hdisj γ).2)
    let w : ↥Lsub := ⟨-ContinuousLinearMap.adjoint V (phiVec hm hsum hdisj γ), hmem⟩
    have hw_eq : b.repr.symm (W (lp.single 2 γ (1 : ℂ))) = w := by
      apply b.repr.injective
      ext γ'
      rw [LinearIsometryEquiv.apply_symm_apply, b.repr_apply_apply, hb γ', Submodule.coe_inner]
      exact (hW1 γ γ').trans (hmat γ' γ).symm
    have hval : (b.repr.symm (W (lp.single 2 γ (1 : ℂ)))).1 =
        -ContinuousLinearMap.adjoint V (phiVec hm hsum hdisj γ) := congrArg Subtype.val hw_eq
    rw [hU_single γ, hval, neg_neg]
    rfl
  intro x
  rw [← hF₁ x, ← hF₂ x]
  exact clm_eq_of_eq_on_single F₁ F₂ (hasSum_lp_single_of_basis b) hsingle x

/-- Lattice characterization of `W` from an isometric embedding `e : ℓ²(α) →ₗᵢ[ℂ] ↥(runKSpace m)`
onto `Ksub m L` intertwining `W` with `-adjoint V`. -/
private theorem lat_W_of_isometry {α : Type} [LinearOrder α] [Countable α] {m : α → ℝ}
    [CompleteSpace ↥(runKSpace m)]
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    (hnull : volume (Set.Ioo (0 : ℝ) (∑' a, m a) \ ⋃ γ, singInterval m γ) = 0)
    (V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m))
    (hLatAdj : Lat (ContinuousLinearMap.adjoint V) = {N | ∃ s ∈ runSigma m, N = Ksub m s})
    (W : lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2)
    (e : lp (fun _ : α => ℂ) 2 →ₗᵢ[ℂ] ↥(runKSpace m))
    (he_mem : ∀ x, e x ∈ Ksub m (∑' a, m a))
    (he_adj : ∀ x, ContinuousLinearMap.adjoint V (e x) = -e (W x))
    (hcoord : ∀ (γ : α) (x : lp (fun _ : α => ℂ) 2), ⟪phiVec hm hsum hdisj γ, e x⟫_ℂ = x γ)
    (hhasSum_x : ∀ x : lp (fun _ : α => ℂ) 2,
      HasSum (fun γ : α => x γ • lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) x) :
    Lat W = {M | ∃ I : Set α, (∀ a b, b ∈ I → a < b → a ∈ I) ∧
      M = (⨆ γ ∈ I, Submodule.span ℂ {lp.single 2 γ (1 : ℂ)}).topologicalClosure} := by
  have hmap_closed : ∀ M : Submodule ℂ (lp (fun _ : α => ℂ) 2),
      IsClosed (M : Set (lp (fun _ : α => ℂ) 2)) →
      IsClosed ((M.map e.toLinearMap : Submodule ℂ ↥(runKSpace m)) : Set ↥(runKSpace m)) := by
    intro M hM_cl
    refine IsSeqClosed.isClosed fun yseq y hyseq hylim => ?_
    choose xseq hxM hxe using hyseq
    have hxe' : ∀ n, e (xseq n) = yseq n := hxe
    have hcauchy : CauchySeq xseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 hylim.cauchySeq ε hε
      refine ⟨N₀, fun i hi j hj => ?_⟩
      rw [dist_eq_norm, ← e.norm_map, map_sub, hxe', hxe', ← dist_eq_norm]
      exact hN₀ i hi j hj
    obtain ⟨x, hxlim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hxM' : x ∈ M := hM_cl.mem_of_tendsto hxlim (Eventually.of_forall hxM)
    have hex : e x = y := tendsto_nhds_unique ((e.continuous.tendsto x).comp hxlim)
      (by simpa only [Function.comp_def, hxe'] using hylim)
    exact ⟨x, hxM', hex⟩
  ext M
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hM
    have hMe_lat : M.map e.toLinearMap ∈ Lat (ContinuousLinearMap.adjoint V) := by
      refine ⟨hmap_closed M hM.1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨-W x, M.neg_mem (hM.2 x hx), ?_⟩
      change e (-W x) = ContinuousLinearMap.adjoint V (e x)
      rw [map_neg, he_adj x]
    have hMe_mem : M.map e.toLinearMap ∈ {N | ∃ s ∈ runSigma m, N = Ksub m s} :=
      hLatAdj ▸ hMe_lat
    obtain ⟨s, hs, hMe_eq⟩ := hMe_mem
    let I : Set α := {γ : α | cumMass m γ + m γ ≤ s}
    have hI_low : ∀ a b, b ∈ I → a < b → a ∈ I := fun a b hb hab =>
      (cumMass_add_le_of_lt hm hsum hab).trans (le_trans (by linarith [hm b]) hb)
    refine ⟨I, hI_low, ?_⟩
    ext x
    rw [mem_closedSpan_single_iff I x (hhasSum_x x)]
    have hx_iff : x ∈ M ↔ e x ∈ Ksub m s := by
      rw [← hMe_eq]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hye⟩ => e.injective hye ▸ hy⟩
    rw [hx_iff, mem_Ksub_iff_inner_phiVec hm hsum hdisj hnull hs (he_mem x)]
    exact forall₂_congr fun γ _ => by rw [hcoord γ x]
  · rintro ⟨I, hI_low, rfl⟩
    obtain ⟨hsSig, -, hsI⟩ := subsetMass_lower_dichotomy hm hsum hI_low
    set s : ℝ := subsetMass m I
    let N : Submodule ℂ (lp (fun _ : α => ℂ) 2) := (Ksub m s).comap e.toLinearMap
    have hN_eq : N = (⨆ γ ∈ I, Submodule.span ℂ {lp.single 2 γ (1 : ℂ)}).topologicalClosure := by
      ext x
      rw [mem_closedSpan_single_iff I x (hhasSum_x x)]
      change e x ∈ Ksub m s ↔ _
      rw [mem_Ksub_iff_inner_phiVec hm hsum hdisj hnull hsSig (he_mem x)]
      refine ⟨fun h γ hγ => ?_, fun h γ hnot => ?_⟩
      · have h1 := h γ (mt (hsI γ).2 hγ); rwa [hcoord γ x] at h1
      · rw [hcoord γ x]; exact h γ (mt (hsI γ).1 hnot)
    rw [← hN_eq]
    have hKs_lat : Ksub m s ∈ Lat (ContinuousLinearMap.adjoint V) := by
      rw [hLatAdj]; exact ⟨s, hsSig, rfl⟩
    refine ⟨hKs_lat.1.preimage e.continuous, fun x hx => ?_⟩
    change e (W x) ∈ Ksub m s
    have hneg : -e (W x) ∈ Ksub m s := he_adj x ▸ hKs_lat.2 (e x) hx
    simpa only [neg_neg] using (Ksub m s).neg_mem hneg

/-- Core unitary identification of `W` with `-adjoint V` restricted to `Ksub m L`. -/
theorem runblock_lat_aux {α : Type} [LinearOrder α] [Countable α]
    {m : α → ℝ} [CompleteSpace ↥(runKSpace m)] [CompleteSpace ↥(Ksub m (∑' a, m a))]
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    (hnull : volume (Set.Ioo (0 : ℝ) (∑' a, m a) \ ⋃ γ, singInterval m γ) = 0)
    (V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m))
    (hadj : ∀ u : ↥(runKSpace m),
      ∀ᵐ r ∂(runMeas (∑' a, m a)),
        ((ContinuousLinearMap.adjoint V u : Lp ℂ 2 (runMeas (∑' a, m a))) : ℝ → ℂ) r =
          -∫ t in Set.Ioo r ((∑' a, m a) + 1),
            ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) *
              ((u : Lp ℂ 2 (runMeas (∑' a, m a))) : ℝ → ℂ) t)
    (hLatAdj : Lat (ContinuousLinearMap.adjoint V) = {N | ∃ s ∈ runSigma m, N = Ksub m s})
    (W : lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2)
    (hW1 : ∀ γ γ', W (lp.single 2 γ (1 : ℂ)) γ' =
      if γ' < γ then
        ((Real.sqrt (m γ' * m γ) * Real.sin (runThetaVal m γ - runThetaVal m γ') : ℝ) : ℂ)
      else 0) :
    Lat W = {M | ∃ I : Set α, (∀ a b, b ∈ I → a < b → a ∈ I) ∧
      M = (⨆ γ ∈ I, Submodule.span ℂ {lp.single 2 γ (1 : ℂ)}).topologicalClosure} := by
  have hKL_lat : Ksub m (∑' a, m a) ∈ Lat (ContinuousLinearMap.adjoint V) := by
    rw [hLatAdj]; exact ⟨∑' a, m a, total_mem_runSigma hm hsum, rfl⟩
  let b := phiBasis hm hsum hdisj hnull
  have hb := phiBasis_apply hm hsum hdisj hnull
  let e : lp (fun _ : α => ℂ) 2 →ₗᵢ[ℂ] ↥(runKSpace m) :=
    (Ksub m (∑' a, m a)).subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine lat_W_of_isometry hm hsum hdisj hnull V hLatAdj W e
    (fun x => (b.repr.symm x).2)
    (adjoint_intertwines_W hm hsum hdisj V hKL_lat.2
      (inner_phiVec_neg_adjoint_V hm hsum hdisj V hadj) b hb W hW1)
    (fun γ x => by
      change ⟪phiL hm hsum hdisj γ, b.repr.symm x⟫_ℂ = x γ
      rw [← hb γ, ← b.repr_apply_apply, b.repr.apply_symm_apply])
    (hasSum_lp_single_of_basis b)

end RunBlockLatProof

open RunBlockLatProof

/-- **Lemma 11.8 (Part B2)** (`stmt_runblock_lat`): from `stmt_AB25_unicellular` and
`stmt_runblock_volterra`, every operator `W` on `ℓ²(α)` with the matrix entries `(W1)` satisfies
the lattice characterization `(W2)`. -/
theorem runblock_lat : stmt_runblock_lat := by
  intro hAB hVolt α _ _ _ hwf m hm hsum W hW1
  obtain ⟨hdisj, -, hnull, hcl, V, hVoltV, hadj⟩ := hVolt α hwf m hm hsum
  have hchainV : ∀ M N, M ∈ Lat V → N ∈ Lat V → M ≤ N ∨ N ≤ M :=
    hAB α hwf m hm hsum V hVoltV
  have hLatAdj :
      have : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
      Lat (ContinuousLinearMap.adjoint V) = {N | ∃ s ∈ runSigma m, N = Ksub m s} :=
    lat_adjoint_eq_Ksub hm hsum hdisj (hcl := hcl) V hchainV hadj
  have hKL_cl : IsClosed (Ksub m (∑' a, m a) : Set ↥(runKSpace m)) := isClosed_Ksub m _
  exact @runblock_lat_aux α _ _ m hcl.completeSpace_coe
    (@IsClosed.completeSpace_coe _ _ hcl.completeSpace_coe _ hKL_cl)
    hm hsum hdisj hnull V hadj hLatAdj W hW1

/-- **Lemma 11.8** (`lem:runblock`), assembled from Aleman–Bergman unicellularity (`hAB`),
operator/decay construction (`hOp`), Volterra realization (`hVolt`), and lattice identification
(`hLat`). -/
theorem lem_runblock_of
    (hAB : stmt_AB25_unicellular)
    (hOp : stmt_runblock_op_decay)
    (hVolt : stmt_runblock_volterra)
    (hLat : stmt_runblock_lat) :
    stmt_runblock := by
  intro α _ _ _ hwf κ ρ hκ hρ
  obtain ⟨m, W, hm, hsum, hcomp, hqn, hθ, hW1, hW3⟩ := hOp α hwf κ ρ hκ hρ
  have hW2 := hLat hAB hVolt α hwf m (fun γ => (hm γ).1) hsum W hW1
  exact ⟨m, runThetaVal m, W, hm, hcomp, hqn, hθ, hW1, hW2, hW3⟩

end ISP
