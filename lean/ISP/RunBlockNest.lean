import ISP.RunBlockSigma

/-!
# Lemma 11.8: singular-interval nest `𝒦_s` and maximality (`Lat 𝒱* = {𝒦_s : s ∈ Σ'}`)

Defines `Ksub m s` (functions in `runKSpace m` vanishing a.e. on `(s, L + 1)`) and the
singular-interval basis vectors `phiVec γ = m_γ^{-1/2} 1_{I_γ}`, proves closedness,
`(adjoint V)`-invariance, strong continuity in `s ∈ runSigma m`, and the 1-dimensional gap
decomposition `Ksub m (c γ + m γ) = Ksub m (c γ) ⊔ ℂ ∙ phiVec γ`, and deduces
`Lat (adjoint V) = {Ksub m s | s ∈ runSigma m}` from `Lat V` being a chain.
-/

namespace ISP

open scoped InnerProductSpace MeasureTheory
open Filter Topology MeasureTheory

namespace RunBlockLatProof

/-! ### Subspaces `Ksub m s` and singular-interval basis vectors `phiVec` -/

/-- The subspace `𝒦_s ⊆ 𝒦` of functions vanishing a.e. on `(s, L + 1)`. -/
noncomputable def Ksub {α : Type} [LinearOrder α] (m : α → ℝ) (s : ℝ) :
    Submodule ℂ ↥(runKSpace m) where
  carrier := {u | ∀ᵐ t ∂((runMeas (∑' γ, m γ)).restrict (Set.Ioo s ((∑' γ, m γ) + 1))),
    ((u : Lp ℂ 2 (runMeas (∑' γ, m γ))) : ℝ → ℂ) t = 0}
  add_mem' {u v} hu hv := by
    change ∀ᵐ t ∂((runMeas (∑' γ, m γ)).restrict (Set.Ioo s ((∑' γ, m γ) + 1))),
      ((↑(u + v) : Lp ℂ 2 (runMeas (∑' γ, m γ))) : ℝ → ℂ) t = 0
    have hadd := ae_restrict_of_ae (s := Set.Ioo s ((∑' γ, m γ) + 1)) (Lp.coeFn_add u.1 v.1)
    filter_upwards [hadd, hu, hv] with t ht htu htv
    change (↑(u.1 + v.1) : ℝ → ℂ) t = 0
    rw [ht, Pi.add_apply, htu, htv, add_zero]
  zero_mem' := by
    change ∀ᵐ t ∂((runMeas (∑' γ, m γ)).restrict (Set.Ioo s ((∑' γ, m γ) + 1))),
      ((↑(0 : ↥(runKSpace m)) : Lp ℂ 2 (runMeas (∑' γ, m γ))) : ℝ → ℂ) t = 0
    have hz := ae_restrict_of_ae (s := Set.Ioo s ((∑' γ, m γ) + 1))
      (Lp.coeFn_zero ℂ 2 (runMeas (∑' γ, m γ)))
    filter_upwards [hz] with t ht
    exact ht
  smul_mem' c {u} hu := by
    change ∀ᵐ t ∂((runMeas (∑' γ, m γ)).restrict (Set.Ioo s ((∑' γ, m γ) + 1))),
      ((↑(c • u) : Lp ℂ 2 (runMeas (∑' γ, m γ))) : ℝ → ℂ) t = 0
    have hsm := ae_restrict_of_ae (s := Set.Ioo s ((∑' γ, m γ) + 1)) (Lp.coeFn_smul c u.1)
    filter_upwards [hsm, hu] with t ht htu
    change (↑(c • u.1) : ℝ → ℂ) t = 0
    rw [ht, Pi.smul_apply, htu, smul_zero]

theorem Ksub_zero {α : Type} [LinearOrder α] (m : α → ℝ) : Ksub m 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext (Lp.ext ?_)
  change ∀ᵐ t ∂((runMeas (∑' γ, m γ)).restrict (Set.Ioo (0 : ℝ) ((∑' γ, m γ) + 1))),
    (u.1 : ℝ → ℂ) t = 0 at hu
  have hres : (runMeas (∑' γ, m γ)).restrict (Set.Ioo (0 : ℝ) ((∑' γ, m γ) + 1)) =
      runMeas (∑' γ, m γ) := by
    unfold runMeas
    rw [Measure.restrict_restrict_of_subset Set.Subset.rfl]
  rw [hres] at hu
  filter_upwards [hu, Lp.coeFn_zero ℂ 2 (runMeas (∑' γ, m γ))] with t ht hz
  change (u.1 : ℝ → ℂ) t = (↑(0 : Lp ℂ 2 (runMeas (∑' γ, m γ))) : ℝ → ℂ) t
  rw [ht, hz]; rfl

theorem Ksub_top {α : Type} [LinearOrder α] (m : α → ℝ) : Ksub m ((∑' γ, m γ) + 1) = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  change ∀ᵐ t ∂((runMeas _).restrict (Set.Ioo ((∑' γ, m γ) + 1) ((∑' γ, m γ) + 1))), _
  rw [Set.Ioo_self, Measure.restrict_empty]
  simp

theorem Ksub_mono {α : Type} [LinearOrder α] (m : α → ℝ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    Ksub m s₁ ≤ Ksub m s₂ := fun _ hu =>
  ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left h) hu

theorem isClosed_Ksub {α : Type} [LinearOrder α] (m : α → ℝ) (s : ℝ) :
    IsClosed (Ksub m s : Set ↥(runKSpace m)) := by
  set L : ℝ := ∑' γ, m γ
  set μL := runMeas L
  set ν := μL.restrict (Set.Ioo s (L + 1))
  refine IsSeqClosed.isClosed fun seq u hseq hlim => ?_
  have hint_u : Integrable (fun t => ‖(u.1 : ℝ → ℂ) t‖ ^ 2) ν :=
    (Lp.memLp u.1).norm.integrable_sq.restrict
  have hint_zero : ∫ t, ‖(u.1 : ℝ → ℂ) t‖ ^ 2 ∂ν = 0 := by
    have hle : ∀ n, ∫ t, ‖(u.1 : ℝ → ℂ) t‖ ^ 2 ∂ν ≤ ‖u - seq n‖ ^ 2 := fun n => by
      have hae : (fun t => ‖(u.1 : ℝ → ℂ) t‖ ^ 2) =ᵐ[ν]
          (fun t => ‖((u - seq n).1 : ℝ → ℂ) t‖ ^ 2) := by
        have hsub := ae_restrict_of_ae (s := Set.Ioo s (L + 1)) (Lp.coeFn_sub u.1 (seq n).1)
        filter_upwards [hsub, hseq n] with t ht hsn
        change ‖(u.1 : ℝ → ℂ) t‖ ^ 2 = ‖(↑(u.1 - (seq n).1) : ℝ → ℂ) t‖ ^ 2
        rw [ht, Pi.sub_apply, hsn, sub_zero]
      have hsq_eq : ∫ t, ‖((u - seq n).1 : ℝ → ℂ) t‖ ^ 2 ∂μL = ‖u - seq n‖ ^ 2 := by
        have hinner : ((‖u - seq n‖ ^ 2 : ℝ) : ℂ) = ⟪(u - seq n).1, (u - seq n).1⟫_ℂ := by
          rw [← Submodule.norm_coe, inner_self_eq_norm_sq_to_K]; push_cast; rfl
        have h1 := congrArg Complex.re hinner
        rw [Complex.ofReal_re, L2.inner_def] at h1
        rw [h1]
        change _ = RCLike.re (∫ t, ⟪((u - seq n).1 : ℝ → ℂ) t, ((u - seq n).1 : ℝ → ℂ) t⟫_ℂ ∂μL)
        rw [← integral_re (L2.integrable_inner _ _)]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        change ‖((u - seq n).1 : ℝ → ℂ) t‖ ^ 2 =
          (⟪((u - seq n).1 : ℝ → ℂ) t, ((u - seq n).1 : ℝ → ℂ) t⟫_ℂ).re
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [integral_congr_ae hae, ← hsq_eq]
      exact setIntegral_le_integral (Lp.memLp (u - seq n).1).norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)
    have htend : Tendsto (fun n => ‖u - seq n‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ‖u - seq n‖) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := u)).sub hlim
        rw [sub_self] at this
        simpa only [norm_zero] using this.norm
      simpa only [zero_pow two_ne_zero] using h1.pow 2
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle))
      (integral_nonneg fun _ => sq_nonneg _)
  have hae_sq : (fun t => ‖(u.1 : ℝ → ℂ) t‖ ^ 2) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hint_u).1
      hint_zero
  filter_upwards [hae_sq] with t ht
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 ht)

theorem Ksub_mem_Lat_adjoint {α : Type} [LinearOrder α] {m : α → ℝ}
    {hcl : IsClosed (runKSpace m : Set (Lp ℂ 2 (runMeas (∑' γ, m γ))))}
    (V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m))
    (hadj :
      have : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
      ∀ u : ↥(runKSpace m),
        ∀ᵐ r ∂(runMeas (∑' γ, m γ)),
          ((ContinuousLinearMap.adjoint V u : Lp ℂ 2 (runMeas (∑' γ, m γ))) : ℝ → ℂ) r =
            -∫ t in Set.Ioo r ((∑' γ, m γ) + 1),
              ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) *
                ((u : Lp ℂ 2 (runMeas (∑' γ, m γ))) : ℝ → ℂ) t)
    {s : ℝ} (hs0 : 0 ≤ s) :
    have : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
    Ksub m s ∈ Lat (ContinuousLinearMap.adjoint V) := by
  let _ : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
  set L : ℝ := ∑' γ, m γ
  refine ⟨isClosed_Ksub m s, fun u hu => ?_⟩
  have h1 := ae_restrict_of_ae (s := Set.Ioo s (L + 1)) (hadj u)
  have h2 := ae_restrict_mem (μ := runMeas L) (measurableSet_Ioo (a := s) (b := L + 1))
  filter_upwards [h1, h2] with r hr hrIoo
  rw [hr]
  have hsub_s : Set.Ioo r (L + 1) ⊆ Set.Ioo s (L + 1) := Set.Ioo_subset_Ioo_left hrIoo.1.le
  have hsub_0 : Set.Ioo r (L + 1) ⊆ Set.Ioo (0 : ℝ) (L + 1) :=
    Set.Ioo_subset_Ioo_left (hs0.trans hrIoo.1.le)
  have hmeas_eq : volume.restrict (Set.Ioo r (L + 1)) = (runMeas L).restrict (Set.Ioo r (L + 1)) := by
    unfold runMeas
    rw [Measure.restrict_restrict_of_subset hsub_0]
  have hu_r : ∀ᵐ t ∂(volume.restrict (Set.Ioo r (L + 1))), (u.1 : ℝ → ℂ) t = 0 := by
    rw [hmeas_eq]
    exact ae_restrict_of_ae_restrict_of_subset hsub_s hu
  have hint0 : ∫ t in Set.Ioo r (L + 1),
      ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * (u.1 : ℝ → ℂ) t = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℂ)
    filter_upwards [hu_r] with t ht
    rw [ht, mul_zero]
  rw [hint0, neg_zero]

theorem measurableSet_singInterval {α : Type} [LinearOrder α] (m : α → ℝ) (γ : α) :
    MeasurableSet (singInterval m γ) := measurableSet_Ioo

/-- Measure of `singInterval m γ` under `runMeas L` equals `ENNReal.ofReal (m γ)`. -/
theorem runMeas_singInterval {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m) (γ : α) :
    runMeas (∑' a, m a) (singInterval m γ) = ENNReal.ofReal (m γ) := by
  have hsub : singInterval m γ ⊆ Set.Ioo (0 : ℝ) ((∑' a, m a) + 1) := fun t ht =>
    ⟨lt_of_le_of_lt (cumMass_nonneg hm γ) ht.1,
      lt_of_lt_of_le ht.2 (by linarith [cumMass_add_le_total hm hsum γ])⟩
  rw [runMeas, Measure.restrict_apply (measurableSet_singInterval m γ), Set.inter_eq_left.2 hsub,
    singInterval, Real.volume_Ioo, add_sub_cancel_left]

theorem runMeas_singInterval_ne_top {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m) (γ : α) :
    runMeas (∑' a, m a) (singInterval m γ) ≠ ⊤ := by
  rw [runMeas_singInterval hm hsum γ]; exact ENNReal.ofReal_ne_top

/-- Orthonormal basis vector `φ_γ = m_γ^{-1/2} 1_{I_γ}` in `↥(runKSpace m)`. -/
noncomputable def phiVec {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    (γ : α) : ↥(runKSpace m) :=
  ⟨indicatorConstLp 2 (measurableSet_singInterval m γ) (runMeas_singInterval_ne_top hm hsum γ)
      (((Real.sqrt (m γ))⁻¹ : ℝ) : ℂ), by
    intro γ'
    by_cases h : γ' = γ
    · subst h
      refine ⟨(((Real.sqrt (m γ'))⁻¹ : ℝ) : ℂ), ?_⟩
      have h1 := ae_restrict_of_ae (s := singInterval m γ')
        (indicatorConstLp_coeFn (p := 2) (μ := runMeas (∑' a, m a))
          (hs := measurableSet_singInterval m γ')
          (hμs := runMeas_singInterval_ne_top hm hsum γ')
          (c := (((Real.sqrt (m γ'))⁻¹ : ℝ) : ℂ)))
      have h2 := ae_restrict_mem (μ := runMeas (∑' a, m a)) (measurableSet_singInterval m γ')
      filter_upwards [h1, h2] with t ht hmem
      rw [ht, Set.indicator_of_mem hmem]
    · refine ⟨0, ?_⟩
      have h1 := ae_restrict_of_ae (s := singInterval m γ')
        (indicatorConstLp_coeFn (p := 2) (μ := runMeas (∑' a, m a))
          (hs := measurableSet_singInterval m γ)
          (hμs := runMeas_singInterval_ne_top hm hsum γ)
          (c := (((Real.sqrt (m γ))⁻¹ : ℝ) : ℂ)))
      have h2 := ae_restrict_mem (μ := runMeas (∑' a, m a)) (measurableSet_singInterval m γ')
      filter_upwards [h1, h2] with t ht hmem
      rw [ht, Set.indicator_of_notMem (Set.disjoint_right.1 (hdisj (Ne.symm h)) hmem)]⟩

theorem phiVec_coeFn {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂)) (γ : α) :
    ((phiVec hm hsum hdisj γ : Lp ℂ 2 (runMeas (∑' a, m a))) : ℝ → ℂ) =ᵐ[runMeas (∑' a, m a)]
      (singInterval m γ).indicator (fun _ => (((Real.sqrt (m γ))⁻¹ : ℝ) : ℂ)) :=
  indicatorConstLp_coeFn (hs := measurableSet_singInterval m γ)
    (hμs := runMeas_singInterval_ne_top hm hsum γ)

theorem phiVec_mem_Ksub {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    {γ : α} {s : ℝ} (hs : cumMass m γ + m γ ≤ s) :
    phiVec hm hsum hdisj γ ∈ Ksub m s := by
  have h1 := ae_restrict_of_ae (s := Set.Ioo s ((∑' a, m a) + 1)) (phiVec_coeFn hm hsum hdisj γ)
  have h2 := ae_restrict_mem (μ := runMeas (∑' a, m a))
    (measurableSet_Ioo (a := s) (b := (∑' a, m a) + 1))
  filter_upwards [h1, h2] with t ht hmem
  rw [ht, Set.indicator_of_notMem fun hI => not_lt_of_ge (hs.trans hmem.1.le) hI.2]

theorem inner_phiVec_self {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂)) (γ : α) :
    ⟪phiVec hm hsum hdisj γ, phiVec hm hsum hdisj γ⟫_ℂ = 1 := by
  change ⟪(phiVec hm hsum hdisj γ).1, (phiVec hm hsum hdisj γ).1⟫_ℂ = 1
  rw [L2.inner_def]
  have hae : (fun t => ⟪(phiVec hm hsum hdisj γ).1 t, (phiVec hm hsum hdisj γ).1 t⟫_ℂ) =ᵐ[
      runMeas (∑' a, m a)]
      (singInterval m γ).indicator (fun _ => (((m γ)⁻¹ : ℝ) : ℂ)) := by
    filter_upwards [phiVec_coeFn hm hsum hdisj γ] with t ht
    rw [ht]
    by_cases hmem : t ∈ singInterval m γ
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, RCLike.inner_apply,
        Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hm γ).le]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, inner_zero_right]
  rw [integral_congr_ae hae, integral_indicator (measurableSet_singInterval m γ), setIntegral_const,
    Measure.real, runMeas_singInterval hm hsum γ, ENNReal.toReal_ofReal (hm γ).le,
    Complex.real_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hm γ).ne', Complex.ofReal_one]

theorem inner_phiVec_ne {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    {γ₁ γ₂ : α} (hne : γ₁ ≠ γ₂) :
    ⟪phiVec hm hsum hdisj γ₁, phiVec hm hsum hdisj γ₂⟫_ℂ = 0 := by
  change ⟪(phiVec hm hsum hdisj γ₁).1, (phiVec hm hsum hdisj γ₂).1⟫_ℂ = 0
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans (integral_zero ℝ ℂ)
  filter_upwards [phiVec_coeFn hm hsum hdisj γ₁, phiVec_coeFn hm hsum hdisj γ₂] with t h1 h2
  rw [h1, h2]
  by_cases hm1 : t ∈ singInterval m γ₁
  · rw [Set.indicator_of_notMem (Set.disjoint_left.1 (hdisj hne) hm1), inner_zero_right]
  · rw [Set.indicator_of_notMem hm1, inner_zero_left]

/-- 1-dimensional gap decomposition: every `u ∈ Ksub m (c γ + m γ)` splits as `u' + λ • φ γ` with
`u' ∈ Ksub m (c γ)`. -/
theorem Ksub_gap_decomp {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    (γ : α) {u : ↥(runKSpace m)} (hu : u ∈ Ksub m (cumMass m γ + m γ)) :
    ∃ (u' : ↥(runKSpace m)) (lam : ℂ), u' ∈ Ksub m (cumMass m γ) ∧
      u = u' + lam • phiVec hm hsum hdisj γ := by
  set L : ℝ := ∑' a, m a
  set μL := runMeas L
  obtain ⟨c, hc⟩ := u.2 γ
  let lam : ℂ := c * ((Real.sqrt (m γ) : ℝ) : ℂ)
  let u' : ↥(runKSpace m) := u - lam • phiVec hm hsum hdisj γ
  refine ⟨u', lam, ?_, by dsimp only [u']; abel⟩
  have hsub_ae := ae_restrict_of_ae (s := Set.Ioo (cumMass m γ) (L + 1))
    (Lp.coeFn_sub u.1 (lam • (phiVec hm hsum hdisj γ).1))
  have hsm_ae := ae_restrict_of_ae (s := Set.Ioo (cumMass m γ) (L + 1))
    (Lp.coeFn_smul lam (phiVec hm hsum hdisj γ).1)
  have hphi_ae := ae_restrict_of_ae (s := Set.Ioo (cumMass m γ) (L + 1))
    (phiVec_coeFn hm hsum hdisj γ)
  have hmem_Ioo := ae_restrict_mem (μ := μL)
    (measurableSet_Ioo (a := cumMass m γ) (b := L + 1))
  have hc_all : ∀ᵐ t ∂μL, t ∈ singInterval m γ → (u.1 : ℝ → ℂ) t = c :=
    (ae_restrict_iff' measurableSet_Ioo).1 hc
  have hu_all : ∀ᵐ t ∂μL, t ∈ Set.Ioo (cumMass m γ + m γ) (L + 1) → (u.1 : ℝ → ℂ) t = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).1 hu
  have hpt : ∀ᵐ t ∂μL, t ≠ cumMass m γ + m γ := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ a ≠ cumMass m γ + m γ} = {cumMass m γ + m γ} := by
      ext t; simp
    rw [hset]
    exact runMeas_singleton_zero L (cumMass m γ + m γ)
  filter_upwards [hsub_ae, hsm_ae, hphi_ae, hmem_Ioo,
    ae_restrict_of_ae hc_all, ae_restrict_of_ae hu_all, ae_restrict_of_ae hpt] with
    t hsub hsm hphi ht htc htu hne
  change (↑(u.1 - lam • (phiVec hm hsum hdisj γ).1) : ℝ → ℂ) t = 0
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hphi, smul_eq_mul]
  rcases lt_trichotomy t (cumMass m γ + m γ) with hlt | heq | hgt
  · have hI : t ∈ singInterval m γ := ⟨ht.1, hlt⟩
    rw [htc hI, Set.indicator_of_mem hI]
    dsimp only [lam]
    rw [mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hm γ)).ne',
      Complex.ofReal_one, mul_one, sub_self]
  · exact absurd heq hne
  · have hnotI : t ∉ singInterval m γ := fun h => not_lt_of_ge hgt.le h.2
    rw [htu ⟨hgt, ht.2⟩, Set.indicator_of_notMem hnotI, mul_zero, sub_zero]

/-! ### Strong continuity and maximality of `{Ksub m s | s ∈ runSigma m}` -/

/-- Strong left-continuity: `Ksub m a ≤ N` for `a = sSup {s ∈ runSigma m | Ksub m s ≤ N}`. -/
private theorem Ksub_sSup_le {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ)
    {N : Submodule ℂ ↥(runKSpace m)} (hN_cl : IsClosed (N : Set ↥(runKSpace m)))
    {a : ℝ}
    (happrox : ∀ n : ℕ, ∃ s ∈ runSigma m, a - ((n : ℝ) + 1)⁻¹ < s ∧ s ≤ a ∧ Ksub m s ≤ N) :
    Ksub m a ≤ N := by
  set L : ℝ := ∑' γ, m γ
  set μL := runMeas L
  choose s hsSig hslo hshi hsN using happrox
  intro u hu
  let v : ℕ → ↥(runKSpace m) := fun n =>
    ⟨((Lp.memLp u.1).indicator (measurableSet_Ioo (a := (0 : ℝ)) (b := s n)).nullMeasurableSet).toLp _,
      by
      intro γ
      obtain ⟨c, hc⟩ := u.2 γ
      have htoLp := ae_restrict_of_ae (s := singInterval m γ)
        (((Lp.memLp u.1).indicator
          (measurableSet_Ioo (a := (0 : ℝ)) (b := s n)).nullMeasurableSet).coeFn_toLp)
      have hmem := ae_restrict_mem (μ := μL) (measurableSet_singInterval m γ)
      by_cases hle : cumMass m γ + m γ ≤ s n
      · refine ⟨c, ?_⟩
        filter_upwards [htoLp, hc, hmem] with t ht htc htm
        have hI : t ∈ Set.Ioo (0 : ℝ) (s n) :=
          ⟨lt_of_le_of_lt (cumMass_nonneg hm γ) htm.1, lt_of_lt_of_le htm.2 hle⟩
        rw [ht, Set.indicator_of_mem hI, htc]
      · have hs_le : s n ≤ cumMass m γ := by
          by_contra hlt
          exact (hsSig n).2 γ ⟨not_le.1 hlt, not_le.1 hle⟩
        refine ⟨0, ?_⟩
        filter_upwards [htoLp, hmem] with t ht htm
        rw [ht, Set.indicator_of_notMem fun hI => not_lt_of_ge (hs_le.trans htm.1.le) hI.2]⟩
  have hv_mem : ∀ n, v n ∈ N := fun n => hsN n <| by
    have htoLp := ae_restrict_of_ae (s := Set.Ioo (s n) (L + 1))
      (((Lp.memLp u.1).indicator
        (measurableSet_Ioo (a := (0 : ℝ)) (b := s n)).nullMeasurableSet).coeFn_toLp)
    have hmem := ae_restrict_mem (μ := μL) (measurableSet_Ioo (a := s n) (b := L + 1))
    filter_upwards [htoLp, hmem] with t ht htm
    rw [ht, Set.indicator_of_notMem fun hI => not_lt_of_ge htm.1.le hI.2]
  have hnorm_sq : ∀ n, ‖v n - u‖ ^ 2 =
      ∫ t, (Set.Ico (s n) a).indicator (fun r => ‖(u.1 : ℝ → ℂ) r‖ ^ 2) t ∂μL := by
    intro n
    have hinner : ((‖v n - u‖ ^ 2 : ℝ) : ℂ) = ⟪(v n - u).1, (v n - u).1⟫_ℂ := by
      rw [← Submodule.norm_coe, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h1 := congrArg Complex.re hinner
    rw [Complex.ofReal_re, L2.inner_def] at h1
    rw [h1]
    have hae : (fun t => (⟪((v n - u).1 : ℝ → ℂ) t, ((v n - u).1 : ℝ → ℂ) t⟫_ℂ).re) =ᵐ[μL]
        (Set.Ico (s n) a).indicator (fun r => ‖(u.1 : ℝ → ℂ) r‖ ^ 2) := by
      have hsub := Lp.coeFn_sub (v n).1 u.1
      have htoLp := ((Lp.memLp u.1).indicator
        (measurableSet_Ioo (a := (0 : ℝ)) (b := s n)).nullMeasurableSet).coeFn_toLp
      have hmem0 := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := L + 1))
      have hu_hi : ∀ᵐ t ∂μL, t ∈ Set.Ioo a (L + 1) → (u.1 : ℝ → ℂ) t = 0 :=
        (ae_restrict_iff' measurableSet_Ioo).1 hu
      have hpt : ∀ᵐ t ∂μL, t ≠ a := by
        rw [ae_iff]
        have hset : {r : ℝ | ¬ r ≠ a} = {a} := by ext r; simp
        rw [hset]
        exact runMeas_singleton_zero L a
      filter_upwards [hsub, htoLp, hmem0, hu_hi, hpt] with t hst htl h0 hhi hne
      have hre : (⟪((v n - u).1 : ℝ → ℂ) t, ((v n - u).1 : ℝ → ℂ) t⟫_ℂ).re =
          ‖((v n - u).1 : ℝ → ℂ) t‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hre]
      change ‖(↑((v n).1 - u.1) : ℝ → ℂ) t‖ ^ 2 = _
      rw [hst, Pi.sub_apply, htl]
      rcases lt_or_ge t (s n) with hlt | hge
      · have hI : t ∈ Set.Ioo (0 : ℝ) (s n) := ⟨h0.1, hlt⟩
        rw [Set.indicator_of_mem hI, sub_self, norm_zero, zero_pow two_ne_zero,
          Set.indicator_of_notMem fun hI' => not_lt_of_ge hI'.1 hlt]
      · rw [Set.indicator_of_notMem fun hI => not_lt_of_ge hge hI.2, zero_sub, norm_neg]
        rcases lt_trichotomy t a with hta | rfl | hta
        · have hIco : t ∈ Set.Ico (s n) a := ⟨hge, hta⟩
          rw [Set.indicator_of_mem hIco]
        · exact absurd rfl hne
        · rw [hhi ⟨hta, h0.2⟩, norm_zero, zero_pow two_ne_zero,
            Set.indicator_of_notMem fun hI => not_lt_of_ge hta.le hI.2]
    change RCLike.re (∫ a : ℝ, ⟪((v n - u).1 : ℝ → ℂ) a, ((v n - u).1 : ℝ → ℂ) a⟫_ℂ ∂μL) = _
    rw [← integral_re (L2.integrable_inner _ _)]
    exact integral_congr_ae hae
  have hsq_tend : Tendsto (fun n => ‖v n - u‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]
    have hbound : Integrable (fun t => ‖(u.1 : ℝ → ℂ) t‖ ^ 2) μL :=
      (Lp.memLp u.1).norm.integrable_sq
    have hlim_int : Tendsto
        (fun n => ∫ t, (Set.Ico (s n) a).indicator (fun r => ‖(u.1 : ℝ → ℂ) r‖ ^ 2) t ∂μL)
        atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μL)) := by
      refine tendsto_integral_of_dominated_convergence (fun t => ‖(u.1 : ℝ → ℂ) t‖ ^ 2)
        (fun n => ((Lp.aestronglyMeasurable u.1).norm.pow 2).indicator measurableSet_Ico)
        hbound (fun n => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
      · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) t)]
        exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) t
      · rcases lt_or_ge t a with hta | hta
        · obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (sub_pos.2 hta)
          rw [one_div] at hN₀
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn => ?_
          have h1 : ((n : ℝ) + 1)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
          have ht_lt : t < s n := by linarith [hslo n, hN₀, h1]
          exact Set.indicator_of_notMem (fun hI => not_lt_of_ge hI.1 ht_lt) _
        · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
          exact Set.indicator_of_notMem (fun hI => not_lt_of_ge hta hI.2) _
    rwa [integral_zero] at hlim_int
  have hv_lim : Tendsto v atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  exact hN_cl.mem_of_tendsto hv_lim (Eventually.of_forall hv_mem)

/-- Strong right-continuity: `N ≤ Ksub m b` for `b = sInf {s ∈ runSigma m | N ≤ Ksub m s}`. -/
private theorem le_Ksub_sInf {α : Type} [LinearOrder α] {m : α → ℝ}
    {N : Submodule ℂ ↥(runKSpace m)} {b : ℝ}
    (happrox : ∀ n : ℕ, ∃ s ∈ runSigma m, b ≤ s ∧ s < b + ((n : ℝ) + 1)⁻¹ ∧ N ≤ Ksub m s) :
    N ≤ Ksub m b := by
  set L : ℝ := ∑' γ, m γ
  set μL := runMeas L
  choose s _ _ hshi hsN using happrox
  intro u hu
  have hall : ∀ᵐ t ∂μL, ∀ n : ℕ, t ∈ Set.Ioo (s n) (L + 1) → (u.1 : ℝ → ℂ) t = 0 :=
    ae_all_iff.2 fun n => (ae_restrict_iff' measurableSet_Ioo).1 (hsN n hu)
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [hall] with t ht htIoo
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 htIoo.1)
  rw [one_div] at hn
  have hs_lt : s n < t := by linarith [hshi n, hn]
  exact ht n ⟨hs_lt, htIoo.2⟩

/-- Maximal nest theorem: when `Lat V` is a chain and `Ksub m s ∈ Lat V*` for every
`s ∈ runSigma m`, `Lat V* = {Ksub m s | s ∈ runSigma m}`. -/
theorem lat_adjoint_eq_Ksub {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    {hcl : IsClosed (runKSpace m : Set (Lp ℂ 2 (runMeas (∑' γ, m γ))))}
    (V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m))
    (hchainV : ∀ M N, M ∈ Lat V → N ∈ Lat V → M ≤ N ∨ N ≤ M)
    (hadj :
      have : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
      ∀ u : ↥(runKSpace m),
        ∀ᵐ r ∂(runMeas (∑' γ, m γ)),
          ((ContinuousLinearMap.adjoint V u : Lp ℂ 2 (runMeas (∑' γ, m γ))) : ℝ → ℂ) r =
            -∫ t in Set.Ioo r ((∑' γ, m γ) + 1),
              ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) *
                ((u : Lp ℂ 2 (runMeas (∑' γ, m γ))) : ℝ → ℂ) t) :
    have : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
    Lat (ContinuousLinearMap.adjoint V) = {N | ∃ s ∈ runSigma m, N = Ksub m s} := by
  let _ : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
  set L : ℝ := ∑' γ, m γ
  have hchainAdj : ∀ M N, M ∈ Lat (ContinuousLinearMap.adjoint V) →
      N ∈ Lat (ContinuousLinearMap.adjoint V) → M ≤ N ∨ N ≤ M := by
    intro M N hM hN
    have hMperp : Mᗮ ∈ Lat V := ⟨M.isClosed_orthogonal, fun x hx =>
      (Submodule.mem_orthogonal M _).2 fun y hy => by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact Submodule.inner_right_of_mem_orthogonal (hM.2 y hy) hx⟩
    have hNperp : Nᗮ ∈ Lat V := ⟨N.isClosed_orthogonal, fun x hx =>
      (Submodule.mem_orthogonal N _).2 fun y hy => by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact Submodule.inner_right_of_mem_orthogonal (hN.2 y hy) hx⟩
    have _ : CompleteSpace M := hM.1.completeSpace_coe
    have _ : CompleteSpace N := hN.1.completeSpace_coe
    rcases hchainV Mᗮ Nᗮ hMperp hNperp with h | h
    · right
      rw [← M.orthogonal_orthogonal, ← N.orthogonal_orthogonal]
      exact Submodule.orthogonal_le h
    · left
      rw [← M.orthogonal_orthogonal, ← N.orthogonal_orthogonal]
      exact Submodule.orthogonal_le h
  ext N
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hN
    let A : Set ℝ := {s ∈ runSigma m | Ksub m s ≤ N}
    let B : Set ℝ := {s ∈ runSigma m | N ≤ Ksub m s}
    have h0A : (0 : ℝ) ∈ A := ⟨zero_mem_runSigma hm, by rw [Ksub_zero]; exact bot_le⟩
    have hLB : L + 1 ∈ B := ⟨total_add_one_mem_runSigma hm hsum, by rw [Ksub_top]; exact le_top⟩
    have hA_bdd : BddAbove A := ⟨L + 1, fun s hs => hs.1.1.2⟩
    have hB_bdd : BddBelow B := ⟨0, fun s hs => hs.1.1.1⟩
    let a : ℝ := sSup A
    let b : ℝ := sInf B
    have haSig : a ∈ runSigma m :=
      (isClosed_runSigma m).closure_subset_iff.2 (fun _ h => h.1) (csSup_mem_closure ⟨0, h0A⟩ hA_bdd)
    have hbSig : b ∈ runSigma m :=
      (isClosed_runSigma m).closure_subset_iff.2 (fun _ h => h.1)
        (csInf_mem_closure ⟨L + 1, hLB⟩ hB_bdd)
    have hKa_le : Ksub m a ≤ N := Ksub_sSup_le hm hN.1 fun n => by
      have hlt : a - ((n : ℝ) + 1)⁻¹ < sSup A := by
        dsimp only [a]; linarith [inv_pos.2 (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
      obtain ⟨s, hsA, hslt⟩ := (lt_csSup_iff hA_bdd ⟨0, h0A⟩).1 hlt
      exact ⟨s, hsA.1, hslt, le_csSup hA_bdd hsA, hsA.2⟩
    have hN_le_Kb : N ≤ Ksub m b := le_Ksub_sInf fun n => by
      have hlt : sInf B < b + ((n : ℝ) + 1)⁻¹ := by
        dsimp only [b]; linarith [inv_pos.2 (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
      obtain ⟨s, hsB, hslt⟩ := (csInf_lt_iff hB_bdd ⟨L + 1, hLB⟩).1 hlt
      exact ⟨s, hsB.1, csInf_le hB_bdd hsB, hslt, hsB.2⟩
    rcases le_or_gt b a with hba | hlt
    · exact ⟨a, haSig, le_antisymm (hN_le_Kb.trans (Ksub_mono m hba)) hKa_le⟩
    · have hgap : ∀ s ∈ runSigma m, ¬ (a < s ∧ s < b) := by
        intro s hs ⟨has, hsb⟩
        have hsLat : Ksub m s ∈ Lat (ContinuousLinearMap.adjoint V) :=
          Ksub_mem_Lat_adjoint (hcl := hcl) V hadj hs.1.1
        rcases hchainAdj (Ksub m s) N hsLat hN with hle | hge
        · exact not_lt_of_ge (le_csSup hA_bdd ⟨hs, hle⟩) has
        · exact not_lt_of_ge (csInf_le hB_bdd ⟨hs, hge⟩) hsb
      obtain ⟨γ, ha_eq, hb_eq⟩ := gap_eq_singInterval hm hsum haSig hbSig hlt hgap
      by_cases hle : N ≤ Ksub m a
      · exact ⟨a, haSig, le_antisymm hle hKa_le⟩
      · refine ⟨b, hbSig, le_antisymm hN_le_Kb fun v hv => ?_⟩
        obtain ⟨u, huN, huKa⟩ := IsConcreteLE.not_le_iff_exists.1 hle
        obtain ⟨u', lam, hu'Ka, hu_eq⟩ := Ksub_gap_decomp hm hsum hdisj γ (hb_eq ▸ hN_le_Kb huN)
        have hlam : lam ≠ 0 := by
          intro h0; apply huKa; rw [hu_eq, h0, zero_smul, add_zero]; exact ha_eq.symm ▸ hu'Ka
        have hphiN : phiVec hm hsum hdisj γ ∈ N := by
          have h1 : lam • phiVec hm hsum hdisj γ = u - u' := by rw [hu_eq]; abel
          have h2 : phiVec hm hsum hdisj γ = lam⁻¹ • (u - u') := by
            rw [← h1, smul_smul, inv_mul_cancel₀ hlam, one_smul]
          rw [h2]
          exact N.smul_mem _ (N.sub_mem huN (hKa_le (ha_eq.symm ▸ hu'Ka)))
        obtain ⟨v', lam', hv'Ka, hv_eq⟩ := Ksub_gap_decomp hm hsum hdisj γ (hb_eq ▸ hv)
        rw [hv_eq]
        exact N.add_mem (hKa_le (ha_eq.symm ▸ hv'Ka)) (N.smul_mem _ hphiN)
  · rintro ⟨s, hs, rfl⟩
    exact Ksub_mem_Lat_adjoint (hcl := hcl) V hadj hs.1.1

end RunBlockLatProof

end ISP
