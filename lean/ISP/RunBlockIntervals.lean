import ISP.Spec23

/-!
# Singular intervals, angle measurability, and closedness of `runKSpace`

This file proves the measure-theoretic foundations for Lemma 11.8 (`ISP/Spec23.lean`):
1. Pairwise disjointness of the singular intervals `singInterval m γ`, containment in
   `Set.Ioo 0 L` (`L = ∑' γ, m γ`), and null complement `volume (Ioo 0 L \ ⋃ γ, singInterval m γ) = 0`.
2. Constancy of `runH m` and `runTheta m` on each `singInterval m γ`, and Borel measurability of
   `runH m` and `runTheta m`.
3. Closedness of the Hilbert subspace `runKSpace m ⊆ Lp ℂ 2 (runMeas L)`.
-/

namespace ISP

open scoped InnerProductSpace MeasureTheory ENNReal
open MeasureTheory Filter

namespace RunBlockVoltProof

section Intervals

variable {α : Type} [LinearOrder α] [Countable α] [Nonempty α]
variable {m : α → ℝ}

omit [LinearOrder α] [Countable α] in
lemma totalMass_pos (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) :
    0 < ∑' γ, m γ := by
  obtain ⟨γ₀⟩ := ‹Nonempty α›
  exact lt_of_lt_of_le (hm_pos γ₀)
    (Summable.le_tsum hm_sum γ₀ fun γ _ => (hm_pos γ).le)

omit [Countable α] [Nonempty α] in
lemma cumMass_eq_tsum_indicator (m : α → ℝ) (γ : α) :
    cumMass m γ = ∑' a : α, ({x : α | x < γ}).indicator m a :=
  tsum_subtype {x : α | x < γ} m

omit [Countable α] [Nonempty α] in
lemma cumMass_nonneg (hm_pos : ∀ γ, 0 < m γ) (γ : α) : 0 ≤ cumMass m γ :=
  tsum_nonneg fun a => (hm_pos a.1).le

omit [Countable α] [Nonempty α] in
lemma cumMass_add_le_of_lt (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    {γ₁ γ₂ : α} (h : γ₁ < γ₂) : cumMass m γ₁ + m γ₁ ≤ cumMass m γ₂ := by
  classical
  rw [cumMass_eq_tsum_indicator, cumMass_eq_tsum_indicator]
  have h1 : Summable ({x : α | x < γ₁}.indicator m) := hm_sum.indicator _
  have h2 : Summable ({x : α | x < γ₂}.indicator m) := hm_sum.indicator _
  have hs : Summable (({γ₁} : Set α).indicator m) := hm_sum.indicator _
  have hm1 : m γ₁ = ∑' a : α, ({γ₁} : Set α).indicator m a := by
    rw [tsum_eq_single γ₁]
    · simp
    · intro b hb; simp [Set.indicator_of_notMem, hb]
  rw [hm1, ← h1.tsum_add hs]
  refine (h1.add hs).tsum_le_tsum (fun a => ?_) h2
  by_cases ha1 : a < γ₁
  · have hne : a ≠ γ₁ := ne_of_lt ha1
    have ha2 : a < γ₂ := lt_trans ha1 h
    simp [Set.indicator, ha1, hne, ha2]
  · by_cases heq : a = γ₁
    · subst heq; simp [Set.indicator, h]
    · simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_singleton_iff, ha1, heq, ↓reduceIte,
        add_zero]
      split_ifs
      · exact (hm_pos a).le
      · exact le_rfl

omit [Countable α] [Nonempty α] in
lemma cumMass_add_le_total (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) (γ : α) :
    cumMass m γ + m γ ≤ ∑' a, m a := by
  classical
  rw [cumMass_eq_tsum_indicator]
  have h1 : Summable ({x : α | x < γ}.indicator m) := hm_sum.indicator _
  have hs : Summable (({γ} : Set α).indicator m) := hm_sum.indicator _
  have hm1 : m γ = ∑' a : α, ({γ} : Set α).indicator m a := by
    rw [tsum_eq_single γ]
    · simp
    · intro b hb; simp [Set.indicator_of_notMem, hb]
  rw [hm1, ← h1.tsum_add hs]
  refine (h1.add hs).tsum_le_tsum (fun a => ?_) hm_sum
  by_cases ha : a < γ
  · have hne : a ≠ γ := ne_of_lt ha
    simp [Set.indicator, ha, hne]
  · by_cases heq : a = γ
    · subst heq; simp [Set.indicator]
    · simp [Set.indicator, ha, heq, (hm_pos a).le]

omit [Countable α] [Nonempty α] in
theorem singInterval_pairwise_disjoint (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) :
    Pairwise (fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂)) := by
  intro γ₁ γ₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := cumMass_add_le_of_lt hm_pos hm_sum hlt
    exact Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]
  · have hle := cumMass_add_le_of_lt hm_pos hm_sum hgt
    exact Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.1, h2.2]

omit [Countable α] [Nonempty α] in
theorem singInterval_subset_Ioo (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) (γ : α) :
    singInterval m γ ⊆ Set.Ioo (0 : ℝ) (∑' a, m a) := fun _ ht =>
  ⟨lt_of_le_of_lt (cumMass_nonneg hm_pos γ) ht.1,
    lt_of_lt_of_le ht.2 (cumMass_add_le_total hm_pos hm_sum γ)⟩

omit [Countable α] [Nonempty α] in
theorem singInterval_subset_Ioo_succ (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) (γ : α) :
    singInterval m γ ⊆ Set.Ioo (0 : ℝ) ((∑' a, m a) + 1) :=
  (singInterval_subset_Ioo hm_pos hm_sum γ).trans (Set.Ioo_subset_Ioo_right (by linarith))

omit [Nonempty α] in
theorem volume_diff_iUnion_singInterval (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) :
    volume (Set.Ioo (0 : ℝ) (∑' a, m a) \ ⋃ γ, singInterval m γ) = 0 := by
  let L := ∑' a, m a
  have hsub : (⋃ γ, singInterval m γ) ⊆ Set.Ioo (0 : ℝ) L :=
    Set.iUnion_subset (singInterval_subset_Ioo hm_pos hm_sum)
  have hmeas : ∀ γ, MeasurableSet (singInterval m γ) := fun _ => measurableSet_Ioo
  have hvol_iUnion : volume (⋃ γ, singInterval m γ) = ENNReal.ofReal L := by
    rw [measure_iUnion (singInterval_pairwise_disjoint hm_pos hm_sum) hmeas]
    simp only [singInterval, Real.volume_Ioo, add_sub_cancel_left]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun γ => (hm_pos γ).le) hm_sum).symm
  have hvol_Ioo : volume (Set.Ioo (0 : ℝ) L) = ENNReal.ofReal L := by
    simp [Real.volume_Ioo]
  rw [measure_sdiff hsub (MeasurableSet.iUnion hmeas).nullMeasurableSet
    (by rw [hvol_iUnion]; exact ENNReal.ofReal_ne_top), hvol_Ioo, hvol_iUnion, tsub_self]

/-! ### 2. Constancy on `singInterval` and Borel measurability of `runH`, `runTheta` -/

omit [Countable α] [Nonempty α] in
lemma runH_eq_of_mem (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    {γ : α} {t : ℝ} (ht : t ∈ singInterval m γ) :
    runH m t = cumMass m γ + m γ / 2 := by
  unfold runH
  have hex : ∃ γ', t ∈ singInterval m γ' := ⟨γ, ht⟩
  simp only [hex, ↓reduceDIte]
  have heq : hex.choose = γ := by
    by_contra hne
    exact Set.disjoint_left.mp (singInterval_pairwise_disjoint hm_pos hm_sum hne)
      hex.choose_spec ht
  rw [heq]

omit [Countable α] [Nonempty α] in
lemma runTheta_eq_of_mem (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    {γ : α} {t : ℝ} (ht : t ∈ singInterval m γ) :
    runTheta m t = runThetaVal m γ := by
  unfold runTheta runThetaVal
  rw [runH_eq_of_mem hm_pos hm_sum ht]

omit [Countable α] [Nonempty α] in
lemma runH_eq_of_notMem {t : ℝ} (ht : t ∉ ⋃ γ, singInterval m γ) :
    runH m t = t := by
  unfold runH
  have hnex : ¬ ∃ γ, t ∈ singInterval m γ := fun ⟨γ, hγ⟩ => ht (Set.mem_iUnion.mpr ⟨γ, hγ⟩)
  simp only [hnex, ↓reduceDIte]

omit [Nonempty α] in
theorem measurable_runH (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) :
    Measurable (runH m) := by
  intro S hS
  let U : Set ℝ := ⋃ γ, singInterval m γ
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_Ioo
  have hpre : runH m ⁻¹' S = (⋃ γ, singInterval m γ ∩ runH m ⁻¹' S) ∪ (Uᶜ ∩ S) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases ht : t ∈ U
    · obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp ht
      constructor
      · intro h; exact Or.inl ⟨γ, hγ, h⟩
      · rintro (⟨_, _, h⟩ | ⟨hnt, _⟩)
        · exact h
        · exact absurd ht hnt
    · constructor
      · intro h; exact Or.inr ⟨ht, by rwa [runH_eq_of_notMem ht] at h⟩
      · rintro (⟨γ, hγ, _⟩ | ⟨_, h⟩)
        · exact absurd (Set.mem_iUnion.mpr ⟨γ, hγ⟩) ht
        · rwa [runH_eq_of_notMem ht]
  rw [hpre]
  refine MeasurableSet.union (MeasurableSet.iUnion fun γ => ?_) (hU_meas.compl.inter hS)
  by_cases hmid : cumMass m γ + m γ / 2 ∈ S
  · have heq : singInterval m γ ∩ runH m ⁻¹' S = singInterval m γ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_left_iff_imp]
      intro ht; rw [runH_eq_of_mem hm_pos hm_sum ht]; exact hmid
    rw [heq]; exact measurableSet_Ioo
  · have heq : singInterval m γ ∩ runH m ⁻¹' S = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      intro ht; rw [runH_eq_of_mem hm_pos hm_sum ht]; exact hmid
    rw [heq]; exact MeasurableSet.empty

omit [Nonempty α] in
theorem measurable_runTheta (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) :
    Measurable (runTheta m) :=
  (measurable_runH hm_pos hm_sum).div_const _

/-! ### 3. Closedness of `runKSpace m` in `Lp ℂ 2 (runMeas L)` -/

omit [Countable α] [Nonempty α] in
lemma runMeas_restrict_singInterval (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) (γ : α) :
    (runMeas (∑' a, m a)).restrict (singInterval m γ) = volume.restrict (singInterval m γ) := by
  unfold runMeas
  have hmeas : MeasurableSet (singInterval m γ) := measurableSet_Ioo
  rw [Measure.restrict_restrict hmeas,
    Set.inter_eq_left.mpr (singInterval_subset_Ioo_succ hm_pos hm_sum γ)]

lemma isFiniteMeasure_runMeas (L : ℝ) : IsFiniteMeasure (runMeas L) := by
  constructor
  rw [runMeas, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

omit [Countable α] [Nonempty α] in
/-- The subspace `runKSpace m` of functions a.e. constant on every singular interval is closed. -/
theorem isClosed_runKSpace (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) :
    IsClosed (runKSpace m : Set (Lp ℂ 2 (runMeas (∑' a, m a)))) := by
  let L := ∑' a, m a
  let μ := runMeas L
  refine IsSeqClosed.isClosed fun u v hu hlim => ?_
  intro γ
  let μγ := μ.restrict (singInterval m γ)
  have hμγ_eq : μγ = volume.restrict (singInterval m γ) :=
    runMeas_restrict_singInterval hm_pos hm_sum γ
  have hμγ_univ : μγ Set.univ = ENNReal.ofReal (m γ) := by
    rw [hμγ_eq, Measure.restrict_apply_univ, singInterval, Real.volume_Ioo, add_sub_cancel_left]
  have hμγ_ne : μγ ≠ 0 := by
    intro h0
    have h1 : μγ Set.univ = 0 := by rw [h0]; rfl
    rw [hμγ_univ] at h1
    exact absurd (ENNReal.ofReal_eq_zero.mp h1) (not_le_of_gt (hm_pos γ))
  have hμγ_le : μγ ≤ μ := Measure.restrict_le_self
  have hsqrt_pos : 0 < Real.sqrt (m γ) := Real.sqrt_pos.mpr (hm_pos γ)
  have hrpow_eq : (μγ Set.univ) ^ (1 / (2 : ℝ)) = ENNReal.ofReal (Real.sqrt (m γ)) := by
    rw [hμγ_univ, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos (hm_pos γ)]
  have hconst_snorm : ∀ z : ℂ,
      eLpNorm (fun _ : ℝ => z) 2 μγ = ENNReal.ofReal (‖z‖ * Real.sqrt (m γ)) := by
    intro z
    rw [eLpNorm_const z (by norm_num : (2 : ℝ≥0∞) ≠ 0) hμγ_ne]
    simp only [ENNReal.toReal_ofNat, hrpow_eq, ENNReal.ofReal_mul (norm_nonneg z),
      ofReal_norm]
  have hcn : ∀ n, ∃ c : ℂ, ∀ᵐ t ∂μγ, u n t = c := fun n => hu n γ
  choose c hc using hcn
  have hdiff_le : ∀ n k, ‖c n - c k‖ * Real.sqrt (m γ) ≤ ‖u n - u k‖ := by
    intro n k
    have hae : (fun t => (u n - u k : Lp ℂ 2 μ) t) =ᵐ[μγ] fun _ => c n - c k := by
      have hsub := ae_restrict_of_ae (s := singInterval m γ) (Lp.coeFn_sub (u n) (u k))
      filter_upwards [hsub, hc n, hc k] with t ht h1 h2
      rw [ht, Pi.sub_apply, h1, h2]
    have he1 : ENNReal.ofReal (‖c n - c k‖ * Real.sqrt (m γ)) ≤
        eLpNorm (u n - u k : Lp ℂ 2 μ) 2 μ := by
      calc ENNReal.ofReal (‖c n - c k‖ * Real.sqrt (m γ))
          = eLpNorm (fun _ : ℝ => c n - c k) 2 μγ := (hconst_snorm _).symm
        _ = eLpNorm (u n - u k : Lp ℂ 2 μ) 2 μγ := (eLpNorm_congr_ae hae).symm
        _ ≤ eLpNorm (u n - u k : Lp ℂ 2 μ) 2 μ := eLpNorm_mono_measure _ hμγ_le
    have hfin : eLpNorm (u n - u k : Lp ℂ 2 μ) 2 μ ≠ ⊤ := (Lp.memLp _).eLpNorm_lt_top.ne
    have hreal := ENNReal.toReal_mono hfin he1
    rw [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) hsqrt_pos.le), ← Lp.norm_def] at hreal
    exact hreal
  have hc_cauchy : CauchySeq c := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε * Real.sqrt (m γ))
      (mul_pos hε hsqrt_pos)
    refine ⟨N, fun n hn k hk => ?_⟩
    rw [dist_eq_norm]
    have h1 := hdiff_le n k
    have h2 : ‖u n - u k‖ < ε * Real.sqrt (m γ) := by
      simpa [dist_eq_norm] using hN n hn k hk
    nlinarith
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hc_cauchy
  refine ⟨c₀, ?_⟩
  have hsnorm_zero : eLpNorm (fun t => v t - c₀) 2 μγ = 0 := by
    have hbound : ∀ n, eLpNorm (fun t => v t - c₀) 2 μγ ≤
        ENNReal.ofReal (‖v - u n‖ + ‖c n - c₀‖ * Real.sqrt (m γ)) := by
      intro n
      have hae : (fun t => v t - c₀) =ᵐ[μγ]
          (fun t => (v - u n : Lp ℂ 2 μ) t + (c n - c₀)) := by
        have hsub := ae_restrict_of_ae (s := singInterval m γ) (Lp.coeFn_sub v (u n))
        filter_upwards [hsub, hc n] with t ht h1
        rw [ht, Pi.sub_apply, h1]; ring
      have h1 : eLpNorm (fun t => v t - c₀) 2 μγ =
          eLpNorm (fun t => (v - u n : Lp ℂ 2 μ) t + (c n - c₀)) 2 μγ := eLpNorm_congr_ae hae
      have h2 : eLpNorm (fun t => (v - u n : Lp ℂ 2 μ) t + (c n - c₀)) 2 μγ ≤
          eLpNorm (v - u n : Lp ℂ 2 μ) 2 μγ + eLpNorm (fun _ : ℝ => c n - c₀) 2 μγ :=
        eLpNorm_add_le (f := fun t => (v - u n : Lp ℂ 2 μ) t) (g := fun _ : ℝ => c n - c₀)
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have h3 : eLpNorm (v - u n : Lp ℂ 2 μ) 2 μγ ≤ ENNReal.ofReal ‖v - u n‖ := by
        calc eLpNorm (v - u n : Lp ℂ 2 μ) 2 μγ
            ≤ eLpNorm (v - u n : Lp ℂ 2 μ) 2 μ := eLpNorm_mono_measure _ hμγ_le
          _ = ENNReal.ofReal ‖v - u n‖ := by
              rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
      rw [h1]
      calc eLpNorm (fun t => (v - u n : Lp ℂ 2 μ) t + (c n - c₀)) 2 μγ
          ≤ eLpNorm (v - u n : Lp ℂ 2 μ) 2 μγ + eLpNorm (fun _ : ℝ => c n - c₀) 2 μγ := h2
        _ ≤ ENNReal.ofReal ‖v - u n‖ + ENNReal.ofReal (‖c n - c₀‖ * Real.sqrt (m γ)) :=
            add_le_add h3 (hconst_snorm _).le
        _ = ENNReal.ofReal (‖v - u n‖ + ‖c n - c₀‖ * Real.sqrt (m γ)) :=
            (ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg (norm_nonneg _) hsqrt_pos.le)).symm
    have htend : Tendsto (fun n => ENNReal.ofReal (‖v - u n‖ + ‖c n - c₀‖ * Real.sqrt (m γ)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n => ‖v - u n‖) atTop (nhds 0) := by
        simpa [dist_eq_norm, norm_sub_rev] using tendsto_iff_dist_tendsto_zero.mp hlim
      have h2 : Tendsto (fun n => ‖c n - c₀‖ * Real.sqrt (m γ)) atTop (nhds 0) := by
        have hc' : Tendsto (fun n => ‖c n - c₀‖) atTop (nhds 0) := by
          simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hc₀
        simpa using hc'.mul_const (Real.sqrt (m γ))
      have h3 : Tendsto (fun n => ‖v - u n‖ + ‖c n - c₀‖ * Real.sqrt (m γ)) atTop (nhds 0) := by
        simpa using h1.add h2
      have h4 := (ENNReal.continuous_ofReal.tendsto 0).comp h3
      rw [ENNReal.ofReal_zero] at h4
      exact h4
    exact le_antisymm (ge_of_tendsto' htend hbound) zero_le
  have hae0 : (fun t => v t - c₀) =ᵐ[μγ] 0 :=
    (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hsnorm_zero
  filter_upwards [hae0] with t ht
  exact sub_eq_zero.mp ht

/-! ### 4. `L¹`/`L²` estimates on `runMeas L` and Volterra kernel integrability -/

lemma runMeas_univ (L : ℝ) : runMeas L Set.univ = ENNReal.ofReal (L + 1) := by
  rw [runMeas, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]

lemma integrable_of_Lp2 {L : ℝ} (u : Lp ℂ 2 (runMeas L)) : Integrable u (runMeas L) := by
  have : IsFiniteMeasure (runMeas L) := isFiniteMeasure_runMeas L
  exact memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent one_le_two)

lemma integral_norm_sq_eq_norm_sq {L : ℝ} (u : Lp ℂ 2 (runMeas L)) :
    ∫ t, ‖u t‖ ^ 2 ∂(runMeas L) = ‖u‖ ^ 2 := by
  have h1 : ⟪u, u⟫_ℂ = ∫ t, ⟪u t, u t⟫_ℂ ∂(runMeas L) := L2.inner_def u u
  have h2 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ∫ t, ((‖u t‖ ^ 2 : ℝ) : ℂ) ∂(runMeas L) := by
    have hL : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
    have hR : (fun t => ⟪u t, u t⟫_ℂ) = fun t => ((‖u t‖ ^ 2 : ℝ) : ℂ) := by
      ext t; rw [inner_self_eq_norm_sq_to_K]; simp
    simpa [hL, hR] using h1
  have hcomm : ∫ t, ((‖u t‖ ^ 2 : ℝ) : ℂ) ∂(runMeas L) =
      ((∫ t, ‖u t‖ ^ 2 ∂(runMeas L) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm ((Lp.memLp u).norm.integrable_sq)
  rw [hcomm] at h2
  exact (Complex.ofReal_inj.mp h2).symm

lemma integral_norm_le_sqrt_mul_norm {L : ℝ} (hL : 0 ≤ L) (u : Lp ℂ 2 (runMeas L)) :
    ∫ t, ‖u t‖ ∂(runMeas L) ≤ Real.sqrt (L + 1) * ‖u‖ := by
  have : IsFiniteMeasure (runMeas L) := isFiniteMeasure_runMeas L
  have hL1 : 0 < L + 1 := by linarith
  have hsq : Real.sqrt (L + 1) > 0 := Real.sqrt_pos.mpr hL1
  by_cases hu0 : ‖u‖ = 0
  · have hu : u = 0 := norm_eq_zero.mp hu0
    have hae : (fun t => ‖u t‖) =ᵐ[runMeas L] fun _ => (0 : ℝ) := by
      filter_upwards [hu ▸ Lp.coeFn_zero ℂ 2 (runMeas L)] with t ht
      simp [ht]
    rw [integral_congr_ae hae, integral_zero, hu0, mul_zero]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    let c : ℝ := ‖u‖ / Real.sqrt (L + 1)
    have hc_pos : 0 < c := div_pos hu_pos hsq
    have hpt : ∀ t, 2 * ‖u t‖ ≤ ‖u t‖ ^ 2 / c + c := fun t => by
      have h0 : 0 ≤ (‖u t‖ - c) ^ 2 / c := div_nonneg (sq_nonneg _) hc_pos.le
      have heq : ‖u t‖ ^ 2 / c + c - 2 * ‖u t‖ = (‖u t‖ - c) ^ 2 / c := by
        field_simp [hc_pos.ne']; ring
      linarith
    have hint1 : Integrable (fun t => 2 * ‖u t‖) (runMeas L) :=
      (integrable_of_Lp2 u).norm.const_mul 2
    have hint_sq : Integrable (fun t => ‖u t‖ ^ 2) (runMeas L) :=
      (Lp.memLp u).norm.integrable_sq
    have hint2 : Integrable (fun t => ‖u t‖ ^ 2 / c + c) (runMeas L) :=
      (hint_sq.div_const c).add (integrable_const c)
    have hint_le : ∫ t, 2 * ‖u t‖ ∂(runMeas L) ≤ ∫ t, (‖u t‖ ^ 2 / c + c) ∂(runMeas L) :=
      integral_mono hint1 hint2 hpt
    rw [integral_const_mul, integral_add (hint_sq.div_const c) (integrable_const c),
      integral_div, integral_norm_sq_eq_norm_sq, integral_const, smul_eq_mul,
      Measure.real, runMeas_univ L, ENNReal.toReal_ofReal hL1.le] at hint_le
    have hrhs : ‖u‖ ^ 2 / c + (L + 1) * c = 2 * (Real.sqrt (L + 1) * ‖u‖) := by
      have hsq2 : Real.sqrt (L + 1) ^ 2 = L + 1 := Real.sq_sqrt hL1.le
      simp only [c]; field_simp [hsq.ne', hu_pos.ne']; nlinarith
    linarith

lemma norm_toLp_le_of_ae_bound {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (runMeas L)) (hbound : ∀ᵐ t ∂(runMeas L), ‖f t‖ ≤ C) :
    ∃ hmem : MemLp f 2 (runMeas L), ‖hmem.toLp f‖ ≤ Real.sqrt (L + 1) * C := by
  have : IsFiniteMeasure (runMeas L) := isFiniteMeasure_runMeas L
  have hmem : MemLp f 2 (runMeas L) := MemLp.of_bound hf C hbound
  refine ⟨hmem, ?_⟩
  have hL1 : 0 < L + 1 := by linarith
  have hμ_ne : runMeas L ≠ 0 := by
    intro h0
    have h1 : runMeas L Set.univ = 0 := by rw [h0]; rfl
    rw [runMeas_univ L] at h1
    exact absurd (ENNReal.ofReal_eq_zero.mp h1) (not_le_of_gt hL1)
  have hconst : eLpNorm (fun _ : ℝ => (C : ℂ)) 2 (runMeas L) =
      ENNReal.ofReal (Real.sqrt (L + 1) * C) := by
    rw [eLpNorm_const (C : ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ 0) hμ_ne, runMeas_univ L]
    simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos hL1,
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC, ← ENNReal.ofReal_mul hC, mul_comm]
  have hle : eLpNorm f 2 (runMeas L) ≤ eLpNorm (fun _ : ℝ => (C : ℂ)) 2 (runMeas L) :=
    eLpNorm_mono_ae hf (by
      filter_upwards [hbound] with t ht
      simpa [Complex.norm_real, Real.norm_of_nonneg hC] using ht)
  rw [hconst] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) hC), ← Lp.norm_toLp f hmem] at hreal
  exact hreal

omit [Nonempty α] in
lemma integrable_trig_mul (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) :
    Integrable (fun r => ((Real.cos (runTheta m r) : ℝ) : ℂ) * u r) (runMeas (∑' γ, m γ)) ∧
    Integrable (fun r => ((Real.sin (runTheta m r) : ℝ) : ℂ) * u r) (runMeas (∑' γ, m γ)) := by
  have hθ := measurable_runTheta hm_pos hm_sum
  have hcos_m : Measurable (fun r => ((Real.cos (runTheta m r) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp hθ)
  have hsin_m : Measurable (fun r => ((Real.sin (runTheta m r) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp hθ)
  have hu := integrable_of_Lp2 u
  refine ⟨hu.norm.mono' (hcos_m.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_,
    hu.norm.mono' (hsin_m.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_⟩
  · filter_upwards with r
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards with r
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)).trans_eq (one_mul _)

omit [Nonempty α] in
lemma integrable_sin_diff_mul (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) (t : ℝ) :
    Integrable (fun r => ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u r)
      (runMeas (∑' γ, m γ)) ∧
    Integrable (fun s => ((Real.sin (runTheta m s - runTheta m t) : ℝ) : ℂ) * u s)
      (runMeas (∑' γ, m γ)) := by
  have hθ := measurable_runTheta hm_pos hm_sum
  have hm1 : Measurable (fun r => ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sin.measurable.comp (measurable_const.sub hθ))
  have hm2 : Measurable (fun s => ((Real.sin (runTheta m s - runTheta m t) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sin.measurable.comp (hθ.sub measurable_const))
  have hu := integrable_of_Lp2 u
  refine ⟨hu.norm.mono' (hm1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_,
    hu.norm.mono' (hm2.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_⟩
  · filter_upwards with r
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards with s
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)).trans_eq (one_mul _)

end Intervals
end RunBlockVoltProof
end ISP
