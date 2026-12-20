import ISP.RunBlockIntervals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Volterra integral operator `𝒱` on `runKSpace m` and its adjoint

This file proves `ISP.runblock_volterra : ISP.stmt_runblock_volterra` (`ISP/Spec23.lean`):
1. Construction of the Volterra integral operator `voltAmbient` and its formal adjoint
   `voltAdjAmbient` as bounded linear operators on `Lp ℂ 2 (runMeas L)` via the trigonometric
   separation `sin(θ(t) - θ(r)) = sin(θ(t)) cos(θ(r)) - cos(θ(t)) sin(θ(r))`.
2. Invariance of the closed subspace `runKSpace m` under both `voltAmbient` and `voltAdjAmbient`.
3. Exact adjoint identification `ContinuousLinearMap.adjoint V = W` on `↥(runKSpace m)` via
   Fubini's theorem (`MeasureTheory.integral_integral_swap`).
-/

namespace ISP

open scoped InnerProductSpace MeasureTheory ENNReal
open MeasureTheory Filter

namespace RunBlockVoltProof

section Volterra

variable {α : Type} [LinearOrder α] [Countable α] [Nonempty α]
variable {m : α → ℝ}

/-- Pointwise Volterra integral `(𝒱 u)(t) = -∫_0^t sin(θ(t) - θ(r)) u(r) dr`. -/
noncomputable def voltFun (m : α → ℝ) (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) (t : ℝ) : ℂ :=
  -∫ r in Set.Ioo (0 : ℝ) t, ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u r

/-- Pointwise adjoint integral `(𝒱^* u)(r) = -∫_r^{L+1} sin(θ(t) - θ(r)) u(t) dt`. -/
noncomputable def voltAdjFun (m : α → ℝ) (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) (r : ℝ) : ℂ :=
  -∫ t in Set.Ioo r ((∑' γ, m γ) + 1), ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u t

omit [Nonempty α] in
lemma aestronglyMeasurable_voltFun (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) :
    AEStronglyMeasurable (voltFun m u) (runMeas (∑' γ, m γ)) := by
  let L := ∑' γ, m γ
  obtain ⟨hcos, hsin⟩ := integrable_trig_mul hm_pos hm_sum u
  let fc : ℝ → ℂ := (Set.Ioo (0 : ℝ) (L + 1)).indicator
    (fun r => ((Real.cos (runTheta m r) : ℝ) : ℂ) * u r)
  let fs : ℝ → ℂ := (Set.Ioo (0 : ℝ) (L + 1)).indicator
    (fun r => ((Real.sin (runTheta m r) : ℝ) : ℂ) * u r)
  have hfc : Integrable fc volume := (integrable_indicator_iff measurableSet_Ioo).mpr hcos
  have hfs : Integrable fs volume := (integrable_indicator_iff measurableSet_Ioo).mpr hsin
  have hcont_c : Continuous (fun t : ℝ => ∫ r in (0 : ℝ)..t, fc r) :=
    intervalIntegral.continuous_primitive (fun a b => hfc.intervalIntegrable) 0
  have hcont_s : Continuous (fun t : ℝ => ∫ r in (0 : ℝ)..t, fs r) :=
    intervalIntegral.continuous_primitive (fun a b => hfs.intervalIntegrable) 0
  have hθ := measurable_runTheta hm_pos hm_sum
  let g : ℝ → ℂ := fun t =>
    -(((Real.sin (runTheta m t) : ℝ) : ℂ) * (∫ r in (0 : ℝ)..t, fc r) -
      ((Real.cos (runTheta m t) : ℝ) : ℂ) * (∫ r in (0 : ℝ)..t, fs r))
  have hg_meas : Measurable g :=
    (((Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp hθ)).mul
        hcont_c.measurable).sub
      ((Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp hθ)).mul
        hcont_s.measurable)).neg
  refine hg_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) (L + 1) := Set.Ioo_subset_Ioo_right ht.2.le
  have h1 : ∫ r in (0 : ℝ)..t, fc r =
      ∫ r in Set.Ioo (0 : ℝ) t, ((Real.cos (runTheta m r) : ℝ) : ℂ) * u r := by
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr => Set.indicator_of_mem (hsub hr) _
  have h2 : ∫ r in (0 : ℝ)..t, fs r =
      ∫ r in Set.Ioo (0 : ℝ) t, ((Real.sin (runTheta m r) : ℝ) : ℂ) * u r := by
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr => Set.indicator_of_mem (hsub hr) _
  have hint_c : IntegrableOn (fun r => ((Real.cos (runTheta m r) : ℝ) : ℂ) * u r)
      (Set.Ioo (0 : ℝ) t) volume :=
    IntegrableOn.mono_set (show IntegrableOn _ (Set.Ioo (0 : ℝ) (L + 1)) volume from hcos) hsub
  have hint_s : IntegrableOn (fun r => ((Real.sin (runTheta m r) : ℝ) : ℂ) * u r)
      (Set.Ioo (0 : ℝ) t) volume :=
    IntegrableOn.mono_set (show IntegrableOn _ (Set.Ioo (0 : ℝ) (L + 1)) volume from hsin) hsub
  simp only [g, voltFun, h1, h2]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hint_c.const_mul _) (hint_s.const_mul _)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  rw [Real.sin_sub, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

omit [Nonempty α] in
lemma aestronglyMeasurable_voltAdjFun (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) :
    AEStronglyMeasurable (voltAdjFun m u) (runMeas (∑' γ, m γ)) := by
  let L := ∑' γ, m γ
  obtain ⟨hcos, hsin⟩ := integrable_trig_mul hm_pos hm_sum u
  let fc : ℝ → ℂ := (Set.Ioo (0 : ℝ) (L + 1)).indicator
    (fun t => ((Real.cos (runTheta m t) : ℝ) : ℂ) * u t)
  let fs : ℝ → ℂ := (Set.Ioo (0 : ℝ) (L + 1)).indicator
    (fun t => ((Real.sin (runTheta m t) : ℝ) : ℂ) * u t)
  have hfc : Integrable fc volume := (integrable_indicator_iff measurableSet_Ioo).mpr hcos
  have hfs : Integrable fs volume := (integrable_indicator_iff measurableSet_Ioo).mpr hsin
  have hcont_c : Continuous (fun r : ℝ => (∫ t in (0 : ℝ)..(L + 1), fc t) - ∫ t in (0 : ℝ)..r, fc t) :=
    continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => hfc.intervalIntegrable) 0)
  have hcont_s : Continuous (fun r : ℝ => (∫ t in (0 : ℝ)..(L + 1), fs t) - ∫ t in (0 : ℝ)..r, fs t) :=
    continuous_const.sub (intervalIntegral.continuous_primitive (fun a b => hfs.intervalIntegrable) 0)
  have hθ := measurable_runTheta hm_pos hm_sum
  let g : ℝ → ℂ := fun r =>
    -(((Real.cos (runTheta m r) : ℝ) : ℂ) *
        ((∫ t in (0 : ℝ)..(L + 1), fs t) - ∫ t in (0 : ℝ)..r, fs t) -
      ((Real.sin (runTheta m r) : ℝ) : ℂ) *
        ((∫ t in (0 : ℝ)..(L + 1), fc t) - ∫ t in (0 : ℝ)..r, fc t))
  have hg_meas : Measurable g :=
    (((Complex.continuous_ofReal.measurable.comp (Real.continuous_cos.measurable.comp hθ)).mul
        hcont_s.measurable).sub
      ((Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp hθ)).mul
        hcont_c.measurable)).neg
  refine hg_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hsub : Set.Ioo r (L + 1) ⊆ Set.Ioo (0 : ℝ) (L + 1) := Set.Ioo_subset_Ioo_left hr.1.le
  have h1 : (∫ t in (0 : ℝ)..(L + 1), fc t) - ∫ t in (0 : ℝ)..r, fc t =
      ∫ t in Set.Ioo r (L + 1), ((Real.cos (runTheta m t) : ℝ) : ℂ) * u t := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := r) (c := L + 1) hfc.intervalIntegrable hfc.intervalIntegrable
    have heq : (∫ t in (0 : ℝ)..(L + 1), fc t) - ∫ t in (0 : ℝ)..r, fc t =
        ∫ t in r..(L + 1), fc t := (eq_sub_of_add_eq' hadj).symm
    rw [heq, intervalIntegral.integral_of_le hr.2.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => Set.indicator_of_mem (hsub ht) _
  have h2 : (∫ t in (0 : ℝ)..(L + 1), fs t) - ∫ t in (0 : ℝ)..r, fs t =
      ∫ t in Set.Ioo r (L + 1), ((Real.sin (runTheta m t) : ℝ) : ℂ) * u t := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := r) (c := L + 1) hfs.intervalIntegrable hfs.intervalIntegrable
    have heq : (∫ t in (0 : ℝ)..(L + 1), fs t) - ∫ t in (0 : ℝ)..r, fs t =
        ∫ t in r..(L + 1), fs t := (eq_sub_of_add_eq' hadj).symm
    rw [heq, intervalIntegral.integral_of_le hr.2.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => Set.indicator_of_mem (hsub ht) _
  have hint_c : IntegrableOn (fun t => ((Real.cos (runTheta m t) : ℝ) : ℂ) * u t)
      (Set.Ioo r (L + 1)) volume :=
    IntegrableOn.mono_set (show IntegrableOn _ (Set.Ioo (0 : ℝ) (L + 1)) volume from hcos) hsub
  have hint_s : IntegrableOn (fun t => ((Real.sin (runTheta m t) : ℝ) : ℂ) * u t)
      (Set.Ioo r (L + 1)) volume :=
    IntegrableOn.mono_set (show IntegrableOn _ (Set.Ioo (0 : ℝ) (L + 1)) volume from hsin) hsub
  simp only [g, voltAdjFun, h1, h2]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hint_s.const_mul _) (hint_c.const_mul _)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  rw [Real.sin_sub, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

omit [Nonempty α] in
lemma norm_voltFun_ae_le (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) :
    ∀ᵐ t ∂(runMeas (∑' γ, m γ)),
      ‖voltFun m u t‖ ≤ Real.sqrt ((∑' γ, m γ) + 1) * ‖u‖ := by
  let L := ∑' γ, m γ
  have hL : 0 ≤ L := tsum_nonneg fun γ => (hm_pos γ).le
  have hu : IntegrableOn (fun r => ‖u r‖) (Set.Ioo (0 : ℝ) (L + 1)) volume :=
    (integrable_of_Lp2 u).norm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) (L + 1) := Set.Ioo_subset_Ioo_right ht.2.le
  have hsin : IntegrableOn (fun r => ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u r)
      (Set.Ioo (0 : ℝ) (L + 1)) volume := (integrable_sin_diff_mul hm_pos hm_sum u t).1
  rw [voltFun, norm_neg]
  calc ‖∫ r in Set.Ioo (0 : ℝ) t, ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u r‖
      ≤ ∫ r in Set.Ioo (0 : ℝ) t, ‖((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u r‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ r in Set.Ioo (0 : ℝ) t, ‖u r‖ := by
        refine setIntegral_mono_on (hsin.mono_set hsub).norm (hu.mono_set hsub)
          measurableSet_Ioo fun r _ => ?_
        rw [norm_mul, Complex.norm_real]
        exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
    _ ≤ ∫ r in Set.Ioo (0 : ℝ) (L + 1), ‖u r‖ :=
        setIntegral_mono_set hu (ae_of_all _ fun _ => norm_nonneg _) hsub.eventuallyLE
    _ ≤ Real.sqrt (L + 1) * ‖u‖ := integral_norm_le_sqrt_mul_norm hL u

omit [Nonempty α] in
lemma norm_voltAdjFun_ae_le (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) :
    ∀ᵐ r ∂(runMeas (∑' γ, m γ)),
      ‖voltAdjFun m u r‖ ≤ Real.sqrt ((∑' γ, m γ) + 1) * ‖u‖ := by
  let L := ∑' γ, m γ
  have hL : 0 ≤ L := tsum_nonneg fun γ => (hm_pos γ).le
  have hu : IntegrableOn (fun t => ‖u t‖) (Set.Ioo (0 : ℝ) (L + 1)) volume :=
    (integrable_of_Lp2 u).norm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hsub : Set.Ioo r (L + 1) ⊆ Set.Ioo (0 : ℝ) (L + 1) := Set.Ioo_subset_Ioo_left hr.1.le
  have hsin : IntegrableOn (fun t => ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u t)
      (Set.Ioo (0 : ℝ) (L + 1)) volume := (integrable_sin_diff_mul hm_pos hm_sum u r).2
  rw [voltAdjFun, norm_neg]
  calc ‖∫ t in Set.Ioo r (L + 1), ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u t‖
      ≤ ∫ t in Set.Ioo r (L + 1), ‖((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioo r (L + 1), ‖u t‖ := by
        refine setIntegral_mono_on (hsin.mono_set hsub).norm (hu.mono_set hsub)
          measurableSet_Ioo fun t _ => ?_
        rw [norm_mul, Complex.norm_real]
        exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
    _ ≤ ∫ t in Set.Ioo (0 : ℝ) (L + 1), ‖u t‖ :=
        setIntegral_mono_set hu (ae_of_all _ fun _ => norm_nonneg _) hsub.eventuallyLE
    _ ≤ Real.sqrt (L + 1) * ‖u‖ := integral_norm_le_sqrt_mul_norm hL u

omit [Nonempty α] in
lemma memLp_voltFun (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) :
    MemLp (voltFun m u) 2 (runMeas (∑' γ, m γ)) :=
  (norm_toLp_le_of_ae_bound (tsum_nonneg fun γ => (hm_pos γ).le)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (aestronglyMeasurable_voltFun hm_pos hm_sum u) (norm_voltFun_ae_le hm_pos hm_sum u)).1

omit [Nonempty α] in
lemma memLp_voltAdjFun (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) :
    MemLp (voltAdjFun m u) 2 (runMeas (∑' γ, m γ)) :=
  (norm_toLp_le_of_ae_bound (tsum_nonneg fun γ => (hm_pos γ).le)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (aestronglyMeasurable_voltAdjFun hm_pos hm_sum u) (norm_voltAdjFun_ae_le hm_pos hm_sum u)).1

/-! ### 2. Bounded linear operators `voltAmbient` and `voltAdjAmbient` -/

/-- The Volterra operator on the ambient space `Lp ℂ 2 (runMeas L)`. -/
noncomputable def voltAmbient (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) :
    Lp ℂ 2 (runMeas (∑' γ, m γ)) →L[ℂ] Lp ℂ 2 (runMeas (∑' γ, m γ)) := by
  let L := ∑' γ, m γ
  have hL : 0 ≤ L := tsum_nonneg fun γ => (hm_pos γ).le
  refine LinearMap.mkContinuous
    { toFun := fun u => (memLp_voltFun hm_pos hm_sum u).toLp (voltFun m u)
      map_add' := fun u v => by
        apply Lp.ext
        refine ((memLp_voltFun hm_pos hm_sum (u + v)).coeFn_toLp.trans ?_).trans
          (Lp.coeFn_add _ _).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          (memLp_voltFun hm_pos hm_sum u).coeFn_toLp,
          (memLp_voltFun hm_pos hm_sum v).coeFn_toLp] with t ht htu htv
        rw [Pi.add_apply, htu, htv, voltFun, voltFun, voltFun]
        have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) (L + 1) := Set.Ioo_subset_Ioo_right ht.2.le
        have hu' : IntegrableOn (fun r => ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u r)
            (Set.Ioo (0 : ℝ) (L + 1)) volume := (integrable_sin_diff_mul hm_pos hm_sum u t).1
        have hv' : IntegrableOn (fun r => ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * v r)
            (Set.Ioo (0 : ℝ) (L + 1)) volume := (integrable_sin_diff_mul hm_pos hm_sum v t).1
        have hae : ∀ᵐ r ∂(volume.restrict (Set.Ioo (0 : ℝ) t)),
            ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * (u + v : Lp ℂ 2 (runMeas L)) r =
            ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u r +
            ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * v r := by
          have hadd := ae_mono (Measure.restrict_mono hsub le_rfl) (Lp.coeFn_add u v)
          filter_upwards [hadd] with r hr
          rw [hr, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (hu'.mono_set hsub) (hv'.mono_set hsub), neg_add]
      map_smul' := fun c u => by
        apply Lp.ext
        refine ((memLp_voltFun hm_pos hm_sum (c • u)).coeFn_toLp.trans ?_).trans
          (Lp.coeFn_smul c _).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          (memLp_voltFun hm_pos hm_sum u).coeFn_toLp] with t ht htu
        rw [Pi.smul_apply, htu, voltFun, voltFun]
        have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) (L + 1) := Set.Ioo_subset_Ioo_right ht.2.le
        have hae : ∀ᵐ r ∂(volume.restrict (Set.Ioo (0 : ℝ) t)),
            ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * (c • u : Lp ℂ 2 (runMeas L)) r =
            c * (((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u r) := by
          have hsm := ae_mono (Measure.restrict_mono hsub le_rfl) (Lp.coeFn_smul c u)
          filter_upwards [hsm] with r hr
          rw [hr, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul, smul_eq_mul, mul_neg] }
    (L + 1) fun u => by
      have h := (norm_toLp_le_of_ae_bound hL
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (aestronglyMeasurable_voltFun hm_pos hm_sum u) (norm_voltFun_ae_le hm_pos hm_sum u)).2
      calc ‖(memLp_voltFun hm_pos hm_sum u).toLp (voltFun m u)‖
          ≤ Real.sqrt (L + 1) * (Real.sqrt (L + 1) * ‖u‖) := h
        _ = (Real.sqrt (L + 1) * Real.sqrt (L + 1)) * ‖u‖ := (mul_assoc _ _ _).symm
        _ = (L + 1) * ‖u‖ := by rw [Real.mul_self_sqrt (by linarith)]

/-- The adjoint Volterra operator on the ambient space `Lp ℂ 2 (runMeas L)`. -/
noncomputable def voltAdjAmbient (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m) :
    Lp ℂ 2 (runMeas (∑' γ, m γ)) →L[ℂ] Lp ℂ 2 (runMeas (∑' γ, m γ)) := by
  let L := ∑' γ, m γ
  have hL : 0 ≤ L := tsum_nonneg fun γ => (hm_pos γ).le
  refine LinearMap.mkContinuous
    { toFun := fun u => (memLp_voltAdjFun hm_pos hm_sum u).toLp (voltAdjFun m u)
      map_add' := fun u v => by
        apply Lp.ext
        refine ((memLp_voltAdjFun hm_pos hm_sum (u + v)).coeFn_toLp.trans ?_).trans
          (Lp.coeFn_add _ _).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          (memLp_voltAdjFun hm_pos hm_sum u).coeFn_toLp,
          (memLp_voltAdjFun hm_pos hm_sum v).coeFn_toLp] with r hr hru hrv
        rw [Pi.add_apply, hru, hrv, voltAdjFun, voltAdjFun, voltAdjFun]
        have hsub : Set.Ioo r (L + 1) ⊆ Set.Ioo (0 : ℝ) (L + 1) := Set.Ioo_subset_Ioo_left hr.1.le
        have hu' : IntegrableOn (fun t => ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u t)
            (Set.Ioo (0 : ℝ) (L + 1)) volume := (integrable_sin_diff_mul hm_pos hm_sum u r).2
        have hv' : IntegrableOn (fun t => ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * v t)
            (Set.Ioo (0 : ℝ) (L + 1)) volume := (integrable_sin_diff_mul hm_pos hm_sum v r).2
        have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo r (L + 1))),
            ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * (u + v : Lp ℂ 2 (runMeas L)) t =
            ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u t +
            ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * v t := by
          have hadd := ae_mono (Measure.restrict_mono hsub le_rfl) (Lp.coeFn_add u v)
          filter_upwards [hadd] with t ht
          rw [ht, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (hu'.mono_set hsub) (hv'.mono_set hsub), neg_add]
      map_smul' := fun c u => by
        apply Lp.ext
        refine ((memLp_voltAdjFun hm_pos hm_sum (c • u)).coeFn_toLp.trans ?_).trans
          (Lp.coeFn_smul c _).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          (memLp_voltAdjFun hm_pos hm_sum u).coeFn_toLp] with r hr hru
        rw [Pi.smul_apply, hru, voltAdjFun, voltAdjFun]
        have hsub : Set.Ioo r (L + 1) ⊆ Set.Ioo (0 : ℝ) (L + 1) := Set.Ioo_subset_Ioo_left hr.1.le
        have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo r (L + 1))),
            ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * (c • u : Lp ℂ 2 (runMeas L)) t =
            c * (((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * u t) := by
          have hsm := ae_mono (Measure.restrict_mono hsub le_rfl) (Lp.coeFn_smul c u)
          filter_upwards [hsm] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul, smul_eq_mul, mul_neg] }
    (L + 1) fun u => by
      have h := (norm_toLp_le_of_ae_bound hL
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (aestronglyMeasurable_voltAdjFun hm_pos hm_sum u) (norm_voltAdjFun_ae_le hm_pos hm_sum u)).2
      calc ‖(memLp_voltAdjFun hm_pos hm_sum u).toLp (voltAdjFun m u)‖
          ≤ Real.sqrt (L + 1) * (Real.sqrt (L + 1) * ‖u‖) := h
        _ = (Real.sqrt (L + 1) * Real.sqrt (L + 1)) * ‖u‖ := (mul_assoc _ _ _).symm
        _ = (L + 1) * ‖u‖ := by rw [Real.mul_self_sqrt (by linarith)]

omit [Nonempty α] in
lemma voltAmbient_mem_runKSpace (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) :
    voltAmbient hm_pos hm_sum u ∈ runKSpace m := by
  intro γ
  refine ⟨-∫ r in Set.Ioo (0 : ℝ) (cumMass m γ),
    ((Real.sin (runThetaVal m γ - runTheta m r) : ℝ) : ℂ) * u r, ?_⟩
  have hae := ae_restrict_of_ae (s := singInterval m γ)
    ((memLp_voltFun hm_pos hm_sum u).coeFn_toLp)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t htu ht
  change ((memLp_voltFun hm_pos hm_sum u).toLp (voltFun m u) : ℝ → ℂ) t = _
  rw [htu, voltFun]
  congr 1
  have hθt : runTheta m t = runThetaVal m γ := runTheta_eq_of_mem hm_pos hm_sum ht
  simp only [hθt]
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ r ∂volume, r ≠ cumMass m γ := by simp [ae_iff]
  filter_upwards [hne] with r hr
  by_cases h1 : r ∈ Set.Ioo (0 : ℝ) (cumMass m γ)
  · have h2 : r ∈ Set.Ioo (0 : ℝ) t := ⟨h1.1, h1.2.trans ht.1⟩
    simp [Set.indicator_of_mem, h1, h2]
  · by_cases h2 : r ∈ Set.Ioo (0 : ℝ) t
    · have hrc : cumMass m γ < r := lt_of_le_of_ne (not_lt.mp fun hlt => h1 ⟨h2.1, hlt⟩) hr.symm
      have hrI : r ∈ singInterval m γ := ⟨hrc, h2.2.trans ht.2⟩
      have hθr : runTheta m r = runThetaVal m γ := runTheta_eq_of_mem hm_pos hm_sum hrI
      simp [Set.indicator_of_mem h2, Set.indicator_of_notMem h1, hθr]
    · simp [Set.indicator_of_notMem, h1, h2]

omit [Nonempty α] in
lemma voltAdjAmbient_mem_runKSpace (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    (u : Lp ℂ 2 (runMeas (∑' γ, m γ))) :
    voltAdjAmbient hm_pos hm_sum u ∈ runKSpace m := by
  intro γ
  refine ⟨-∫ t in Set.Ioo (cumMass m γ + m γ) ((∑' a, m a) + 1),
    ((Real.sin (runTheta m t - runThetaVal m γ) : ℝ) : ℂ) * u t, ?_⟩
  have hae := ae_restrict_of_ae (s := singInterval m γ)
    ((memLp_voltAdjFun hm_pos hm_sum u).coeFn_toLp)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with r hru hr
  change ((memLp_voltAdjFun hm_pos hm_sum u).toLp (voltAdjFun m u) : ℝ → ℂ) r = _
  rw [hru, voltAdjFun]
  congr 1
  have hθr : runTheta m r = runThetaVal m γ := runTheta_eq_of_mem hm_pos hm_sum hr
  simp only [hθr]
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ cumMass m γ + m γ := by simp [ae_iff]
  filter_upwards [hne] with t ht
  by_cases h1 : t ∈ Set.Ioo (cumMass m γ + m γ) ((∑' a, m a) + 1)
  · have h2 : t ∈ Set.Ioo r ((∑' a, m a) + 1) := ⟨hr.2.trans h1.1, h1.2⟩
    simp [Set.indicator_of_mem, h1, h2]
  · by_cases h2 : t ∈ Set.Ioo r ((∑' a, m a) + 1)
    · have htc : t < cumMass m γ + m γ := lt_of_le_of_ne (not_lt.mp fun hlt => h1 ⟨hlt, h2.2⟩) ht
      have htI : t ∈ singInterval m γ := ⟨hr.1.trans h2.1, htc⟩
      have hθt : runTheta m t = runThetaVal m γ := runTheta_eq_of_mem hm_pos hm_sum htI
      simp [Set.indicator_of_mem h2, Set.indicator_of_notMem h1, hθt]
    · simp [Set.indicator_of_notMem, h1, h2]

/-! ### 3. Fubini adjoint identity `⟪voltAmbient v, u⟫ = ⟪v, voltAdjAmbient u⟫` -/

omit [Nonempty α] in
theorem inner_voltAmbient (hm_pos : ∀ γ, 0 < m γ) (hm_sum : Summable m)
    (v u : Lp ℂ 2 (runMeas (∑' γ, m γ))) :
    ⟪voltAmbient hm_pos hm_sum v, u⟫_ℂ = ⟪v, voltAdjAmbient hm_pos hm_sum u⟫_ℂ := by
  let L := ∑' γ, m γ
  let μ := runMeas L
  have : IsFiniteMeasure μ := isFiniteMeasure_runMeas L
  let F : ℝ → ℝ → ℂ := fun t r =>
    if r < t then
      -((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * starRingEnd ℂ (v r) * u t
    else 0
  have hθ := measurable_runTheta hm_pos hm_sum
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
    have hlt_meas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have hsin_m : Measurable (fun p : ℝ × ℝ =>
        -((Real.sin (runTheta m p.1 - runTheta m p.2) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sin.measurable.comp
          ((hθ.comp measurable_fst).sub (hθ.comp measurable_snd)))).neg
    have hv_m : AEStronglyMeasurable (fun p : ℝ × ℝ => starRingEnd ℂ (v p.2)) (μ.prod μ) :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hu_m : AEStronglyMeasurable (fun p : ℝ × ℝ => u p.1) (μ.prod μ) :=
      (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact ((hsin_m.aestronglyMeasurable.mul hv_m).mul hu_m).indicator hlt_meas
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hdom : Integrable (fun p : ℝ × ℝ => ‖u p.1‖ * ‖v p.2‖) (μ.prod μ) :=
      (integrable_of_Lp2 u).norm.mul_prod (integrable_of_Lp2 v).norm
    refine hdom.mono' hF_meas ?_
    filter_upwards with ⟨t, r⟩
    simp only [Function.uncurry, F]
    split_ifs
    · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, RCLike.norm_conj]
      calc ‖Real.sin (runTheta m t - runTheta m r)‖ * ‖v r‖ * ‖u t‖
          ≤ 1 * ‖v r‖ * ‖u t‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)) (norm_nonneg _)
        _ = ‖u t‖ * ‖v r‖ := by ring
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hLHS : ⟪voltAmbient hm_pos hm_sum v, u⟫_ℂ = ∫ t, (∫ r, F t r ∂μ) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_voltFun hm_pos hm_sum v).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t htv ht
    change ⟪((memLp_voltFun hm_pos hm_sum v).toLp (voltFun m v) : ℝ → ℂ) t, u t⟫_ℂ = _
    rw [htv, voltFun, RCLike.inner_apply, map_neg, ← integral_conj, mul_neg,
      ← integral_const_mul, ← integral_neg]
    have hF_eq : ∫ r, F t r ∂μ = ∫ r in Set.Ioo (0 : ℝ) t,
        -((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * starRingEnd ℂ (v r) * u t := by
      change ∫ r in Set.Ioo (0 : ℝ) (L + 1), F t r = _
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      by_cases h1 : r ∈ Set.Ioo (0 : ℝ) (L + 1)
      · by_cases hrt : r < t
        · have hrI : r ∈ Set.Ioo (0 : ℝ) t := ⟨h1.1, hrt⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem hrI]; simp [F, hrt]
        · have hrnI : r ∉ Set.Ioo (0 : ℝ) t := fun h => hrt h.2
          rw [Set.indicator_of_mem h1, Set.indicator_of_notMem hrnI]; simp [F, hrt]
      · have hnt : r ∉ Set.Ioo (0 : ℝ) t := fun h => h1 ⟨h.1, h.2.trans ht.2⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnt]
    rw [hF_eq]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    simp only [map_mul, Complex.conj_ofReal]
    ring
  have hRHS : ⟪v, voltAdjAmbient hm_pos hm_sum u⟫_ℂ = ∫ r, (∫ t, F t r ∂μ) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_voltAdjFun hm_pos hm_sum u).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with r hru hr
    change ⟪v r, ((memLp_voltAdjFun hm_pos hm_sum u).toLp (voltAdjFun m u) : ℝ → ℂ) r⟫_ℂ = _
    rw [hru, voltAdjFun, RCLike.inner_apply, neg_mul, ← integral_mul_const, ← integral_neg]
    have hF_eq : ∫ t, F t r ∂μ = ∫ t in Set.Ioo r (L + 1),
        -((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * starRingEnd ℂ (v r) * u t := by
      change ∫ t in Set.Ioo (0 : ℝ) (L + 1), F t r = _
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      by_cases h1 : t ∈ Set.Ioo (0 : ℝ) (L + 1)
      · by_cases hrt : r < t
        · have htI : t ∈ Set.Ioo r (L + 1) := ⟨hrt, h1.2⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem htI]; simp [F, hrt]
        · have htnI : t ∉ Set.Ioo r (L + 1) := fun h => hrt h.1
          rw [Set.indicator_of_mem h1, Set.indicator_of_notMem htnI]; simp [F, hrt]
      · have hnr : t ∉ Set.Ioo r (L + 1) := fun h => h1 ⟨hr.1.trans h.1, h.2⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnr]
    rw [hF_eq]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
  rw [hLHS, hRHS]
  exact integral_integral_swap hF_int

end Volterra
end RunBlockVoltProof

open RunBlockVoltProof

/-- **Lemma 11.8 (Part B1)**: singular-interval decomposition of `(0, L)`, closedness of
`runKSpace m`, existence of the Volterra operator `V` on `runKSpace m`, and the explicit integral
formula for `ContinuousLinearMap.adjoint V`. -/
theorem runblock_volterra : stmt_runblock_volterra := by
  intro α _ _ _ _ m hm_pos hm_sum
  refine ⟨singInterval_pairwise_disjoint hm_pos hm_sum,
    singInterval_subset_Ioo hm_pos hm_sum,
    volume_diff_iUnion_singInterval hm_pos hm_sum,
    isClosed_runKSpace hm_pos hm_sum, ?_⟩
  let hcl := isClosed_runKSpace hm_pos hm_sum
  have : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
  let V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m) :=
    ((voltAmbient hm_pos hm_sum).comp (runKSpace m).subtypeL).codRestrict (runKSpace m)
      fun u => voltAmbient_mem_runKSpace hm_pos hm_sum u.1
  let W : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m) :=
    ((voltAdjAmbient hm_pos hm_sum).comp (runKSpace m).subtypeL).codRestrict (runKSpace m)
      fun u => voltAdjAmbient_mem_runKSpace hm_pos hm_sum u.1
  refine ⟨V, ?_, ?_⟩
  · intro u
    exact (memLp_voltFun hm_pos hm_sum u.1).coeFn_toLp
  · have hadj : ContinuousLinearMap.adjoint V = W := by
      apply ContinuousLinearMap.ext
      intro u
      have horth : ∀ v : ↥(runKSpace m), ⟪v, ContinuousLinearMap.adjoint V u - W u⟫_ℂ = 0 := by
        intro v
        rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
        have h1 : ⟪V v, u⟫_ℂ = ⟪v, W u⟫_ℂ := inner_voltAmbient hm_pos hm_sum v.1 u.1
        rw [h1, sub_self]
      have h0 := horth (ContinuousLinearMap.adjoint V u - W u)
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    intro u
    rw [hadj]
    exact (memLp_voltAdjFun hm_pos hm_sum u.1).coeFn_toLp

end ISP
