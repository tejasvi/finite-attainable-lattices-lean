import ISP.Spec19
import ISP.PentagonAux

/-!
# Auxiliary facts for Proposition 8.5 (`L_7` non-modular lattice)

Let `A` be a bounded operator on a complex Hilbert space `H` and `ψ ∈ H`. On
`E = H ⊕ ℂ ⊕ H = WithLp 2 (WithLp 2 (H × ℂ) × H)`, consider `T = opL7 A ψ` with
`T (h, s, k) = (A h + k, 2 ⟨k, ψ⟩, 2 A k)`, the map `Φ (h) = (h, ⟨h, ψ⟩, A h)`, and the five
intermediate subspaces `u = 0 ⊕ ℂ ⊕ 0`, `y₁ = H ⊕ 0 ⊕ 0`, `a = H ⊕ ℂ ⊕ 0`, `𝒞 = ran Φ`, and
`b = 𝒞 + u = {(h, s, A h)}`.

* Quasinilpotence: if `r(A) = 0`, then `z - A` and `z - 2A` are bijective for every `z ≠ 0`, so
  `z - T` is bijective by upper block triangularity; hence `r(T) = 0`.
* Basic lattice facts: for injective `A` with dense range and `ψ ∉ ran A^*`, `ker T = u`, all seven
  subspaces are closed and `T`-invariant, the meets match `L_7`, `u ∨ y₁ = a`, `u ∨ 𝒞 = b`, and
  `(y₁ + 𝒞)^⊥ = 0` (so `y₁ ∨ 𝒞 = E`).
-/

namespace ISP

open scoped InnerProductSpace NNReal ENNReal

namespace PropL7Proof

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Construct a vector `(h, s, k)` in `H ⊕ ℂ ⊕ H`. -/
noncomputable abbrev mkL7 (h : H) (s : ℂ) (k : H) : WithLp 2 (WithLp 2 (H × ℂ) × H) :=
  WithLp.toLp 2 (WithLp.toLp 2 (h, s), k)

/-- The unit generator `(0, 1, 0)` of `u = 0 ⊕ ℂ ⊕ 0`. -/
noncomputable abbrev eu : WithLp 2 (WithLp 2 (H × ℂ) × H) := mkL7 (0 : H) (1 : ℂ) (0 : H)

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
theorem ext_L7 {z w : WithLp 2 (WithLp 2 (H × ℂ) × H)} (h1 : z.fst.fst = w.fst.fst)
    (h2 : z.fst.snd = w.fst.snd) (h3 : z.snd = w.snd) : z = w :=
  GraphCrit.ext_fst_snd (GraphCrit.ext_fst_snd h1 h2) h3

theorem opL7_fst_fst (A : H →L[ℂ] H) (ψ : H) (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (opL7 A ψ z).fst.fst = A z.fst.fst + z.snd := by
  change (A z.fst.fst + (0 : ℂ →L[ℂ] H) z.fst.snd) + z.snd = A z.fst.fst + z.snd
  rw [zero_apply, add_zero]

theorem opL7_fst_snd (A : H →L[ℂ] H) (ψ : H) (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (opL7 A ψ z).fst.snd = 2 * ⟪ψ, z.snd⟫_ℂ := by
  change (0 : ℂ →L[ℂ] ℂ) z.fst.snd + ((2 : ℂ) • innerSL ℂ ψ) z.snd = 2 * ⟪ψ, z.snd⟫_ℂ
  rw [zero_apply, zero_add, smul_apply, innerSL_apply_apply, smul_eq_mul]

theorem opL7_snd (A : H →L[ℂ] H) (ψ : H) (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (opL7 A ψ z).snd = (2 : ℂ) • A z.snd := rfl

theorem phiL7_fst_fst (A : H →L[ℂ] H) (ψ : H) (h : H) : (phiL7 A ψ h).fst.fst = h := rfl

theorem phiL7_fst_snd (A : H →L[ℂ] H) (ψ : H) (h : H) : (phiL7 A ψ h).fst.snd = ⟪ψ, h⟫_ℂ := rfl

theorem phiL7_snd (A : H →L[ℂ] H) (ψ : H) (h : H) : (phiL7 A ψ h).snd = A h := rfl

theorem opL7_phiL7 (A : H →L[ℂ] H) (ψ : H) (h : H) :
    opL7 A ψ (phiL7 A ψ h) = phiL7 A ψ ((2 : ℂ) • A h) := by
  refine ext_L7 ?_ ?_ ?_
  · rw [opL7_fst_fst, phiL7_fst_fst, phiL7_snd, phiL7_fst_fst, two_smul]
  · rw [opL7_fst_snd, phiL7_snd, phiL7_fst_snd, inner_smul_right]
  · rw [opL7_snd, phiL7_snd, phiL7_snd, map_smul]

theorem mem_uSubL7 {z : WithLp 2 (WithLp 2 (H × ℂ) × H)} :
    z ∈ (uSubL7 : Submodule ℂ _) ↔ z.fst.fst = 0 ∧ z.snd = 0 := by
  show (z.fst.fst ∈ (⊥ : Submodule ℂ H) ∧ z.fst.snd ∈ (⊤ : Submodule ℂ ℂ)) ∧
    z.snd ∈ (⊥ : Submodule ℂ H) ↔ _
  simp only [Submodule.mem_bot, Submodule.mem_top, and_true]

theorem mem_y1SubL7 {z : WithLp 2 (WithLp 2 (H × ℂ) × H)} :
    z ∈ (y1SubL7 : Submodule ℂ _) ↔ z.fst.snd = 0 ∧ z.snd = 0 := by
  show z.fst ∈ (firstSummand : Submodule ℂ (WithLp 2 (H × ℂ))) ∧ z.snd ∈ (⊥ : Submodule ℂ H) ↔ _
  rw [GraphCrit.mem_firstSummand, Submodule.mem_bot]

theorem mem_aSubL7 {z : WithLp 2 (WithLp 2 (H × ℂ) × H)} :
    z ∈ (aSubL7 : Submodule ℂ _) ↔ z.snd = 0 :=
  GraphCrit.mem_firstSummand

theorem mem_cSubL7 {A : H →L[ℂ] H} {ψ : H} {z : WithLp 2 (WithLp 2 (H × ℂ) × H)} :
    z ∈ cSubL7 A ψ ↔ z.fst.snd = ⟪ψ, z.fst.fst⟫_ℂ ∧ z.snd = A z.fst.fst := by
  constructor
  · intro hz
    obtain ⟨h, rfl⟩ := LinearMap.mem_range.mp hz
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine LinearMap.mem_range.mpr ⟨z.fst.fst, ext_L7 rfl h1.symm h2.symm⟩

theorem phiL7_mem_cSubL7 (A : H →L[ℂ] H) (ψ : H) (h : H) : phiL7 A ψ h ∈ cSubL7 A ψ :=
  LinearMap.mem_range_self _ h

theorem mem_bSubL7 {A : H →L[ℂ] H} {ψ : H} {z : WithLp 2 (WithLp 2 (H × ℂ) × H)} :
    z ∈ bSubL7 A ψ ↔ z.snd = A z.fst.fst := by
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    rw [mem_cSubL7] at hx
    rw [mem_uSubL7] at hy
    change x.snd + y.snd = A (x.fst.fst + y.fst.fst)
    rw [hx.2, hy.1, hy.2, add_zero, add_zero]
  · intro hz
    have e : z = phiL7 A ψ z.fst.fst + (z - phiL7 A ψ z.fst.fst) := (add_sub_cancel _ _).symm
    rw [e]
    refine Submodule.add_mem_sup (phiL7_mem_cSubL7 A ψ z.fst.fst) ?_
    rw [mem_uSubL7]
    refine ⟨?_, ?_⟩
    · change z.fst.fst - z.fst.fst = 0
      exact sub_self _
    · change z.snd - A z.fst.fst = 0
      rw [hz, sub_self]

omit [InnerProductSpace ℂ H] in
theorem eu_ne_zero : (eu : WithLp 2 (WithLp 2 (H × ℂ) × H)) ≠ 0 := by
  intro h
  exact one_ne_zero (show (1 : ℂ) = 0 from
    congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.snd) h)

theorem uSubL7_eq_span :
    (uSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) = ℂ ∙ eu := by
  ext z
  rw [mem_uSubL7, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨z.fst.snd, ext_L7 ?_ ?_ ?_⟩
    · change z.fst.snd • (0 : H) = z.fst.fst
      rw [smul_zero, h1]
    · change z.fst.snd • (1 : ℂ) = z.fst.snd
      rw [smul_eq_mul, mul_one]
    · change z.fst.snd • (0 : H) = z.snd
      rw [smul_zero, h2]
  · rintro ⟨α, rfl⟩
    refine ⟨?_, ?_⟩
    · change α • (0 : H) = 0
      exact smul_zero α
    · change α • (0 : H) = 0
      exact smul_zero α

end Basic

/-! ### Quasinilpotence of `opL7 A ψ` -/

section Quasinilpotent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem isUnit_sub_of_spectralRadius_zero {B : H →L[ℂ] H} (hB : spectralRadius ℂ B = 0)
    {z : ℂ} (hz : z ≠ 0) : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - B) := by
  have hlt : spectralRadius ℂ B < (‖z‖₊ : ℝ≥0∞) := by
    rw [hB]
    exact ENNReal.coe_pos.2 (nnnorm_pos.2 hz)
  exact spectrum.mem_resolventSet_iff.1 (spectrum.mem_resolventSet_of_spectralRadius_lt hlt)

/-- If `A` is quasinilpotent, then `opL7 A ψ` is quasinilpotent: for `z ≠ 0`, `z - opL7 A ψ` is
bijective by upper block triangularity with diagonal blocks `z - A`, `z`, and `z - 2A`. -/
theorem spectralRadius_opL7_eq_zero {A : H →L[ℂ] H} (hA : spectralRadius ℂ A = 0) (ψ : H) :
    spectralRadius ℂ (opL7 A ψ) = 0 := by
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun z hz => ?_) (zero_le ..)
  have hz0 : z = 0 := by
    by_contra hz0
    set R₁ : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - A
    set R₂ : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - (2 : ℂ) • A
    have hR₁ : Function.Bijective R₁ :=
      ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_sub_of_spectralRadius_zero hA hz0)
    have hR₂_unit : IsUnit R₂ := by
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      have hz2 : (2 : ℂ)⁻¹ * z ≠ 0 := mul_ne_zero (inv_ne_zero h2) hz0
      have hu1 := isUnit_sub_of_spectralRadius_zero hA hz2
      have hu2 : IsUnit (algebraMap ℂ (H →L[ℂ] H) (2 : ℂ)) :=
        (Ne.isUnit h2).map (algebraMap ℂ (H →L[ℂ] H))
      have heq : R₂ = algebraMap ℂ (H →L[ℂ] H) (2 : ℂ) *
          (algebraMap ℂ (H →L[ℂ] H) ((2 : ℂ)⁻¹ * z) - A) := by
        rw [mul_sub, ← map_mul, mul_inv_cancel_left₀ h2, ← Algebra.smul_def]
      rw [heq]
      exact hu2.mul hu1
    have hR₂ : Function.Bijective R₂ := ContinuousLinearMap.isUnit_iff_bijective.1 hR₂_unit
    set F := algebraMap ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H) →L[ℂ]
      WithLp 2 (WithLp 2 (H × ℂ) × H)) z - opL7 A ψ
    have hF_ff : ∀ x, (F x).fst.fst = R₁ x.fst.fst - x.snd := fun x => by
      change z • x.fst.fst - (opL7 A ψ x).fst.fst = (z • x.fst.fst - A x.fst.fst) - x.snd
      rw [opL7_fst_fst, sub_add_eq_sub_sub]
    have hF_fs : ∀ x, (F x).fst.snd = z * x.fst.snd - 2 * ⟪ψ, x.snd⟫_ℂ := fun x => by
      change z • x.fst.snd - (opL7 A ψ x).fst.snd = _
      rw [opL7_fst_snd, smul_eq_mul]
    have hF_s : ∀ x, (F x).snd = R₂ x.snd := fun x => by
      change z • x.snd - (opL7 A ψ x).snd = z • x.snd - (2 : ℂ) • A x.snd
      rw [opL7_snd]
    have hunit : IsUnit F := by
      rw [ContinuousLinearMap.isUnit_iff_bijective]
      refine ⟨?_, ?_⟩
      · rw [injective_iff_map_eq_zero]
        intro x hx
        have hs : R₂ x.snd = 0 := by rw [← hF_s, hx]; rfl
        have hx2 : x.snd = 0 := hR₂.1 (hs.trans (map_zero R₂).symm)
        have hfs : z * x.fst.snd - 2 * ⟪ψ, x.snd⟫_ℂ = 0 := by rw [← hF_fs, hx]; rfl
        rw [hx2, inner_zero_right, mul_zero, sub_zero] at hfs
        have hx0 : x.fst.snd = 0 := (mul_eq_zero.mp hfs).resolve_left hz0
        have hff : R₁ x.fst.fst - x.snd = 0 := by rw [← hF_ff, hx]; rfl
        rw [hx2, sub_zero] at hff
        have hx1 : x.fst.fst = 0 := hR₁.1 (hff.trans (map_zero R₁).symm)
        exact ext_L7 hx1 hx0 hx2
      · intro y
        obtain ⟨k, hk⟩ := hR₂.2 y.snd
        set s : ℂ := z⁻¹ * (y.fst.snd + 2 * ⟪ψ, k⟫_ℂ)
        obtain ⟨h, hh⟩ := hR₁.2 (y.fst.fst + k)
        refine ⟨mkL7 h s k, ext_L7 ?_ ?_ ?_⟩
        · rw [hF_ff]
          change R₁ h - k = y.fst.fst
          rw [hh, add_sub_cancel_right]
        · rw [hF_fs]
          change z * s - 2 * ⟪ψ, k⟫_ℂ = y.fst.snd
          rw [show s = z⁻¹ * (y.fst.snd + 2 * ⟪ψ, k⟫_ℂ) from rfl, ← mul_assoc,
            mul_inv_cancel₀ hz0, one_mul, add_sub_cancel_right]
        · rw [hF_s]
          exact hk
    exact spectrum.mem_iff.1 hz hunit
  rw [hz0, nnnorm_zero, ENNReal.coe_zero]

end Quasinilpotent

/-! ### Kernel, `Lat`, meets, and joins -/

section LatticeBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem uSubL7_eq_ker {A : H →L[ℂ] H} (hAinj : Function.Injective A) (ψ : H) :
    (uSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) =
      LinearMap.ker (opL7 A ψ : WithLp 2 (WithLp 2 (H × ℂ) × H) →ₗ[ℂ]
        WithLp 2 (WithLp 2 (H × ℂ) × H)) := by
  ext z
  rw [mem_uSubL7, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨h1, h2⟩
    refine ext_L7 ?_ ?_ ?_
    · rw [opL7_fst_fst, h1, h2, map_zero, add_zero]; rfl
    · rw [opL7_fst_snd, h2, inner_zero_right, mul_zero]; rfl
    · rw [opL7_snd, h2, map_zero, smul_zero]; rfl
  · intro hz
    have h3 : (2 : ℂ) • A z.snd = 0 := by rw [← opL7_snd A ψ z, hz]; rfl
    have hz2 : z.snd = 0 :=
      hAinj (((smul_eq_zero.mp h3).resolve_left two_ne_zero).trans (map_zero A).symm)
    have h1 : A z.fst.fst + z.snd = 0 := by rw [← opL7_fst_fst A ψ z, hz]; rfl
    rw [hz2, add_zero] at h1
    exact ⟨hAinj (h1.trans (map_zero A).symm), hz2⟩

theorem isClosed_uSubL7 :
    IsClosed ((uSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) :
      Set (WithLp 2 (WithLp 2 (H × ℂ) × H))) :=
  PentagonProof.isClosed_prodSub
    (PentagonProof.isClosed_prodSub (GraphCrit.bot_mem_Lat (0 : H →L[ℂ] H)).1
      (GraphCrit.top_mem_Lat (0 : ℂ →L[ℂ] ℂ)).1)
    (GraphCrit.bot_mem_Lat (0 : H →L[ℂ] H)).1

theorem isClosed_y1SubL7 :
    IsClosed ((y1SubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) :
      Set (WithLp 2 (WithLp 2 (H × ℂ) × H))) :=
  PentagonProof.isClosed_prodSub
    (GraphCrit.firstSummand_mem_Lat (0 : H →L[ℂ] H) (0 : ℂ →L[ℂ] H) 0).1
    (GraphCrit.bot_mem_Lat (0 : H →L[ℂ] H)).1

theorem isClosed_cSubL7 (A : H →L[ℂ] H) (ψ : H) :
    IsClosed ((cSubL7 A ψ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) :
      Set (WithLp 2 (WithLp 2 (H × ℂ) × H))) := by
  have e : ((cSubL7 A ψ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) :
      Set (WithLp 2 (WithLp 2 (H × ℂ) × H))) =
      {z | z.fst.snd = ⟪ψ, z.fst.fst⟫_ℂ} ∩ {z | z.snd = A z.fst.fst} := by
    ext z
    exact mem_cSubL7
  rw [e]
  have hfst1 : Continuous (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.fst) :=
    GraphCrit.continuous_fstLp.comp GraphCrit.continuous_fstLp
  have hfst2 : Continuous (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.snd) :=
    GraphCrit.continuous_sndLp.comp GraphCrit.continuous_fstLp
  exact (isClosed_eq hfst2 ((innerSL ℂ ψ).continuous.comp hfst1)).inter
    (isClosed_eq GraphCrit.continuous_sndLp (A.continuous.comp hfst1))

theorem isClosed_bSubL7 (A : H →L[ℂ] H) (ψ : H) :
    IsClosed ((bSubL7 A ψ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) :
      Set (WithLp 2 (WithLp 2 (H × ℂ) × H))) := by
  have e : ((bSubL7 A ψ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) :
      Set (WithLp 2 (WithLp 2 (H × ℂ) × H))) =
      {z | z.snd = A z.fst.fst} := by
    ext z
    exact mem_bSubL7
  rw [e]
  have hfst1 : Continuous (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.fst) :=
    GraphCrit.continuous_fstLp.comp GraphCrit.continuous_fstLp
  exact isClosed_eq GraphCrit.continuous_sndLp (A.continuous.comp hfst1)

theorem uSubL7_mem_Lat (A : H →L[ℂ] H) (ψ : H) : uSubL7 ∈ Lat (opL7 A ψ) := by
  refine ⟨isClosed_uSubL7, fun z hz => ?_⟩
  rw [mem_uSubL7] at hz ⊢
  rw [opL7_fst_fst, opL7_snd, hz.1, hz.2, map_zero, add_zero, smul_zero]
  exact ⟨rfl, rfl⟩

theorem y1SubL7_mem_Lat (A : H →L[ℂ] H) (ψ : H) : y1SubL7 ∈ Lat (opL7 A ψ) := by
  refine ⟨isClosed_y1SubL7, fun z hz => ?_⟩
  rw [mem_y1SubL7] at hz ⊢
  rw [opL7_fst_snd, opL7_snd, hz.2, inner_zero_right, mul_zero, map_zero, smul_zero]
  exact ⟨rfl, rfl⟩

theorem aSubL7_mem_Lat (A : H →L[ℂ] H) (ψ : H) : aSubL7 ∈ Lat (opL7 A ψ) :=
  GraphCrit.firstSummand_mem_Lat _ _ _

theorem cSubL7_mem_Lat (A : H →L[ℂ] H) (ψ : H) : cSubL7 A ψ ∈ Lat (opL7 A ψ) := by
  refine ⟨isClosed_cSubL7 A ψ, fun z hz => ?_⟩
  obtain ⟨h, rfl⟩ := LinearMap.mem_range.mp hz
  rw [ContinuousLinearMap.coe_coe, opL7_phiL7]
  exact phiL7_mem_cSubL7 A ψ _

theorem bSubL7_mem_Lat (A : H →L[ℂ] H) (ψ : H) : bSubL7 A ψ ∈ Lat (opL7 A ψ) := by
  refine ⟨isClosed_bSubL7 A ψ, fun z hz => ?_⟩
  rw [mem_bSubL7] at hz ⊢
  rw [opL7_snd, opL7_fst_fst, hz, map_add, two_smul]

/-! ### Meets and joins -/

theorem u_inf_y1 :
    (uSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊓ y1SubL7 = ⊥ := by
  ext z
  rw [Submodule.mem_inf, mem_uSubL7, mem_y1SubL7, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨h1, h3⟩, ⟨h2, _⟩⟩
    exact ext_L7 h1 h2 h3
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem u_inf_c (A : H →L[ℂ] H) (ψ : H) :
    (uSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊓ cSubL7 A ψ = ⊥ := by
  ext z
  rw [Submodule.mem_inf, mem_uSubL7, mem_cSubL7, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨h1, h3⟩, ⟨h2, _⟩⟩
    rw [h1, inner_zero_right] at h2
    exact ext_L7 h1 h2 h3
  · rintro rfl
    refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · change (0 : ℂ) = ⟪ψ, (0 : H)⟫_ℂ
      rw [inner_zero_right]
    · change (0 : H) = A 0
      rw [map_zero]

theorem a_inf_c {A : H →L[ℂ] H} (hAinj : Function.Injective A) (ψ : H) :
    (aSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊓ cSubL7 A ψ = ⊥ := by
  ext z
  rw [Submodule.mem_inf, mem_aSubL7, mem_cSubL7, Submodule.mem_bot]
  constructor
  · rintro ⟨h3, ⟨h2, hA⟩⟩
    rw [h3] at hA
    have h1 : z.fst.fst = 0 := hAinj (hA.symm.trans (map_zero A).symm)
    rw [h1, inner_zero_right] at h2
    exact ext_L7 h1 h2 h3
  · rintro rfl
    refine ⟨rfl, ?_, ?_⟩
    · change (0 : ℂ) = ⟪ψ, (0 : H)⟫_ℂ
      rw [inner_zero_right]
    · change (0 : H) = A 0
      rw [map_zero]

theorem y1_inf_c {A : H →L[ℂ] H} (hAinj : Function.Injective A) (ψ : H) :
    (y1SubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊓ cSubL7 A ψ = ⊥ := by
  rw [← le_bot_iff, ← a_inf_c hAinj ψ]
  refine inf_le_inf_right _ fun z hz => ?_
  rw [mem_aSubL7]
  exact (mem_y1SubL7.1 hz).2

theorem b_inf_y1 {A : H →L[ℂ] H} (hAinj : Function.Injective A) (ψ : H) :
    bSubL7 A ψ ⊓ y1SubL7 = ⊥ := by
  ext z
  rw [Submodule.mem_inf, mem_bSubL7, mem_y1SubL7, Submodule.mem_bot]
  constructor
  · rintro ⟨hA, ⟨h2, h3⟩⟩
    rw [h3] at hA
    exact ext_L7 (hAinj (hA.symm.trans (map_zero A).symm)) h2 h3
  · rintro rfl
    refine ⟨?_, rfl, rfl⟩
    change (0 : H) = A 0
    rw [map_zero]

theorem a_inf_b {A : H →L[ℂ] H} (hAinj : Function.Injective A) (ψ : H) :
    aSubL7 ⊓ bSubL7 A ψ = uSubL7 := by
  ext z
  rw [Submodule.mem_inf, mem_aSubL7, mem_bSubL7, mem_uSubL7]
  constructor
  · rintro ⟨h3, hA⟩
    rw [h3] at hA
    exact ⟨hAinj (hA.symm.trans (map_zero A).symm), h3⟩
  · rintro ⟨h1, h3⟩
    rw [h1, h3, map_zero]
    exact ⟨rfl, rfl⟩

theorem latSup_u_y1 :
    latSup (uSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) y1SubL7 = aSubL7 := by
  have hsup : (uSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊔ y1SubL7 = aSubL7 := by
    apply le_antisymm
    · refine sup_le (fun z hz => mem_aSubL7.2 (mem_uSubL7.1 hz).2)
        (fun z hz => mem_aSubL7.2 (mem_y1SubL7.1 hz).2)
    · intro z hz
      have h3 : z.snd = 0 := mem_aSubL7.1 hz
      have e : z = mkL7 (0 : H) z.fst.snd (0 : H) + mkL7 z.fst.fst (0 : ℂ) (0 : H) :=
        ext_L7 (by change z.fst.fst = 0 + z.fst.fst; rw [zero_add])
          (by change z.fst.snd = z.fst.snd + 0; rw [add_zero])
          (by change z.snd = 0 + 0; rw [h3, add_zero])
      rw [e]
      exact Submodule.add_mem_sup (mem_uSubL7.2 ⟨rfl, rfl⟩) (mem_y1SubL7.2 ⟨rfl, rfl⟩)
  unfold latSup
  rw [hsup]
  exact (aSubL7_mem_Lat (0 : H →L[ℂ] H) 0).1.submodule_topologicalClosure_eq

theorem latSup_u_c (A : H →L[ℂ] H) (ψ : H) : latSup uSubL7 (cSubL7 A ψ) = bSubL7 A ψ := by
  unfold latSup bSubL7
  rw [sup_comm]
  exact (isClosed_bSubL7 A ψ).submodule_topologicalClosure_eq

/-- `(y₁ + 𝒞)^⊥ = 0` when `A` has dense range and `ψ ∉ ran A^*`. -/
theorem y1_sup_c_orth_eq_bot [CompleteSpace H] {A : H →L[ℂ] H} {ψ : H}
    (hdense : ∀ y : H, (∀ h, ⟪y, A h⟫_ℂ = 0) → y = 0)
    (hψ : ψ ∉ LinearMap.range (ContinuousLinearMap.adjoint A : H →ₗ[ℂ] H)) :
    (y1SubL7 ⊔ cSubL7 A ψ)ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hperp : ∀ v ∈ y1SubL7 ⊔ cSubL7 A ψ, ⟪w, v⟫_ℂ = 0 := fun v hv =>
    (Submodule.mem_orthogonal' _ w).1 hw v hv
  have hw1 : w.fst.fst = 0 := by
    have h := hperp (mkL7 w.fst.fst 0 0) (Submodule.mem_sup_left (mem_y1SubL7.2 ⟨rfl, rfl⟩))
    have h' : (⟪w.fst.fst, w.fst.fst⟫_ℂ + ⟪w.fst.snd, (0 : ℂ)⟫_ℂ) + ⟪w.snd, (0 : H)⟫_ℂ = 0 := h
    rw [inner_zero_right, inner_zero_right, add_zero, add_zero] at h'
    exact inner_self_eq_zero.mp h'
  have hsum : w.fst.snd • ψ + ContinuousLinearMap.adjoint A w.snd = 0 := by
    refine ext_inner_right ℂ fun h => ?_
    rw [inner_zero_left, inner_add_left, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    have h1 := hperp (phiL7 A ψ h) (Submodule.mem_sup_right (phiL7_mem_cSubL7 A ψ h))
    have h2 : (⟪w.fst.fst, h⟫_ℂ + ⟪w.fst.snd, ⟪ψ, h⟫_ℂ⟫_ℂ) + ⟪w.snd, A h⟫_ℂ = 0 := h1
    rw [hw1, inner_zero_left, zero_add, RCLike.inner_apply'] at h2
    exact h2
  have hw0 : w.fst.snd = 0 := by
    by_contra h0
    apply hψ
    refine LinearMap.mem_range.mpr ⟨-(w.fst.snd⁻¹ • w.snd), ?_⟩
    change ContinuousLinearMap.adjoint A (-(w.fst.snd⁻¹ • w.snd)) = ψ
    have hneg : ContinuousLinearMap.adjoint A w.snd = -(w.fst.snd • ψ) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [map_neg, map_smul, hneg, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [hw0, zero_smul, zero_add] at hsum
  have hw2 : w.snd = 0 := by
    refine hdense w.snd fun h => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, hsum, inner_zero_left]
  exact ext_L7 hw1 hw0 hw2

theorem latSup_y1_c [CompleteSpace H] {A : H →L[ℂ] H} {ψ : H}
    (hdense : ∀ y : H, (∀ h, ⟪y, A h⟫_ℂ = 0) → y = 0)
    (hψ : ψ ∉ LinearMap.range (ContinuousLinearMap.adjoint A : H →ₗ[ℂ] H)) :
    latSup y1SubL7 (cSubL7 A ψ) = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.mpr (y1_sup_c_orth_eq_bot hdense hψ)

end LatticeBasic

end PropL7Proof

end ISP
