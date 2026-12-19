import ISP.PropL7Lat
import ISP.KConstruction

/-!
# Proposition 8.5: the seven-element non-modular lattice `L_7`

Let `A` be a bounded operator on a separable infinite-dimensional complex Hilbert space `H` with
`IsKBase A` (`ISP/Spec13.lean`), and let `ψ ∈ H \ ran A^*`. On `H ⊕ ℂ ⊕ H`, the operator
`T = opL7 A ψ` is quasinilpotent (`ISP/PropL7Aux.lean`), has `ker T = u`, and satisfies
`Lat T = {0, u, y₁, a, 𝒞, b, H ⊕ ℂ ⊕ H}` (`ISP/PropL7Lat.lean`).

This file verifies the nine covering pairs of `L_7` with their prescribed gap dimensions (`1` on
`0 ⋖ u`, `y₁ ⋖ a`, `𝒞 ⋖ b`, and `∞` on the remaining six covers), proving `ISP.prop_L7_gen`, and
deduces `ISP.prop_L7_construction` for the operator `A` of the construction under `(S)` and `(Q)`.
-/

namespace ISP

open scoped InnerProductSpace

namespace PropL7Proof

section CoversAndDims

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem eu_mem_u : (eu : WithLp 2 (WithLp 2 (H × ℂ) × H)) ∈ uSubL7 :=
  mem_uSubL7.2 ⟨rfl, rfl⟩

theorem eu_not_mem_bot : (eu : WithLp 2 (WithLp 2 (H × ℂ) × H)) ∉ (⊥ : Submodule ℂ _) :=
  fun h => eu_ne_zero ((Submodule.mem_bot ℂ).1 h)

theorem eu_not_mem_y1 : (eu : WithLp 2 (WithLp 2 (H × ℂ) × H)) ∉ y1SubL7 :=
  fun h => one_ne_zero (show (1 : ℂ) = 0 from (mem_y1SubL7.1 h).1)

theorem eu_not_mem_c (A : H →L[ℂ] H) (ψ : H) :
    (eu : WithLp 2 (WithLp 2 (H × ℂ) × H)) ∉ cSubL7 A ψ := fun h => by
  have h1 : (1 : ℂ) = ⟪ψ, (0 : H)⟫_ℂ := (mem_cSubL7.1 h).1
  rw [inner_zero_right] at h1
  exact one_ne_zero h1

theorem finrank_u_inf_bot_perp :
    Module.finrank ℂ
      ↥((uSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊓ (⊥ : Submodule ℂ _)ᗮ) = 1 := by
  rw [Submodule.bot_orthogonal_eq_top, inf_top_eq, uSubL7_eq_span]
  exact finrank_span_singleton eu_ne_zero

theorem finrank_a_inf_y1_perp :
    Module.finrank ℂ
      ↥((aSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊓ y1SubL7ᗮ) = 1 := by
  have hEq : (aSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊓ y1SubL7ᗮ = ℂ ∙ eu := by
    rw [← uSubL7_eq_span]
    ext z
    rw [Submodule.mem_inf, mem_aSubL7, mem_uSubL7]
    constructor
    · rintro ⟨hz2, hzorth⟩
      have h1 : z.fst.fst = 0 := by
        have h := Submodule.inner_right_of_mem_orthogonal
          (mem_y1SubL7.2 ⟨rfl, rfl⟩ : mkL7 z.fst.fst 0 0 ∈ y1SubL7) hzorth
        have h' : (⟪z.fst.fst, z.fst.fst⟫_ℂ + ⟪(0 : ℂ), z.fst.snd⟫_ℂ) + ⟪(0 : H), z.snd⟫_ℂ = 0 := h
        rw [inner_zero_left, inner_zero_left, add_zero, add_zero] at h'
        exact inner_self_eq_zero.mp h'
      exact ⟨h1, hz2⟩
    · rintro ⟨hz1, hz2⟩
      refine ⟨hz2, (Submodule.mem_orthogonal _ _).2 fun v hv => ?_⟩
      have hv' := mem_y1SubL7.1 hv
      show (⟪v.fst.fst, z.fst.fst⟫_ℂ + ⟪v.fst.snd, z.fst.snd⟫_ℂ) + ⟪v.snd, z.snd⟫_ℂ = 0
      rw [hz1, hv'.1, hz2, inner_zero_right, inner_zero_left, inner_zero_right, add_zero, add_zero]
  rw [hEq]
  exact finrank_span_singleton eu_ne_zero

theorem finrank_b_inf_c_perp [CompleteSpace H] (A : H →L[ℂ] H) (ψ : H) :
    Module.finrank ℂ ↥(bSubL7 A ψ ⊓ (cSubL7 A ψ)ᗮ) = 1 := by
  have : CompleteSpace ↥(cSubL7 A ψ) := (isClosed_cSubL7 A ψ).completeSpace_coe
  set p := eu - (cSubL7 A ψ).starProjection eu
  have hp_orth : p ∈ (cSubL7 A ψ)ᗮ := Submodule.sub_starProjection_mem_orthogonal eu
  have hp_b : p ∈ bSubL7 A ψ :=
    (bSubL7 A ψ).sub_mem (Submodule.mem_sup_right eu_mem_u)
      (Submodule.mem_sup_left ((cSubL7 A ψ).starProjection_apply_mem eu))
  have hp_ne : p ≠ 0 := fun h0 => by
    have heq : eu = (cSubL7 A ψ).starProjection eu := sub_eq_zero.1 h0
    exact eu_not_mem_c A ψ (heq ▸ (cSubL7 A ψ).starProjection_apply_mem eu)
  have hEq : bSubL7 A ψ ⊓ (cSubL7 A ψ)ᗮ = ℂ ∙ p := by
    apply le_antisymm
    · intro z hz
      obtain ⟨hzb, hzorth⟩ := Submodule.mem_inf.mp hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hzb
      rw [uSubL7_eq_span, Submodule.mem_span_singleton] at hy
      obtain ⟨α, rfl⟩ := hy
      have hmemC : (x + α • eu) - α • p ∈ cSubL7 A ψ := by
        have e : (x + α • eu) - α • p = x + α • (cSubL7 A ψ).starProjection eu := by
          simp only [p, smul_sub]
          abel
        rw [e]
        exact (cSubL7 A ψ).add_mem hx
          ((cSubL7 A ψ).smul_mem α ((cSubL7 A ψ).starProjection_apply_mem eu))
      have hmemO : (x + α • eu) - α • p ∈ (cSubL7 A ψ)ᗮ :=
        (cSubL7 A ψ)ᗮ.sub_mem hzorth ((cSubL7 A ψ)ᗮ.smul_mem α hp_orth)
      have hzero : (x + α • eu) - α • p = 0 :=
        inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hmemC hmemO)
      exact Submodule.mem_span_singleton.mpr ⟨α, (sub_eq_zero.1 hzero).symm⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_inf.mpr ⟨hp_b, hp_orth⟩)
  rw [hEq]
  exact finrank_span_singleton hp_ne

/-- The linear embedding `h ↦ (h, 0, 0)` of `H` into `H ⊕ ℂ ⊕ H`. -/
noncomputable def embY1 : H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (WithLp 2 (H × ℂ)) H).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℂ (WithLp 2 (H × ℂ)) H ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℂ H ℂ

theorem not_fd_y1_inf_bot_perp (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ
      ↥((y1SubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊓ (⊥ : Submodule ℂ _)ᗮ) :=
  PentagonProof.not_finiteDimensional_of_injective hinf _ (embY1 (H := H)).toLinearMap
    (fun _ _ h => congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.fst) h)
    (fun _ => Submodule.mem_inf.mpr ⟨mem_y1SubL7.2 ⟨rfl, rfl⟩,
      by rw [Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top⟩)

theorem not_fd_c_inf_bot_perp (A : H →L[ℂ] H) (ψ : H) (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ ↥(cSubL7 A ψ ⊓ (⊥ : Submodule ℂ _)ᗮ) :=
  PentagonProof.not_finiteDimensional_of_injective hinf _ (phiL7 A ψ).toLinearMap
    (fun _ _ h => congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.fst) h)
    (fun h => Submodule.mem_inf.mpr ⟨phiL7_mem_cSubL7 A ψ h,
      by rw [Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top⟩)

theorem not_fd_a_inf_u_perp (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ
      ↥((aSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊓ uSubL7ᗮ) :=
  PentagonProof.not_finiteDimensional_of_injective hinf _ (embY1 (H := H)).toLinearMap
    (fun _ _ h => congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.fst) h)
    (fun h => Submodule.mem_inf.mpr ⟨mem_aSubL7.2 rfl,
      (Submodule.mem_orthogonal _ _).2 fun z hz => by
        have hz' := mem_uSubL7.1 hz
        show (⟪z.fst.fst, h⟫_ℂ + ⟪z.fst.snd, (0 : ℂ)⟫_ℂ) + ⟪z.snd, (0 : H)⟫_ℂ = 0
        rw [hz'.1, inner_zero_left, inner_zero_right, inner_zero_right, add_zero, add_zero]⟩)

theorem not_fd_b_inf_u_perp (A : H →L[ℂ] H) (ψ : H) (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ ↥(bSubL7 A ψ ⊓ uSubL7ᗮ) := by
  let f : H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (WithLp 2 (H × ℂ)) H).symm.toContinuousLinearMap ∘L
      (((WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inl ℂ H ℂ).prod A)
  refine PentagonProof.not_finiteDimensional_of_injective hinf _ f.toLinearMap
    (fun _ _ h => congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.fst) h)
    (fun h => Submodule.mem_inf.mpr ⟨mem_bSubL7.2 rfl,
      (Submodule.mem_orthogonal _ _).2 fun z hz => by
        have hz' := mem_uSubL7.1 hz
        show (⟪z.fst.fst, h⟫_ℂ + ⟪z.fst.snd, (0 : ℂ)⟫_ℂ) + ⟪z.snd, A h⟫_ℂ = 0
        rw [hz'.1, hz'.2, inner_zero_left, inner_zero_right, inner_zero_left, add_zero, add_zero]⟩)

theorem not_fd_top_inf_a_perp (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ
      ↥((⊤ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊓ aSubL7ᗮ) :=
  PentagonProof.not_finiteDimensional_of_injective hinf _
    (GraphCrit.incl₂ : H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H)).toLinearMap
    (fun _ _ h => congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.snd) h)
    (fun h => Submodule.mem_inf.mpr ⟨Submodule.mem_top,
      (Submodule.mem_orthogonal _ _).2 fun z hz => by
        have hz2 : z.snd = 0 := mem_aSubL7.1 hz
        show ⟪z.fst, (0 : WithLp 2 (H × ℂ))⟫_ℂ + ⟪z.snd, h⟫_ℂ = 0
        rw [hz2, inner_zero_right, inner_zero_left, add_zero]⟩)

theorem not_fd_top_inf_b_perp [CompleteSpace H] (A : H →L[ℂ] H) (ψ : H)
    (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ FiniteDimensional ℂ
      ↥((⊤ : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ⊓ (bSubL7 A ψ)ᗮ) := by
  let f : H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ (WithLp 2 (H × ℂ)) H).symm.toContinuousLinearMap ∘L
      (((WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inl ℂ H ℂ ∘L (-(ContinuousLinearMap.adjoint A))).prod
        (ContinuousLinearMap.id ℂ H))
  refine PentagonProof.not_finiteDimensional_of_injective hinf _ f.toLinearMap
    (fun _ _ h => congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.snd) h)
    (fun y => Submodule.mem_inf.mpr ⟨Submodule.mem_top,
      (Submodule.mem_orthogonal _ _).2 fun z hz => by
        have hz2 : z.snd = A z.fst.fst := mem_bSubL7.1 hz
        show (⟪z.fst.fst, -(ContinuousLinearMap.adjoint A y)⟫_ℂ + ⟪z.fst.snd, (0 : ℂ)⟫_ℂ) +
          ⟪z.snd, y⟫_ℂ = 0
        rw [hz2, inner_zero_right, add_zero, inner_neg_right,
          ContinuousLinearMap.adjoint_inner_right, neg_add_cancel]⟩)

/-- Full verification of `IsL7Lat (opL7 A ψ) u y₁ a 𝒞 b`. -/
theorem isL7Lat_opL7 [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H} {ψ : H}
    (hK : IsKBase A) (hψ : ψ ∉ LinearMap.range (ContinuousLinearMap.adjoint A : H →ₗ[ℂ] H)) :
    IsL7Lat (opL7 A ψ) uSubL7 y1SubL7 aSubL7 (cSubL7 A ψ) (bSubL7 A ψ) := by
  have hinf : ¬ FiniteDimensional ℂ H := hK.1
  have hAinj : Function.Injective A := JordanProof.injective_of_transitive hK.2.1 hinf
  have hdense : ∀ y : H, (∀ h, ⟪y, A h⟫_ℂ = 0) → y = 0 :=
    fun _ => PentagonProof.eq_zero_of_inner_range hK.2.1 hinf
  have hLat := lat_opL7 hK hψ
  obtain ⟨h₀, hh₀⟩ := JordanProof.exists_ne_zero_of_not_finiteDimensional hinf
  have hAh₀ : A h₀ ≠ 0 := fun h => hh₀ (hAinj (h.trans (map_zero A).symm))
  -- Witness vectors separating the seven subspaces.
  set ey := mkL7 h₀ (0 : ℂ) (0 : H)
  set ec := phiL7 A ψ h₀
  set et := mkL7 (0 : H) (0 : ℂ) h₀
  have hey_y1 : ey ∈ y1SubL7 := mem_y1SubL7.2 ⟨rfl, rfl⟩
  have hey_a : ey ∈ aSubL7 := mem_aSubL7.2 rfl
  have hey_nbot : ey ∉ (⊥ : Submodule ℂ _) := fun h =>
    hh₀ (congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.fst.fst)
      ((Submodule.mem_bot ℂ).1 h))
  have hey_nu : ey ∉ uSubL7 := fun h => hh₀ (mem_uSubL7.1 h).1
  have hey_nb : ey ∉ bSubL7 A ψ := fun h => hAh₀ (mem_bSubL7.1 h).symm
  have hec_c : ec ∈ cSubL7 A ψ := phiL7_mem_cSubL7 A ψ h₀
  have hec_b : ec ∈ bSubL7 A ψ := Submodule.mem_sup_left hec_c
  have hec_na : ec ∉ aSubL7 := fun h => hAh₀ (mem_aSubL7.1 h)
  have hec_nu : ec ∉ uSubL7 := fun h => hAh₀ (mem_uSubL7.1 h).2
  have hec_ny1 : ec ∉ y1SubL7 := fun h => hAh₀ (mem_y1SubL7.1 h).2
  have hec_nbot : ec ∉ (⊥ : Submodule ℂ _) := fun h =>
    hAh₀ (congrArg (fun z : WithLp 2 (WithLp 2 (H × ℂ) × H) => z.snd)
      ((Submodule.mem_bot ℂ).1 h))
  have het_na : et ∉ aSubL7 := fun h => hh₀ (mem_aSubL7.1 h)
  have het_nb : et ∉ bSubL7 A ψ := fun h => by
    have h1 : h₀ = A 0 := mem_bSubL7.1 h
    rw [map_zero] at h1
    exact hh₀ h1
  have heu_a : (eu : WithLp 2 (WithLp 2 (H × ℂ) × H)) ∈ aSubL7 := mem_aSubL7.2 rfl
  have heu_b : (eu : WithLp 2 (WithLp 2 (H × ℂ) × H)) ∈ bSubL7 A ψ :=
    Submodule.mem_sup_right eu_mem_u
  have hu_le_a : (uSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ≤ aSubL7 :=
    fun _ hz => mem_aSubL7.2 (mem_uSubL7.1 hz).2
  have hy1_le_a : (y1SubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))) ≤ aSubL7 :=
    fun _ hz => mem_aSubL7.2 (mem_y1SubL7.1 hz).2
  refine ⟨hLat, u_inf_y1, u_inf_c A ψ, y1_inf_c hAinj ψ, a_inf_c hAinj ψ, b_inf_y1 hAinj ψ,
    a_inf_b hAinj ψ, latSup_u_y1, latSup_u_c A ψ, latSup_y1_c hdense hψ, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · -- `⊥ ⋖ u` (dim 1)
    refine ⟨⟨GraphCrit.bot_mem_Lat _, uSubL7_mem_Lat A ψ,
      IsConcreteLE.lt_iff_le_and_exists.2 ⟨bot_le, eu, eu_mem_u, eu_not_mem_bot⟩,
      fun L hL _ hLu => ?_⟩, finrank_u_inf_bot_perp⟩
    rw [hLat] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hey_nu (hLu hey_y1)).elim
    · exact (hey_nu (hLu hey_a)).elim
    · exact (hec_nu (hLu hec_c)).elim
    · exact (hec_nu (hLu hec_b)).elim
    · exact (hey_nu (hLu Submodule.mem_top)).elim
  · -- `y₁ ⋖ a` (dim 1)
    refine ⟨⟨y1SubL7_mem_Lat A ψ, aSubL7_mem_Lat A ψ,
      IsConcreteLE.lt_iff_le_and_exists.2 ⟨hy1_le_a, eu, heu_a, eu_not_mem_y1⟩,
      fun L hL hyL hLa => ?_⟩, finrank_a_inf_y1_perp⟩
    rw [hLat] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hey_nbot (hyL hey_y1)).elim
    · exact (hey_nu (hyL hey_y1)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hec_na (hLa hec_c)).elim
    · exact (hec_na (hLa hec_b)).elim
    · exact (het_na (hLa Submodule.mem_top)).elim
  · -- `𝒞 ⋖ b` (dim 1)
    refine ⟨⟨cSubL7_mem_Lat A ψ, bSubL7_mem_Lat A ψ,
      IsConcreteLE.lt_iff_le_and_exists.2 ⟨le_sup_left, eu, heu_b, eu_not_mem_c A ψ⟩,
      fun L hL hcL hLb => ?_⟩, finrank_b_inf_c_perp A ψ⟩
    rw [hLat] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hec_nbot (hcL hec_c)).elim
    · exact (hec_nu (hcL hec_c)).elim
    · exact (hec_ny1 (hcL hec_c)).elim
    · exact (hec_na (hcL hec_c)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (het_nb (hLb Submodule.mem_top)).elim
  · -- `⊥ ⋖ y₁` (dim ∞)
    refine ⟨⟨GraphCrit.bot_mem_Lat _, y1SubL7_mem_Lat A ψ,
      IsConcreteLE.lt_iff_le_and_exists.2 ⟨bot_le, ey, hey_y1, hey_nbot⟩,
      fun L hL _ hLy => ?_⟩, not_fd_y1_inf_bot_perp hinf⟩
    rw [hLat] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (eu_not_mem_y1 (hLy eu_mem_u)).elim
    · exact Or.inr rfl
    · exact (eu_not_mem_y1 (hLy heu_a)).elim
    · exact (hec_ny1 (hLy hec_c)).elim
    · exact (hec_ny1 (hLy hec_b)).elim
    · exact (eu_not_mem_y1 (hLy Submodule.mem_top)).elim
  · -- `⊥ ⋖ 𝒞` (dim ∞)
    refine ⟨⟨GraphCrit.bot_mem_Lat _, cSubL7_mem_Lat A ψ,
      IsConcreteLE.lt_iff_le_and_exists.2 ⟨bot_le, ec, hec_c, hec_nbot⟩,
      fun L hL _ hLc => ?_⟩, not_fd_c_inf_bot_perp A ψ hinf⟩
    rw [hLat] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (eu_not_mem_c A ψ (hLc eu_mem_u)).elim
    · exact (hey_nb (Submodule.mem_sup_left (hLc hey_y1))).elim
    · exact (eu_not_mem_c A ψ (hLc heu_a)).elim
    · exact Or.inr rfl
    · exact (eu_not_mem_c A ψ (hLc heu_b)).elim
    · exact (eu_not_mem_c A ψ (hLc Submodule.mem_top)).elim
  · -- `u ⋖ a` (dim ∞)
    refine ⟨⟨uSubL7_mem_Lat A ψ, aSubL7_mem_Lat A ψ,
      IsConcreteLE.lt_iff_le_and_exists.2 ⟨hu_le_a, ey, hey_a, hey_nu⟩,
      fun L hL huL hLa => ?_⟩, not_fd_a_inf_u_perp hinf⟩
    rw [hLat] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (eu_not_mem_bot (huL eu_mem_u)).elim
    · exact Or.inl rfl
    · exact (eu_not_mem_y1 (huL eu_mem_u)).elim
    · exact Or.inr rfl
    · exact (eu_not_mem_c A ψ (huL eu_mem_u)).elim
    · exact (hec_na (hLa hec_b)).elim
    · exact (het_na (hLa Submodule.mem_top)).elim
  · -- `u ⋖ b` (dim ∞)
    refine ⟨⟨uSubL7_mem_Lat A ψ, bSubL7_mem_Lat A ψ,
      IsConcreteLE.lt_iff_le_and_exists.2 ⟨le_sup_right, ec, hec_b, hec_nu⟩,
      fun L hL huL hLb => ?_⟩, not_fd_b_inf_u_perp A ψ hinf⟩
    rw [hLat] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (eu_not_mem_bot (huL eu_mem_u)).elim
    · exact Or.inl rfl
    · exact (eu_not_mem_y1 (huL eu_mem_u)).elim
    · exact (hey_nb (hLb hey_a)).elim
    · exact (eu_not_mem_c A ψ (huL eu_mem_u)).elim
    · exact Or.inr rfl
    · exact (het_nb (hLb Submodule.mem_top)).elim
  · -- `a ⋖ ⊤` (dim ∞)
    refine ⟨⟨aSubL7_mem_Lat A ψ, GraphCrit.top_mem_Lat _,
      IsConcreteLE.lt_iff_le_and_exists.2 ⟨le_top, et, Submodule.mem_top, het_na⟩,
      fun L hL haL _ => ?_⟩, not_fd_top_inf_a_perp hinf⟩
    rw [hLat] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (eu_not_mem_bot (haL heu_a)).elim
    · exact (hey_nu (haL hey_a)).elim
    · exact (eu_not_mem_y1 (haL heu_a)).elim
    · exact Or.inl rfl
    · exact (eu_not_mem_c A ψ (haL heu_a)).elim
    · exact (hey_nb (haL hey_a)).elim
    · exact Or.inr rfl
  · -- `b ⋖ ⊤` (dim ∞)
    refine ⟨⟨bSubL7_mem_Lat A ψ, GraphCrit.top_mem_Lat _,
      IsConcreteLE.lt_iff_le_and_exists.2 ⟨le_top, et, Submodule.mem_top, het_nb⟩,
      fun L hL hbL _ => ?_⟩, not_fd_top_inf_b_perp A ψ hinf⟩
    rw [hLat] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (eu_not_mem_bot (hbL heu_b)).elim
    · exact (hec_nu (hbL hec_b)).elim
    · exact (eu_not_mem_y1 (hbL heu_b)).elim
    · exact (hec_na (hbL hec_b)).elim
    · exact (eu_not_mem_c A ψ (hbL heu_b)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl

end CoversAndDims

end PropL7Proof

open PropL7Proof in
/-- **Proposition 8.5** (`prop:L7`), general form: for any `A` on a separable infinite-dimensional
Hilbert space `H` with `IsKBase A` and any `ψ ∉ ran A^*`, `T = opL7 A ψ` on `H ⊕ ℂ ⊕ H` is
quasinilpotent, has `ker T = uSubL7`, and has `Lat T = {0, u, y₁, a, 𝒞, b, H ⊕ ℂ ⊕ H} ≅ L_7`
with the prescribed gap dimensions. -/
theorem prop_L7_gen : stmt_prop_L7_gen := by
  intro H _ _ _ _ A ψ hK hψ
  have hAinj : Function.Injective A := JordanProof.injective_of_transitive hK.2.1 hK.1
  exact ⟨spectralRadius_opL7_eq_zero hK.2.2.2.1 ψ, uSubL7_eq_ker hAinj ψ, isL7Lat_opL7 hK hψ⟩

/-- **Proposition 8.5** (`prop:L7`) for the operator `A` of the construction under `(S)` and `(Q)`
(when transitive). -/
theorem prop_L7_construction : stmt_prop_L7_construction := by
  intro c hc hQ htr
  have : TopologicalSpace.SeparableSpace ell2 := ThmABProof.ell2_separableSpace
  have hK : IsKBase c.A := isKBase_construction c hc hQ htr
  have hns : ¬ Function.Surjective (ContinuousLinearMap.adjoint c.A) :=
    (abasic_construction_of abasic_gen.{0} abasic_qn_gen.{0} c hc htr).2.2.2.2.1
  refine ⟨?_, fun ψ hψ => prop_L7_gen ell2 c.A ψ hK hψ⟩
  obtain ⟨ψ, hψ⟩ := not_forall.mp hns
  exact ⟨ψ, fun hmem => hψ (LinearMap.mem_range.mp hmem)⟩

end ISP
