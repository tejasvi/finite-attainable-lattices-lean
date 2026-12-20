import ISP.CountOp
import ISP.DistTransport

/-!
# Theorem 10.1: unitary transport from `CountSp κ` to `ℓ²`

For every `κ : ℕ → Bool`, the countable Hilbert direct sum `CountSp κ = ⊕_{n : ℕ} BlockSp (κ n)`
admits a countably infinite orthonormal basis indexed by `Σ n : ℕ, idxFiber (κ n)` (every fiber
is nonempty and `ℕ` is infinite), hence a unitary equivalence `U : CountSp κ ≃ₗᵢ[ℂ] ℓ²`.
Conjugating by `U` transports a quasinilpotent countable realization of a poset on `ℕ` through
`countBlockSub κ` to a quasinilpotent countable realization on `ℓ²` with the same block dimensions
(`∞` for `κ p = true`, `1` for `κ p = false`), establishing `ISP.count_transport`.
-/

namespace ISP

open scoped InnerProductSpace ENNReal

namespace CountOp

open DistG1

/-! ### Unitary equivalence `CountSp κ ≃ₗᵢ[ℂ] ell2` -/

section Basis

/-- Index set of the combined orthonormal basis of `CountSp κ`. -/
abbrev CountIdx (κ : ℕ → Bool) : Type := Σ n : ℕ, idxFiber (κ n)

/-- Canonical element of each fiber `idxFiber b`. -/
def defaultFiber : ∀ b : Bool, idxFiber b
  | false => ()
  | true => (0 : ℕ)

/-- The combined orthonormal basis vectors of `CountSp κ`. -/
noncomputable def countVec (κ : ℕ → Bool) : CountIdx κ → CountSp κ
  | ⟨n, i⟩ => lpIncl κ n (basisVec (κ n) i)

theorem orthonormal_countVec (κ : ℕ → Bool) : Orthonormal ℂ (countVec κ) := by
  refine ⟨fun ⟨n, i⟩ => ?_, ?_⟩
  · rw [countVec, norm_lpIncl, norm_basisVec]
  · rintro ⟨n, i⟩ ⟨m, j⟩ hne
    by_cases hnm : n = m
    · subst hnm
      have hij : i ≠ j := fun h => hne (by rw [h])
      rw [countVec, countVec, inner_lpIncl_lpIncl_same, inner_basisVec_ne (κ n) hij]
    · exact inner_lpIncl_lpIncl_ne κ hnm _ _

theorem span_countVec_perp (κ : ℕ → Bool) :
    (Submodule.span ℂ (Set.range (countVec κ)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun z hz => lp.ext (funext fun n => ?_)
  refine eq_zero_of_inner_basisVec (κ n) (z n) fun i => ?_
  have hmem : countVec κ ⟨n, i⟩ ∈ Submodule.span ℂ (Set.range (countVec κ)) :=
    Submodule.subset_span ⟨⟨n, i⟩, rfl⟩
  have h0 : ⟪countVec κ ⟨n, i⟩, z⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hmem hz
  rwa [countVec, inner_lpIncl_left] at h0

/-- Every `CountSp κ` is unitarily equivalent to `ℓ²`. -/
theorem exists_count_unitary_ell2 (κ : ℕ → Bool) : Nonempty (CountSp κ ≃ₗᵢ[ℂ] ell2) := by
  have hinfI : Infinite (CountIdx κ) :=
    Infinite.of_injective (fun n : ℕ => (⟨n, defaultFiber (κ n)⟩ : CountIdx κ))
      fun _ _ h => (Sigma.mk.inj h).1
  obtain ⟨hden⟩ := @nonempty_denumerable (CountIdx κ) inferInstance hinfI
  let e : CountIdx κ ≃ ℕ := @Denumerable.eqv (CountIdx κ) hden
  let v : ℕ → CountSp κ := countVec κ ∘ e.symm
  have hv : Orthonormal ℂ v := (orthonormal_countVec κ).comp e.symm e.symm.injective
  have hr : Set.range v = Set.range (countVec κ) := by
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [hr]
    exact span_countVec_perp κ
  exact ⟨(HilbertBasis.mkOfOrthogonalEqBot hv hsp).repr⟩

end Basis

/-! ### Unitary transport of `RealizesCountable` -/

section Transport

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

theorem mapSub_topologicalClosure (U : H₁ ≃ₗᵢ[ℂ] H₂) (M : Submodule ℂ H₁) :
    mapSub U M.topologicalClosure = (mapSub U M).topologicalClosure := by
  apply le_antisymm
  · have h1 : M ≤ mapSub U.symm (mapSub U M).topologicalClosure := fun x hx =>
      (mem_mapSub U.symm _).2 (Submodule.le_topologicalClosure _
        ((mem_mapSub U M).2 (by simpa only [LinearIsometryEquiv.symm_symm,
          LinearIsometryEquiv.symm_apply_apply] using hx)))
    have h2 : M.topologicalClosure ≤ mapSub U.symm (mapSub U M).topologicalClosure :=
      Submodule.topologicalClosure_minimal _ h1
        (isClosed_mapSub U.symm (Submodule.isClosed_topologicalClosure _))
    intro y hy
    have h3 : U.symm y ∈ mapSub U.symm (mapSub U M).topologicalClosure :=
      h2 ((mem_mapSub U M.topologicalClosure).1 hy)
    rwa [mem_mapSub, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply] at h3
  · refine Submodule.topologicalClosure_minimal _ ?_
      (isClosed_mapSub U (Submodule.isClosed_topologicalClosure _))
    intro y hy
    exact (mem_mapSub U _).2 (Submodule.le_topologicalClosure _ ((mem_mapSub U M).1 hy))

theorem mapSub_closedSumSub {P : Type*} (U : H₁ ≃ₗᵢ[ℂ] H₂) (Kp : P → Submodule ℂ H₁) (S : Set P) :
    mapSub U (closedSumSub Kp S) = closedSumSub (fun q => mapSub U (Kp q)) S := by
  rw [closedSumSub, mapSub_topologicalClosure]
  simp only [closedSumSub, mapSub, Submodule.map_iSup]

theorem realizesCountable_conjOp {P : Type*} [PartialOrder P] (U : H₁ ≃ₗᵢ[ℂ] H₂)
    {T : H₁ →L[ℂ] H₁} {Kp : P → Submodule ℂ H₁} (hR : RealizesCountable T Kp) :
    RealizesCountable (conjOp U T) (fun q => mapSub U (Kp q)) := by
  obtain ⟨hne, hCl, hO, hTop, hLat⟩ := hR
  refine ⟨fun q hq => hne q ?_, fun q => isClosed_mapSub U (hCl q), fun p q hpq => ?_, ?_, ?_⟩
  · have h := congrArg (mapSub U.symm) hq
    rw [mapSub_symm_mapSub, mapSub, Submodule.map_bot] at h
    exact h
  · dsimp only
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    rw [← U.symm.inner_map_map u v]
    exact (hO hpq).inner_eq ((mem_mapSub U (Kp p)).1 hu) ((mem_mapSub U (Kp q)).1 hv)
  · have h1 : (⨆ q, mapSub U (Kp q)).topologicalClosure =
        mapSub U (⨆ q, Kp q).topologicalClosure := by
      rw [mapSub_topologicalClosure]
      simp only [mapSub, Submodule.map_iSup]
    rw [h1, hTop]
    exact eq_top_iff.2 fun y _ => (mem_mapSub U ⊤).2 Submodule.mem_top
  · ext N
    rw [mem_Lat_conjOp, hLat]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hS, hN⟩
      refine ⟨S, hS, ?_⟩
      rw [← mapSub_closedSumSub, ← hN, mapSub_mapSub_symm]
    · rintro ⟨S, hS, rfl⟩
      refine ⟨S, hS, ?_⟩
      rw [← mapSub_closedSumSub, mapSub_symm_mapSub]

end Transport

end CountOp

/-- Transport of a countable realization on `CountSp κ` to `ℓ²` by unitary equivalence. -/
theorem count_transport : stmt_count_transport := by
  intro ord κ T hqn hR
  obtain ⟨U⟩ := CountOp.exists_count_unitary_ell2 κ
  refine ⟨DistG1.conjOp U T, fun p => DistG1.mapSub U (countBlockSub κ p), ?_,
    @CountOp.realizesCountable_conjOp _ _ _ _ _ _ ℕ ord U T _ hR, fun p => ?_⟩
  · rw [DistG1.spectralRadius_conjOp, hqn]
  · let e1 : BlockSp (κ p) ≃ₗ[ℂ] countBlockSub κ p :=
      LinearEquiv.ofInjective (lpIncl κ p : blk κ p →ₗ[ℂ] CountSp κ)
        (CountOp.lpIncl_injective κ p)
    let e2 : countBlockSub κ p ≃ₗ[ℂ] DistG1.mapSub U (countBlockSub κ p) :=
      U.toLinearEquiv.submoduleMap (countBlockSub κ p)
    exact DistG1.hasDim_of_equiv_blockSp (κ p) _ (e1.trans e2)

end ISP
