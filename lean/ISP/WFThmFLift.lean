import ISP.Spec22
import ISP.Graph

/-!
# Universe transport for Hilbert-space statements

Provides a universe-lifted Hilbert space `Lifted.{u} H ≃ₗᵢ[ℂ] H` and deduces the `Type 0`
instances `stmt_wf_Aprime.{0}` and `stmt_realizesCountable_adjoint.{0}` from the universe-polymorphic
statements `stmt_wf_Aprime.{u}` and `stmt_realizesCountable_adjoint.{u}`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFThmFProof

universe u

/-- Universe-lifted copy of a type `H : Type` in `Type u`. -/
structure Lifted (H : Type) : Type u where
  val : H

section LiftedInstances

variable {H : Type}

noncomputable instance instNormedAddCommGroupLifted [NormedAddCommGroup H] :
    NormedAddCommGroup (Lifted.{u} H) :=
  { toMetricSpace := MetricSpace.induced Lifted.val
      (fun a b h => by cases a; cases b; cases h; rfl) inferInstance
    add := fun x y => ⟨x.val + y.val⟩
    zero := ⟨0⟩
    neg := fun x => ⟨-x.val⟩
    sub := fun x y => ⟨x.val - y.val⟩
    nsmul := fun n x => ⟨n • x.val⟩
    zsmul := fun n x => ⟨n • x.val⟩
    add_assoc := fun x y z => congrArg Lifted.mk (add_assoc x.val y.val z.val)
    zero_add := fun x => congrArg Lifted.mk (zero_add x.val)
    add_zero := fun x => congrArg Lifted.mk (add_zero x.val)
    nsmul_zero := fun x => congrArg Lifted.mk (zero_nsmul x.val)
    nsmul_succ := fun n x => congrArg Lifted.mk (succ_nsmul x.val n)
    zsmul_zero' := fun x => congrArg Lifted.mk (zero_zsmul x.val)
    zsmul_succ' := fun n x => congrArg Lifted.mk (SubNegMonoid.zsmul_succ' n x.val)
    zsmul_neg' := fun n x => congrArg Lifted.mk (SubNegMonoid.zsmul_neg' n x.val)
    sub_eq_add_neg := fun x y => congrArg Lifted.mk (sub_eq_add_neg x.val y.val)
    neg_add_cancel := fun x => congrArg Lifted.mk (neg_add_cancel x.val)
    add_comm := fun x y => congrArg Lifted.mk (add_comm x.val y.val)
    norm := fun x => ‖x.val‖
    dist_eq := fun x y => by
      change dist x.val y.val = ‖-x.val + y.val‖
      rw [neg_add_eq_sub, dist_comm, dist_eq_norm] }

noncomputable instance instInnerProductSpaceLifted [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : InnerProductSpace ℂ (Lifted.{u} H) :=
  { smul := fun c x => ⟨c • x.val⟩
    one_smul := fun x => congrArg Lifted.mk (one_smul ℂ x.val)
    mul_smul := fun c d x => congrArg Lifted.mk (mul_smul c d x.val)
    smul_zero := fun c => congrArg Lifted.mk (smul_zero c)
    smul_add := fun c x y => congrArg Lifted.mk (smul_add c x.val y.val)
    add_smul := fun c d x => congrArg Lifted.mk (add_smul c d x.val)
    zero_smul := fun x => congrArg Lifted.mk (zero_smul ℂ x.val)
    norm_smul_le := fun c x => norm_smul_le c x.val
    inner := fun x y => ⟪x.val, y.val⟫_ℂ
    norm_sq_eq_re_inner := fun x => InnerProductSpace.norm_sq_eq_re_inner x.val
    conj_inner_symm := fun x y => inner_conj_symm (𝕜 := ℂ) x.val y.val
    add_left := fun x y z => inner_add_left x.val y.val z.val
    smul_left := fun x y r => inner_smul_left x.val y.val r }

instance instCompleteSpaceLifted [NormedAddCommGroup H] [CompleteSpace H] :
    CompleteSpace (Lifted.{u} H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun s hs => ?_
  have hs' : CauchySeq (fun n => (s n).val) := Metric.cauchySeq_iff.2 fun ε hε =>
    Metric.cauchySeq_iff.1 hs ε hε
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hs'
  exact ⟨⟨x⟩, Metric.tendsto_atTop.2 fun ε hε => Metric.tendsto_atTop.1 hx ε hε⟩

/-- Canonical linear isometry equivalence `Lifted.{u} H ≃ₗᵢ[ℂ] H`. -/
noncomputable def liftedEquiv (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Lifted.{u} H ≃ₗᵢ[ℂ] H where
  toFun := Lifted.val
  invFun := Lifted.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

end LiftedInstances

/-! ### Downgrade of `stmt_wf_Aprime` from universe `u` to universe `0` -/

theorem stmt_wf_Aprime_zero_of_univ (hAp : stmt_wf_Aprime.{u}) : stmt_wf_Aprime.{0} := by
  intro K _ _ _ T_Y c' B u v β m ψ φ hc'ne htr hB1 hβ0 hβ1 htv hdtv A hdec1 hdec2 hdec3
    G hG hG_inf hG_dense
  let e : Lifted.{u} K ≃ₗᵢ[ℂ] K := liftedEquiv K
  let eL : Lifted.{u} K →L[ℂ] K := e.toContinuousLinearEquiv.toContinuousLinearMap
  let eR : K →L[ℂ] Lifted.{u} K := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T_Y' : Lifted.{u} K →L[ℂ] Lifted.{u} K := eR ∘L T_Y ∘L eL
  let c'' : Lifted.{u} K := e.symm c'
  have hpow : ∀ k : ℕ, T_Y' ^ k = eR ∘L (T_Y ^ k) ∘L eL := fun k => by
    induction k with
    | zero =>
      refine ContinuousLinearMap.ext fun x => ?_
      change x = e.symm (e x)
      exact (e.symm_apply_apply x).symm
    | succ k ih =>
      refine ContinuousLinearMap.ext fun x => ?_
      rw [pow_succ', pow_succ']
      change T_Y' ((T_Y' ^ k) x) = e.symm (T_Y ((T_Y ^ k) (e x)))
      rw [ih]
      change e.symm (T_Y (e (e.symm ((T_Y ^ k) (e x))))) = e.symm (T_Y ((T_Y ^ k) (e x)))
      rw [LinearIsometryEquiv.apply_symm_apply]
  have hnorm_pow : ∀ k : ℕ, ‖T_Y' ^ k‖ = ‖T_Y ^ k‖ := fun k => by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T_Y ^ k)) fun x => ?_
      rw [hpow k]
      change ‖e.symm ((T_Y ^ k) (e x))‖ ≤ ‖T_Y ^ k‖ * ‖x‖
      rw [e.symm.norm_map]
      exact ((T_Y ^ k).le_opNorm (e x)).trans (by rw [e.norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T_Y' ^ k)) fun x => ?_
      have h1 := (T_Y' ^ k).le_opNorm (e.symm x)
      have h2 : (T_Y' ^ k) (e.symm x) = e.symm ((T_Y ^ k) x) := by
        rw [hpow k]
        change e.symm ((T_Y ^ k) (e (e.symm x))) = _
        rw [LinearIsometryEquiv.apply_symm_apply]
      rw [h2, e.symm.norm_map, e.symm.norm_map] at h1
      exact h1
  let Φ : WithLp 2 (Lifted.{u} K × ell2) ≃ₗᵢ[ℂ] WithLp 2 (K × ell2) :=
    { toFun := fun z => WithLp.toLp 2 (e z.fst, z.snd)
      invFun := fun w => WithLp.toLp 2 (e.symm w.fst, w.snd)
      left_inv := fun z => GraphCrit.ext_fst_snd (e.symm_apply_apply z.fst) rfl
      right_inv := fun w => GraphCrit.ext_fst_snd (e.apply_symm_apply w.fst) rfl
      map_add' := fun z w => GraphCrit.ext_fst_snd (map_add e _ _) rfl
      map_smul' := fun c z => GraphCrit.ext_fst_snd (map_smul e _ _) rfl
      norm_map' := fun z => by
        have hsq : ‖WithLp.toLp 2 (e z.fst, z.snd)‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
            WithLp.toLp_fst, e.norm_map]
          rfl
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq }
  let G' : Submodule ℂ (WithLp 2 (Lifted.{u} K × ell2)) := G.comap Φ.toLinearMap
  have hG'_mem : G' ∈ Lat (blockOp T_Y' (rankOneCLM c'' v) A) := by
    refine ⟨hG.1.preimage Φ.continuous, fun z hz => ?_⟩
    have hcomm : Φ (blockOp T_Y' (rankOneCLM c'' v) A z) =
        blockOp T_Y (rankOneCLM c' v) A (Φ z) := by
      refine GraphCrit.ext_fst_snd ?_ rfl
      change e (T_Y' z.fst + ⟪v, z.snd⟫_ℂ • e.symm c') = T_Y (e z.fst) + ⟪v, z.snd⟫_ℂ • c'
      rw [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]
      change e (e.symm (T_Y (e z.fst))) + _ = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    change Φ (blockOp T_Y' (rankOneCLM c'' v) A z) ∈ G
    rw [hcomm]
    exact hG.2 (Φ z) hz
  have hG'_inf : G' ⊓ firstSummand = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    have h1 : Φ z ∈ G ⊓ firstSummand :=
      ⟨hz.1, GraphCrit.mem_firstSummand.2 (GraphCrit.mem_firstSummand.1 hz.2)⟩
    rw [hG_inf, Submodule.mem_bot] at h1
    exact Φ.injective (h1.trans (map_zero Φ).symm)
  have hG'_dense : (G'.map (WithLp.sndₗ 2 ℂ (Lifted.{u} K) ell2)).topologicalClosure = ⊤ := by
    have hmap : G'.map (WithLp.sndₗ 2 ℂ (Lifted.{u} K) ell2) =
        G.map (WithLp.sndₗ 2 ℂ K ell2) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨Φ z, hz, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨Φ.symm w, ?_, rfl⟩
        change Φ (Φ.symm w) ∈ G
        rwa [LinearIsometryEquiv.apply_symm_apply]
    rw [hmap, hG_dense]
  have hc''ne : c'' ≠ 0 := fun h => hc'ne (e.symm.map_eq_zero_iff.1 h)
  exact hAp T_Y' c'' B u v β m ψ φ hc''ne htr hB1 hβ0 hβ1 htv hdtv
    (by simpa only [hnorm_pow] using hdec1)
    (by simpa only [hnorm_pow] using hdec2)
    (by simpa only [hnorm_pow] using hdec3)
    G' hG'_mem hG'_inf hG'_dense

/-! ### Downgrade of `stmt_realizesCountable_adjoint` from universe `u` to universe `0` -/

theorem realizesCountable_of_linearIsometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {P : Type*} [PartialOrder P] (e : H₁ ≃ₗᵢ[ℂ] H₂)
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} (hT : ∀ x, e (T₁ x) = T₂ (e x))
    {K₁ : P → Submodule ℂ H₁} {K₂ : P → Submodule ℂ H₂}
    (hK : ∀ p, K₁ p = (K₂ p).comap e.toLinearMap)
    (hR : RealizesCountable T₂ K₂) : RealizesCountable T₁ K₁ := by
  obtain ⟨hne, hcl, horth, htop, hlat⟩ := hR
  have hcl_sum : ∀ S : Set P, closedSumSub K₁ S = (closedSumSub K₂ S).comap e.toLinearMap := fun S => by
    have hsup : (⨆ p ∈ S, K₁ p) = (⨆ p ∈ S, K₂ p).comap e.toLinearMap := by
      apply le_antisymm
      · refine iSup₂_le fun p hp => ?_
        rw [hK p]
        exact Submodule.comap_mono (le_iSup₂ (f := fun r (_ : r ∈ S) => K₂ r) p hp)
      · intro x hx
        have h1 : e x ∈ ⨆ p ∈ S, K₂ p := hx
        have h2 : (⨆ p ∈ S, K₂ p) ≤ (⨆ p ∈ S, K₁ p).map e.toLinearMap :=
          iSup₂_le fun p hp => fun y hy => ⟨e.symm y,
            (le_iSup₂ (f := fun r (_ : r ∈ S) => K₁ r) p hp)
              (by rw [hK p]; change e (e.symm y) ∈ K₂ p; rwa [LinearIsometryEquiv.apply_symm_apply]),
            LinearIsometryEquiv.apply_symm_apply e y⟩
        obtain ⟨z, hz, hzx⟩ := h2 h1
        exact e.injective hzx ▸ hz
    apply SetLike.ext
    intro x
    change x ∈ closure ((⨆ p ∈ S, K₁ p : Submodule ℂ H₁) : Set H₁) ↔
      e x ∈ closure ((⨆ p ∈ S, K₂ p : Submodule ℂ H₂) : Set H₂)
    rw [hsup]
    have hpre : ((Submodule.comap e.toLinearMap (⨆ p ∈ S, K₂ p) : Submodule ℂ H₁) : Set H₁) =
        e.toHomeomorph ⁻¹' ((⨆ p ∈ S, K₂ p : Submodule ℂ H₂) : Set H₂) := rfl
    rw [hpre, ← e.toHomeomorph.preimage_closure]
    rfl
  refine ⟨fun p hbot => hne p ?_, fun p => ?_, fun p q hpq x hx y hy => ?_, ?_, ?_⟩
  · refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    have h1 : e.symm y ∈ K₁ p := by
      rw [hK p]; change e (e.symm y) ∈ K₂ p; rwa [LinearIsometryEquiv.apply_symm_apply]
    rw [hbot, Submodule.mem_bot] at h1
    exact e.symm.map_eq_zero_iff.1 h1
  · rw [hK p]; exact (hcl p).preimage e.continuous
  · rw [hK p] at hx; rw [hK q] at hy
    rw [← e.inner_map_map y x]
    exact horth hpq hx (e y) hy
  · have h := hcl_sum Set.univ
    have h1 : closedSumSub K₁ Set.univ = (⨆ p, K₁ p).topologicalClosure := by
      simp [closedSumSub]
    have h2 : closedSumSub K₂ Set.univ = (⨆ p, K₂ p).topologicalClosure := by
      simp [closedSumSub]
    rw [← h1, h, h2, htop]
    exact Submodule.comap_top _
  · ext M
    constructor
    · intro hM
      have hMe : M.map e.toLinearMap ∈ Lat T₂ := by
        refine ⟨?_, fun y hy => ?_⟩
        · have heq : ((M.map e.toLinearMap : Submodule ℂ H₂) : Set H₂) = e.symm ⁻¹' (M : Set H₁) := by
            ext y
            constructor
            · rintro ⟨x, hx, rfl⟩; change e.symm (e x) ∈ M; rwa [e.symm_apply_apply]
            · intro hy; exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
          rw [heq]; exact hM.1.preimage e.symm.continuous
        · rcases hy with ⟨x, hx, rfl⟩
          exact ⟨T₁ x, hM.2 x hx, hT x⟩
      rw [hlat] at hMe
      obtain ⟨S, hS, hMeq⟩ := hMe
      refine ⟨S, hS, ?_⟩
      rw [hcl_sum S, ← hMeq]
      ext x
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hyx⟩; exact e.injective hyx ▸ hy
    · rintro ⟨S, hS, rfl⟩
      have hS_lat : closedSumSub K₂ S ∈ Lat T₂ := by rw [hlat]; exact ⟨S, hS, rfl⟩
      rw [hcl_sum S]
      refine ⟨hS_lat.1.preimage e.continuous, fun x hx => ?_⟩
      change e (T₁ x) ∈ closedSumSub K₂ S
      rw [hT x]
      exact hS_lat.2 (e x) hx

theorem stmt_realizesCountable_adjoint_zero_of_univ
    (hAdj : stmt_realizesCountable_adjoint.{u}) : stmt_realizesCountable_adjoint.{0} := by
  intro H _ _ _ P _ T K hR
  let e : Lifted.{u} H ≃ₗᵢ[ℂ] H := liftedEquiv H
  let eL : Lifted.{u} H →L[ℂ] H := e.toContinuousLinearEquiv.toContinuousLinearMap
  let eR : H →L[ℂ] Lifted.{u} H := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T' : Lifted.{u} H →L[ℂ] Lifted.{u} H := eR ∘L T ∘L eL
  let K' : P → Submodule ℂ (Lifted.{u} H) := fun p => (K p).comap e.toLinearMap
  have hT_int : ∀ x, e (T' x) = T (e x) := fun x => by
    change e (e.symm (T (e x))) = T (e x)
    exact LinearIsometryEquiv.apply_symm_apply e _
  have hR' : RealizesCountable T' K' :=
    realizesCountable_of_linearIsometryEquiv e hT_int (fun _ => rfl) hR
  have hR'_adj := hAdj P T' K' hR'
  have hT_adj : ∀ y, e.symm (ContinuousLinearMap.adjoint T y) =
      ContinuousLinearMap.adjoint T' (e.symm y) := fun y => by
    refine ext_inner_right ℂ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← e.inner_map_map,
      LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left, ← hT_int x,
      ← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  refine realizesCountable_of_linearIsometryEquiv e.symm hT_adj (fun p => ?_) hR'_adj
  ext y
  change y ∈ K (OrderDual.ofDual p) ↔ e (e.symm y) ∈ K (OrderDual.ofDual p)
  rw [LinearIsometryEquiv.apply_symm_apply]

end WFThmFProof

end ISP
