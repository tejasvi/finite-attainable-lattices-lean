import ISP.DisjointChainReal
import ISP.DisjointChainSplit
import ISP.KClassBase
import ISP.SpecEx

/-!
# The example after Theorem 8.4: `diag(α, β) ⊕ A` realizes the three-element antichain

Let `A` be transitive and quasinilpotent on an infinite-dimensional Hilbert space `H`, and `α ≠ β` nonzero. For
`T = diag(α, β) ⊕ A` and `x = (w, s, z)` in a closed invariant subspace `M`,
`(α^N (α − β))⁻¹ (T^{N+1} x − β T^N x) = (w, 0, (α^N (α − β))⁻¹ (A^{N+1} z − β A^N z)) ∈ M`, and the last
coordinate tends to `0` by Gelfand's formula (`‖A^N‖ ≤ (|α|/2)^N` eventually). Hence `(w, 0, 0) ∈ M` (the Riesz
decomposition), and every `M ∈ Lat T` splits along `ℂ ⊕ (ℂ ⊕ H)`; likewise every invariant subspace of `β ⊕ A`
splits along `ℂ ⊕ H` (`δ = 0`). Since `ℂ` carries only `0, ℂ` and `Lat A = {0, H}`, `T` realizes the antichain
`Unit ⊕ (Unit ⊕ Unit)` through `ℂ ⊕ 0 ⊕ 0`, `0 ⊕ ℂ ⊕ 0`, `0 ⊕ 0 ⊕ H` (`realizes_sumFam_gen`), with gaps
`(1, 1, ∞)`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace ExAnti

section Sum

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- If the invariant subspaces of `T₁ ⊕ T₂` split, `T₁` realizes `Q` and `T₂` realizes `R`, then `T₁ ⊕ T₂`
realizes the disjoint union `Q ⊕ R` through `K_q ⊕ 0` and `0 ⊕ L_r`. -/
theorem realizes_sumFam_gen {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (hsplit : ∀ M ∈ Lat (blockOp T₁ 0 T₂), M = prodSub (interFst M) (interSnd M))
    {Q R : Type*} [PartialOrder Q] [PartialOrder R] {Kq : Q → Submodule ℂ H₁} {Lr : R → Submodule ℂ H₂}
    (hR : Realizes T₁ Kq) (hR' : Realizes T₂ Lr) : Realizes (blockOp T₁ 0 T₂) (sumFam Kq Lr) := by
  obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := hR
  obtain ⟨hR1', hR2', hR3', hR4', hR5'⟩ := hR'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (q | r)
    · exact DisjointChain.prodSub_bot_ne_bot (hR1 q)
    · exact DisjointChain.bot_prodSub_ne_bot (hR1' r)
  · rintro (q | r)
    · exact DisjointChain.isClosed_prodSub (hR2 q) DisjointChain.isClosed_bot_coe
    · exact DisjointChain.isClosed_prodSub DisjointChain.isClosed_bot_coe (hR2' r)
  · intro x y hxy
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    show ⟪u.fst, v.fst⟫_ℂ + ⟪u.snd, v.snd⟫_ℂ = 0
    rcases x with a | r <;> rcases y with b | s
    · have hu' : u.fst ∈ Kq a ∧ u.snd ∈ (⊥ : Submodule ℂ H₂) := hu
      have hv' : v.fst ∈ Kq b ∧ v.snd ∈ (⊥ : Submodule ℂ H₂) := hv
      have hab : a ≠ b := fun e => hxy (congrArg Sum.inl e)
      rw [(Submodule.mem_bot ℂ).mp hu'.2, inner_zero_left, add_zero]
      exact (hR3 hab).inner_eq hu'.1 hv'.1
    · have hu' : u.fst ∈ Kq a ∧ u.snd ∈ (⊥ : Submodule ℂ H₂) := hu
      have hv' : v.fst ∈ (⊥ : Submodule ℂ H₁) ∧ v.snd ∈ Lr s := hv
      rw [(Submodule.mem_bot ℂ).mp hv'.1, (Submodule.mem_bot ℂ).mp hu'.2, inner_zero_right,
        inner_zero_left, add_zero]
    · have hu' : u.fst ∈ (⊥ : Submodule ℂ H₁) ∧ u.snd ∈ Lr r := hu
      have hv' : v.fst ∈ Kq b ∧ v.snd ∈ (⊥ : Submodule ℂ H₂) := hv
      rw [(Submodule.mem_bot ℂ).mp hu'.1, (Submodule.mem_bot ℂ).mp hv'.2, inner_zero_left,
        inner_zero_right, add_zero]
    · have hu' : u.fst ∈ (⊥ : Submodule ℂ H₁) ∧ u.snd ∈ Lr r := hu
      have hv' : v.fst ∈ (⊥ : Submodule ℂ H₁) ∧ v.snd ∈ Lr s := hv
      have hrs : r ≠ s := fun e => hxy (congrArg Sum.inr e)
      rw [(Submodule.mem_bot ℂ).mp hu'.1, inner_zero_left, zero_add]
      exact (hR3' hrs).inner_eq hu'.2 hv'.2
  · have e1 : (⨆ x, sumFam Kq Lr x) = sumSub (sumFam Kq Lr) Set.univ := iSup_univ.symm
    have e2 : sumSub Kq Set.univ = ⊤ := by
      rw [sumSub, iSup_univ]
      exact hR4
    have e3 : sumSub Lr Set.univ = ⊤ := by
      rw [sumSub, iSup_univ]
      exact hR4'
    rw [e1, DisjointChain.sumSub_sumFam, Set.preimage_univ, Set.preimage_univ, e2, e3]
    exact AddTopAux.prodSub_top_top
  · ext M
    constructor
    · intro hM
      have hs := hsplit M hM
      have h1 : interFst M ∈ Lat T₁ := by
        rw [DisjointChain.interFst_eq_comap]
        exact GraphCrit.comap_incl₁_mem_Lat T₁ 0 T₂ hM
      rw [hR5] at h1
      obtain ⟨S₁, hS₁, hS₁eq⟩ := h1
      have h2 : interSnd M ∈ Lat T₂ := by
        rw [DisjointChain.interSnd_eq_comap]
        exact DisjointProof.comap_incl₂_mem_Lat_zero T₁ T₂ hM
      rw [hR5'] at h2
      obtain ⟨S₂, hS₂, hS₂eq⟩ := h2
      refine ⟨{x | Sum.elim (fun q => q ∈ S₁) (fun r => r ∈ S₂) x}, ?_, ?_⟩
      · intro x y hyx hx
        rcases x with a | r <;> rcases y with b | s
        · exact hS₁ (Sum.inl_le_inl_iff.mp hyx) hx
        · exact absurd hyx Sum.not_inr_le_inl
        · exact absurd hyx Sum.not_inl_le_inr
        · exact hS₂ (Sum.inr_le_inr_iff.mp hyx) hx
      · rw [DisjointChain.sumSub_sumFam, hs]
        show prodSub (interFst M) (interSnd M) = prodSub (sumSub Kq S₁) (sumSub Lr S₂)
        rw [← hS₁eq, ← hS₂eq]
    · rintro ⟨S, hS, rfl⟩
      rw [DisjointChain.sumSub_sumFam]
      have hS₁ : IsLowerSet (Sum.inl ⁻¹' S : Set Q) := fun a b hba ha =>
        hS (Sum.inl_le_inl_iff.mpr hba) ha
      have hS₂ : IsLowerSet (Sum.inr ⁻¹' S : Set R) := fun a b hba ha =>
        hS (Sum.inr_le_inr_iff.mpr hba) ha
      refine DisjointProof.prodSub_mem_Lat ?_ ?_
      · rw [hR5]
        exact ⟨_, hS₁, rfl⟩
      · rw [hR5']
        exact ⟨_, hS₂, rfl⟩

end Sum

section Unit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A transitive operator on a nonzero space realizes the one-point poset through the whole space. -/
theorem realizes_unit [Nontrivial E] {B : E →L[ℂ] E} (hB : IsTransitive B) :
    Realizes B (fun _ : Unit => (⊤ : Submodule ℂ E)) := by
  refine ⟨fun _ => top_ne_bot, fun _ => ?_, fun a b h => absurd (Subsingleton.elim a b) h, iSup_const, ?_⟩
  · rw [Submodule.top_coe]
    exact isClosed_univ
  · rw [hB]
    ext M
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨∅, isLowerSet_empty, by simp [sumSub]⟩
      · exact ⟨Set.univ, isLowerSet_univ, by simp [sumSub]⟩
    · rintro ⟨S, -, rfl⟩
      rcases S.eq_empty_or_nonempty with h | ⟨u, hu⟩
      · left
        simp [sumSub, h]
      · right
        have hS : S = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim u x ▸ hu
        simp [sumSub, hS]

end Unit

/-- A scalar operator on `ℂ` is transitive. -/
theorem isTransitive_scalar (γ : ℂ) : IsTransitive (γ • ContinuousLinearMap.id ℂ ℂ) := by
  show Lat (γ • ContinuousLinearMap.id ℂ ℂ) = {⊥, ⊤}
  ext M
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro _
    exact Ideal.eq_bot_or_top M
  · rintro (rfl | rfl)
    · exact GraphCrit.bot_mem_Lat _
    · exact GraphCrit.top_mem_Lat _

theorem scal_pow_apply (γ : ℂ) (k : ℕ) (w : ℂ) : ((γ • ContinuousLinearMap.id ℂ ℂ) ^ k) w = γ ^ k * w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

section Analytic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Gelfand's formula: for quasinilpotent `A`, `γ ≠ 0` and `δ ≠ γ`,
`(γ^N (γ − δ))⁻¹ (A^{N+1} z − δ A^N z) → 0`. -/
theorem err_tendsto (A : H →L[ℂ] H) (hA : spectralRadius ℂ A = 0) {γ δ : ℂ} (hγ : γ ≠ 0) (hγδ : γ ≠ δ)
    (z : H) :
    Tendsto (fun N : ℕ => (γ ^ N * (γ - δ))⁻¹ • ((A ^ (N + 1)) z - δ • (A ^ N) z)) atTop (𝓝 0) := by
  have hγ' : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hγδ' : 0 < ‖γ - δ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hγδ)
  have hev := AddTopAux.norm_pow_le_of_spectralRadius A hA (half_pos hγ')
  have ht : Tendsto (fun N : ℕ => (‖A‖ + ‖δ‖) * ‖z‖ / ‖γ - δ‖ * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
      ((‖A‖ + ‖δ‖) * ‖z‖ / ‖γ - δ‖)
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hev] with N hN
  have h1 : ‖(A ^ (N + 1)) z - δ • (A ^ N) z‖ ≤ (‖A‖ + ‖δ‖) * ‖A ^ N‖ * ‖z‖ := by
    have ha : ‖(A ^ (N + 1)) z‖ ≤ ‖A‖ * (‖A ^ N‖ * ‖z‖) := by
      rw [pow_succ', mul_apply_eq_comp]
      exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((A ^ N).le_opNorm z) (norm_nonneg A))
    have hb : ‖δ • (A ^ N) z‖ ≤ ‖δ‖ * (‖A ^ N‖ * ‖z‖) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((A ^ N).le_opNorm z) (norm_nonneg δ)
    calc ‖(A ^ (N + 1)) z - δ • (A ^ N) z‖ ≤ ‖(A ^ (N + 1)) z‖ + ‖δ • (A ^ N) z‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * (‖A ^ N‖ * ‖z‖) + ‖δ‖ * (‖A ^ N‖ * ‖z‖) := add_le_add ha hb
      _ = (‖A‖ + ‖δ‖) * ‖A ^ N‖ * ‖z‖ := by ring
  have hpos : 0 < ‖γ‖ ^ N * ‖γ - δ‖ := mul_pos (pow_pos hγ' N) hγδ'
  have hγ0 : ‖γ‖ ≠ 0 := hγ'.ne'
  have hγδ0 : ‖γ - δ‖ ≠ 0 := hγδ'.ne'
  rw [norm_smul, norm_inv, norm_mul, norm_pow]
  calc (‖γ‖ ^ N * ‖γ - δ‖)⁻¹ * ‖(A ^ (N + 1)) z - δ • (A ^ N) z‖
      ≤ (‖γ‖ ^ N * ‖γ - δ‖)⁻¹ * ((‖A‖ + ‖δ‖) * (‖γ‖ / 2) ^ N * ‖z‖) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (inv_nonneg.mpr hpos.le)
        have hAδ : 0 ≤ ‖A‖ + ‖δ‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hAδ) (norm_nonneg z)
    _ = (‖A‖ + ‖δ‖) * ‖z‖ / ‖γ - δ‖ * (1 / 2 : ℝ) ^ N := by
        rw [div_pow, one_div_pow]
        field_simp

/-- A closed subspace containing `(x₁, e N)` for every `N`, with `e N → 0`, contains `(x₁, 0)`. -/
theorem fst_mem_of_tendsto {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] {M : Submodule ℂ (WithLp 2 (X × Y))} (hM : IsClosed (M : Set (WithLp 2 (X × Y))))
    (x₁ : X) {e : ℕ → Y} (he : Tendsto e atTop (𝓝 0)) (hv : ∀ N, WithLp.toLp 2 (x₁, e N) ∈ M) :
    WithLp.toLp 2 (x₁, (0 : Y)) ∈ M := by
  have hc : Tendsto (fun N => (GraphCrit.incl₂ : Y →L[ℂ] WithLp 2 (X × Y)) (e N)) atTop (𝓝 0) := by
    have h := ((GraphCrit.incl₂ : Y →L[ℂ] WithLp 2 (X × Y)).continuous.tendsto 0).comp he
    rwa [map_zero] at h
  have h2 := (tendsto_const_nhds (x := WithLp.toLp 2 (x₁, (0 : Y)))).add hc
  rw [add_zero] at h2
  refine hM.mem_of_tendsto h2 (Eventually.of_forall fun N => ?_)
  have heq : WithLp.toLp 2 (x₁, (0 : Y)) + (GraphCrit.incl₂ : Y →L[ℂ] WithLp 2 (X × Y)) (e N) =
      WithLp.toLp 2 (x₁, e N) := by
    apply AddTopAux.ext_fst_snd
    · show x₁ + 0 = x₁
      rw [add_zero]
    · show 0 + e N = e N
      rw [zero_add]
  change WithLp.toLp 2 (x₁, (0 : Y)) + (GraphCrit.incl₂ : Y →L[ℂ] WithLp 2 (X × Y)) (e N) ∈ M
  rw [heq]
  exact hv N

omit [CompleteSpace H] in
/-- `(β ⊕ A)^k (s, z) = (β^k s, A^k z)`. -/
theorem inner_pow_apply (β : ℂ) (A : H →L[ℂ] H) (k : ℕ) (y : WithLp 2 (ℂ × H)) :
    (blockOp (β • ContinuousLinearMap.id ℂ ℂ) 0 A ^ k) y = WithLp.toLp 2 (β ^ k * y.fst, (A ^ k) y.snd) := by
  rw [DisjointProof.blockOp_zero_pow_apply, scal_pow_apply]

omit [CompleteSpace H] in
/-- `T^k (w, s, z) = (α^k w, β^k s, A^k z)` for `T = diag(α, β) ⊕ A`. -/
theorem outer_pow_apply (α β : ℂ) (A : H →L[ℂ] H) (k : ℕ) (x : WithLp 2 (ℂ × WithLp 2 (ℂ × H))) :
    (diagSumOp α β A ^ k) x =
      WithLp.toLp 2 (α ^ k * x.fst, WithLp.toLp 2 (β ^ k * x.snd.fst, (A ^ k) x.snd.snd)) := by
  unfold diagSumOp
  rw [DisjointProof.blockOp_zero_pow_apply, scal_pow_apply, inner_pow_apply]

variable {A : H →L[ℂ] H}

/-- Every closed invariant subspace of `β ⊕ A` (`β ≠ 0`, `A` quasinilpotent) splits along `ℂ ⊕ H`. -/
theorem split_inner (hA : spectralRadius ℂ A = 0) {β : ℂ} (hβ : β ≠ 0) :
    ∀ M ∈ Lat (blockOp (β • ContinuousLinearMap.id ℂ ℂ) 0 A), M = prodSub (interFst M) (interSnd M) := by
  intro M hM
  have hfst : ∀ y ∈ M, WithLp.toLp 2 (y.fst, (0 : H)) ∈ M := by
    intro y hy
    refine fst_mem_of_tendsto hM.1 y.fst (err_tendsto A hA hβ hβ y.snd)
      fun N => ?_
    have h3 := M.smul_mem (β ^ N * (β - 0))⁻¹ (M.sub_mem (DisjointProof.pow_apply_mem_Lat hM hy (N + 1))
      (M.smul_mem (0 : ℂ) (DisjointProof.pow_apply_mem_Lat hM hy N)))
    convert h3 using 1
    rw [inner_pow_apply, inner_pow_apply]
    apply AddTopAux.ext_fst_snd
    · simp only [WithLp.smul_fst, WithLp.toLp_fst, smul_eq_mul, zero_smul, sub_zero]
      field_simp
      ring
    · simp only [WithLp.smul_snd, WithLp.toLp_snd, zero_smul, sub_zero]
  refine DisjointChain.split_of_snd fun z hz => ?_
  rw [DisjointChain.interSnd_eq_comap]
  show (GraphCrit.incl₂ z.snd : WithLp 2 (ℂ × H)) ∈ M
  have e : (GraphCrit.incl₂ z.snd : WithLp 2 (ℂ × H)) = z - WithLp.toLp 2 (z.fst, (0 : H)) := by
    apply AddTopAux.ext_fst_snd
    · show (0 : ℂ) = z.fst - z.fst
      rw [sub_self]
    · show z.snd = z.snd - 0
      rw [sub_zero]
  rw [e]
  exact M.sub_mem hz (hfst z hz)

/-- Every closed invariant subspace of `diag(α, β) ⊕ A` (`α ≠ 0`, `α ≠ β`, `A` quasinilpotent) splits along
`ℂ ⊕ (ℂ ⊕ H)`. -/
theorem split_outer (hA : spectralRadius ℂ A = 0) {α β : ℂ} (hα : α ≠ 0) (hαβ : α ≠ β) :
    ∀ M ∈ Lat (diagSumOp α β A), M = prodSub (interFst M) (interSnd M) := by
  intro M hM
  have hfst : ∀ x ∈ M, WithLp.toLp 2 (x.fst, (0 : WithLp 2 (ℂ × H))) ∈ M := by
    intro x hx
    have he : Tendsto (fun N => (GraphCrit.incl₂ : H →L[ℂ] WithLp 2 (ℂ × H))
        ((α ^ N * (α - β))⁻¹ • ((A ^ (N + 1)) x.snd.snd - β • (A ^ N) x.snd.snd))) atTop (𝓝 0) := by
      have h := ((GraphCrit.incl₂ : H →L[ℂ] WithLp 2 (ℂ × H)).continuous.tendsto 0).comp
        (err_tendsto A hA hα hαβ x.snd.snd)
      rwa [map_zero] at h
    refine fst_mem_of_tendsto hM.1 x.fst he fun N => ?_
    have h3 := M.smul_mem (α ^ N * (α - β))⁻¹ (M.sub_mem (DisjointProof.pow_apply_mem_Lat hM hx (N + 1))
      (M.smul_mem β (DisjointProof.pow_apply_mem_Lat hM hx N)))
    convert h3 using 1
    rw [outer_pow_apply, outer_pow_apply]
    have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
    apply AddTopAux.ext_fst_snd
    · simp only [WithLp.smul_fst, WithLp.sub_fst, WithLp.toLp_fst, smul_eq_mul]
      field_simp
      ring
    · apply AddTopAux.ext_fst_snd
      · simp only [WithLp.smul_snd, WithLp.sub_snd, WithLp.toLp_snd, WithLp.smul_fst, WithLp.sub_fst,
          WithLp.toLp_fst, smul_eq_mul, GraphCrit.incl₂_apply]
        ring
      · simp only [WithLp.smul_snd, WithLp.sub_snd, WithLp.toLp_snd, GraphCrit.incl₂_apply]
  refine DisjointChain.split_of_snd fun z hz => ?_
  rw [DisjointChain.interSnd_eq_comap]
  show (GraphCrit.incl₂ z.snd : WithLp 2 (ℂ × WithLp 2 (ℂ × H))) ∈ M
  have e : (GraphCrit.incl₂ z.snd : WithLp 2 (ℂ × WithLp 2 (ℂ × H))) =
      z - WithLp.toLp 2 (z.fst, (0 : WithLp 2 (ℂ × H))) := by
    apply AddTopAux.ext_fst_snd
    · show (0 : ℂ) = z.fst - z.fst
      rw [sub_self]
    · show z.snd = z.snd - 0
      rw [sub_zero]
  rw [e]
  exact M.sub_mem hz (hfst z hz)

end Analytic

end ExAnti

open ExAnti in
/-- **The example after Theorem 8.4**, general form. -/
theorem ex_antichain : stmt_ex_antichain := by
  intro H _ _ _ A hfd htr hqn α β hα hβ hαβ
  have hnt : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hfd inferInstance
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Realizes (blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 (blockOp (β • ContinuousLinearMap.id ℂ ℂ) 0 A))
      (sumFam (fun _ : Unit => (⊤ : Submodule ℂ ℂ)) (sumFam (fun _ : Unit => (⊤ : Submodule ℂ ℂ))
        (fun _ : Unit => (⊤ : Submodule ℂ H))))
    exact realizes_sumFam_gen (split_outer hqn hα hαβ) (realizes_unit (isTransitive_scalar α))
      (realizes_sumFam_gen (split_inner hqn hβ) (realizes_unit (isTransitive_scalar β)) (realizes_unit htr))
  · show Module.finrank ℂ (prodSub (⊤ : Submodule ℂ ℂ) (⊥ : Submodule ℂ (WithLp 2 (ℂ × H)))) = 1
    rw [KClass.finrank_prodSub_bot_right, finrank_top, Module.finrank_self]
  · show Module.finrank ℂ (prodSub (⊥ : Submodule ℂ ℂ)
      (prodSub (⊤ : Submodule ℂ ℂ) (⊥ : Submodule ℂ H))) = 1
    rw [KClass.finrank_prodSub_bot_left, KClass.finrank_prodSub_bot_right, finrank_top, Module.finrank_self]
  · show ¬ FiniteDimensional ℂ (prodSub (⊥ : Submodule ℂ ℂ)
      (prodSub (⊥ : Submodule ℂ ℂ) (⊤ : Submodule ℂ H)))
    refine KClass.not_finiteDimensional_prodSub_bot_left (KClass.not_finiteDimensional_prodSub_bot_left ?_)
    intro h
    exact hfd (Submodule.topEquiv.finiteDimensional)

end ISP
