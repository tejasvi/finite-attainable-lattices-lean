import ISP.PropL7Lat
import ISP.KConstruction
import ISP.SpecEx

/-!
# The example after Proposition 5.6: `Lat(A ⊕ cA)` for `0 < c ≠ 1`

Let `A` have the properties `IsKBase` on a separable space `H`. For `0 < a < b`, Proposition 5.6
(`prop_disjoint_gen`) with `T₁ = aA` (power bound `‖(aA)^k‖ = a^k ‖A^k‖`, `N = 0`, `C = 1`, `c_* = a`), scale `b`
and `n = 1` splits every closed invariant subspace of `aA ⊕ 𝒥₁(bA)`; identifying `𝒥₁(bA)` with `bA` on `H`
(`PropL7Proof.unpack1`), every closed invariant subspace of `aA ⊕ bA` splits (`split_ab`). For `c > 1` take
`(a, b) = (1, c)`; for `c < 1` take `(a, b) = (c, 1)` and swap the summands (`split_swap`). Since `Lat A = {0, H}`
and `Lat(cA) = Lat A`, `Lat(A ⊕ cA) = {L₁ ⊕ L₂ : L₁, L₂ ∈ {0, H}}` (`lat_desc`). Both `A` and `cA` have spectrum
`{0}` (quasinilpotence and the nonemptiness of the spectrum).
-/

namespace ISP

open scoped InnerProductSpace

namespace ExDisj

open PropL7Proof

section Swap

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- The swap `H₁ ⊕ H₂ → H₂ ⊕ H₁`. -/
noncomputable def swapLp : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₂ × H₁) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₂ H₁).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.snd ℂ H₁ H₂).prod (ContinuousLinearMap.fst ℂ H₁ H₂)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).toContinuousLinearMap

/-- If the closed invariant subspaces of `B₂ ⊕ B₁` split, so do those of `B₁ ⊕ B₂`. -/
theorem split_swap {B₁ : H₁ →L[ℂ] H₁} {B₂ : H₂ →L[ℂ] H₂}
    (h : ∀ M ∈ Lat (blockOp B₂ 0 B₁), M = prodSub (interFst M) (interSnd M)) :
    ∀ M ∈ Lat (blockOp B₁ 0 B₂), M = prodSub (interFst M) (interSnd M) := by
  intro M hM
  have hM' : M.comap (swapLp : WithLp 2 (H₂ × H₁) →L[ℂ] WithLp 2 (H₁ × H₂)).toLinearMap ∈
      Lat (blockOp B₂ 0 B₁) := by
    refine ⟨hM.1.preimage (swapLp : WithLp 2 (H₂ × H₁) →L[ℂ] WithLp 2 (H₁ × H₂)).continuous,
      fun z hz => ?_⟩
    show (swapLp : WithLp 2 (H₂ × H₁) →L[ℂ] WithLp 2 (H₁ × H₂)) (blockOp B₂ 0 B₁ z) ∈ M
    have e : (swapLp : WithLp 2 (H₂ × H₁) →L[ℂ] WithLp 2 (H₁ × H₂)) (blockOp B₂ 0 B₁ z) =
        blockOp B₁ 0 B₂ ((swapLp : WithLp 2 (H₂ × H₁) →L[ℂ] WithLp 2 (H₁ × H₂)) z) := by
      apply GraphCrit.ext_fst_snd
      · change B₁ z.snd = B₁ z.snd + (0 : H₂ →L[ℂ] H₁) z.fst
        rw [zero_apply, add_zero]
      · change B₂ z.fst + (0 : H₁ →L[ℂ] H₂) z.snd = B₂ z.fst
        rw [zero_apply, add_zero]
    rw [e]
    exact hM.2 _ hz
  have hs := h _ hM'
  have hzz : ∀ z : WithLp 2 (H₁ × H₂),
      (swapLp : WithLp 2 (H₂ × H₁) →L[ℂ] WithLp 2 (H₁ × H₂))
        ((swapLp : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₂ × H₁)) z) = z :=
    fun z => GraphCrit.ext_fst_snd rfl rfl
  ext z
  have h1 : z ∈ M ↔ (swapLp : WithLp 2 (H₁ × H₂) →L[ℂ] WithLp 2 (H₂ × H₁)) z ∈
      M.comap (swapLp : WithLp 2 (H₂ × H₁) →L[ℂ] WithLp 2 (H₁ × H₂)).toLinearMap := by
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hzz]
  rw [h1, hs, DisjointProof.mem_prodSub, DisjointProof.mem_prodSub]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h2, h3⟩
    exact ⟨h3, h2⟩

end Swap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For `0 < a < b`, every closed invariant subspace of `aA ⊕ bA` splits (Proposition 5.6 with `n = 1`). -/
theorem split_ab [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H} (hK : IsKBase A)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ M ∈ Lat (blockOp ((a : ℂ) • A) 0 ((b : ℂ) • A)), M = prodSub (interFst M) (interSnd M) := by
  obtain ⟨hinf, htr, hA1, -, m, ξ, ζ, hm, hξ, hζ, hpers, hratio⟩ := hK
  have hgrowth : ∀ k : ℕ, 0 ≤ k →
      ‖((a : ℂ) • A) ^ k‖ ≤ 1 * (k : ℝ) ^ 0 * a ^ k * ∑ s ∈ Finset.range (0 + 1), ‖A ^ (k - s)‖ := by
    intro k _
    rw [DisjointChain.norm_smul_pow ha.le]
    simp
  have hsplit := (prop_disjoint_gen.{0} H H A m ξ ζ ((a : ℂ) • A) 1 a b 0 1 hinf htr hA1 hm hξ hζ hpers
    hratio ha.le hgrowth hab le_rfl).1
  intro M hM
  have hM' : M.comap (unpack1 (H := H)).toLinearMap ∈
      Lat (blockOp ((a : ℂ) • A) 0 (jordanOp ((b : ℂ) • A) 1)) := by
    refine ⟨hM.1.preimage (unpack1 (H := H)).continuous, fun z hz => ?_⟩
    show unpack1 (blockOp ((a : ℂ) • A) 0 (jordanOp ((b : ℂ) • A) 1) z) ∈ M
    rw [unpack1_intertwine]
    exact hM.2 (unpack1 z) hz
  have hMeq' := hsplit _ hM'
  ext z
  have h1 : z ∈ M ↔ pack1 z ∈ M.comap (unpack1 (H := H)).toLinearMap := by
    show z ∈ M ↔ unpack1 (pack1 z) ∈ M
    rw [unpack1_pack1]
  rw [h1, hMeq', DisjointProof.mem_prodSub, DisjointProof.mem_prodSub]
  exact Iff.rfl

/-- If the closed invariant subspaces of `sA ⊕ tA` (`s, t ≠ 0`, `A` transitive) split, they are the `L₁ ⊕ L₂` with
`L₁, L₂ ∈ {0, H}`. -/
theorem lat_desc {A : H →L[ℂ] H} (htr : IsTransitive A) {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hsplit : ∀ M ∈ Lat (blockOp (s • A) 0 (t • A)), M = prodSub (interFst M) (interSnd M)) :
    Lat (blockOp (s • A) 0 (t • A)) =
      {M | ∃ L₁ L₂ : Submodule ℂ H, (L₁ = ⊥ ∨ L₁ = ⊤) ∧ (L₂ = ⊥ ∨ L₂ = ⊤) ∧ M = prodSub L₁ L₂} := by
  have hs' : Lat (s • A) = {⊥, ⊤} := by
    rw [DisjointChain.lat_smul_eq hs]
    exact htr
  have ht' : Lat (t • A) = {⊥, ⊤} := by
    rw [DisjointChain.lat_smul_eq ht]
    exact htr
  ext M
  constructor
  · intro hM
    have h1 : interFst M ∈ Lat (s • A) := by
      rw [DisjointChain.interFst_eq_comap]
      exact GraphCrit.comap_incl₁_mem_Lat _ 0 _ hM
    have h2 : interSnd M ∈ Lat (t • A) := by
      rw [DisjointChain.interSnd_eq_comap]
      exact DisjointProof.comap_incl₂_mem_Lat_zero _ _ hM
    rw [hs'] at h1
    rw [ht'] at h2
    exact ⟨interFst M, interSnd M, h1, h2, hsplit M hM⟩
  · rintro ⟨L₁, L₂, h1, h2, rfl⟩
    refine DisjointProof.prodSub_mem_Lat ?_ ?_
    · rw [hs']
      exact h1
    · rw [ht']
      exact h2

/-- A quasinilpotent operator on a nonzero complete space has spectrum `{0}`. -/
theorem spectrum_eq_zero [CompleteSpace H] [Nontrivial H] {B : H →L[ℂ] H} (hB : spectralRadius ℂ B = 0) :
    spectrum ℂ B = {0} := by
  have hsub : ∀ k ∈ spectrum ℂ B, k = 0 := by
    intro k hk
    have h1 : (‖k‖₊ : ENNReal) ≤ spectralRadius ℂ B :=
      le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ B) => (‖k‖₊ : ENNReal)) k
        (spectrum_subset_quasispectrum ℂ B hk)
    rw [hB, nonpos_iff_eq_zero, ENNReal.coe_eq_zero, nnnorm_eq_zero] at h1
    exact h1
  obtain ⟨k₀, hk₀⟩ := spectrum.nonempty B
  ext k
  rw [Set.mem_singleton_iff]
  constructor
  · exact hsub k
  · rintro rfl
    rw [← hsub k₀ hk₀]
    exact hk₀

end ExDisj

open ExDisj in
/-- **The example after Proposition 5.6**, general form. -/
theorem ex_lat_disjoint : stmt_ex_lat_disjoint := by
  intro H _ _ _ _ A hK c hc hc1
  have hnt : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hK.1 inferInstance
  have hqn : spectralRadius ℂ A = 0 := hK.2.2.2.1
  refine ⟨?_, spectrum_eq_zero hqn, ?_⟩
  · have hsplit : ∀ M ∈ Lat (blockOp ((1 : ℂ) • A) 0 ((c : ℂ) • A)),
        M = prodSub (interFst M) (interSnd M) := by
      rcases lt_or_gt_of_ne hc1 with hlt | hgt
      · have h := split_ab hK hc hlt
        rw [Complex.ofReal_one] at h
        exact split_swap h
      · have h := split_ab hK zero_lt_one hgt
        rw [Complex.ofReal_one] at h
        exact h
    have hL := lat_desc hK.2.1 one_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hsplit
    rw [one_smul] at hL
    exact hL
  · rw [spectrum.smul_eq_smul _ _ (spectrum.nonempty A), spectrum_eq_zero hqn]
    simp

/-- **The example after Proposition 5.6** for the operator of data satisfying (P1)–(P4), (S) and (Q), if it is
transitive: the general form applied on `ℓ²`. -/
theorem ex_lat_disjoint_construction_of (h : stmt_ex_lat_disjoint) : stmt_ex_lat_disjoint_construction := by
  intro c hc hQ htr s hs hs1
  have := ThmABProof.ell2_separableSpace
  exact h ell2 c.A (isKBase_construction c hc hQ htr) s hs hs1

end ISP
