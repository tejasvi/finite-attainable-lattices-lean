import ISP.SpecNonQn
import ISP.FunctorIIIA
import ISP.WFNec
import ISP.ThmD

/-!
# `prop:nonqn`(iii): general tools

* A realization gives the lattice isomorphism of `𝒪(Q)` with gaps `K_x` (`attains_of_realizes`).
* Passing to the adjoint reverses the poset: a realization of `P` by `T` is a realization of `Pᵒᵈ` by `T^*` with the
  same blocks (`realizes_adjoint`, from `(K_S)^⊥ = K_{Sᶜ}`), and a lattice isomorphism of `𝒪(Pᵒᵈ)` onto `Lat T` with gap
  dimensions `δ` gives one of `𝒪(P)` onto `Lat T^*`, `S ↦ M_{Sᶜ}^⊥` (`attains_of_attains_dual`), since
  `Lat T^* = {N^⊥ : N ∈ Lat T}` and `M^⊥ ⊖ N^⊥ = N ⊖ M` for closed `M ⊆ N`.
* Unitary conjugation preserves transitivity and the spectrum (`isTransitive_conjOp`, `spectrum_conjOp`).
* A point `μ` of the spectrum of an operator without eigenvalues on a Hilbert space gives `x ∉ ran(μ − B)`
  (`exists_not_mem_range`).
-/

namespace ISP

open scoped InnerProductSpace

namespace NonQnV

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Realizations and lattice isomorphisms -/

theorem attains_of_realizes {Q : Type} [PartialOrder Q] {δ : Q → ℕ∞} (h : RealizesGapsL2 Q δ) :
    AttainsGapsL2 Q δ := by
  obtain ⟨T, K, hR, hdim⟩ := h
  refine ⟨T, sumSub K, DistG1.isDownsetIso_of_realizes hR, fun x S _ hx _ => ?_⟩
  rw [DistG1.sumSub_insert_inf_perp K hR.2.2.1 hx]
  exact hdim x

/-- `(K_S)^⊥ = K_{Sᶜ}` for pairwise orthogonal `K_x` with `⨆ K_x = H`. -/
theorem orth_sumSub {P : Type*} (K : P → Submodule ℂ H) (hO : Pairwise fun a b => K a ⟂ K b)
    (htop : (⨆ x, K x) = ⊤) (S : Set P) : (sumSub K S)ᗮ = sumSub K Sᶜ := by
  have hle : sumSub K Sᶜ ≤ (sumSub K S)ᗮ := iSup₂_le fun p hp => DistG1.isOrtho_sumSub K hO hp
  refine le_antisymm (fun z hz => ?_) hle
  have hsup : (⨆ x, K x) ≤ sumSub K S ⊔ sumSub K Sᶜ := iSup_le fun x => by
    by_cases hx : x ∈ S
    · exact (le_iSup₂ (f := fun r (_ : r ∈ S) => K r) x hx).trans le_sup_left
    · exact (le_iSup₂ (f := fun r (_ : r ∈ Sᶜ) => K r) x hx).trans le_sup_right
  rw [htop] at hsup
  have hz' : z ∈ sumSub K S ⊔ sumSub K Sᶜ := hsup Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz'
  have ha' : a ∈ (sumSub K S)ᗮ := by
    have h := (sumSub K S)ᗮ.sub_mem hz (hle hb)
    rwa [add_sub_cancel_right] at h
  have ha0 : a = 0 := inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal ha ha')
  rw [ha0, zero_add]
  exact hb

variable [CompleteSpace H]

/-- The adjoint of a realization of `P` realizes `Pᵒᵈ` with the same blocks. -/
theorem realizes_adjoint {P : Type*} [PartialOrder P] {T : H →L[ℂ] H} {K : P → Submodule ℂ H}
    (hR : Realizes T K) : Realizes (ContinuousLinearMap.adjoint T) (fun x : Pᵒᵈ => K (OrderDual.ofDual x)) := by
  obtain ⟨hne, hcl, hO, htop, hLat⟩ := hR
  refine ⟨fun x => hne _, fun x => hcl _, fun x y hxy => hO fun h => hxy (congrArg OrderDual.toDual h), ?_, ?_⟩
  · rw [← htop]
    exact OrderDual.ofDual.surjective.iSup_comp K
  · ext N
    rw [WFNecProof.mem_lat_adjoint_iff]
    constructor
    · rintro ⟨N₀, hN₀, rfl⟩
      rw [hLat] at hN₀
      obtain ⟨S, hS, rfl⟩ := hN₀
      exact ⟨OrderDual.ofDual ⁻¹' Sᶜ, WFNecProof.isLowerSet_dual_compl hS, orth_sumSub K hO htop S⟩
    · rintro ⟨S', hS', rfl⟩
      have hS := WFNecProof.isLowerSet_of_dual_compl hS'
      refine ⟨sumSub K (OrderDual.toDual ⁻¹' S')ᶜ, by rw [hLat]; exact ⟨_, hS, rfl⟩, ?_⟩
      rw [orth_sumSub K hO htop, compl_compl]
      rfl

theorem orth_le_orth_iff {A B : Submodule ℂ H} (hA : IsClosed (A : Set H)) (hB : IsClosed (B : Set H)) :
    Aᗮ ≤ Bᗮ ↔ B ≤ A := by
  have : CompleteSpace A := hA.completeSpace_coe
  have : CompleteSpace B := hB.completeSpace_coe
  constructor
  · intro h
    have h2 := Submodule.orthogonal_le h
    rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h2
  · exact Submodule.orthogonal_le

omit [CompleteSpace H] in
theorem insert_dual_compl {P : Type*} {x : P} {S : Set P} (hx : x ∉ S) :
    insert (OrderDual.toDual x) (OrderDual.ofDual ⁻¹' (insert x S)ᶜ) = (OrderDual.ofDual ⁻¹' Sᶜ : Set Pᵒᵈ) := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_preimage, Set.mem_compl_iff]
  constructor
  · rintro (rfl | h)
    · exact hx
    · exact fun hy => h (Or.inr hy)
  · intro hy
    by_cases h : y = OrderDual.toDual x
    · exact Or.inl h
    · refine Or.inr fun h' => ?_
      rcases h' with h' | h'
      · exact h (congrArg OrderDual.toDual h')
      · exact hy h'

/-- A lattice isomorphism of `𝒪(Pᵒᵈ)` onto `Lat T` with gap dimensions `δ` gives one of `𝒪(P)` onto `Lat T^*`. -/
theorem attains_of_attains_dual {P : Type} [PartialOrder P] {δ : P → ℕ∞}
    (h : AttainsGapsL2 Pᵒᵈ (δ ∘ OrderDual.ofDual)) : AttainsGapsL2 P δ := by
  obtain ⟨T, M, hiso, hgap⟩ := h
  have hcl : ∀ X : Set Pᵒᵈ, IsLowerSet X → IsClosed (M X : Set ell2) := fun X hX => (hiso.1 X hX).1
  refine ⟨ContinuousLinearMap.adjoint T, fun S => (M (OrderDual.ofDual ⁻¹' Sᶜ))ᗮ, ⟨fun S hS => ?_,
    fun N hN => ?_, fun S S' hS hS' => ?_⟩, fun x S hS hx hins => ?_⟩
  · exact (WFNecProof.mem_lat_adjoint_iff _ _).2 ⟨_, hiso.1 _ (WFNecProof.isLowerSet_dual_compl hS), rfl⟩
  · obtain ⟨N₀, hN₀, rfl⟩ := (WFNecProof.mem_lat_adjoint_iff _ _).1 hN
    obtain ⟨S', hS', rfl⟩ := hiso.2.1 N₀ hN₀
    refine ⟨(OrderDual.toDual ⁻¹' S')ᶜ, WFNecProof.isLowerSet_of_dual_compl hS', ?_⟩
    simp only [compl_compl]
    rfl
  · have h1 := WFNecProof.isLowerSet_dual_compl hS
    have h2 := WFNecProof.isLowerSet_dual_compl hS'
    rw [orth_le_orth_iff (hcl _ h1) (hcl _ h2), ← hiso.2.2 _ _ h2 h1]
    show S ⊆ S' ↔ S'ᶜ ⊆ Sᶜ
    exact Set.compl_subset_compl.symm
  · have hR := WFNecProof.isLowerSet_dual_compl hins
    have hx' : OrderDual.toDual x ∉ (OrderDual.ofDual ⁻¹' (insert x S)ᶜ : Set Pᵒᵈ) :=
      fun h => h (Set.mem_insert x S)
    have heq := insert_dual_compl (P := P) hx
    have hins' : IsLowerSet (insert (OrderDual.toDual x) (OrderDual.ofDual ⁻¹' (insert x S)ᶜ)) := by
      rw [heq]
      exact WFNecProof.isLowerSet_dual_compl hS
    have hg := hgap _ _ hR hx' hins'
    rw [heq] at hg
    have : CompleteSpace (M (OrderDual.ofDual ⁻¹' Sᶜ)) :=
      (hcl _ (WFNecProof.isLowerSet_dual_compl hS)).completeSpace_coe
    show HasDim ((M (OrderDual.ofDual ⁻¹' (insert x S)ᶜ))ᗮ ⊓ (M (OrderDual.ofDual ⁻¹' Sᶜ))ᗮᗮ) (δ x)
    rw [Submodule.orthogonal_orthogonal, inf_comm]
    exact hg

/-! ### Unitary conjugation and the spectrum -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [CompleteSpace H] in
theorem isTransitive_conjOp (U : H ≃ₗᵢ[ℂ] F) {B : H →L[ℂ] H} (hB : IsTransitive B) :
    IsTransitive (DistG1.conjOp U B) := by
  have hbot : DistG1.mapSub U ⊥ = ⊥ := Submodule.map_bot _
  have htop : DistG1.mapSub U ⊤ = ⊤ := eq_top_iff.2 fun y _ => (DistG1.mem_mapSub U ⊤).2 Submodule.mem_top
  ext N
  rw [DistG1.mem_Lat_conjOp, hB]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left
      rw [← DistG1.mapSub_mapSub_symm U N, h, hbot]
    · right
      rw [← DistG1.mapSub_mapSub_symm U N, h, htop]
  · rintro (rfl | rfl)
    · left
      exact Submodule.map_bot _
    · right
      exact eq_top_iff.2 fun y _ => (DistG1.mem_mapSub U.symm ⊤).2 Submodule.mem_top

omit [CompleteSpace H] in
theorem spectrum_conjOp (U : H ≃ₗᵢ[ℂ] F) (B : H →L[ℂ] H) :
    spectrum ℂ (DistG1.conjOp U B) = spectrum ℂ B :=
  AlgEquiv.spectrum_eq (DistG1.conjAlgEquiv U) B

theorem isUnit_of_bijective (f : H →L[ℂ] H) (hinj : Function.Injective f) (hsurj : Function.Surjective f) :
    IsUnit f := by
  let e := ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj)
  have he : ∀ x, e x = f x := fun x => by
    rw [ContinuousLinearEquiv.coeFn_ofBijective]
  refine ⟨⟨f, e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · ext x
    show f (e.symm x) = x
    rw [← he]
    exact e.apply_symm_apply x
  · ext x
    show e.symm (f x) = x
    rw [← he]
    exact e.symm_apply_apply x

/-- For `μ` in the spectrum of an operator without eigenvalues, `μ − B` is not surjective. -/
theorem exists_not_mem_range {B : H →L[ℂ] H} (hno : ∀ (μ : ℂ) (x : H), B x = μ • x → x = 0) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ B) : ∃ x : H, ∀ y, (algebraMap ℂ (H →L[ℂ] H) μ - B) y ≠ x := by
  by_contra hcon
  push Not at hcon
  apply spectrum.mem_iff.1 hμ
  refine isUnit_of_bijective _ (fun y z hyz => ?_) fun x => ?_
  · have h0 : (algebraMap ℂ (H →L[ℂ] H) μ - B) (y - z) = 0 := by rw [map_sub, hyz, sub_self]
    have h1 : (algebraMap ℂ (H →L[ℂ] H) μ - B) (y - z) = μ • (y - z) - B (y - z) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h1, sub_eq_zero] at h0
    exact sub_eq_zero.1 (hno μ _ h0.symm)
  · exact hcon x

end NonQnV

end ISP
