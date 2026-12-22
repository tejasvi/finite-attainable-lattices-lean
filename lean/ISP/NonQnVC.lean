import ISP.NonQnVB
import ISP.Main
import ISP.CorNecAux

/-!
# `prop:nonqn`(iii)

* Sufficiency (`realizes_vee`): `veeOp` realizes `V` with `dim K_a = ∞`, `dim K_p = dim K_q = 1`; a unitary
  `ℓ² ⊕ ℂ ⊕ ℂ ≃ ℓ²` transports it.
* Necessity (`transTwoSpec_of_attains`): let `S ↦ M_S` be a lattice isomorphism of `𝒪(V)` onto `Lat T` with gap
  dimensions `(∞; 1, 1)`. Then `M_∅ = 0`, `0 ⋖ M_{a}` has an infinite-dimensional gap, so `B = T|_{M_{a}}` is
  transitive (Lemma 2.1(b)); the `1`-covers `M_{a} ⋖ M_{a, r}` have eigenvalues `λ_r` with `λ_p ≠ λ_q`
  (Corollary 8.2(e)). If `λ_r ∉ σ(B)`, take `u ≠ 0` in `M_{a,r} ⊖ M_{a}` and `y = (λ_r − B)^{-1}(T u − λ_r u)`; then
  `u + y` is an eigenvector of `T`, and `ℂ (u + y) ∈ Lat T` is neither `0` nor contains `M_{a}`. A unitary
  `M_{a} ≃ ℓ²` transports `B`.
* `V^op` by passing to adjoints (`realizes_adjoint`, `attains_of_attains_dual`).
-/

namespace ISP

open scoped InnerProductSpace

namespace NonQnV

open AddTopAux

/-! ### Sufficiency -/

section Suff

variable {B : ell2 →L[ℂ] ell2} {l₁ l₂ : ℂ} {x₁ x₂ : ell2}

theorem realizes_veeOp (hB : IsTransitive B) (h12 : l₁ ≠ l₂)
    (hx₁ : ∀ g, (algebraMap ℂ (ell2 →L[ℂ] ell2) l₁ - B) g ≠ x₁)
    (hx₂ : ∀ g, (algebraMap ℂ (ell2 →L[ℂ] ell2) l₂ - B) g ≠ x₂) : Realizes (veeOp B l₁ l₂ x₁ x₂) Kv := by
  refine ⟨fun x => ?_, fun x => isClosed_cS _, fun x y hxy => ?_, ?_, ?_⟩
  · have hv : ((default : HilbertBasis ℕ ℂ ell2) 0) ≠ 0 := (default : HilbertBasis ℕ ℂ ell2).orthonormal.ne_zero 0
    cases x
    · refine Submodule.ne_bot_iff _ |>.2 ⟨inl₁ ((default : HilbertBasis ℕ ℂ ell2) 0),
        ⟨fun h => absurd rfl h, fun _ => rfl, fun _ => rfl⟩, fun h => hv ?_⟩
      have := congrArg WithLp.fst h
      exact this
    · refine Submodule.ne_bot_iff _ |>.2 ⟨inr₂ (inl₁ (1 : ℂ)), ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩,
        fun h => (one_ne_zero : (1 : ℂ) ≠ 0) ?_⟩
      have := congrArg (fun z : HV => z.snd.fst) h
      exact this
    · refine Submodule.ne_bot_iff _ |>.2 ⟨inr₂ (inr₂ (1 : ℂ)), ⟨fun _ => rfl, fun _ => rfl, fun h => absurd rfl h⟩,
        fun h => (one_ne_zero : (1 : ℂ) ≠ 0) ?_⟩
      have := congrArg (fun z : HV => z.snd.snd) h
      exact this
  · show Kv x ⟂ Kv y
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    exact inner_cS_eq_zero (Set.disjoint_singleton.2 hxy) hu hv
  · rw [← iSup_univ]
    show sumSub Kv Set.univ = ⊤
    rw [sumSub_Kv]
    exact eq_top_iff.2 fun z _ => ⟨fun h => absurd trivial h, fun h => absurd trivial h, fun h => absurd trivial h⟩
  · ext M
    constructor
    · intro hM
      obtain ⟨S, hS, rfl⟩ := lat_veeOp hB h12 hx₁ hx₂ hM
      exact ⟨S, hS, (sumSub_Kv S).symm⟩
    · rintro ⟨S, hS, rfl⟩
      rw [sumSub_Kv]
      exact cS_mem_Lat hS

theorem Kv_a_eq : Kv Vee.a = (⊤ : Submodule ℂ ell2).map (inl₁ : ell2 →ₗ[ℂ] HV) := by
  ext z
  constructor
  · intro hz
    refine ⟨z.fst, Submodule.mem_top, ext_fst_snd ?_ (ext_fst_snd ?_ ?_)⟩
    · rfl
    · exact (hz.2.1 (by decide)).symm
    · exact (hz.2.2 (by decide)).symm
  · rintro ⟨h, -, rfl⟩
    exact ⟨fun h' => absurd rfl h', fun _ => rfl, fun _ => rfl⟩

theorem Kv_p_eq : Kv Vee.p = (⊤ : Submodule ℂ ℂ).map ((inr₂ : E2 →ₗ[ℂ] HV) ∘ₗ (inl₁ : ℂ →ₗ[ℂ] E2)) := by
  ext z
  constructor
  · intro hz
    refine ⟨z.snd.fst, Submodule.mem_top, ext_fst_snd ?_ (ext_fst_snd ?_ ?_)⟩
    · exact (hz.1 (by decide)).symm
    · rfl
    · exact (hz.2.2 (by decide)).symm
  · rintro ⟨c, -, rfl⟩
    exact ⟨fun _ => rfl, fun h' => absurd rfl h', fun _ => rfl⟩

theorem Kv_q_eq : Kv Vee.q = (⊤ : Submodule ℂ ℂ).map ((inr₂ : E2 →ₗ[ℂ] HV) ∘ₗ (inr₂ : ℂ →ₗ[ℂ] E2)) := by
  ext z
  constructor
  · intro hz
    refine ⟨z.snd.snd, Submodule.mem_top, ext_fst_snd ?_ (ext_fst_snd ?_ ?_)⟩
    · exact (hz.1 (by decide)).symm
    · exact (hz.2.1 (by decide)).symm
    · rfl
  · rintro ⟨c, -, rfl⟩
    exact ⟨fun _ => rfl, fun _ => rfl, fun h' => absurd rfl h'⟩

theorem hasDim_top_C : HasDim (⊤ : Submodule ℂ ℂ) 1 :=
  Or.inr ⟨1, rfl, inferInstance, by rw [finrank_top, Module.finrank_self]⟩

theorem hasDim_Kv (x : Vee) : HasDim (Kv x) (veeDelta x) := by
  cases x
  · rw [Kv_a_eq, FunctorIII.hasDim_map_iff (inl₁ : ell2 →ₗ[ℂ] HV) (fun u v h => congrArg WithLp.fst h)]
    refine Or.inl ⟨rfl, fun h => ThmABProof.ell2_not_finiteDimensional ?_⟩
    exact LinearEquiv.finiteDimensional Submodule.topEquiv
  · rw [Kv_p_eq, FunctorIII.hasDim_map_iff ((inr₂ : E2 →ₗ[ℂ] HV) ∘ₗ (inl₁ : ℂ →ₗ[ℂ] E2))
      (fun u v h => congrArg (fun z : HV => z.snd.fst) h)]
    exact hasDim_top_C
  · rw [Kv_q_eq, FunctorIII.hasDim_map_iff ((inr₂ : E2 →ₗ[ℂ] HV) ∘ₗ (inr₂ : ℂ →ₗ[ℂ] E2))
      (fun u v h => congrArg (fun z : HV => z.snd.snd) h)]
    exact hasDim_top_C

end Suff

theorem separable_E2 : TopologicalSpace.SeparableSpace E2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm.surjective.denseRange.separableSpace
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm.continuous

theorem separable_HV : TopologicalSpace.SeparableSpace HV := by
  have := ThmABProof.ell2_separableSpace
  have := separable_E2
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ ell2 E2).symm.surjective.denseRange.separableSpace
    (WithLp.prodContinuousLinearEquiv 2 ℂ ell2 E2).symm.continuous

/-- **Sufficiency**: a transitive `B` on `ℓ²` with two spectral points gives a realization of `V`. -/
theorem realizes_vee (h : TransTwoSpec) : RealizesGapsL2 Vee veeDelta := by
  obtain ⟨B, hB, μ₁, h1, μ₂, h2, hne⟩ := h
  have hno : ∀ (μ : ℂ) (x : ell2), B x = μ • x → x = 0 :=
    (lem_gaps_a ell2 B hB ThmABProof.two_le_rank_ell2).2.2.1
  obtain ⟨x₁, hx₁⟩ := exists_not_mem_range hno h1
  obtain ⟨x₂, hx₂⟩ := exists_not_mem_range hno h2
  have hR := realizes_veeOp hB hne hx₁ hx₂
  have := separable_HV
  have hinf : ¬ FiniteDimensional ℂ HV := fun hfin => by
    rcases hasDim_Kv Vee.a with ⟨-, h⟩ | ⟨n, hn, -⟩
    · exact h inferInstance
    · exact ENat.top_ne_natCast n hn
  obtain ⟨U⟩ := FunctorIII.exists_unitary_ell2 HV hinf
  exact ⟨DistG1.conjOp U (veeOp B μ₁ μ₂ x₁ x₂), fun x => DistG1.mapSub U (Kv x), DistG1.realizes_conjOp U hR,
    fun x => (FunctorIII.hasDim_mapSub_iff U _ _).2 (hasDim_Kv x)⟩

/-! ### Necessity -/

theorem isLowerSet_a : IsLowerSet ({Vee.a} : Set Vee) := fun y x hxy hy => by
  rw [Set.mem_singleton_iff] at hy ⊢
  subst hy
  rcases vee_le_iff.1 hxy with h | h <;> exact h

theorem isLowerSet_ins {r : Vee} : IsLowerSet (insert r ({Vee.a} : Set Vee)) := fun y x hxy hy => by
  rcases vee_le_iff.1 hxy with rfl | rfl
  · exact Set.mem_insert_of_mem _ rfl
  · exact hy

/-- If `μ ∉ σ(B)`, then `μ y − B y = x` is solvable. -/
theorem exists_solve {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {B : E →L[ℂ] E}
    {μ : ℂ} (h : μ ∉ spectrum ℂ B) (x : E) : ∃ y : E, μ • y - B y = x := by
  rw [spectrum.mem_iff, not_not] at h
  refine ⟨((h.unit⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) x, ?_⟩
  have h1 := congrArg (fun f : E →L[ℂ] E => f x) h.mul_val_inv
  have h2 : ∀ z : E, (algebraMap ℂ (E →L[ℂ] E) μ - B) z = μ • z - B z := fun z => by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  rw [← h2]
  exact h1

theorem veeDelta_eq_one {r : Vee} (hr : r ≠ Vee.a) : veeDelta r = 1 := by
  cases r
  · exact absurd rfl hr
  · rfl
  · rfl

/-- **Necessity**: a lattice isomorphism of `𝒪(V)` onto `Lat T` with gap dimensions `(∞; 1, 1)` gives a transitive
operator on `ℓ²` with two spectral points. -/
theorem transTwoSpec_of_attains (h : AttainsGapsL2 Vee veeDelta) : TransTwoSpec := by
  obtain ⟨T, M, hiso, hgap⟩ := h
  have hle := hiso.2.2
  have hbotL : (⊥ : Submodule ℂ ell2) ∈ Lat T :=
    ⟨by rw [Submodule.bot_coe]; exact isClosed_singleton, fun x hx => by
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]⟩
  -- `M ∅ = 0`
  have hbot : M ∅ = ⊥ := by
    obtain ⟨S, hS, hS0⟩ := hiso.2.1 ⊥ hbotL
    have h1 := (hle ∅ S isLowerSet_empty hS).1 (Set.empty_subset S)
    rw [hS0] at h1
    exact le_bot_iff.1 h1
  have hins0 : (insert Vee.a ∅ : Set Vee) = {Vee.a} := Set.ext fun x => by simp
  -- the gap `M_{a} ⊖ 0` and `B = T|_{M_{a}}`
  let A : Submodule ℂ ell2 := M {Vee.a} ⊓ (M ∅)ᗮ
  have hAeq : ∀ x, x ∈ A ↔ x ∈ M {Vee.a} := fun x => by
    show x ∈ M {Vee.a} ⊓ (M ∅)ᗮ ↔ _
    rw [hbot, Submodule.bot_orthogonal_eq_top, inf_top_eq]
  have hdA : HasDim A ⊤ := by
    have h1 := hgap Vee.a ∅ isLowerSet_empty (Set.notMem_empty _) (by rw [hins0]; exact isLowerSet_a)
    rw [hins0] at h1
    exact h1
  have hAinf : ¬ FiniteDimensional ℂ A := by
    rcases hdA with ⟨-, h⟩ | ⟨n, hn, -⟩
    · exact h
    · exact absurd hn (ENat.top_ne_natCast n)
  have hcov0 : IsCoverIn T (M ∅) (M {Vee.a}) := by
    refine ⟨hiso.1 _ isLowerSet_empty, hiso.1 _ isLowerSet_a,
      lt_of_le_of_ne ((hle _ _ isLowerSet_empty isLowerSet_a).1 (Set.empty_subset _)) fun h => ?_,
      fun L hL h1 h2 => ?_⟩
    · have := (hle _ _ isLowerSet_a isLowerSet_empty).2 h.ge
      exact Set.notMem_empty Vee.a (this rfl)
    · obtain ⟨S, hS, rfl⟩ := hiso.2.1 L hL
      rcases Set.subset_singleton_iff_eq.1 ((hle _ _ hS isLowerSet_a).2 h2) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have : CompleteSpace A :=
    ((hiso.1 _ isLowerSet_a).1.inter (Submodule.isClosed_orthogonal (M ∅))).completeSpace_coe
  have hBt : IsTransitive (compression T A) := (lem_gaps_b ell2 T (M ∅) (M {Vee.a}) hcov0).1
  -- the `1`-covers `M_{a} ⋖ M_{a, r}`
  have hcovr : ∀ r : Vee, r ≠ Vee.a → IsDimOneCover T (M {Vee.a}) (M (insert r {Vee.a})) := by
    intro r hr
    have hrA : r ∉ ({Vee.a} : Set Vee) := fun h => hr (Set.mem_singleton_iff.1 h)
    refine ⟨⟨hiso.1 _ isLowerSet_a, hiso.1 _ isLowerSet_ins,
      lt_of_le_of_ne ((hle _ _ isLowerSet_a isLowerSet_ins).1 (Set.subset_insert _ _)) fun h => ?_,
      fun L hL h1 h2 => ?_⟩, ?_⟩
    · have := (hle _ _ isLowerSet_ins isLowerSet_a).2 h.ge
      exact hrA (this (Set.mem_insert r _))
    · obtain ⟨S, hS, rfl⟩ := hiso.2.1 L hL
      have hS1 := (hle _ _ isLowerSet_a hS).2 h1
      have hS2 := (hle _ _ hS isLowerSet_ins).2 h2
      by_cases hrS : r ∈ S
      · right
        congr 1
        exact Set.Subset.antisymm hS2 (Set.insert_subset hrS hS1)
      · left
        congr 1
        refine Set.Subset.antisymm (fun x hx => ?_) hS1
        rcases hS2 hx with rfl | hx'
        · exact absurd hx hrS
        · exact hx'
    · have hg := hgap r {Vee.a} isLowerSet_a hrA isLowerSet_ins
      rw [veeDelta_eq_one hr] at hg
      rcases hg with ⟨h, -⟩ | ⟨n, hn, -, hr'⟩
      · exact absurd h ENat.one_ne_top
      · rw [hr']
        exact_mod_cast hn.symm
  obtain ⟨μp, hp⟩ := CorNecProof.exists_eigenvalue (hcovr Vee.p (by decide))
  obtain ⟨μq, hq⟩ := CorNecProof.exists_eigenvalue (hcovr Vee.q (by decide))
  have hpq : μp ≠ μq := by
    intro heq
    rw [heq] at hp
    exact (cor_nec_e ell2 T Vee M ThmABProof.ell2_not_finiteDimensional hiso).2 Vee.p Vee.q {Vee.a} {Vee.a} μq
      (fun h => absurd (vee_le_iff.1 h) (by decide)) (fun h => absurd (vee_le_iff.1 h) (by decide))
      isLowerSet_a isLowerSet_a (by decide) (by decide) isLowerSet_ins isLowerSet_ins hp hq
  -- the eigenvalues lie in `σ(B)`
  have hspec : ∀ (r : Vee) (μ : ℂ), IsOneCover T (M {Vee.a}) (M (insert r {Vee.a})) μ →
      μ ∈ spectrum ℂ (compression T A) := by
    intro r μ hμ
    by_contra hns
    have hfr : Module.finrank ℂ ↥(M (insert r {Vee.a}) ⊓ (M {Vee.a})ᗮ) = 1 := hμ.1.2
    have : Module.Finite ℂ ↥(M (insert r {Vee.a}) ⊓ (M {Vee.a})ᗮ) :=
      Module.finite_of_finrank_pos (by rw [hfr]; exact one_pos)
    obtain ⟨u, hu0⟩ : ∃ u : ↥(M (insert r {Vee.a}) ⊓ (M {Vee.a})ᗮ), u ≠ 0 :=
      Module.finrank_pos_iff_exists_ne_zero.1 (by rw [hfr]; exact one_pos)
    have hu1 : (u : ell2) ∈ M (insert r {Vee.a}) := u.2.1
    have hu2 : (u : ell2) ∈ (M {Vee.a})ᗮ := u.2.2
    have hx : T u - μ • (u : ell2) ∈ A := (hAeq _).2 (hμ.2 _ hu1)
    obtain ⟨y, hy⟩ := exists_solve hns ⟨T u - μ • (u : ell2), hx⟩
    have hTy : T (y : ell2) ∈ A := (hAeq _).2 ((hiso.1 _ isLowerSet_a).2 _ ((hAeq _).1 y.2))
    have hcomp : μ • (y : ell2) - T y = T u - μ • (u : ell2) := by
      have h1 := congrArg Subtype.val hy
      have h3 : ((compression T A y : A) : ell2) = T y := by
        show ((A.orthogonalProjectionOnto (T y) : A) : ell2) = T y
        rw [show T (y : ell2) = ((⟨T y, hTy⟩ : A) : ell2) from rfl,
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      rw [Submodule.coe_sub, Submodule.coe_smul, h3] at h1
      exact h1
    set v : ell2 := (u : ell2) + y with hvdef
    have hTv : T v = μ • v := by
      have h3 : T (y : ell2) = μ • (y : ell2) - (T u - μ • (u : ell2)) := by rw [← hcomp, sub_sub_cancel]
      rw [hvdef, map_add, h3, smul_add]
      abel
    have hv0 : v ≠ 0 := by
      intro h
      have huy : (u : ell2) = -(y : ell2) := eq_neg_of_add_eq_zero_left h
      have huA : (u : ell2) ∈ M {Vee.a} := by
        rw [huy]
        exact (M {Vee.a}).neg_mem ((hAeq _).1 y.2)
      exact hu0 (Subtype.ext (inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal huA hu2)))
    have hNlat : (ℂ ∙ v) ∈ Lat T := by
      refine ⟨Submodule.closed_of_finiteDimensional _, fun x hx => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, hTv, smul_smul]
      exact Submodule.mem_span_singleton.2 ⟨c * μ, rfl⟩
    obtain ⟨S, hS, hSN⟩ := hiso.2.1 _ hNlat
    by_cases ha : Vee.a ∈ S
    · have h1 : M {Vee.a} ≤ ℂ ∙ v := hSN ▸ (hle _ _ isLowerSet_a hS).1 (Set.singleton_subset_iff.2 ha)
      exact hAinf (Submodule.finiteDimensional_of_le (inf_le_left.trans h1))
    · have h0 := eq_empty_of_a_notMem hS ha
      subst h0
      have hv : v ∈ M ∅ := by
        rw [hSN]
        exact Submodule.mem_span_singleton_self v
      rw [hbot, Submodule.mem_bot] at hv
      exact hv0 hv
  -- transport `B` to `ℓ²`
  have hsepA : TopologicalSpace.SeparableSpace A := by
    have := ThmABProof.ell2_separableSpace
    infer_instance
  obtain ⟨U⟩ := FunctorIII.exists_unitary_ell2 A hAinf
  exact ⟨DistG1.conjOp U (compression T A), isTransitive_conjOp U hBt, μp,
    by rw [spectrum_conjOp]; exact hspec _ _ hp, μq, by rw [spectrum_conjOp]; exact hspec _ _ hq, hpq⟩

/-! ### `V^op` and the assembly -/

/-- The realization of `V^op` by the adjoint. -/
theorem realizes_vee_dual (h : TransTwoSpec) : RealizesGapsL2 Veeᵒᵈ (veeDelta ∘ OrderDual.ofDual) := by
  obtain ⟨T, K, hR, hdim⟩ := realizes_vee h
  exact ⟨ContinuousLinearMap.adjoint T, fun x => K (OrderDual.ofDual x), realizes_adjoint hR,
    fun x => hdim (OrderDual.ofDual x)⟩

end NonQnV

/-- **Proposition `prop:nonqn`(iii)**. -/
theorem prop_nonqn_vee : stmt_prop_nonqn_vee :=
  ⟨⟨NonQnV.transTwoSpec_of_attains, fun h => NonQnV.attains_of_realizes (NonQnV.realizes_vee h)⟩,
    NonQnV.realizes_vee,
    ⟨fun h => NonQnV.transTwoSpec_of_attains (NonQnV.attains_of_attains_dual h),
      fun h => NonQnV.attains_of_realizes (NonQnV.realizes_vee_dual h)⟩,
    NonQnV.realizes_vee_dual⟩

end ISP
