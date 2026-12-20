import ISP.Spec21
import ISP.AddTopAux

/-!
# Countable realizations and necessity of Theorem 10.1

1. `ISP.realizesCountable_downsetIso`: if `T` realizes a (possibly infinite) poset `P` through
   closed, nonzero, pairwise orthogonal subspaces `K_p`, then `S ↦ H_S = closedSumSub K S` is a
   lattice isomorphism of the down-sets `𝒪(P)` onto `Lat T`, and for `p ∉ S` the gap
   `H_{S ∪ {p}} ⊖ H_S` equals `K_p` (using closedness of `A ⊔ B` for closed orthogonal `A ⟂ B`).
2. `ISP.thm_countable_nec`: for a quasinilpotent operator `T` on `ℓ²` with `Lat T ≅ 𝒪(P)` and gap
   dimensions `δ : P → {1, ∞}`:
   * `δ⁻¹(1)` is a chain: if `δ(p) = δ(q) = 1` with `p, q` incomparable, putting
     `S₀ = {r | (r ≤ p ∨ r ≤ q) ∧ r ≠ p ∧ r ≠ q}` gives two linearly independent gap vectors
     `v₁ ∈ M_{S₀ ∪ {p}} ⊖ M_{S₀}` and `v₂ ∈ M_{S₀ ∪ {q}} ⊖ M_{S₀}`. Quasinilpotence forces
     `T v₁, T v₂ ∈ M_{S₀}`, so `M_{S₀} ⊔ ℂ (v₁ + v₂)` is a closed `T`-invariant subspace strictly
     between `M_{S₀}` and `M_{S₀ ∪ {p, q}}` different from `M_{S₀ ∪ {p}}` and `M_{S₀ ∪ {q}}`, a
     contradiction.
   * Either `P` is infinite or `δ(p) = ∞` for some `p`: if `P` is finite and `δ ≡ 1`, induction on
     `|S|` makes every `M_S` finite-dimensional, contradicting `¬ FiniteDimensional ℂ ℓ²`.
-/

namespace ISP

open scoped InnerProductSpace

namespace CountNecProof

/-! ### Orthogonal sums and `RealizesCountable` -/

section RealizesCountable

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem closedSumSub_mono (K : P → Submodule ℂ H) {S S' : Set P} (h : S ⊆ S') :
    closedSumSub K S ≤ closedSumSub K S' :=
  Submodule.topologicalClosure_mono (iSup₂_le fun q hq =>
    le_iSup₂ (f := fun r (_ : r ∈ S') => K r) q (h hq))

theorem isOrtho_closedSumSub (K : P → Submodule ℂ H) (hO : Pairwise fun a b => K a ⟂ K b)
    {S : Set P} {p : P} (hp : p ∉ S) : K p ⟂ closedSumSub K S := by
  have h1 : (⨆ q ∈ S, K q) ≤ (K p)ᗮ :=
    iSup₂_le fun q hq => hO (show q ≠ p from fun h => hp (h ▸ hq))
  exact Submodule.IsOrtho.symm
    (Submodule.topologicalClosure_minimal _ h1 (Submodule.isClosed_orthogonal (K p)))

/-- The sum of two closed mutually orthogonal subspaces of a Hilbert space is closed. -/
theorem isClosed_sup_of_isOrtho [CompleteSpace H] {A B : Submodule ℂ H}
    (hA : IsClosed (A : Set H)) (hB : IsClosed (B : Set H)) (hAB : A ⟂ B) :
    IsClosed ((A ⊔ B : Submodule ℂ H) : Set H) := by
  have : CompleteSpace A := hA.completeSpace_coe
  have : CompleteSpace B := hB.completeSpace_coe
  have hAB0 : ∀ b ∈ B, A.starProjection b = 0 := fun b hb => by
    have h1 : A.starProjection b ∈ A := A.starProjection_apply_mem b
    have h2 : b - A.starProjection b ∈ Aᗮ := Submodule.sub_starProjection_mem_orthogonal b
    have h3 : A.starProjection b ∈ Aᗮ := by
      have e : A.starProjection b = b - (b - A.starProjection b) := (sub_sub_cancel b _).symm
      rw [e]
      exact Aᗮ.sub_mem (hAB.symm hb) h2
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal h1 h3)
  have hBA0 : ∀ a ∈ A, B.starProjection a = 0 := fun a ha => by
    have h1 : B.starProjection a ∈ B := B.starProjection_apply_mem a
    have h2 : a - B.starProjection a ∈ Bᗮ := Submodule.sub_starProjection_mem_orthogonal a
    have h3 : B.starProjection a ∈ Bᗮ := by
      have e : B.starProjection a = a - (a - B.starProjection a) := (sub_sub_cancel a _).symm
      rw [e]
      exact Bᗮ.sub_mem (hAB ha) h2
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal h1 h3)
  have heq : ((A ⊔ B : Submodule ℂ H) : Set H) =
      {z : H | A.starProjection z + B.starProjection z = z} := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
      show A.starProjection (a + b) + B.starProjection (a + b) = a + b
      rw [map_add, map_add, Submodule.starProjection_eq_self_iff.2 ha, hAB0 b hb, add_zero,
        hBA0 a ha, Submodule.starProjection_eq_self_iff.2 hb, zero_add]
    · intro hz
      show z ∈ A ⊔ B
      rw [← hz]
      exact Submodule.add_mem_sup (A.starProjection_apply_mem z) (B.starProjection_apply_mem z)
  rw [heq]
  exact isClosed_eq (A.starProjection.continuous.add B.starProjection.continuous) continuous_id

theorem closedSumSub_insert [CompleteSpace H] (K : P → Submodule ℂ H)
    (hC : ∀ q, IsClosed (K q : Set H)) (hO : Pairwise fun a b => K a ⟂ K b)
    {p : P} {S : Set P} (hp : p ∉ S) :
    closedSumSub K (insert p S) = K p ⊔ closedSumSub K S := by
  have hor : K p ⟂ closedSumSub K S := isOrtho_closedSumSub K hO hp
  have hcl : IsClosed ((K p ⊔ closedSumSub K S : Submodule ℂ H) : Set H) :=
    isClosed_sup_of_isOrtho (hC p) (Submodule.isClosed_topologicalClosure _) hor
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun q hq => ?_) hcl
    rcases Set.mem_insert_iff.1 hq with rfl | hqS
    · exact le_sup_left
    · exact ((le_iSup₂ (f := fun r (_ : r ∈ S) => K r) q hqS).trans
        (Submodule.le_topologicalClosure _)).trans le_sup_right
  · refine sup_le ?_ (closedSumSub_mono K (Set.subset_insert p S))
    exact (le_iSup₂ (f := fun r (_ : r ∈ insert p S) => K r) p (Set.mem_insert p S)).trans
      (Submodule.le_topologicalClosure _)

theorem closedSumSub_insert_inf_perp [CompleteSpace H] (K : P → Submodule ℂ H)
    (hC : ∀ q, IsClosed (K q : Set H)) (hO : Pairwise fun a b => K a ⟂ K b)
    {p : P} {S : Set P} (hp : p ∉ S) :
    closedSumSub K (insert p S) ⊓ (closedSumSub K S)ᗮ = K p := by
  have hor : K p ⟂ closedSumSub K S := isOrtho_closedSumSub K hO hp
  rw [closedSumSub_insert K hC hO hp]
  apply le_antisymm
  · intro z hz
    obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz1
    have h1 : ⟪b, a + b⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hb hz2
    have h2 : ⟪b, a⟫_ℂ = 0 := hor.symm.inner_eq hb ha
    rw [inner_add_right, h2, zero_add] at h1
    have hb0 : b = 0 := inner_self_eq_zero.1 h1
    rw [hb0, add_zero]
    exact ha
  · exact le_inf le_sup_left hor

end RealizesCountable

/-! ### Necessity of Theorem 10.1 -/

section Necessity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem hasDim_one {K : Submodule ℂ H} (h : HasDim K 1) :
    FiniteDimensional ℂ K ∧ Module.finrank ℂ K = 1 := by
  rcases h with ⟨h1, -⟩ | ⟨n, hn, hfin, hrank⟩
  · exact absurd h1 ENat.one_ne_top
  · refine ⟨hfin, ?_⟩
    rw [hrank]
    exact_mod_cast hn.symm

/-- If `T` is quasinilpotent, `A, B ∈ Lat T`, `A ≤ B`, and `B ⊓ Aᗮ` is one-dimensional spanned by
`v`, then `T v ∈ A`. -/
theorem apply_mem_of_quasinilpotent_dimOne {T : H →L[ℂ] H} (hqn : spectralRadius ℂ T = 0)
    {A B : Submodule ℂ H} (hA : A ∈ Lat T) (hB : B ∈ Lat T) (hAB : A ≤ B)
    {v : H} (hv0 : v ≠ 0) (hv_span : B ⊓ Aᗮ = ℂ ∙ v) : T v ∈ A := by
  have : CompleteSpace A := hA.1.completeSpace_coe
  have hdec : A ⊔ (B ⊓ Aᗮ) = B := by
    rw [inf_comm]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hAB
  have hv_mem : v ∈ B ⊓ Aᗮ := by rw [hv_span]; exact Submodule.mem_span_singleton_self v
  have hvB : v ∈ B := (Submodule.mem_inf.1 hv_mem).1
  have hvO : v ∈ Aᗮ := (Submodule.mem_inf.1 hv_mem).2
  have hTvB : T v ∈ A ⊔ (ℂ ∙ v) := by rw [← hv_span, hdec]; exact hB.2 v hvB
  obtain ⟨a, haA, w, hw, hTv⟩ := Submodule.mem_sup.1 hTvB
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hstep : T v - μ • v ∈ A := by
    have e : T v - μ • v = a := by rw [← hTv]; abel
    rwa [e]
  have hpow : ∀ m : ℕ, (T ^ m) v - (μ ^ m) • v ∈ A := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_smul, sub_self]; exact A.zero_mem
    | succ m ih =>
        have e : (T ^ (m + 1)) v - (μ ^ (m + 1)) • v =
            T ((T ^ m) v - (μ ^ m) • v) + (μ ^ m) • (T v - μ • v) := by
          rw [pow_succ', mul_apply_eq_comp, map_sub, map_smul, smul_sub, smul_smul, pow_succ',
            mul_comm μ (μ ^ m)]
          abel
        rw [e]
        exact A.add_mem (hA.2 _ ih) (A.smul_mem _ hstep)
  have hμ0 : μ = 0 := by
    by_contra hμ
    have hpos : 0 < ‖μ‖ := norm_pos_iff.2 hμ
    have hle : ∀ m : ℕ, ‖μ‖ ^ m ≤ ‖T ^ m‖ := fun m => by
      have hor : ⟪(μ ^ m) • v, (T ^ m) v - (μ ^ m) • v⟫_ℂ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (hpow m) (Aᗮ.smul_mem _ hvO)
      have hin : ⟪(μ ^ m) • v, (T ^ m) v⟫_ℂ = ⟪(μ ^ m) • v, (μ ^ m) • v⟫_ℂ := by
        have h1 : (T ^ m) v = ((T ^ m) v - (μ ^ m) • v) + (μ ^ m) • v := (sub_add_cancel _ _).symm
        conv_lhs => rw [h1, inner_add_right, hor, zero_add]
      have hsq : ‖(μ ^ m) • v‖ ^ 2 ≤ ‖(μ ^ m) • v‖ * ‖(T ^ m) v‖ := by
        calc ‖(μ ^ m) • v‖ ^ 2 = ‖⟪(μ ^ m) • v, (μ ^ m) • v⟫_ℂ‖ := by
              rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
                abs_of_nonneg (norm_nonneg _)]
          _ = ‖⟪(μ ^ m) • v, (T ^ m) v⟫_ℂ‖ := by rw [hin]
          _ ≤ ‖(μ ^ m) • v‖ * ‖(T ^ m) v‖ := norm_inner_le_norm _ _
      have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hmn : 0 < ‖(μ ^ m) • v‖ := by rw [norm_smul, norm_pow]; positivity
      have h1 : ‖(μ ^ m) • v‖ ≤ ‖(T ^ m) v‖ := le_of_mul_le_mul_left (by nlinarith) hmn
      have h2 : ‖μ‖ ^ m * ‖v‖ ≤ ‖T ^ m‖ * ‖v‖ := by
        rw [norm_smul, norm_pow] at h1
        exact h1.trans ((T ^ m).le_opNorm v)
      exact le_of_mul_le_mul_right h2 hnv
    have hev := AddTopAux.norm_pow_le_of_spectralRadius T hqn (half_pos hpos)
    obtain ⟨m, hm1, hm2⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
    have hlt : (‖μ‖ / 2) ^ m < ‖μ‖ ^ m :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
    linarith [hle m]
  rw [hμ0, zero_smul, sub_zero] at hstep
  exact hstep

omit [CompleteSpace H] in
theorem eq_span_of_finrank_one {K : Submodule ℂ H} (hfin : FiniteDimensional ℂ K)
    (hrk : Module.finrank ℂ K = 1) : ∃ v : H, v ≠ 0 ∧ K = ℂ ∙ v := by
  have hne : K ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hrk
    exact one_ne_zero hrk.symm
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨v, hv0, (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).2 hvK) ?_).symm⟩
  rw [finrank_span_singleton hv0, hrk]

/-- If `M : Set P → Submodule ℂ H` is a down-set isomorphism onto `Lat T` for finite `P` and every
cover gap is finite-dimensional, then `M S` is finite-dimensional for every down-set `S`. -/
theorem findim_of_gaps {P : Type*} [PartialOrder P] [Finite P] {T : H →L[ℂ] H}
    {M : Set P → Submodule ℂ H} (hM : IsDownsetIso T M)
    (hgap : ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
      FiniteDimensional ℂ ↥(M (insert p S) ⊓ (M S)ᗮ)) :
    ∀ S : Set P, IsLowerSet S → FiniteDimensional ℂ ↥(M S) := by
  have hbot : M ∅ = ⊥ := by
    obtain ⟨S, hS, hSbot⟩ := hM.2.1 ⊥ (AddTopAux.bot_mem_Lat T)
    rw [← le_bot_iff, ← hSbot]
    exact (hM.2.2 ∅ S isLowerSet_empty hS).1 (Set.empty_subset S)
  suffices key : ∀ n : ℕ, ∀ S : Set P, S.ncard = n → IsLowerSet S → FiniteDimensional ℂ ↥(M S) from
    fun S hS => key _ S rfl hS
  intro n
  refine Nat.strong_induction_on n fun n ih S hn hS => ?_
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · rw [hS0, hbot]; infer_instance
  · obtain ⟨p, hpS, hpmax⟩ := (Set.toFinite S).exists_maximal hne
    have hS' : IsLowerSet (S \ {p}) := fun a b hba ha =>
      ⟨hS hba ha.1, fun hbp => ha.2 (Set.mem_singleton_iff.2
        (le_antisymm (hpmax ha.1 (Set.mem_singleton_iff.1 hbp ▸ hba))
          (Set.mem_singleton_iff.1 hbp ▸ hba)))⟩
    have hp' : p ∉ S \ {p} := fun h' => h'.2 rfl
    have hins : insert p (S \ {p}) = S := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hpS]
    have hfin' : FiniteDimensional ℂ ↥(M (S \ {p})) :=
      ih _ (hn ▸ Set.ncard_sdiff_singleton_lt_of_mem hpS) (S \ {p}) rfl hS'
    have hgp : FiniteDimensional ℂ ↥(M S ⊓ (M (S \ {p}))ᗮ) := by
      have h1 := hgap p (S \ {p}) hS' hp' (by rw [hins]; exact hS)
      rwa [hins] at h1
    have : CompleteSpace ↥(M (S \ {p})) := (hM.1 _ hS').1.completeSpace_coe
    have hle : M (S \ {p}) ≤ M S := (hM.2.2 _ _ hS' hS).1 Set.sdiff_subset
    have hdec : M (S \ {p}) ⊔ (M (S \ {p}))ᗮ ⊓ M S = M S :=
      Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
    rw [← hdec, inf_comm]
    infer_instance

end Necessity

end CountNecProof

/-- A countable realization gives a lattice isomorphism `S ↦ H_S` of `𝒪(P)` onto `Lat T` with gap
`K_p`. -/
theorem realizesCountable_downsetIso : stmt_realizesCountable_downsetIso := by
  intro H _ _ _ P _ T K hR
  obtain ⟨hne, hC, hO, -, hLat⟩ := hR
  refine ⟨⟨fun S hS => by rw [hLat]; exact ⟨S, hS, rfl⟩,
    fun N hN => by rw [hLat] at hN; obtain ⟨S, hS, rfl⟩ := hN; exact ⟨S, hS, rfl⟩,
    fun S S' _ _ => ⟨CountNecProof.closedSumSub_mono K, fun hle p hpS => ?_⟩⟩,
    fun p S _ hp _ => CountNecProof.closedSumSub_insert_inf_perp K hC hO hp⟩
  by_contra hpS'
  apply hne p
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hx' : x ∈ closedSumSub K S' :=
    hle ((Submodule.le_topologicalClosure _) (le_iSup₂ (f := fun r (_ : r ∈ S) => K r) p hpS hx))
  exact inner_self_eq_zero.1 ((CountNecProof.isOrtho_closedSumSub K hO hpS').inner_eq hx hx')

/-- **Theorem 10.1** (`thm:countable`), necessity: `δ⁻¹(1)` is a chain and either `P` is infinite or
`δ⁻¹(∞) ≠ ∅`. -/
theorem thm_countable_nec : stmt_thm_countable_nec := by
  intro P _ _ δ _ hδ T M hqn hM hgap
  constructor
  · intro p q hδp hδq
    by_contra hnc
    rw [not_or] at hnc
    obtain ⟨hpq, hqp⟩ := hnc
    have hne : p ≠ q := fun h => hpq (le_of_eq h)
    set S₀ : Set P := {r | (r ≤ p ∨ r ≤ q) ∧ r ≠ p ∧ r ≠ q}
    have hS₀ : IsLowerSet S₀ := fun a b hba ⟨hb, hbp, hbq⟩ =>
      ⟨hb.elim (fun h => Or.inl (hba.trans h)) (fun h => Or.inr (hba.trans h)),
        fun hap => hb.elim (fun h => hbp (le_antisymm h (hap ▸ hba)))
          (fun h => hpq ((hap ▸ hba).trans h)),
        fun haq => hb.elim (fun h => hqp ((haq ▸ hba).trans h))
          (fun h => hbq (le_antisymm h (haq ▸ hba)))⟩
    have hpS₀ : p ∉ S₀ := fun h => h.2.1 rfl
    have hqS₀ : q ∉ S₀ := fun h => h.2.2 rfl
    have hp1 : IsLowerSet (insert p S₀) := fun a b hba ha => by
      rcases Set.mem_insert_iff.1 ha with hap | haS
      · by_cases hbp : b = p
        · exact hbp ▸ Set.mem_insert p S₀
        · exact Set.mem_insert_of_mem _ ⟨Or.inl (hap ▸ hba), hbp, fun hbq => hqp (hbq ▸ hap ▸ hba)⟩
      · exact Set.mem_insert_of_mem _ (hS₀ hba haS)
    have hq1 : IsLowerSet (insert q S₀) := fun a b hba ha => by
      rcases Set.mem_insert_iff.1 ha with haq | haS
      · by_cases hbq : b = q
        · exact hbq ▸ Set.mem_insert q S₀
        · exact Set.mem_insert_of_mem _ ⟨Or.inr (haq ▸ hba), fun hbp => hpq (hbp ▸ haq ▸ hba), hbq⟩
      · exact Set.mem_insert_of_mem _ (hS₀ hba haS)
    have hpq2 : IsLowerSet (insert p (insert q S₀)) := fun a b hba ha => by
      rcases Set.mem_insert_iff.1 ha with hap | haS
      · rcases Set.mem_insert_iff.1 (hp1 hba (hap ▸ Set.mem_insert p S₀)) with hbp | hbS
        · rw [hbp]; exact Set.mem_insert p _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hbS)
      · exact Set.mem_insert_of_mem _ (hq1 hba haS)
    set A := M S₀; set B₁ := M (insert p S₀); set B₂ := M (insert q S₀)
    set C := M (insert p (insert q S₀))
    have hA : A ∈ Lat T := hM.1 S₀ hS₀
    have hB₁ : B₁ ∈ Lat T := hM.1 _ hp1
    have hB₂ : B₂ ∈ Lat T := hM.1 _ hq1
    have hAB₁ : A ≤ B₁ := (hM.2.2 _ _ hS₀ hp1).1 (Set.subset_insert p S₀)
    have hAB₂ : A ≤ B₂ := (hM.2.2 _ _ hS₀ hq1).1 (Set.subset_insert q S₀)
    have hB₁C : B₁ ≤ C := (hM.2.2 _ _ hp1 hpq2).1 fun r hr => by
      rcases Set.mem_insert_iff.1 hr with hrp | hrS
      · rw [hrp]; exact Set.mem_insert p _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hrS)
    have hB₂C : B₂ ≤ C := (hM.2.2 _ _ hq1 hpq2).1 (Set.subset_insert p _)
    obtain ⟨hfin1, hrk1⟩ := CountNecProof.hasDim_one (hδp ▸ hgap p S₀ hS₀ hpS₀ hp1)
    obtain ⟨hfin2, hrk2⟩ := CountNecProof.hasDim_one (hδq ▸ hgap q S₀ hS₀ hqS₀ hq1)
    obtain ⟨v₁, hv₁0, hv₁⟩ := CountNecProof.eq_span_of_finrank_one hfin1 hrk1
    obtain ⟨v₂, hv₂0, hv₂⟩ := CountNecProof.eq_span_of_finrank_one hfin2 hrk2
    have hv₁_mem : v₁ ∈ B₁ ⊓ Aᗮ := by rw [hv₁]; exact Submodule.mem_span_singleton_self v₁
    have hv₂_mem : v₂ ∈ B₂ ⊓ Aᗮ := by rw [hv₂]; exact Submodule.mem_span_singleton_self v₂
    have hTv₁ : T v₁ ∈ A := CountNecProof.apply_mem_of_quasinilpotent_dimOne hqn hA hB₁ hAB₁ hv₁0 hv₁
    have hTv₂ : T v₂ ∈ A := CountNecProof.apply_mem_of_quasinilpotent_dimOne hqn hA hB₂ hAB₂ hv₂0 hv₂
    have hli : ∀ α β : ℂ, α • v₁ + β • v₂ = 0 → α = 0 ∧ β = 0 := fun α β h => by
      have hv₂_not : v₂ ∉ B₁ := fun hmem => by
        have : CompleteSpace A := hA.1.completeSpace_coe
        have hle21 : B₂ ≤ B₁ := by
          rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hAB₂, inf_comm, hv₂]
          exact sup_le hAB₁ ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
        have hsub := (hM.2.2 _ _ hq1 hp1).2 hle21
        rcases Set.mem_insert_iff.1 (hsub (Set.mem_insert q S₀)) with hqp' | hqS
        · exact hne hqp'.symm
        · exact hqS₀ hqS
      have hβ : β = 0 := by
        by_contra hβ0
        apply hv₂_not
        have e : v₂ = (-(β⁻¹ * α)) • v₁ := by
          have h1 : β • v₂ = -(α • v₁) := eq_neg_of_add_eq_zero_right h
          calc v₂ = β⁻¹ • (β • v₂) := by rw [smul_smul, inv_mul_cancel₀ hβ0, one_smul]
            _ = β⁻¹ • (-(α • v₁)) := by rw [h1]
            _ = (-(β⁻¹ * α)) • v₁ := by rw [smul_neg, smul_smul, neg_smul]
        rw [e]
        exact B₁.smul_mem _ (Submodule.mem_inf.1 hv₁_mem).1
      rw [hβ, zero_smul, add_zero] at h
      exact ⟨(smul_eq_zero.1 h).resolve_right hv₁0, hβ⟩
    -- `W = A ⊔ ℂ (v₁ + v₂)` is a closed `T`-invariant subspace strictly between `A` and `C`.
    set W : Submodule ℂ ell2 := A ⊔ (ℂ ∙ (v₁ + v₂))
    have hW_orth : A ⟂ (ℂ ∙ (v₁ + v₂)) :=
      Submodule.IsOrtho.symm ((Submodule.span_singleton_le_iff_mem _ _).2
        (Aᗮ.add_mem (Submodule.mem_inf.1 hv₁_mem).2 (Submodule.mem_inf.1 hv₂_mem).2))
    have hW_lat : W ∈ Lat T := by
      refine ⟨CountNecProof.isClosed_sup_of_isOrtho hA.1 (Submodule.closed_of_finiteDimensional _)
        hW_orth, fun z hz => ?_⟩
      obtain ⟨a, haA, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_add, map_smul, map_add]
      exact Submodule.mem_sup_left (A.add_mem (hA.2 a haA) (A.smul_mem α (A.add_mem hTv₁ hTv₂)))
    obtain ⟨S, hS, hSW⟩ := hM.2.1 W hW_lat
    have hS₀S : S₀ ⊆ S := (hM.2.2 _ _ hS₀ hS).2 (hSW.symm ▸ le_sup_left)
    have hSC : S ⊆ insert p (insert q S₀) := (hM.2.2 _ _ hS hpq2).2 <| by
      rw [hSW]
      exact sup_le (hAB₁.trans hB₁C) ((Submodule.span_singleton_le_iff_mem _ _).2
        (C.add_mem (hB₁C (Submodule.mem_inf.1 hv₁_mem).1) (hB₂C (Submodule.mem_inf.1 hv₂_mem).1)))
    have hmem_v12 : v₁ + v₂ ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    by_cases hpS : p ∈ S <;> by_cases hqS : q ∈ S
    · have hSeq : S = insert p (insert q S₀) :=
        Set.Subset.antisymm hSC fun r hr => by
          rcases Set.mem_insert_iff.1 hr with rfl | hr1
          · exact hpS
          · rcases Set.mem_insert_iff.1 hr1 with rfl | hr2
            · exact hqS
            · exact hS₀S hr2
      have hv₁W : v₁ ∈ W := by rw [← hSW, hSeq]; exact hB₁C (Submodule.mem_inf.1 hv₁_mem).1
      obtain ⟨a, haA, w, hw, ha⟩ := Submodule.mem_sup.1 hv₁W
      obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hw
      have haO : a ∈ Aᗮ := by
        have e : a = v₁ - α • (v₁ + v₂) := eq_sub_of_add_eq ha
        rw [e]
        exact Aᗮ.sub_mem (Submodule.mem_inf.1 hv₁_mem).2
          (Aᗮ.smul_mem α (Aᗮ.add_mem (Submodule.mem_inf.1 hv₁_mem).2
            (Submodule.mem_inf.1 hv₂_mem).2))
      have ha0 : a = 0 := inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal haA haO)
      have hcomb : (1 - α) • v₁ + (-α) • v₂ = 0 := by
        rw [ha0, zero_add] at ha
        calc (1 - α) • v₁ + (-α) • v₂ = v₁ - α • (v₁ + v₂) := by
              rw [sub_smul, one_smul, neg_smul, smul_add]; abel
          _ = 0 := by rw [ha, sub_self]
      have h0 := hli (1 - α) (-α) hcomb
      have : α = 0 := neg_eq_zero.1 h0.2
      rw [this, sub_zero] at h0
      exact one_ne_zero h0.1
    · have hSeq : S = insert p S₀ := Set.Subset.antisymm (fun r hr => by
        rcases Set.mem_insert_iff.1 (hSC hr) with hrp | hr1
        · exact hrp ▸ Set.mem_insert p S₀
        · rcases Set.mem_insert_iff.1 hr1 with hrq | hr2
          · exact absurd (hrq ▸ hr) hqS
          · exact Set.mem_insert_of_mem p hr2)
        (Set.insert_subset hpS hS₀S)
      have hv12B₁ : v₁ + v₂ ∈ B₁ := by
        change v₁ + v₂ ∈ M (insert p S₀)
        rw [← hSeq, hSW]; exact hmem_v12
      have hv₂B₁ : v₂ ∈ B₁ := by
        have e : v₂ = (v₁ + v₂) - v₁ := (add_sub_cancel_left v₁ v₂).symm
        rw [e]
        exact B₁.sub_mem hv12B₁ (Submodule.mem_inf.1 hv₁_mem).1
      have hv₂L₁ : v₂ ∈ ℂ ∙ v₁ := by
        rw [← hv₁]; exact Submodule.mem_inf.2 ⟨hv₂B₁, (Submodule.mem_inf.1 hv₂_mem).2⟩
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 hv₂L₁
      have h0 := hli α (-1) (by rw [hα, neg_one_smul, add_neg_cancel])
      exact neg_ne_zero.2 one_ne_zero h0.2
    · have hSeq : S = insert q S₀ := Set.Subset.antisymm (fun r hr => by
        rcases Set.mem_insert_iff.1 (hSC hr) with rfl | hr1
        · exact absurd hr hpS
        · rcases Set.mem_insert_iff.1 hr1 with rfl | hr2
          · exact Set.mem_insert _ S₀
          · exact Set.mem_insert_of_mem q hr2)
        (Set.insert_subset hqS hS₀S)
      have hv12B₂ : v₁ + v₂ ∈ B₂ := by
        change v₁ + v₂ ∈ M (insert q S₀)
        rw [← hSeq, hSW]; exact hmem_v12
      have hv₁B₂ : v₁ ∈ B₂ := by
        have e : v₁ = (v₁ + v₂) - v₂ := (add_sub_cancel_right v₁ v₂).symm
        rw [e]
        exact B₂.sub_mem hv12B₂ (Submodule.mem_inf.1 hv₂_mem).1
      have hv₁L₂ : v₁ ∈ ℂ ∙ v₂ := by
        rw [← hv₂]; exact Submodule.mem_inf.2 ⟨hv₁B₂, (Submodule.mem_inf.1 hv₁_mem).2⟩
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 hv₁L₂
      have h0 := hli (-1) α (by rw [hα, neg_one_smul, neg_add_cancel])
      exact neg_ne_zero.2 one_ne_zero h0.1
    · have hSeq : S = S₀ := Set.Subset.antisymm (fun r hr => by
        rcases Set.mem_insert_iff.1 (hSC hr) with rfl | hr1
        · exact absurd hr hpS
        · rcases Set.mem_insert_iff.1 hr1 with rfl | hr2
          · exact absurd hr hqS
          · exact hr2) hS₀S
      have hv12A : v₁ + v₂ ∈ A := by
        change v₁ + v₂ ∈ M S₀
        rw [← hSeq, hSW]; exact hmem_v12
      have hv12O : v₁ + v₂ ∈ Aᗮ :=
        Aᗮ.add_mem (Submodule.mem_inf.1 hv₁_mem).2 (Submodule.mem_inf.1 hv₂_mem).2
      have h0 := hli 1 1 (by
        rw [one_smul, one_smul]
        exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hv12A hv12O))
      exact one_ne_zero h0.1
  · by_contra hfin
    rw [not_or] at hfin
    obtain ⟨hni, hntop⟩ := hfin
    have : Finite P := not_infinite_iff_finite.1 hni
    have hδ1 : ∀ p, δ p = 1 := fun p => (hδ p).resolve_right fun h => hntop ⟨p, h⟩
    have hfd_univ : FiniteDimensional ℂ ↥(M Set.univ) :=
      CountNecProof.findim_of_gaps hM (fun p S hS hp hpS =>
        (CountNecProof.hasDim_one (hδ1 p ▸ hgap p S hS hp hpS)).1) Set.univ isLowerSet_univ
    have htop : M Set.univ = ⊤ := by
      obtain ⟨S, hS, hStop⟩ := hM.2.1 ⊤ (AddTopAux.top_mem_Lat T)
      rw [eq_top_iff, ← hStop]
      exact (hM.2.2 S Set.univ hS isLowerSet_univ).1 (Set.subset_univ S)
    rw [htop] at hfd_univ
    have hfd : FiniteDimensional ℂ ell2 :=
      Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := ell2))
    exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _
      (default : HilbertBasis ℕ ℂ ell2).orthonormal.linearIndependent

end ISP
