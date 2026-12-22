import ISP.SpecCountAll
import ISP.CountNec
import ISP.Spec22

/-!
# Necessity in Theorem 10.1 of version 4 (`thm:allcountable`), for every countable poset

`ISP.thm_allcountable_nec : stmt_thm_allcountable_nec`. The proof is the proof of `ISP.thm_countable_nec`
(`ISP/CountNec.lean`, version 3), which never uses the hypothesis that principal ideals are finite; it is repeated
here with that hypothesis removed, and it uses the auxiliary lemmas of `ISP/CountNec.lean`.
* `δ⁻¹(1)` is a chain: if `δ(p) = δ(q) = 1` with `p, q` incomparable, put
  `S₀ = {r | (r ≤ p ∨ r ≤ q) ∧ r ≠ p ∧ r ≠ q}`, a down-set (possibly infinite), and take unit gap vectors
  `v₁ ∈ M_{S₀ ∪ {p}} ⊖ M_{S₀}` and `v₂ ∈ M_{S₀ ∪ {q}} ⊖ M_{S₀}`. Quasinilpotence gives `T v₁, T v₂ ∈ M_{S₀}`, so
  `M_{S₀} ⊔ ℂ (v₁ + v₂)` is a closed invariant subspace of `T`. It lies between `M_{S₀}` and `M_{S₀ ∪ {p, q}}` and is
  none of the four subspaces `M_S` with `S₀ ⊆ S ⊆ S₀ ∪ {p, q}`, a contradiction. (The paper phrases this through the
  compression of `T` to the two-dimensional space `M_{S₀ ∪ {p, q}} ⊖ M_{S₀}`.)
* If `P` is finite and `δ ≡ 1`, induction on `|S|` makes every `M_S` finite-dimensional, so `ℓ² = M_P` would be
  finite-dimensional.

The two corollaries record that the version-4 necessity contains the necessity statements of version 3:
`stmt_thm_countable_nec` (finite principal ideals) and `stmt_thm_wf_nec` (well-founded or co-well-founded posets).
-/

namespace ISP

open scoped InnerProductSpace

/-- **Theorem 10.1** (version 4, `thm:allcountable`), necessity, for every countable poset. -/
theorem thm_allcountable_nec : stmt_thm_allcountable_nec := by
  intro P _ _ δ hδ T M hqn hM hgap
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

/-- The version-4 necessity contains the version-3 necessity for posets with finite principal ideals. -/
theorem countable_nec_of_allcountable_nec (h : stmt_thm_allcountable_nec) : stmt_thm_countable_nec := by
  intro P _ _ δ _ hδ T M hqn hM hgap
  exact h P δ hδ T M hqn hM hgap

/-- The version-4 necessity contains the version-3 necessity for well-founded or co-well-founded posets. -/
theorem wf_nec_of_allcountable_nec (h : stmt_thm_allcountable_nec) : stmt_thm_wf_nec := by
  intro P _ _ δ _ hδ hex
  obtain ⟨T, M, hqn, hM, hgap⟩ := hex
  exact h P δ hδ T M hqn hM hgap

end ISP
