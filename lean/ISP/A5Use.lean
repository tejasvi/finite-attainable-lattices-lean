import ISP.A5F
import ISP.Main7
import ISP.NonQn2D

/-!
# Consequences of the existence of the data of the construction

Theorems of this record with the premise `stmt_A5_exists` or `stmt_A5_dual_exists`, with this premise replaced by its
proof (`ISP/A5F.lean`). Theorem 11.7 still has the premise `stmt_AB25_unicellular` (Aleman and Bergman). The numbers of
the theorems in Sections 10 and 11 are those of version 3 of the paper; Theorem 10.1 of version 3 is the theorem for
posets with finite principal ideals, not the theorem for all countable posets of version 4.

`stmt_thm_wfiff` (`ISP/Spec22.lean`) states the existence of a lattice isomorphism with the given gap dimensions, as
Theorem F of version 3. Theorem 11.7 of version 3 says that the operator realizes `P`, that is, that the invariant
subspaces are the closed sums of orthogonal subspaces `H_p`, with `dim H_p = δ(p)`. This is `stmt_thm_wfiff_realizes`.

The lattice form of Theorem 8.4 (`thmDist_all`) and the theorem on gap data for distributive lattices
(`thm_gap_iii_i_dist_all`) were already proved without a premise in `ISP/GenPosUse.lean`.
-/

namespace ISP

/-- The supply of operators with test vectors and prescribed decay. -/
theorem tv_supply_all : stmt_tv_supply := tv_supply A5_exists

/-- The supply with dual test vectors. -/
theorem tv_dual_supply_all : stmt_tv_dual_supply := tv_dual_supply A5_dual_exists

/-- **Theorem 8.4**, sufficiency, with its last sentence: the realization by orthogonal blocks `H_p` with
`dim H_p = δ(p)`. -/
theorem thmDist_suff_all : stmt_thmDist_suff := thmDist_suff A5_exists

/-- **Proposition 8.5(ii)** of version 4. -/
theorem prop_nonqn_suff_all : stmt_prop_nonqn_suff := prop_nonqn_suff A5_exists

/-- **Theorem 10.1 of version 3** (finite principal ideals), sufficiency, with its last sentence: the operator realizes
`P` with `dim H_p = δ(p)`. -/
theorem thm_countable_suff_all : stmt_thm_countable_suff := thm_countable_suff A5_exists

/-- **Theorem 10.1 of version 3** (finite principal ideals), the equivalence. -/
theorem thm_countable_all : stmt_thm_countable := thm_countable A5_exists

/-- **Theorem 11.1** of version 3, for finite `δ⁻¹(1)`. -/
theorem thm_wellfounded_fin_all : stmt_thm_wellfounded_fin := thm_wellfounded_fin A5_exists

/-- **Theorem 11.1** of version 3. -/
theorem thm_wellfounded_all : stmt_thm_wellfounded := thm_wellfounded A5_dual_exists

/-- **Corollary 11.2** of version 3. -/
theorem cor_omega2_all : stmt_cor_omega2 := cor_omega2 A5_dual_exists

/-- **Theorem F** of version 3 (the equivalence of Theorem 11.7 for lattice isomorphisms), from the theorem of Aleman
and Bergman. -/
theorem thm_wfiff_of_unicellular (h : stmt_AB25_unicellular) : stmt_thm_wfiff := thm_wfiff_of_AB25 h A5_dual_exists

/-- **Theorem 11.7** of version 3 in full: let `P` be a countable poset that is well-founded or in which every nonempty
subset has a maximal element, and `δ : P → {1, ∞}`. A quasinilpotent operator on `ℓ²` that realizes `P` with
`dim H_p = δ(p)` exists if and only if `δ⁻¹(1)` is a chain and either `P` is infinite or `δ⁻¹(∞) ≠ ∅`. -/
def stmt_thm_wfiff_realizes : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞),
    (WellFounded ((· < ·) : P → P → Prop) ∨ WellFounded ((· > ·) : P → P → Prop)) →
    (∀ p, δ p = 1 ∨ δ p = ⊤) →
    ((∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
        spectralRadius ℂ T = 0 ∧ RealizesCountable T K ∧ ∀ p, HasDim (K p) (δ p)) ↔
      (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) ∧ (Infinite P ∨ ∃ p, δ p = ⊤))

/-- **Theorem 11.7** of version 3 in full, from the theorem of Aleman and Bergman. The necessity is that of Theorem F,
since a realization gives a lattice isomorphism with the gaps `H_p`. The sufficiency for well-founded `P` is
`thm_wfiff_wf_suff_of`; the other case follows by passing to the adjoint, which realizes the dual poset. -/
theorem thm_wfiff_realizes_of_unicellular (h : stmt_AB25_unicellular) : stmt_thm_wfiff_realizes := by
  have hsuff : ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞), WellFounded ((· < ·) : P → P → Prop) →
      (∀ p, δ p = 1 ∨ δ p = ⊤) → (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) → (Infinite P ∨ ∃ p, δ p = ⊤) →
        ∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
          spectralRadius ℂ T = 0 ∧ RealizesCountable T K ∧ ∀ p, HasDim (K p) (δ p) := fun P _ _ δ =>
    WFThmFProof.thm_wfiff_wf_suff_of (lem_runblock h) tv_dual_supply_all thm_wellfounded_fin_all wf_qn wf_path
      wf_Aprime.{0} wf_Rcomp count_transport P δ
  intro P _ _ δ hwf hδ
  constructor
  · rintro ⟨T, K, hT, hreal, hdim⟩
    obtain ⟨h1, h2⟩ := realizesCountable_downsetIso ell2 P T K hreal
    exact thm_wf_nec P δ hwf hδ ⟨T, closedSumSub K, hT, h1, fun p S hS hpS hins => by
      rw [h2 p S hS hpS hins]
      exact hdim p⟩
  · rintro ⟨hchain, hinf⟩
    rcases hwf with hwf | hwf
    · exact hsuff P δ hwf hδ hchain hinf
    · have : Countable Pᵒᵈ := Function.Injective.countable OrderDual.ofDual.injective
      obtain ⟨T, K, hT, hreal, hdim⟩ := hsuff Pᵒᵈ (fun p => δ (OrderDual.ofDual p)) hwf
        (fun p => hδ (OrderDual.ofDual p))
        (fun p q hp hq => (hchain (OrderDual.ofDual p) (OrderDual.ofDual q) hp hq).symm)
        (hinf.imp (fun h => (Equiv.infinite_iff OrderDual.ofDual).2 h) fun ⟨p, hp⟩ => ⟨OrderDual.toDual p, hp⟩)
      let e : P ≃o (Pᵒᵈ)ᵒᵈ :=
        { toEquiv := OrderDual.toDual.trans OrderDual.toDual
          map_rel_iff' := Iff.rfl }
      exact ⟨ContinuousLinearMap.adjoint T, fun p => K (OrderDual.toDual p),
        WFThmFProof.spectralRadius_adjoint_eq_zero hT,
        WFThmFProof.realizesCountable_of_orderIso e (realizesCountable_adjoint.{0} Pᵒᵈ T K hreal),
        fun p => hdim (OrderDual.toDual p)⟩

end ISP
