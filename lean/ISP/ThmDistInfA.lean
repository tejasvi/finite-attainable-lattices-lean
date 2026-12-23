import ISP.SpecThmDistInf
import ISP.FunctorIIID2

/-!
# Lemma 9.7(a) and Theorem 9.1 (iii) ⇒ (i) for distributive `M`, from the case `δ ≡ ∞` of Theorem 8.4

`genpos_exists_dist_of_inf : stmt_thmDist_inf → stmt_genpos_exists_dist`. For `M ≅ 𝒪(P)` (`P` finite, nonempty since
`⊥ ≠ ⊤`), the case `δ ≡ ∞` of Theorem 8.4 gives a quasinilpotent `T` on `ℓ²` realizing `P` through
infinite-dimensional `K_p`. The gaps of `Lat T = {K_S : S ∈ 𝒪(P)}` are the spaces `K_p`, so they are
infinite-dimensional, and Lemma 9.7(a) shows that `T` is in general position for `S ↦ K_S`; transport along
`M ≅ 𝒪(P)`.

`thm_gap_iii_i_dist_of_inf`: Theorem 9.1 (iii) ⇒ (i) for distributive `M ≅ 𝒪(P)`, from Theorem 9.8 and the operator
in general position for `M ∪ {0} ≅ 𝒪(1 ⊕ P)`.
-/

namespace ISP

open scoped InnerProductSpace

namespace ThmDistInf

open FunctorIII

/-- **Lemma 9.7(a)** for distributive `M`, from the case `δ ≡ ∞` of Theorem 8.4. -/
theorem genpos_exists_dist_of_inf (hI : stmt_thmDist_inf) : stmt_genpos_exists_dist := by
  intro M _ _ _ hne ⟨P, _, _, ⟨eM⟩⟩
  have hPne : Nonempty P := by
    by_contra hP
    rw [not_nonempty_iff] at hP
    apply hne
    apply eM.injective
    ext x
    exact isEmptyElim x
  obtain ⟨T, K, hqn, hR, hdim⟩ := hI P hPne
  have hgaps : ∀ L L' : Submodule ℂ ell2, IsCoverIn T L L' → ¬ FiniteDimensional ℂ ↥(L' ⊓ Lᗮ) := by
    intro L L' hc
    obtain ⟨p, hp⟩ := realizes_gap hR hc
    rw [hp]
    rcases hdim p with ⟨-, h⟩ | ⟨n, hn, -⟩
    · exact h
    · simp at hn
  have hdi := DistG1.isDownsetIso_of_realizes hR
  let f : LowerSet P → ↥(Lat T) := fun S => ⟨sumSub K (S : Set P), hdi.1 _ S.lower⟩
  have hf : ∀ S S', f S ≤ f S' ↔ S ≤ S' := fun S S' =>
    (hdi.2.2 S S' S.lower S'.lower).symm
  have hfs : Function.Surjective f := by
    intro N
    obtain ⟨S, hS, h⟩ := hdi.2.1 N.1 N.2
    exact ⟨⟨S, hS⟩, Subtype.ext h⟩
  let eL : LowerSet P ≃o ↥(Lat T) := OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hfs
  have hgp := lem_genpos_a ell2 P T K hR hqn hgaps
  refine ⟨T, fun m => sumSub K (eM m : Set P), ⟨⟨⟨eM.trans eL, fun m => rfl⟩, hgaps, hne⟩, hqn⟩, ?_⟩
  intro c d hcd
  exact hgp (eM c) (eM d) fun h => hcd (eM.le_iff_le.1 h)

/-- **Theorem 9.1 (iii) ⇒ (i) for distributive `M`**, from Theorem 9.8 (`stmt_thm_functor_gap`) and the case
`δ ≡ ∞` of Theorem 8.4 (through Lemma 9.7(a)). -/
theorem thm_gap_iii_i_dist_of_inf (hF : stmt_thm_functor_gap.{0}) (hI : stmt_thmDist_inf) :
    stmt_thm_gap_iii_i_dist := by
  intro L _ _ _ δ ⟨D, hD, ⟨P, _, _, ⟨eM⟩⟩, instL, hL, hiso⟩
  refine gapRealizable_of_genpos hF hD ?_ instL hL hiso
  exact genpos_exists_dist_of_inf hI (WithBot D.M) (WithBot.bot_ne_coe (a := (⊤ : D.M)))
    ⟨WithBot P, inferInstance, inferInstance, ⟨eM.withBotCongr.trans (withBotLowerSetIso P)⟩⟩

end ThmDistInf

end ISP
