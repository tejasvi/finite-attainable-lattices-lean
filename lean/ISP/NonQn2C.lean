import ISP.NonQn2B
import ISP.FunctorIIIA
import ISP.ThmAB

/-!
# `prop:nonqn`(ii): the induction over connected components

`GoodReal Q δ`: some operator on a separable Hilbert space realizes `Q` with `dim K_q = δ(q)` and has spectral blocks.
* Theorem 8.4 (as the hypothesis `stmt_thmDist_suff`) gives `GoodReal` when `δ⁻¹(1)` is a chain and `δ⁻¹(∞) ≠ ∅`
  (`goodReal_dist`); a finite chain with `δ ≡ 1` has it through a nilpotent Jordan block (`goodReal_chain`).
* `GoodReal` passes to disjoint sums (`goodReal_sum`, from `combine`) and along order isomorphisms.
* `goodReal_all`: by strong induction on `|Q|`, splitting off the connected component of an element of `δ⁻¹(1)` that
  is incomparable to another one.
* `prop_nonqn_suff_of : stmt_thmDist_suff → stmt_prop_nonqn_suff`: the space is infinite-dimensional (`δ⁻¹(∞) ≠ ∅`),
  hence unitarily equivalent to `ℓ²` (`FunctorIII.exists_unitary_ell2`), and the realization is transported
  (`DistG1.realizes_conjOp`).
-/

open Filter Topology
open scoped InnerProductSpace

namespace ISP
namespace NonQn2

/-- `Q` is realized with gap dimensions `δ` by an operator with spectral blocks on a separable Hilbert space. -/
def GoodReal (Q : Type) [PartialOrder Q] (δ : Q → ℕ∞) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
    (_ : TopologicalSpace.SeparableSpace E) (T : E →L[ℂ] E) (K : Q → Submodule ℂ E),
    Realizes T K ∧ (∀ q, HasDim (K q) (δ q)) ∧ HasSpecBlocks T

lemma goodReal_sum {A B : Type} [PartialOrder A] [PartialOrder B] {δA : A → ℕ∞} {δB : B → ℕ∞}
    (hA : ∀ a, δA a = 1 ∨ δA a = ⊤) (hB : ∀ b, δB b = 1 ∨ δB b = ⊤) (h₁ : GoodReal A δA) (h₂ : GoodReal B δB) :
    GoodReal (A ⊕ B) (Sum.elim δA δB) := by
  obtain ⟨E₁, _, _, _, _, T₁, K₁, hR₁, hD₁, hB₁⟩ := h₁
  obtain ⟨E₂, _, _, _, _, T₂, K₂, hR₂, hD₂, hB₂⟩ := h₂
  obtain ⟨T, hR, hBl⟩ := combine hR₁ hR₂ hB₁ hB₂
  have hsep : TopologicalSpace.SeparableSpace (WithLp 2 (E₁ × E₂)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.surjective.denseRange.separableSpace
      (WithLp.prodContinuousLinearEquiv 2 ℂ E₁ E₂).symm.continuous
  refine ⟨WithLp 2 (E₁ × E₂), inferInstance, inferInstance, inferInstance, hsep, T, sumFam K₁ K₂, hR,
    hasDim_sumFam (δ := Sum.elim δA δB) ?_ hD₁ hD₂, hBl⟩
  rintro (a | b)
  · exact hA a
  · exact hB b

lemma goodReal_orderIso {Q Q' : Type} [PartialOrder Q] [PartialOrder Q'] (e : Q ≃o Q') {δ' : Q' → ℕ∞}
    (h : GoodReal Q' δ') : GoodReal Q (fun q => δ' (e q)) := by
  obtain ⟨E, _, _, _, _, T, K, hR, hD, hB⟩ := h
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, T, fun q => K (e q),
    realizes_comp_orderIso e hR, fun q => hD (e q), hB⟩

lemma goodReal_dist (hT : stmt_thmDist_suff) (Q : Type) [PartialOrder Q] [Finite Q] (δ : Q → ℕ∞)
    (hδ : ∀ p, δ p = 1 ∨ δ p = ⊤) (hch : ∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) (hinf : ∃ p, δ p = ⊤) :
    GoodReal Q δ := by
  obtain ⟨T, K, hqn, hR, hD⟩ := hT Q δ hδ hch hinf
  exact ⟨ell2, inferInstance, inferInstance, inferInstance, ThmABProof.ell2_separableSpace, T, K, hR, hD,
    hasSpecBlocks_of_qn hqn⟩

lemma goodReal_chain (Q : Type) [PartialOrder Q] [Fintype Q] (δ : Q → ℕ∞) (hall : ∀ q, δ q = 1)
    (htot : ∀ p q : Q, p ≤ q ∨ q ≤ p) : GoodReal Q δ := by
  obtain ⟨k, K, hR, hD⟩ := realizes_chain Q htot
  exact ⟨PiLp 2 (fun _ : Fin k => ℂ), inferInstance, inferInstance, inferInstance, inferInstance,
    jordanOp (0 : ℂ →L[ℂ] ℂ) k, K, hR, fun q => by rw [hall q]; exact hD q, hasSpecBlocks_jordan0⟩

lemma eqvGen_val {Q : Type} [PartialOrder Q] {C : Q → Prop} {a b : {x // C x}}
    (h : Relation.EqvGen (fun x y : {x // C x} => x ≤ y) a b) :
    Relation.EqvGen (fun x y : Q => x ≤ y) a b := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ hxy
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- `Q ≃o C ⊕ Cᶜ` for a set `C` closed under comparability. -/
noncomputable def splitIso {Q : Type} [PartialOrder Q] (C : Q → Prop) [DecidablePred C]
    (hC : ∀ x y, C x → (x ≤ y ∨ y ≤ x) → C y) : ({x // C x} ⊕ {x // ¬ C x}) ≃o Q where
  toEquiv := Equiv.sumCompl C
  map_rel_iff' := by
    rintro (a | b) (a' | b')
    · simp only [Equiv.sumCompl_apply_inl, Sum.inl_le_inl_iff]
      exact Iff.rfl
    · simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
      exact ⟨fun h => absurd (hC _ _ a.2 (Or.inl h)) b'.2, fun h => absurd h Sum.not_inl_le_inr⟩
    · simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
      exact ⟨fun h => absurd (hC _ _ a'.2 (Or.inr h)) b.2, fun h => absurd h Sum.not_inr_le_inl⟩
    · simp only [Equiv.sumCompl_apply_inr, Sum.inr_le_inr_iff]
      exact Iff.rfl

/-- **Every admissible pattern is realized** (relative to Theorem 8.4). -/
theorem goodReal_all (hT : stmt_thmDist_suff) : ∀ (n : ℕ) (Q : Type) [PartialOrder Q] [Fintype Q],
    Fintype.card Q = n → ∀ δ : Q → ℕ∞, (∀ p, δ p = 1 ∨ δ p = ⊤) →
      (∀ p q, δ p = 1 → δ q = 1 → Relation.EqvGen (fun x y : Q => x ≤ y) p q → p ≤ q ∨ q ≤ p) → GoodReal Q δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q _ _ hn δ hδ hcomp
  classical
  by_cases hch : ∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p
  · by_cases hinf : ∃ p, δ p = ⊤
    · exact goodReal_dist hT Q δ hδ hch hinf
    · have hall : ∀ q, δ q = 1 := fun q => (hδ q).resolve_right fun h => hinf ⟨q, h⟩
      exact goodReal_chain Q δ hall fun p q => hch p q (hall p) (hall q)
  · push Not at hch
    obtain ⟨p, q, hp, hq, hpq, hqp⟩ := hch
    let C : Q → Prop := fun x => Relation.EqvGen (fun x y : Q => x ≤ y) p x
    have hC : ∀ x y, C x → (x ≤ y ∨ y ≤ x) → C y := by
      intro x y hx hxy
      rcases hxy with h | h
      · exact Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.rel _ _ h)
      · exact Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))
    have hCq : ¬ C q := fun h => by
      rcases hcomp p q hp hq h with h' | h'
      · exact hpq h'
      · exact hqp h'
    have hCp : C p := Relation.EqvGen.refl _
    have hcardA : Fintype.card {x // C x} < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt hCq
    have hcardB : Fintype.card {x // ¬ C x} < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (fun h => h hCp)
    have hA := ih _ hcardA {x // C x} rfl (fun a => δ a) (fun a => hδ a) (fun a a' ha ha' h => hcomp a a' ha ha'
      (eqvGen_val h))
    have hB := ih _ hcardB {x // ¬ C x} rfl (fun b => δ b) (fun b => hδ b) (fun b b' hb hb' h => hcomp b b' hb hb'
      (eqvGen_val h))
    have hsum := goodReal_sum (A := {x // C x}) (B := {x // ¬ C x}) (δA := fun a => δ a) (δB := fun b => δ b)
      (fun a => hδ a) (fun b => hδ b) hA hB
    have h := goodReal_orderIso (splitIso C hC).symm hsum
    have hfun : (fun x : Q => Sum.elim (fun a : {x // C x} => δ a) (fun b : {x // ¬ C x} => δ b)
        ((splitIso C hC).symm x)) = δ := by
      funext x
      by_cases hx : C x
      · show Sum.elim _ _ ((Equiv.sumCompl C).symm x) = δ x
        rw [Equiv.sumCompl_symm_apply_of_pos hx]
        rfl
      · show Sum.elim _ _ ((Equiv.sumCompl C).symm x) = δ x
        rw [Equiv.sumCompl_symm_apply_of_neg hx]
        rfl
    rw [hfun] at h
    exact h

lemma hasDim_mapSub {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] (U : H₁ ≃ₗᵢ[ℂ] H₂) {K : Submodule ℂ H₁} {d : ℕ∞} (h : HasDim K d) :
    HasDim (DistG1.mapSub U K) d := by
  have e : K ≃ₗ[ℂ] DistG1.mapSub U K := U.toLinearEquiv.submoduleMap K
  rcases h with ⟨hd, hinf⟩ | ⟨n, hn, hfin, hrk⟩
  · exact Or.inl ⟨hd, fun hfd => hinf e.symm.finiteDimensional⟩
  · exact Or.inr ⟨n, hn, e.finiteDimensional, by rw [← e.finrank_eq]; exact hrk⟩

/-- **Proposition `prop:nonqn`(ii)**, relative to Theorem 8.4 (`stmt_thmDist_suff`). -/
theorem prop_nonqn_suff_of (hT : stmt_thmDist_suff) : stmt_prop_nonqn_suff := by
  intro P _ _ δ hδ hinf hcomp
  have := Fintype.ofFinite P
  obtain ⟨E, _, _, _, _, T, K, hR, hD, -⟩ := goodReal_all hT _ P rfl δ hδ hcomp
  obtain ⟨p, hp⟩ := hinf
  have hE : ¬ FiniteDimensional ℂ E := by
    intro hfin
    have h := hD p
    rw [hp] at h
    rcases h with ⟨-, hinf'⟩ | ⟨n, hn, -, -⟩
    · exact hinf' inferInstance
    · exact absurd hn (ENat.top_ne_natCast n)
  obtain ⟨U⟩ := FunctorIII.exists_unitary_ell2 E hE
  exact ⟨DistG1.conjOp U T, fun q => DistG1.mapSub U (K q), DistG1.realizes_conjOp U hR,
    fun q => hasDim_mapSub U (hD q)⟩

end NonQn2
end ISP
