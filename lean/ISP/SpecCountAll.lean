import ISP.Spec21

/-!
# Lean statement: necessity in Theorem 10.1 of version 4 (`thm:allcountable`), for every countable poset

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 4 (Zenodo
10.5281/zenodo.25511091), Section 10 "Countable posets", Theorem 10.1 (`thm:allcountable`; Theorem C of the
introduction), and the paragraph "Necessity is elementary" after it.

Version 3 states Theorem 10.1 for countable posets with finite principal ideals; its necessity is
`stmt_thm_countable_nec` (`ISP/Spec21.lean`). Version 4 states Theorem 10.1 for every countable poset. The statement
below is its necessity: the hypothesis `∀ p, Set.Finite {q | q ≤ p}` of `stmt_thm_countable_nec` is dropped, and
nothing else changes.

Encoding choices are those of `ISP/Spec21.lean` and `ISP/Spec7.lean`:
* a countable poset is `(P : Type) [PartialOrder P] [Countable P]`, and `δ : P → {1, ∞}` is `δ : P → ℕ∞` with
  `δ p = 1 ∨ δ p = ⊤`;
* "a lattice isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T`" is `IsDownsetIso T M` for `M : Set P → Submodule ℂ ℓ²`;
* "`dim (M_{S ∪ {p}} ⊖ M_S) = δ(p)` whenever `p ∉ S` and `S, S ∪ {p} ∈ 𝒪(P)`" is
  `HasDim (M (insert p S) ⊓ (M S)ᗮ) (δ p)` for lower sets `S` and `insert p S` with `p ∉ S`;
* quasinilpotent is `spectralRadius ℂ T = 0`.
-/

namespace ISP

open scoped InnerProductSpace

/-- **Theorem 10.1** (version 4, `thm:allcountable`), necessity: let `P` be a countable poset and
`δ : P → {1, ∞}`. If there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism `S ↦ M_S` of
`𝒪(P)` onto `Lat T` with `dim (M_{S ∪ {p}} ⊖ M_S) = δ(p)` whenever `p ∉ S` and `S, S ∪ {p} ∈ 𝒪(P)`, then
`δ⁻¹(1)` is a chain in `P`, and either `P` is infinite or `δ⁻¹(∞) ≠ ∅`. -/
def stmt_thm_allcountable_nec : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞), (∀ p, δ p = 1 ∨ δ p = ⊤) →
    ∀ (T : ell2 →L[ℂ] ell2) (M : Set P → Submodule ℂ ell2), spectralRadius ℂ T = 0 → IsDownsetIso T M →
      (∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
        HasDim (M (insert p S) ⊓ (M S)ᗮ) (δ p)) →
      (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) ∧ (Infinite P ∨ ∃ p, δ p = ⊤)

end ISP
