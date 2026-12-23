import ISP.Spec16

/-!
# Lean statements: Theorem 8.4 for general `δ` from the case `δ ≡ ∞` (version 4, end of Section 9; no proofs)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 4, Theorem 8.4
(`thm:distributive`) and the last paragraph of Section 9 "Finite lattices" (after the proof of Theorem 9.1 (iii) ⇒ (i)):
"The equivalence of (i) and (ii) in Theorem 8.4 for general `δ` follows from the case `δ ≡ ∞`. Indeed, let
`Ξ = δ⁻¹(1)` be a chain with `Ξ ≠ P` and let `Ξ_j` be the set of its `j` smallest elements. … `𝒪(P)` with the assignment
given by `δ` is `L(M; k, κ)` with `κ(m, m') = min(k(m), α(m') − α(m))`."

* `stmt_thmDist_inf` (**Theorem 8.4, the case `δ ≡ ∞`**, with its last sentence): every finite nonempty poset `P` is
  realized by a quasinilpotent operator on `ℓ²` all of whose spaces `ℋ_p` are infinite-dimensional.
* `stmt_thmDist_of_inf` (**the deduction**): the case `δ ≡ ∞` implies the equivalence of (i) and (ii) of Theorem 8.4
  for every `δ` (`stmt_thmDist`).

Encoding choices (in addition to `ISP/Spec16.lean`).
* `stmt_thmDist_inf` is `stmt_thmDist_suff` (`ISP/Spec16.lean`) for the constant assignment `δ ≡ ∞`: for it, `δ⁻¹(1)`
  is empty, hence a chain, and `δ⁻¹(∞) ≠ ∅` says that `P` is nonempty. "`T` realizes `P` with `dim ℋ_p = ∞`" is
  `Realizes T K ∧ ∀ p, HasDim (K p) ⊤`, as in `stmt_thmDist_suff`. This is the form of the case `δ ≡ ∞` that the
  deduction uses: the proof of Theorem 9.1 (iii) ⇒ (i) for distributive `M ≅ 𝒪(Q)` starts from an operator realizing
  `1 ⊕ Q` with infinite-dimensional spaces (Lemma 9.7(a)).
* The deduced statement is `stmt_thmDist`, the equivalence of (i) and (ii) of Theorem 8.4 (with the lattice
  isomorphism `S ↦ M_S` of (i)); it does not include the last sentence of Theorem 8.4 (a realization of `P` with
  `dim ℋ_p = δ(p)`), which the closing paragraph does not deduce.
* The premise enters only (ii) ⇒ (i), which is what the closing paragraph concerns; (i) ⇒ (ii) is Corollary 8.2(a),
  (e) and needs no premise.
-/

namespace ISP

/-- **Theorem 8.4** (`thm:distributive`), **the case `δ ≡ ∞`**, with its last sentence: every finite nonempty poset
`P` is realized by a quasinilpotent operator on `ℓ²` with `dim ℋ_p = ∞` for all `p`. -/
def stmt_thmDist_inf : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P], Nonempty P →
    ∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
      spectralRadius ℂ T = 0 ∧ Realizes T K ∧ ∀ p, HasDim (K p) ⊤

/-- **The last paragraph of Section 9**: the equivalence of (i) and (ii) in Theorem 8.4 for general `δ` follows from
the case `δ ≡ ∞`. -/
def stmt_thmDist_of_inf : Prop :=
  stmt_thmDist_inf → stmt_thmDist

end ISP
