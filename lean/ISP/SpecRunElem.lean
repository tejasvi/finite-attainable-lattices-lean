import ISP.SpecAllC

/-!
# Lean statements: a run block for every countable chain, without a premise (no proofs)

The property `RunBlock` (`ISP/SpecAllC.lean`) of the chain of the one-dimensional gaps is what the proof of Theorem 10.1
of "Attainable lattices after a counterexample to the invariant subspace problem", version 4, uses. The paper takes it
from Lemma 10.2, whose proof uses the unicellularity of the operator `𝒱`, which the paper derives from results of Aleman
and Bergman and the Krein-de Branges formula. Lemma 10.2 prescribes the form `√(m_r m_q) sin (θ_q - θ_r)` of the
entries. The property `RunBlock` does not; for it the entries can be chosen, and then no external result is needed.

The proof is elementary and does not use canonical systems. Barría and Davidson (1984) constructed unicellular operators
whose lattices are the ordinal sums `α + X + β*`, where `α` and `β` are countable ordinals and `X` is one of the few
chains then known to be attained. That every countable chain is attained in this way by a compact quasinilpotent
operator, without the bounds on the entries, is contained in a claim of the preprint of Z. He cited in the paper.

* `stmt_runBlock_every`: every countable chain has the property `RunBlock`.
* `stmt_runBlock_strong`: the operator can be chosen compact and quasinilpotent, with entries that are positive real
  numbers above the diagonal.
* `stmt_chain_one_compact_all`: every countably infinite chain is realized by a compact quasinilpotent operator on `ℓ²`
  with one-dimensional spaces `H_p`.

Theorem 10.1 in full is `stmt_allC_full` (`ISP/SpecAllC.lean`). Theorem F and Theorem 11.7 of version 3 are
`stmt_thm_wfiff` (`ISP/Spec22.lean`) and `stmt_thm_wfiff_realizes` (`ISP/A5Use.lean`).
-/

namespace ISP

/-- Every countable chain has a run block. -/
def stmt_runBlock_every : Prop := ∀ (Ξ : Type) [LinearOrder Ξ] [Countable Ξ], RunBlock Ξ

/-- Every countable chain has a run block that is compact and quasinilpotent, with `0 < W_{rq} ≤ √(κ_r κ_q)` for `r < q`
and `W_{rq} = 0` otherwise. -/
def stmt_runBlock_strong : Prop :=
  ∀ (Ξ : Type) [LinearOrder Ξ] [Countable Ξ] (κ : Ξ → ℝ), (∀ q, 0 < κ q) →
    ∃ W : lp (fun _ : Ξ => ℂ) 2 →L[ℂ] lp (fun _ : Ξ => ℂ) 2, IsCompactOperator W ∧ spectralRadius ℂ W = 0 ∧
      (∀ q r, ¬ r < q → W (chainVec q) r = 0) ∧
      (∀ q r, r < q → ∃ a : ℝ, 0 < a ∧ a ≤ Real.sqrt (κ r * κ q) ∧ W (chainVec q) r = a) ∧
      Lat W = {M | ∃ D : Set Ξ, IsLowerSet D ∧ M = chainSub D}

/-- Every countably infinite chain is realized by a compact quasinilpotent operator on `ℓ²` with one-dimensional spaces
`H_p`. -/
def stmt_chain_one_compact_all : Prop :=
  ∀ (P : Type) [LinearOrder P] [Countable P] [Infinite P],
    ∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
      IsCompactOperator T ∧ spectralRadius ℂ T = 0 ∧ RealizesCountable T K ∧ ∀ p, HasDim (K p) 1

end ISP
