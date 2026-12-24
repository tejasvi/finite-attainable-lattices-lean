import ISP.SpecAllC
import ISP.Spec23

/-!
# Lean statements: Lemma 10.2 and Theorem 10.1 of version 4 from one external input (no proofs)

Paper: T. S. Tomar, "Attainable lattices after a counterexample to the invariant subspace problem", version 4 (Zenodo
10.5281/zenodo.25511091), Section 10: Lemma 10.2 (`lem:runblock`) and Theorem 10.1 (`thm:allcountable`; Theorem C).

* `stmt_AB25_unicellular_chain`: the external input, for every nonempty countable chain `Ξ`. It is
  `stmt_AB25_unicellular` (`ISP/Spec23.lean`) without the hypothesis that `Ξ` is well-ordered.
* `stmt_AB25_chain_imp`: it implies `stmt_AB25_unicellular`.
* `stmt_lem_runblock_chain`: Lemma 10.2, relative to this input.
* `stmt_runBlock_chain`: every countable chain has the property `RunBlock` (`ISP/SpecAllC.lean`), relative to this
  input.
* `stmt_allC_of_AB25`: Theorem 10.1 in full, relative to this input only.
* `stmt_chain_one_of_AB25`: for every countably infinite chain `P`, a quasinilpotent operator realizes `P` with
  one-dimensional spaces `H_p`, relative to this input only.
* `stmt_chain_one_compact`: the same with a compact quasinilpotent operator, as in the introduction of the paper.

These forms with the premise are kept. The theorems without it are `lem_runblock_all` (`ISP/RunSinMain.lean`),
`runBlock_every`, `allC_full` and `chain_one_compact_all` (`ISP/RunElemMain.lean`).

**The external input and the paper.** In the proof of Lemma 10.2 the masses `m_q > 0`, `q ∈ Ξ`, have the finite sum `L`,
and `I_q = (∑_{r < q} m_r, ∑_{r ≤ q} m_r)`. On `(0, L + 1)` the function `h` is the midpoint of `I_q` on `I_q` and
`h(t) = t` elsewhere, `θ = h / (4 (L + 1))`, and `𝒦` is the space of the `u ∈ L²(0, L + 1)` that are constant a.e. on
each `I_q`. The paper shows, from the results of Aleman and Bergman and the Krein-de Branges formula, that the operator
`(𝒱 u)(t) = -∫_0^t sin(θ(t) - θ(r)) u(r) dr` on `𝒦` is unicellular. This is the statement here; `𝒦`, `θ` and `𝒱` are
`runKSpace`, `runTheta` and `IsVolterraOp`. Their definitions do not use that `Ξ` is well-ordered.
* The paper states the unicellularity for the canonical system with the Hamiltonian `e_θ e_θ^T`, on the space of the
  functions `f` with `e_θ^T f` constant a.e. on each singular interval; `u = e_θ^T f` is the coordinate used here. So
  this statement is the conclusion of the first part of that proof, not a theorem as printed in the article of Aleman
  and Bergman.
* The set `Σ` of the points of `[0, L]` in no `I_q` may be uncountable, for instance for `Ξ = ℚ`. It has measure `0`,
  because the lengths of the `I_q` have the sum `L`. So the values of `θ` on `Σ` do not matter.

**Encoding of Lemma 10.2.**
* `𝔚 e_q = ∑_{r < q} 𝔚_{rq} e_r` is given by its coordinates `(𝔚 e_q)(r)`.
* `𝔚_Y` is `P_Y 𝔚 P_Y`, and (W2) is stated for the closed subspaces of `H_Y = ℓ²(Y)` that are invariant under it. A
  down-set `D` of `Y` is a subset `D ⊆ Y` with `a ∈ D` if `a ∈ Y`, `a ≤ b`, `b ∈ D`.
-/

namespace ISP

open scoped InnerProductSpace

/-- **External input** (first part of the proof of Lemma 10.2, where the paper derives it from results of Aleman and
Bergman and the Krein-de Branges formula): for every nonempty countable chain and all positive summable masses, the
operator `𝒱` on `𝒦 = runKSpace m` is unicellular.
-/
def stmt_AB25_unicellular_chain : Prop :=
  ∀ (Ξ : Type) [LinearOrder Ξ] [Countable Ξ] [Nonempty Ξ] (m : Ξ → ℝ), (∀ q, 0 < m q) → Summable m →
    ∀ V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m), IsVolterraOp m V →
      ∀ M N, M ∈ Lat V → N ∈ Lat V → M ≤ N ∨ N ≤ M

/-- The input for all countable chains contains the input for the well-ordered ones. -/
def stmt_AB25_chain_imp : Prop := stmt_AB25_unicellular_chain → stmt_AB25_unicellular

/-- **Lemma 10.2**, relative to `stmt_AB25_unicellular_chain`. -/
def stmt_lem_runblock_chain : Prop :=
  stmt_AB25_unicellular_chain → ∀ (Ξ : Type) [LinearOrder Ξ] [Countable Ξ] [Nonempty Ξ] (κ : Ξ → ℝ), (∀ q, 0 < κ q) →
    ∃ (m θ : Ξ → ℝ) (W : lp (fun _ : Ξ => ℂ) 2 →L[ℂ] lp (fun _ : Ξ => ℂ) 2),
      (∀ q, 0 < m q ∧ m q ≤ κ q) ∧ Summable m ∧ IsCompactOperator W ∧ spectralRadius ℂ W = 0 ∧
      -- (W1)
      (∀ q r, W (chainVec q) r = if r < q then ((Real.sqrt (m r * m q) * Real.sin (θ q - θ r) : ℝ) : ℂ) else 0) ∧
      (∀ r q, r < q → 0 < θ q - θ r ∧ θ q - θ r < 1 / 4 ∧
        0 < Real.sqrt (m r * m q) * Real.sin (θ q - θ r) ∧
        Real.sqrt (m r * m q) * Real.sin (θ q - θ r) ≤ Real.sqrt (m r * m q)) ∧
      -- (W2)
      (∀ Y : Set Ξ, Y.OrdConnected → ∀ N : Submodule ℂ (lp (fun _ : Ξ => ℂ) 2),
        (IsClosed (N : Set (lp (fun _ : Ξ => ℂ) 2)) ∧ N ≤ chainSub Y ∧
            ∀ x ∈ N, (ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) x ∈ N) ↔
          ∃ D ⊆ Y, (∀ a b, b ∈ D → a ∈ Y → a ≤ b → a ∈ D) ∧ N = chainSub D) ∧
      Lat W = {M | ∃ D : Set Ξ, IsLowerSet D ∧ M = chainSub D}

/-- Every countable chain has a run block, relative to `stmt_AB25_unicellular_chain`. -/
def stmt_runBlock_chain : Prop :=
  stmt_AB25_unicellular_chain → ∀ (Ξ : Type) [LinearOrder Ξ] [Countable Ξ], RunBlock Ξ

/-- **Theorem 10.1** (Theorem C) in full, relative to `stmt_AB25_unicellular_chain` only. -/
def stmt_allC_of_AB25 : Prop := stmt_AB25_unicellular_chain → stmt_allC_full

/-- Every countably infinite chain is realized by a quasinilpotent operator on `ℓ²` with one-dimensional spaces `H_p`,
relative to `stmt_AB25_unicellular_chain` only. -/
def stmt_chain_one_of_AB25 : Prop :=
  stmt_AB25_unicellular_chain → ∀ (P : Type) [LinearOrder P] [Countable P] [Infinite P], RealizedBy P fun _ => 1

/-- Every countably infinite chain is realized by a compact quasinilpotent operator on `ℓ²` with one-dimensional spaces
`H_p`, relative to `stmt_AB25_unicellular_chain` only. -/
def stmt_chain_one_compact : Prop :=
  stmt_AB25_unicellular_chain → ∀ (P : Type) [LinearOrder P] [Countable P] [Infinite P],
    ∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
      IsCompactOperator T ∧ spectralRadius ℂ T = 0 ∧ RealizesCountable T K ∧ ∀ p, HasDim (K p) 1

end ISP
