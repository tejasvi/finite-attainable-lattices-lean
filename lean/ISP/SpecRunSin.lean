import ISP.SpecAllC
import ISP.Spec22

/-!
# Lean statements: Lemma 10.2 of version 4 and Lemma 11.8 of version 3, without a premise (no proofs)

Paper: T. S. Tomar, "Attainable lattices after a counterexample to the invariant subspace problem", version 4 (Zenodo
10.5281/zenodo.25511091), Lemma 10.2 (`lem:runblock`), and version 3 (Zenodo 10.5281/zenodo.25404283), Lemma 11.8
(`lem:runblock`).

* `stmt_lem_runblock_all`: Lemma 10.2 as printed. It is the conclusion of `stmt_lem_runblock_chain`
  (`ISP/SpecRunAll.lean`), without the premise on the operator `𝒱`.
* `stmt_lem_runblock_decay`: the operator can be chosen so that in addition `‖𝔚_Y^n‖ ≤ ‖𝔚^n‖ ≤ ρ_n` for prescribed
  `ρ_n > 0`, all `n ≥ 1` and all convex sets `Y`. This statement contains Lemma 10.2 of version 4 and Lemma 11.8 of
  version 3 with (W1), (W2) and (W3) as printed, for every countable chain. The intervals of Lemma 11.8 are convex sets,
  so its (W2) for compressions to intervals is the clause on convex sets here.

Lemma 10.2 asserts that masses `m_q ≤ κ_q`, numbers `θ_q` and an operator exist. The paper takes for `θ_q` the values of
the angle function of a canonical system that is built from the masses. The statement does not say this; in the proof in
Lean the `θ_q` are chosen first, and the masses after them. For Lemma 11.8 of version 3 there is also the older
statement `stmt_runblock` (`ISP/Spec22.lean`), for well-ordered chains; it leaves out the clause of (W2) on the lattices
of the compressions.
-/

namespace ISP

/-- **Lemma 10.2.** -/
def stmt_lem_runblock_all : Prop :=
  ∀ (Ξ : Type) [LinearOrder Ξ] [Countable Ξ] [Nonempty Ξ] (κ : Ξ → ℝ), (∀ q, 0 < κ q) →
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

/-- **Lemma 10.2 of version 4 and Lemma 11.8 of version 3 in one statement**, for every countable chain: (W1), (W2) for
all convex sets, and (W3), the prescribed decay of the powers of the operator and of its compressions to convex sets.
The intervals of Lemma 11.8 are convex sets. (`stmt_runblock` leaves out the clause on the lattices of the
compressions.) -/
def stmt_lem_runblock_decay : Prop :=
  ∀ (Ξ : Type) [LinearOrder Ξ] [Countable Ξ] (κ : Ξ → ℝ) (ρ : ℕ → ℝ), (∀ q, 0 < κ q) → (∀ n, 1 ≤ n → 0 < ρ n) →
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
      Lat W = {M | ∃ D : Set Ξ, IsLowerSet D ∧ M = chainSub D} ∧
      -- (W3)
      ∀ Y : Set Ξ, Y.OrdConnected → ∀ n, 1 ≤ n →
        ‖(ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) ^ n‖ ≤ ‖W ^ n‖ ∧ ‖W ^ n‖ ≤ ρ n

end ISP
