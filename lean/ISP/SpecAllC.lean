import ISP.SpecCountAll
import ISP.Spec23

/-!
# Lean statements: Theorem 10.1 of version 4 for every countable poset, relative to a run block (no proofs)

Paper: T. S. Tomar, "Attainable lattices after a counterexample to the invariant subspace problem", version 4 (Zenodo
10.5281/zenodo.25511091), Section 10 "Countable posets": Theorem 10.1 (`thm:allcountable`; Theorem C of the
introduction) and Lemma 10.2 (`lem:runblock`).

* `RunBlock Ξ`: the property of a chain `Ξ` that the proof uses. For all positive numbers `κ_q` there is an operator `W`
  on `ℓ²(Ξ)` that maps `e_q` into the closed span of the `e_r`, `r < q`, with `|⟨W e_q, e_r⟩| ≤ √(κ_r κ_q)`, and whose
  closed invariant subspaces are exactly the `ℓ²(D)`, `D` a down-set of `Ξ`.
* `stmt_allC_realizes`: the sufficiency in Theorem 10.1 with its last sentence ("`T` can be chosen to realize `P` with
  `dim H_p = δ(p)`"), for every countable poset `P` for which `δ⁻¹(1)` has the property `RunBlock`.
* `stmt_allC`: the equivalence of Theorem 10.1, for the same posets. The necessity holds for every countable `P`,
  without a run block (`thm_allcountable_nec`, `ISP/CountAllNec.lean`).
* `stmt_runBlock_finite`, `stmt_runBlock_omega`, `stmt_runBlock_dual`: finite chains and `ω` have the property, and the
  dual of a chain with the property has it. So `ω^op` has it.
* `stmt_allC_finite`, `stmt_allC_omega`, `stmt_allC_omegaOp`, `stmt_allC_top`: Theorem 10.1 with its last sentence,
  without a premise, if `δ⁻¹(1)` is finite, or has the order type `ω` or `ω^op`, or if all gaps are
  infinite-dimensional.
* `stmt_runBlock_wellOrdered`, `stmt_allC_wellOrdered`: relative to `stmt_AB25_unicellular` (`ISP/Spec23.lean`: the
  unicellularity of the operator `𝒱` for well-ordered chains, which the paper derives from results of Aleman and Bergman
  and the Krein-de Branges formula), every countable well-ordered chain has the property, and Theorem 10.1 with its last
  sentence holds if `δ⁻¹(1)` is well-ordered or its dual is well-ordered.
* `stmt_allC_of_runBlock`: if every countable chain has the property, then Theorem 10.1 holds in full
  (`stmt_allC_full`).

Every countable chain has the property (`runBlock_every`), and Theorem 10.1 holds in full without a premise
(`allC_full`; both in `ISP/RunElemMain.lean`). The forms with a premise are kept.

Encoding choices (in addition to `ISP/Spec21.lean` and `ISP/SpecCountAll.lean`), and differences from the text.
* "`T` realizes `P`" is `RealizesCountable T K`, with `H_p = K p`; `δ : P → {1, ∞}` is `δ : P → ℕ∞` with values `1` or
  `⊤`; the lattice isomorphism `S ↦ M_S` with its gaps is `IsDownsetIso` with `HasDim`, as in
  `stmt_thm_allcountable_nec`.
* The paper proves the sufficiency for every countable `P`, with Lemma 10.2 for the chain `δ⁻¹(1)`. Here the property
  `RunBlock` of this chain is a hypothesis.
* `RunBlock` asks for less than Lemma 10.2: there `W` is also compact and quasinilpotent, the entries are `√(m_r m_q)
  sin (θ_q - θ_r)` with summable masses `m_q ≤ κ_q`, and (W2) is stated for the compressions to all convex subsets. The
  statement for convex subsets follows from the one for `Ξ`. `RunBlock` is meant for chains, but the definition does not
  ask for this; in the theorems `δ⁻¹(1)` is a chain. The empty chain has the property.
* The paper uses for `ω^op` the adjoint of the operator for the dual poset; here the adjoint of the run block is used.
* `P` ranges over types in `Type`; a countable poset is isomorphic to one of these.
-/

namespace ISP

open scoped InnerProductSpace

/-- The vectors `e_q` of `ℓ²(Ξ)`. -/
noncomputable def chainVec {Ξ : Type} (q : Ξ) : lp (fun _ : Ξ => ℂ) 2 := by
  classical
  exact lp.single (E := fun _ : Ξ => ℂ) 2 q (1 : ℂ)

/-- `ℓ²(D)`: the closed span of the `e_q`, `q ∈ D`. -/
noncomputable def chainSub {Ξ : Type} (D : Set Ξ) : Submodule ℂ (lp (fun _ : Ξ => ℂ) 2) :=
  closedSumSub (fun q : Ξ => Submodule.span ℂ {chainVec q}) D

/-- The property of the chain of the one-dimensional gaps that is used in the proof of Theorem 10.1. -/
def RunBlock (Ξ : Type) [PartialOrder Ξ] : Prop :=
  ∀ κ : Ξ → ℝ, (∀ q, 0 < κ q) → ∃ W : lp (fun _ : Ξ => ℂ) 2 →L[ℂ] lp (fun _ : Ξ => ℂ) 2,
    (∀ q r, ¬ r < q → W (chainVec q) r = 0) ∧ (∀ q r, ‖W (chainVec q) r‖ ≤ Real.sqrt (κ r * κ q)) ∧
    Lat W = {M | ∃ D : Set Ξ, IsLowerSet D ∧ M = chainSub D}

/-- A quasinilpotent operator on `ℓ²` realizes `P` with `dim H_p = δ(p)`. -/
def RealizedBy (P : Type) [PartialOrder P] (δ : P → ℕ∞) : Prop :=
  ∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
    spectralRadius ℂ T = 0 ∧ RealizesCountable T K ∧ ∀ p, HasDim (K p) (δ p)

/-- `𝒪(P)` is the lattice of a quasinilpotent operator on `ℓ²` whose gaps with label `p` have the dimension `δ(p)`. -/
def AttainedBy (P : Type) [PartialOrder P] (δ : P → ℕ∞) : Prop :=
  ∃ (T : ell2 →L[ℂ] ell2) (M : Set P → Submodule ℂ ell2), spectralRadius ℂ T = 0 ∧ IsDownsetIso T M ∧
    ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) → HasDim (M (insert p S) ⊓ (M S)ᗮ) (δ p)

/-- The condition of Theorem 10.1: `δ⁻¹(1)` is a chain, and `P` is infinite or `δ⁻¹(∞) ≠ ∅`. -/
def GapCond (P : Type) [PartialOrder P] (δ : P → ℕ∞) : Prop :=
  (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) ∧ (Infinite P ∨ ∃ p, δ p = ⊤)

/-- **Theorem 10.1**, sufficiency with its last sentence, if `δ⁻¹(1)` has a run block. -/
def stmt_allC_realizes : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞), (∀ p, δ p = 1 ∨ δ p = ⊤) →
    RunBlock {p : P // δ p = 1} → GapCond P δ → RealizedBy P δ

/-- **Theorem 10.1**, the equivalence, if `δ⁻¹(1)` has a run block. The premise is needed for the sufficiency only: the
necessity is `stmt_thm_allcountable_nec`, for every countable `P`. In fact a poset with a run block is a chain (this is
not proved here), so here the condition that `δ⁻¹(1)` is a chain is already contained in the premise. -/
def stmt_allC : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞), (∀ p, δ p = 1 ∨ δ p = ⊤) →
    RunBlock {p : P // δ p = 1} → (AttainedBy P δ ↔ GapCond P δ)

/-- Finite chains have run blocks. -/
def stmt_runBlock_finite : Prop := ∀ (Ξ : Type) [LinearOrder Ξ] [Finite Ξ], RunBlock Ξ

/-- `ω` has a run block (Donoghue). -/
def stmt_runBlock_omega : Prop := RunBlock ℕ

/-- The dual of a countable chain with a run block has a run block. -/
def stmt_runBlock_dual : Prop := ∀ (Ξ : Type) [LinearOrder Ξ] [Countable Ξ], RunBlock Ξ → RunBlock Ξᵒᵈ

/-- **Theorem 10.1** with its last sentence, if `δ⁻¹(1)` is finite. -/
def stmt_allC_finite : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞), (∀ p, δ p = 1 ∨ δ p = ⊤) →
    Finite {p : P // δ p = 1} → (AttainedBy P δ ↔ GapCond P δ) ∧ (GapCond P δ → RealizedBy P δ)

/-- **Theorem 10.1** with its last sentence, if `δ⁻¹(1)` has the order type `ω`. Then the condition of the theorem is
satisfied. -/
def stmt_allC_omega : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞), (∀ p, δ p = 1 ∨ δ p = ⊤) →
    Nonempty ({p : P // δ p = 1} ≃o ℕ) → AttainedBy P δ ∧ RealizedBy P δ

/-- **Theorem 10.1** with its last sentence, if `δ⁻¹(1)` has the order type `ω^op`. -/
def stmt_allC_omegaOp : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞), (∀ p, δ p = 1 ∨ δ p = ⊤) →
    Nonempty ({p : P // δ p = 1} ≃o ℕᵒᵈ) → AttainedBy P δ ∧ RealizedBy P δ

/-- **Theorem 10.1** for `δ ≡ ∞`: every nonempty countable poset is realized by a quasinilpotent operator on `ℓ²` with
infinite-dimensional spaces `H_p`. -/
def stmt_allC_top : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] [Nonempty P], RealizedBy P fun _ => ⊤

/-- Countable well-ordered chains have run blocks, from the unicellularity of the operator `𝒱`, which the paper derives
from results of Aleman and Bergman and the Krein-de Branges formula. A theorem without this premise is `runBlock_every`.
-/
def stmt_runBlock_wellOrdered : Prop :=
  stmt_AB25_unicellular → ∀ (Ξ : Type) [LinearOrder Ξ] [Countable Ξ], WellFounded ((· < ·) : Ξ → Ξ → Prop) → RunBlock Ξ

/-- **Theorem 10.1** with its last sentence, from the unicellularity of the operator `𝒱` as in
`stmt_runBlock_wellOrdered`, if every nonempty subset of `δ⁻¹(1)` has a least element, or every nonempty subset has a
greatest element. A theorem without this premise is `allC_full`. -/
def stmt_allC_wellOrdered : Prop :=
  stmt_AB25_unicellular → ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞), (∀ p, δ p = 1 ∨ δ p = ⊤) →
    (WellFounded ((· < ·) : {p : P // δ p = 1} → {p : P // δ p = 1} → Prop) ∨
      WellFounded ((· > ·) : {p : P // δ p = 1} → {p : P // δ p = 1} → Prop)) →
    (AttainedBy P δ ↔ GapCond P δ) ∧ (GapCond P δ → RealizedBy P δ)

/-- **Theorem 10.1** (Theorem C) in full. -/
def stmt_allC_full : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞), (∀ p, δ p = 1 ∨ δ p = ⊤) →
    (AttainedBy P δ ↔ GapCond P δ) ∧ (GapCond P δ → RealizedBy P δ)

/-- If every countable chain has a run block, then Theorem 10.1 holds in full. -/
def stmt_allC_of_runBlock : Prop :=
  (∀ (Ξ : Type) [LinearOrder Ξ] [Countable Ξ], RunBlock Ξ) → stmt_allC_full

end ISP
