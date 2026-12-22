import ISP.SpecGap

/-!
# Lean statement: down-set lattices with a chain of one-dimensional gaps (version 4)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 4 (`main.tex`,
section `sec:gappatterns`). References are to LaTeX labels. This statement was moved here from `ISP/SpecGapEx.lean`
(audited there); it is proved in `ISP/GapChainA.lean`–`ISP/GapChainC.lean` (`ISP.gap_chain`).

* **The paragraph after the proof of (iii) ⇒ (i) of `thm:gappatterns`** (`stmt_gap_chain`): for a finite poset `P`
  whose `1`-labelled points `Ξ` form a chain `Ξ ≠ P`, the down-sets `S` with `S ∖ Ξ = m` are the `m ∪ Ξ_j`,
  `α(m) ≤ j ≤ α(m) + k(m)`, and `𝒪(P)` with its gap assignment is `L(𝒪(P ∖ Ξ); k, κ)` with
  `κ(m, m') = min(k(m), α(m') − α(m))`.

Encoding choices (in addition to `ISP/SpecEx9.lean` and `ISP/SpecGap.lean`).
* In `stmt_gap_chain`, the labels are `lab : P → Bool` (`true` for `1`), `Ξ = {p | lab p = true}`, the gap assignment
  of `𝒪(P)` is `labelAssign lab` (`ISP/SpecEx9.lean`), `P ∖ Ξ` is the subtype `{p // lab p = false}`, `α(m)` is
  `chainAlpha lab m`, and `Ξ_j` (the `j` smallest elements of `Ξ`) is `chainInit lab j`.
-/

namespace ISP

section GapChainDefs

/-! ### Down-set lattices with a chain of one-dimensional gaps -/

/-- `α(m)`: the number of elements of `Ξ = {lab = true}` that lie below some element of `m ∈ 𝒪(P ∖ Ξ)`. -/
noncomputable def chainAlpha {P : Type} [PartialOrder P] [Fintype P] (lab : P → Bool)
    (m : LowerSet {p : P // lab p = false}) : ℕ := by
  classical exact (Finset.univ.filter (fun ξ : P => lab ξ = true ∧ ∃ q ∈ m, ξ ≤ (q : P))).card

/-- `Ξ_j`: the set of the `j` smallest elements of the chain `Ξ = {lab = true}` (the `ξ ∈ Ξ` with fewer than `j`
elements of `Ξ` below them). -/
noncomputable def chainInit {P : Type} [PartialOrder P] [Fintype P] (lab : P → Bool) (j : ℕ) : Set P := by
  classical exact {ξ | lab ξ = true ∧ (Finset.univ.filter (fun ξ' : P => lab ξ' = true ∧ ξ' < ξ)).card < j}

end GapChainDefs

/-! ### Statement -/

/-- **The paragraph after the proof of (iii) ⇒ (i) of `thm:gappatterns`**: let `Ξ = {lab = true}` be a chain with
`Ξ ≠ P`. Then there is `k : 𝒪(P ∖ Ξ) → ℕ` such that the down-sets `S` of `P` with `S ∖ Ξ = m` are the sets `m ∪ Ξ_j`
with `α(m) ≤ j ≤ α(m) + k(m)`, and `𝒪(P)` with the assignment given by the labels is `L(M; k, κ)` for the gap datum with
`M = 𝒪(P ∖ Ξ)` and `κ(m, m') = min(k(m), α(m') − α(m))`. -/
def stmt_gap_chain : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] (lab : P → Bool),
    IsChain (· ≤ ·) {p | lab p = true} → (∃ p, lab p = false) →
    ∃ k : LowerSet {p : P // lab p = false} → ℕ,
      (∀ (m : LowerSet {p : P // lab p = false}) (S : LowerSet P),
        {q : {p : P // lab p = false} | (q : P) ∈ S} = (m : Set {p : P // lab p = false}) ↔
          ∃ j, chainAlpha lab m ≤ j ∧ j ≤ chainAlpha lab m + k m ∧
            (S : Set P) = Subtype.val '' (m : Set {p : P // lab p = false}) ∪ chainInit lab j) ∧
      let D : GapDatum := ⟨LowerSet {p : P // lab p = false}, k,
        fun m m' => min (k m) (chainAlpha lab m' - chainAlpha lab m)⟩
      IsGapDatum D ∧ ∀ instL : Lattice (GapLat D), IsGapLat D instL → IsGapIso (LowerSet P) (labelAssign lab) D instL

end ISP
