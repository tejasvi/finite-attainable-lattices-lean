import ISP.Spec14

/-!
# Lean statements: three inline examples of the paper (no proofs)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem" (titled "Finite attainable
lattices after a counterexample to the invariant subspace problem" in versions 1 and 2).

* The example after Proposition 5.6 (version 1, `main.tex` l.657–659; version 3, l.756–758): for `0 < c ≠ 1`,
  `Lat(A ⊕ cA) = {L₁ ⊕ L₂ : L₁, L₂ ∈ {0, ℓ²}}`, although `A` and `cA` both have spectrum `{0}`
  (`stmt_ex_lat_disjoint`, `stmt_ex_lat_disjoint_construction`).
* **Example 5.8** (iv) (version 1, l.686, in Example 5.8, l.678–692; version 3, l.785): the iterates
  `1 ⊕ ({p} ⊔ C_n) ⊕ 1` and `(1 ⊕ (P₁ ⊔ C_n)) ⊔ C_{n'}` are attainable on `ℓ²` by Theorem 5.7
  (`stmt_ex_K_iter`, `stmt_ex_K_iter_construction`).
* The example after Theorem 8.4 (Theorem D) of versions 2 and 3 (version 3, `main.tex` l.1357–1359): if `A` is built
  under (S) and (Q) and `α ≠ β` are nonzero, then `diag(α, β) ⊕ A` realizes the three-element antichain with gaps
  `(1, 1, ∞)` (`stmt_ex_antichain`, `stmt_ex_antichain_construction`).

As in `ISP/Spec13.lean` and `ISP/Spec14.lean`, each example is stated in a general form, for every operator `A`
with the properties that its proof uses, and for the operator `A` of data satisfying (P1)–(P4), (S) and (Q)
(`IsA5Construction`, `SatisfiesQ`, `ISP/Spec10.lean`) when `A` is transitive.

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec14.lean`).
* `A ⊕ cA` is `blockOp A 0 ((c : ℂ) • A)` on `H ⊕ H`, and `L₁ ⊕ L₂` is `prodSub L₁ L₂`; `L₁, L₂ ∈ {0, ℓ²}` is
  `L_i = ⊥ ∨ L_i = ⊤`. The general form is for `A` with the properties `IsKBase` of §5.3 on a separable space (the
  paper derives the example from Proposition 5.6).
* `diag(α, β) ⊕ A` is `blockOp (α • 1) 0 (blockOp (β • 1) 0 A)` on `ℂ ⊕ (ℂ ⊕ H)`. The three-element antichain is
  `Unit ⊕ (Unit ⊕ Unit)` with the disjoint-sum order, and its summands `ℂ ⊕ 0 ⊕ 0`, `0 ⊕ ℂ ⊕ 0`, `0 ⊕ 0 ⊕ H` are
  `antichainFam` (built with `sumFam`); the gaps `(1, 1, ∞)` are the dimensions of these summands. The general form
  is for `A` transitive and quasinilpotent on an infinite-dimensional Hilbert space (what the Riesz decomposition
  uses).
* In Example 5.8 (iv), `1 ⊕ ({p} ⊔ C_n) ⊕ 1` is `WithTop (WithBot (Unit ⊕ Fin n))` (`n ≥ 1`), and
  `(1 ⊕ (P₁ ⊔ C_n)) ⊔ C_{n'}` is `WithBot (P₁ ⊕ Fin n) ⊕ Fin n'` (`n, n' ≥ 1`) for every triple `(P₁, T₁, c_*) ∈ 𝒦`
  (`InK A t`, `P₁ = t.P`). Attainability is `AttainsWithGaps` (`ISP/Spec14.lean`), with the gap dimensions given by
  Theorem 5.7: infinite-dimensional exactly at the points of the chains `C_n`, `C_{n'}` and at the chain points of
  `P₁` (`t.chain`), one-dimensional elsewhere.
-/

namespace ISP

open scoped InnerProductSpace

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `diag(α, β) ⊕ A` on `ℂ ⊕ (ℂ ⊕ H)`. -/
noncomputable def diagSumOp (α β : ℂ) (A : H →L[ℂ] H) :
    WithLp 2 (ℂ × WithLp 2 (ℂ × H)) →L[ℂ] WithLp 2 (ℂ × WithLp 2 (ℂ × H)) :=
  blockOp (α • ContinuousLinearMap.id ℂ ℂ) 0 (blockOp (β • ContinuousLinearMap.id ℂ ℂ) 0 A)

variable (H) in
/-- The summands `ℂ ⊕ 0 ⊕ 0`, `0 ⊕ ℂ ⊕ 0`, `0 ⊕ 0 ⊕ H` of `ℂ ⊕ (ℂ ⊕ H)`, indexed by the three-element antichain
`Unit ⊕ (Unit ⊕ Unit)`. -/
noncomputable def antichainFam : Unit ⊕ (Unit ⊕ Unit) → Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × H))) :=
  sumFam (fun _ : Unit => (⊤ : Submodule ℂ ℂ)) (sumFam (fun _ : Unit => (⊤ : Submodule ℂ ℂ))
    (fun _ : Unit => (⊤ : Submodule ℂ H)))

/-- `diag(α, β) ⊕ A` realizes the three-element antichain with gaps `(1, 1, ∞)`. -/
def AntichainProps (α β : ℂ) (A : H →L[ℂ] H) : Prop :=
  Realizes (diagSumOp α β A) (antichainFam H) ∧
    Module.finrank ℂ (antichainFam H (Sum.inl ())) = 1 ∧
    Module.finrank ℂ (antichainFam H (Sum.inr (Sum.inl ()))) = 1 ∧
    ¬ FiniteDimensional ℂ (antichainFam H (Sum.inr (Sum.inr ())))

/-- `Lat(A ⊕ cA) = {L₁ ⊕ L₂ : L₁, L₂ ∈ {0, H}}`, and `A`, `cA` have spectrum `{0}`. -/
def LatDisjointProps (A : H →L[ℂ] H) (c : ℝ) : Prop :=
  Lat (blockOp A 0 ((c : ℂ) • A)) =
      {M | ∃ L₁ L₂ : Submodule ℂ H, (L₁ = ⊥ ∨ L₁ = ⊤) ∧ (L₂ = ⊥ ∨ L₂ = ⊤) ∧ M = prodSub L₁ L₂} ∧
    spectrum ℂ A = {0} ∧ spectrum ℂ ((c : ℂ) • A) = {0}

end Defs

/-- The gap dimensions of Example 5.8 (iv) for `1 ⊕ ({p} ⊔ C_n) ⊕ 1`: infinite-dimensional exactly at the points
of `C_n`. -/
def iterBigA (n : ℕ) (p : WithTop (WithBot (Unit ⊕ Fin n))) : Prop :=
  ∃ k : Fin n, p = (((Sum.inr k : Unit ⊕ Fin n) : WithBot (Unit ⊕ Fin n)) : WithTop (WithBot (Unit ⊕ Fin n)))

/-- The gap dimensions of Example 5.8 (iv) for `(1 ⊕ (P₁ ⊔ C_n)) ⊔ C_{n'}`, `P₁ = t.P`: infinite-dimensional
exactly at the points of `C_n` and `C_{n'}` and at the chain points of `P₁`. -/
def iterBigB (t : KTriple) (n n' : ℕ) : WithBot (t.P ⊕ Fin n) ⊕ Fin n' → Prop
  | Sum.inl none => False
  | Sum.inl (some (Sum.inl q)) => t.chain q
  | Sum.inl (some (Sum.inr _)) => True
  | Sum.inr _ => True

/-- The example after Proposition 5.6, general form: for `A` with the properties `IsKBase` of §5.3 on a separable
space and `0 < c ≠ 1`, `Lat(A ⊕ cA) = {L₁ ⊕ L₂ : L₁, L₂ ∈ {0, H}}`, although `A` and `cA` both have spectrum
`{0}`. -/
def stmt_ex_lat_disjoint : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : H →L[ℂ] H), IsKBase A →
    ∀ c : ℝ, 0 < c → c ≠ 1 → LatDisjointProps A c

/-- The example after Proposition 5.6 for the operator `A` of data satisfying (P1)–(P4), (S) and (Q), if it is
transitive: for `0 < c ≠ 1`, `Lat(A ⊕ cA) = {L₁ ⊕ L₂ : L₁, L₂ ∈ {0, ℓ²}}`, and `A`, `cA` have spectrum `{0}`. -/
def stmt_ex_lat_disjoint_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → c.SatisfiesQ → IsTransitive c.A →
    ∀ s : ℝ, 0 < s → s ≠ 1 → LatDisjointProps c.A s

/-- **Example 5.8** (iv), general form: for `A` with the properties `IsKBase` on a separable space, the iterates
`1 ⊕ ({p} ⊔ C_n) ⊕ 1` (`n ≥ 1`) and, for every `(P₁, T₁, c_*) ∈ 𝒦`, `(1 ⊕ (P₁ ⊔ C_n)) ⊔ C_{n'}` (`n, n' ≥ 1`) are
attainable, with the gap dimensions given by Theorem 5.7. -/
def stmt_ex_K_iter : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : H →L[ℂ] H), IsKBase A →
    (∀ n : ℕ, 1 ≤ n → AttainsWithGaps (WithTop (WithBot (Unit ⊕ Fin n))) (iterBigA n)) ∧
    ∀ t : KTriple, InK A t → ∀ n n' : ℕ, 1 ≤ n → 1 ≤ n' →
      AttainsWithGaps (WithBot (t.P ⊕ Fin n) ⊕ Fin n') (iterBigB t n n')

/-- **Example 5.8** (iv) for the operator `A` of data satisfying (P1)–(P4), (S) and (Q), if it is transitive. -/
def stmt_ex_K_iter_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → c.SatisfiesQ → IsTransitive c.A →
    (∀ n : ℕ, 1 ≤ n → AttainsWithGaps (WithTop (WithBot (Unit ⊕ Fin n))) (iterBigA n)) ∧
    ∀ t : KTriple, InK c.A t → ∀ n n' : ℕ, 1 ≤ n → 1 ≤ n' →
      AttainsWithGaps (WithBot (t.P ⊕ Fin n) ⊕ Fin n') (iterBigB t n n')

/-- The example after Theorem 8.4 (Theorem D), general form: for `A` transitive and quasinilpotent on an
infinite-dimensional Hilbert space and nonzero `α ≠ β`, `diag(α, β) ⊕ A` realizes the three-element antichain with
gaps `(1, 1, ∞)`. -/
def stmt_ex_antichain : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H),
    ¬ FiniteDimensional ℂ H → IsTransitive A → spectralRadius ℂ A = 0 →
    ∀ α β : ℂ, α ≠ 0 → β ≠ 0 → α ≠ β → AntichainProps α β A

/-- The example after Theorem 8.4 (Theorem D): if `A` is built under (S) and (Q) (data satisfying (P1)–(P4), (S) and
(Q), with `A` transitive) and `α ≠ β` are nonzero, then `diag(α, β) ⊕ A` realizes the three-element antichain with
gaps `(1, 1, ∞)`. -/
def stmt_ex_antichain_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → c.SatisfiesQ → IsTransitive c.A →
    ∀ α β : ℂ, α ≠ 0 → β ≠ 0 → α ≠ β → AntichainProps α β c.A

end ISP
