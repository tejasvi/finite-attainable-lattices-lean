import ISP.A5F
import ISP.Main2
import ISP.Main4
import ISP.ExMain

/-!
# One operator with the properties that the paper proves for the operator of [10]

Paper: T. S. Tomar, "Attainable lattices after a counterexample to the invariant subspace problem" (versions 1 and 2:
"Finite attainable lattices after a counterexample to the invariant subspace problem"). [10] is the preprint Claude
(Anthropic), "A counterexample to the invariant subspace problem on ℓ²", Hexagon 2612.00240 (reference [7] in version 1,
[10] in version 2, [11] in versions 3 and 4).
Many results of the paper are about the operator `A` of the construction of [10]. In this record they are proved for the
operator `A` of all data that satisfy the facts used (`IsA5Construction`, transitivity and, where needed, (Q), (P7) and
`(S_u)`). Since such data exist (`ISP/A5F.lean`), there is an operator with all these properties; this is what is stated
and proved here (`operator_exists`, `ex_K_all`, `ex_K_iter_all`). It is not stated that the operator of [10] has them.

* `stmt_operator`: there is a transitive quasinilpotent operator `A` on `ℓ²` with `‖A‖ ≤ 1` such that all of the
  following hold for this one `A`: the properties of Section 3 that the later sections use (`PropsA5S`, `IsKBase`), the
  elementary properties of Lemma 3.4 (`BasicProps`), Theorem 4.4 (`ChainProps`), Corollary 4.5 (`ProductProps`),
  Proposition 5.1 (`VProps`), Proposition 5.6 (`DisjointProps`), Theorem 5.7 (`KClassProps`), the second lattice of
  Example 5.8 (iv) (`KIterProps`), the examples on `A ⊕ cA` and on `diag(α, β) ⊕ A`, the example of Lemma 6.5
  (`TopSumProps`), Theorem 6.7 on the pentagon in the form of Theorem B, for some `x₁` and `U` (`PentagonProps`),
  Theorem 7.7 of versions 3 and 4 (Theorem 7.5 of version 2) (`HeteroProps`), and Proposition 8.5 of versions 2 and 3 on
  the lattice `L_7` (`L7Props`). In `HeteroProps` the bounds for the powers of the second operator are a hypothesis;
  that there are transitive operators with these bounds is not part of the statement.
* `stmt_ex_K_all`, `stmt_ex_K_iter_all`: the lattices of Example 5.8 (i), (iii) and the first lattice of (iv) are
  attainable. No operator `A` occurs in these statements.

The numbers of Sections 3 to 6 are those of all versions. Not included are Corollary 3.2 for every weak cluster point
(`PropsA5S` contains one nonzero cluster point) and the sentences of Theorem 6.7 on similarity (`ISP/Spec15.lean`).
-/

namespace ISP

open scoped InnerProductSpace

/-- Lemma 3.4 for `A`. -/
def BasicProps (A : ell2 →L[ℂ] ell2) : Prop :=
  Function.Injective A ∧ Dense (LinearMap.range (A : ell2 →ₗ[ℂ] ell2) : Set ell2) ∧
    ¬ IsClosed (LinearMap.range (A : ell2 →ₗ[ℂ] ell2) : Set ell2) ∧ ¬ IsUnit A ∧
    ¬ Function.Surjective (ContinuousLinearMap.adjoint A) ∧
    (∀ (μ : ℂ) (v : ell2), A v = μ • v → v = 0) ∧
    ∀ (μ : ℂ) (v : ell2), ContinuousLinearMap.adjoint A v = μ • v → v = 0

/-- Theorem 4.4 (first part of Theorem A of version 1, Theorem D of version 4) for `A`: `Lat 𝒥_n(A)` is a chain with
`n + 1` elements and infinite-dimensional gaps. -/
def ChainProps (A : ell2 →L[ℂ] ell2) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Lat (jordanOp A n) = Set.range (fun k : Fin (n + 1) => jordanSub ell2 n k) ∧
    ∀ k : ℕ, k < n → ¬ FiniteDimensional ℂ ↥(jordanSub ell2 n (k + 1) ⊓ (jordanSub ell2 n k)ᗮ)

/-- Corollary 4.5 (second part of Theorem A of version 1, Theorem D of version 4) for `A`:
`Lat (A ⊗ I + I ⊗ N) = {ℓ² ⊗ V : V ∈ Lat N}` for every cyclic matrix `N`; so every finite product of finite chains is
the lattice of such an operator, with infinite-dimensional gaps. -/
def ProductProps (A : ell2 →L[ℂ] ell2) : Prop :=
  (∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ), IsCyclicMatrix N →
    Lat (tensorOp A N) = tensorSub ell2 n '' matLat N) ∧
  ∀ (r : ℕ) (ns : Fin r → ℕ), ∃ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℂ),
    Nonempty (↥(Lat (tensorOp A N)) ≃o (∀ i : Fin r, Fin (ns i + 1))) ∧
    ∀ a b, IsCoverIn (tensorOp A N) a b → IsInfCover (tensorOp A N) a b

/-- Proposition 5.1, last sentence, for `A`: the poset `{a < b, a < c}` with gap dimensions `1, 1, ∞`. -/
def VProps (A : ell2 →L[ℂ] ell2) : Prop :=
  (∃ y : ell2, y ∉ LinearMap.range (ContinuousLinearMap.adjoint A : ell2 →ₗ[ℂ] ell2)) ∧
  ∀ y : ell2, y ∉ LinearMap.range (ContinuousLinearMap.adjoint A : ell2 →ₗ[ℂ] ell2) →
    IsOneTwoSq (opV 0 1 y A) firstSummand (prodSub ⊤ firstSummand) (prodSub ⊤ (prodSub ⊥ ⊤)) ∧
    Module.finrank ℂ (firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × ell2)))) = 1 ∧
    Module.finrank ℂ ↥((prodSub ⊤ firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × ell2)))) ⊓
      (firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × ell2))))ᗮ) = 1 ∧
    ¬ FiniteDimensional ℂ ↥((prodSub ⊤ (prodSub ⊥ ⊤) : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × ell2)))) ⊓
      (firstSummand : Submodule ℂ (WithLp 2 (ℂ × WithLp 2 (ℂ × ell2))))ᗮ)

/-- Proposition 5.6 for `A`: for `(P₁, T₁, c_*) ∈ 𝒦` built from `A`, `n ≥ 1` and `κ > c_*`, every invariant subspace of
`T₁ ⊕ 𝒥_n(κA)` is the sum of its intersections with the two summands, and this operator realizes `P₁ ⊔ C_n`. -/
def DisjointProps (A : ell2 →L[ℂ] ell2) : Prop :=
  ∀ (t : KTriple) (κ : ℝ) (n : ℕ), InK A t → t.cstar < κ → 1 ≤ n →
    (∀ M ∈ Lat (blockOp t.T 0 (jordanOp ((κ : ℂ) • A) n)), M = prodSub (interFst M) (interSnd M)) ∧
    Realizes (blockOp t.T 0 (jordanOp ((κ : ℂ) • A) n)) (sumFam t.Kp (coordSub ell2 n))

/-- Theorem 5.7 (with Lemma 5.5) for the class `𝒦` built from `A`. -/
def KClassProps (A : ell2 →L[ℂ] ell2) : Prop :=
  ∀ t : KTriple, InK A t → KGood A t ∧ (∃ y : t.K, AddBotCond t.T t.Kp y) ∧ ∃ x : t.K, AddTopCond t.T t.Kp x

/-- Example 5.8 (iv), the second lattice, for `A`: for every triple `(P₁, T₁, c_*) ∈ 𝒦` built from `A` and `n, n' ≥ 1`,
`(1 ⊕ (P₁ ⊔ C_n)) ⊔ C_{n'}` is attainable with the gap dimensions given by Theorem 5.7. -/
def KIterProps (A : ell2 →L[ℂ] ell2) : Prop :=
  ∀ t : KTriple, InK A t → ∀ n n' : ℕ, 1 ≤ n → 1 ≤ n' →
    AttainsWithGaps (WithBot (t.P ⊕ Fin n) ⊕ Fin n') (iterBigB t n n')

/-- The example of Lemma 6.5 for `A`: for `x₁ ∉ ran A` and `|κ| > 1`, the lattice of `S₁ = [[A, x₁], [0, 0]]` is a chain
with three elements, and every invariant subspace of `S₁ ⊕ κA` is a sum `L₁ ⊕ L₂`. -/
def TopSumProps (A : ell2 →L[ℂ] ell2) : Prop :=
  ∀ (x₁ : ell2) (κ : ℂ), x₁ ∉ LinearMap.range (A : ell2 →ₗ[ℂ] ell2) → 1 < ‖κ‖ →
    Lat (S1op A x₁) = {⊥, firstSummand, ⊤} ∧
    Lat (blockOp (S1op A x₁) 0 (κ • A)) =
      {L | ∃ L₁ ∈ Lat (S1op A x₁), ∃ L₂ ∈ ({⊥, ⊤} : Set (Submodule ℂ ell2)), L = prodSub L₁ L₂}

/-- Theorem 6.7 on the pentagon for `A`, in the form of Theorem B of version 1 (Theorem E of version 4): for some
`x₁ ∉ ran A`, some unitary `U` with `U (ran A) = ran [A, x₁]` and the bounded operator `V : ℓ² → ℓ² ⊕ ℂ` with
`[A, x₁] V = U A`, the operator `pentOp A x₁ U V` has exactly the five
invariant subspaces of a pentagon, with the gap dimensions `(∞, 1, ∞)` and `(∞, ∞)`. -/
def PentagonProps (A : ell2 →L[ℂ] ell2) : Prop :=
  ∃ (x₁ : ell2) (U : ell2 ≃ₗᵢ[ℂ] ell2) (V : ell2 →L[ℂ] WithLp 2 (ell2 × ℂ)),
    x₁ ∉ LinearMap.range (A : ell2 →ₗ[ℂ] ell2) ∧
    (LinearMap.range (A : ell2 →ₗ[ℂ] ell2)).map (U.toLinearEquiv : ell2 →ₗ[ℂ] ell2) =
      LinearMap.range (Mop A x₁ : WithLp 2 (ell2 × ℂ) →ₗ[ℂ] ell2) ∧
    Mop A x₁ ∘L V = (U.toContinuousLinearEquiv : ell2 →L[ℂ] ell2) ∘L A ∧
    let 𝒜 : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) := prodSub firstSummand ⊥
    let ℬ : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) := firstSummand
    let 𝒞 : Submodule ℂ (WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) :=
      LinearMap.range (graphMap ((U.symm.toContinuousLinearEquiv : ell2 →L[ℂ] ell2) ∘L Mop A x₁) :
        WithLp 2 (ell2 × ℂ) →ₗ[ℂ] WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2))
    IsPentagon (pentOp A x₁ U V) 𝒜 ℬ 𝒞 ∧
      ¬ FiniteDimensional ℂ 𝒜 ∧ Module.finrank ℂ ↥(ℬ ⊓ 𝒜ᗮ) = 1 ∧
      ¬ FiniteDimensional ℂ ℬᗮ ∧ ¬ FiniteDimensional ℂ 𝒞 ∧ ¬ FiniteDimensional ℂ 𝒞ᗮ

/-- Theorem 7.7 of versions 3 and 4 (Theorem 7.5 of version 2) for `A`: there are a vector `u`, exponents `m` and test
vectors `ψ` such that for every transitive `B` on a separable infinite-dimensional space whose powers satisfy the given
bounds, and every `v ≠ 0`, the lattice of `[[A, u ⊗ v^*], [0, B]]` is a chain with three elements. -/
def HeteroProps (A : ell2 →L[ℂ] ell2) : Prop :=
  ∃ (u : ell2) (m : ℕ → ℕ) (ψ : ℕ → ℕ → ell2), TVProps A u m ψ ∧
    ∀ (H₂ : Type) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
      [TopologicalSpace.SeparableSpace H₂] (B : H₂ →L[ℂ] H₂) (v : H₂),
      ¬ FiniteDimensional ℂ H₂ → IsTransitive B → v ≠ 0 →
      (∀ i, 1 ≤ i →
        ‖B ^ i‖ * 2 ^ i * (1 + ratioConst A m (i + 1)) ≤ 1 ∧
        (∀ n, m n = i → ‖B ^ i‖ * 2 ^ i ≤ ‖A ^ i‖) ∧
        ∀ n, 2 ≤ n → m n ≤ i + 2 → ‖B ^ i‖ * 2 ^ i * (1 + ratioConst A m (i + 1) * ‖ψ n 1‖) ≤ 1) →
      Lat (blockOp A ((innerSL ℂ v).smulRight u) B) = {⊥, firstSummand, ⊤}

/-- Proposition 8.5 of versions 2 and 3 for `A`: the lattice `L_7` with its gap dimensions. -/
def L7Props (A : ell2 →L[ℂ] ell2) : Prop :=
  (∃ ψ : ell2, ψ ∉ LinearMap.range (ContinuousLinearMap.adjoint A : ell2 →ₗ[ℂ] ell2)) ∧
  ∀ ψ : ell2, ψ ∉ LinearMap.range (ContinuousLinearMap.adjoint A : ell2 →ₗ[ℂ] ell2) →
    spectralRadius ℂ (opL7 A ψ) = 0 ∧
    uSubL7 = LinearMap.ker (opL7 A ψ : WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2) →ₗ[ℂ]
      WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) ∧
    IsL7Lat (opL7 A ψ) uSubL7 y1SubL7 aSubL7 (cSubL7 A ψ) (bSubL7 A ψ)

/-- There is one transitive quasinilpotent operator on `ℓ²` with all the properties listed above. -/
def stmt_operator : Prop :=
  ∃ A : ell2 →L[ℂ] ell2, IsTransitive A ∧ ‖A‖ ≤ 1 ∧ spectralRadius ℂ A = 0 ∧
    BasicProps A ∧ PropsA5S A ∧ IsKBase A ∧ ChainProps A ∧ ProductProps A ∧ VProps A ∧ DisjointProps A ∧
    KClassProps A ∧ KIterProps A ∧ (∀ s : ℝ, 0 < s → s ≠ 1 → LatDisjointProps A s) ∧
    (∀ α β : ℂ, α ≠ 0 → β ≠ 0 → α ≠ β → AntichainProps α β A) ∧ TopSumProps A ∧ PentagonProps A ∧
    HeteroProps A ∧ L7Props A

/-- **Example 5.8** (i) and (iii): `1 ⊕ 2²` and `2² ⊕ 1` with the given gap dimensions, and the chains with an initial
and a final run of one-dimensional gaps around `n ≥ 1` infinite-dimensional gaps, are attainable. -/
def stmt_ex_K_all : Prop :=
  AttainsWithGaps (WithBot (Unit ⊕ Unit)) (fun p => p = ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))) ∧
  AttainsWithGaps (WithBot (Unit ⊕ Unit)) (fun p => p ≠ ⊥) ∧
  AttainsWithGaps (WithTop (Unit ⊕ Unit)) (fun p => p = ((Sum.inr () : Unit ⊕ Unit) : WithTop (Unit ⊕ Unit))) ∧
  AttainsWithGaps (WithTop (Unit ⊕ Unit)) (fun p => p ≠ ⊤) ∧
  ∀ r n s : ℕ, 1 ≤ n → AttainsWithGaps (Fin (r + n + s)) (fun p => r ≤ p.val ∧ p.val < r + n)

/-- **Example 5.8** (iv), the first lattice: `1 ⊕ ({p} ⊔ C_n) ⊕ 1` is attainable for `n ≥ 1`. -/
def stmt_ex_K_iter_all : Prop :=
  ∀ n : ℕ, 1 ≤ n → AttainsWithGaps (WithTop (WithBot (Unit ⊕ Fin n))) (iterBigA n)

/-! ### Proofs -/

/-- The data of `A5_exists`, without the bounds for the powers. -/
theorem exists_data : ∃ (c : A5Data) (u : Blk c.D 1), IsA5Construction c ∧ c.SatisfiesQ ∧ IsTransitive c.A ∧ c.HasP7 ∧
    u ∉ Set.range (c.T 1) ∧ c.SatisfiesSu u := by
  obtain ⟨c, u, _, h1, h2, h3, h4, h5, h6, -⟩ := A5_exists (fun _ => 1) fun _ => one_pos
  exact ⟨c, u, h1, h2, h3, h4, h5, h6⟩

/-- There is one operator with all the properties. -/
theorem operator_exists : stmt_operator := by
  obtain ⟨c, u, h, hQ, ht, hP, hu, hSu⟩ := exists_data
  have hK := isKBase_construction c h hQ ht
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := abasic_construction c h ht
  exact ⟨c.A, ht, hK.2.2.1, b8 hQ, ⟨b1, b2, b3, b4, b5, b6, b7⟩, propsA5S_of_construction c h ht, hK,
    thmA_first_construction c h ht, thmA_second_construction c h hQ ht, prop_V_construction c h ht,
    prop_disjoint_construction c h hQ ht, thm_K_construction c h hQ ht, (ex_K_iter_construction c h hQ ht).2,
    ex_lat_disjoint_construction c h hQ ht, ex_antichain_construction c h hQ ht,
    fun x₁ κ => lem_disjoint_construction c x₁ κ h ht, thmB_construction c h ht,
    ⟨c.J 1 u, thm_hetero_construction c u h ht hP hu hSu⟩, prop_L7_construction c h hQ ht⟩

/-- **Example 5.8** (i) and (iii). -/
theorem ex_K_all : stmt_ex_K_all := by
  obtain ⟨c, _, h, hQ, ht, -⟩ := exists_data
  exact ex_K_construction c h hQ ht

/-- **Example 5.8** (iv), the first lattice. -/
theorem ex_K_iter_all : stmt_ex_K_iter_all := by
  obtain ⟨c, _, h, hQ, ht, -⟩ := exists_data
  exact (ex_K_iter_construction c h hQ ht).1

end ISP
