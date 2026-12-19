import ISP.Spec13
import ISP.Spec16

/-!
# Lean statements: Theorem 7.5 (v3: Theorem 7.7) and Proposition 8.5 of version 2/3 of the paper (no proofs)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 3 (Zenodo
10.5281/zenodo.25404283; and version 2, Zenodo 10.5281/zenodo.25381446):
* **Theorem 7.5** in version 2 = **Theorem 7.7** in version 3 (`thm:hetero`, version 2 l.1109–1116, version 3
  l.1206–1213): the heterogeneous three-element chain `Lat [[A, u ⊗ v^*], [0, B]] = {0, ℓ² ⊕ 0, ℓ² ⊕ H₂}`.
* **Proposition 8.5** (`prop:L7`, version 2 l.1387–1394, version 3 l.1483–1490): the seven-element non-modular
  lattice `L_7` attained by the quasinilpotent operator `T(h, s, k) = (A h + k, 2 ⟨k, ψ⟩, 2 A k)` on
  `H₀ ⊕ ℂ ⊕ H₀` with prescribed gap dimensions (`1` on `0 ⋖ u`, `y₁ ⋖ a`, `𝒞 ⋖ b`, and `∞` on all other covers).

Together with `ISP/Spec.lean`–`ISP/Spec17.lean`, these are the last two numbered results of version 2 of the paper.

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec16.lean`).
* In `stmt_thm_hetero_gen`, the upper bound `‖B^i‖ ≤ ρ_i` with
  `ρ_i = 2^{−i} min {1/(1 + C_{i+1}), θ_i, 1/(1 + C_{i+1} max {‖ψ_n^{(1)}‖ : n ≥ 2, m_n ≤ i + 2})}` (`θ_i = ‖A^i‖`
  if `i ∈ {m_n}` and `1` otherwise) is stated by the equivalent universal inequalities for every `n`.
* In Proposition 8.5, `H₀ ⊕ ℂ ⊕ H₀` is `WithLp 2 (WithLp 2 (H₀ × ℂ) × H₀)` (as in `ISP/Spec4.lean`), and the seven
  subspaces are `⊥`, `uSub = 0 ⊕ ℂ ⊕ 0`, `y1Sub = H₀ ⊕ 0 ⊕ 0`, `aSub = H₀ ⊕ ℂ ⊕ 0`,
  `cSub A ψ = ran (h ↦ (h, ⟨h, ψ⟩, A h))`,
  `bSub A ψ = cSub A ψ ⊔ uSub`, and `⊤`. `IsL7Lat T u y1 a c b` records the exact lattice structure of `L_7` and the
  gap dimensions of all nine covering pairs (`1` on `⊥ ⋖ u`, `y₁ ⋖ a`, `c ⋖ b`; `∞` on the other six).
-/

namespace ISP

open scoped InnerProductSpace

section L7Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `T(h, s, k) = (A h + k, 2 ⟨k, ψ⟩, 2 A k)` on `H ⊕ ℂ ⊕ H = WithLp 2 (WithLp 2 (H × ℂ) × H)` of
Proposition 8.5. -/
noncomputable def opL7 (A : H →L[ℂ] H) (ψ : H) :
    WithLp 2 (WithLp 2 (H × ℂ) × H) →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
  blockOp
    (blockOp A 0 (0 : ℂ →L[ℂ] ℂ))
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.id ℂ H).prod ((2 : ℂ) • innerSL ℂ ψ))
    ((2 : ℂ) • A)

/-- The map `Φ : H → H ⊕ ℂ ⊕ H`, `h ↦ ((h, ⟨h, ψ⟩), A h)`, whose range is `𝒞`. -/
noncomputable def phiL7 (A : H →L[ℂ] H) (ψ : H) : H →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (WithLp 2 (H × ℂ)) H).symm.toContinuousLinearMap ∘L
    (((WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.id ℂ H).prod (innerSL ℂ ψ)).prod A)

/-- `u = 0 ⊕ ℂ ⊕ 0` in `H ⊕ ℂ ⊕ H`. -/
noncomputable def uSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) :=
  prodSub (prodSub ⊥ ⊤) ⊥

/-- `y₁ = H ⊕ 0 ⊕ 0` in `H ⊕ ℂ ⊕ H`. -/
noncomputable def y1SubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) :=
  prodSub firstSummand ⊥

/-- `a = H ⊕ ℂ ⊕ 0` in `H ⊕ ℂ ⊕ H`. -/
noncomputable def aSubL7 : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) :=
  firstSummand

/-- `𝒞 = {(h, ⟨h, ψ⟩, A h) : h ∈ H}` in `H ⊕ ℂ ⊕ H`. -/
noncomputable def cSubL7 (A : H →L[ℂ] H) (ψ : H) : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) :=
  LinearMap.range (phiL7 A ψ : H →ₗ[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H))

/-- `b = 𝒞 + u` in `H ⊕ ℂ ⊕ H`. -/
noncomputable def bSubL7 (A : H →L[ℂ] H) (ψ : H) : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H)) :=
  cSubL7 A ψ ⊔ uSubL7

/-- `Lat T = {0, u, y₁, a, c, b, H} ≅ L_7` with the prescribed gap dimensions (`1` on `0 ⋖ u`, `y₁ ⋖ a`, `c ⋖ b`;
`∞` on the six remaining covers `0 ⋖ y₁`, `0 ⋖ c`, `u ⋖ a`, `u ⋖ b`, `a ⋖ H`, `b ⋖ H`). -/
def IsL7Lat (T : H →L[ℂ] H) (u y1 a c b : Submodule ℂ H) : Prop :=
  Lat T = {⊥, u, y1, a, c, b, ⊤} ∧
  -- the lattice relations of `L_7` (distinctness and order follow from the meets, joins, and covers)
  u ⊓ y1 = ⊥ ∧ u ⊓ c = ⊥ ∧ y1 ⊓ c = ⊥ ∧ a ⊓ c = ⊥ ∧ b ⊓ y1 = ⊥ ∧ a ⊓ b = u ∧
  latSup u y1 = a ∧ latSup u c = b ∧ latSup y1 c = ⊤ ∧
  -- the nine covering pairs with their prescribed gap dimensions
  IsDimOneCover T ⊥ u ∧ IsDimOneCover T y1 a ∧ IsDimOneCover T c b ∧
  IsInfCover T ⊥ y1 ∧ IsInfCover T ⊥ c ∧ IsInfCover T u a ∧ IsInfCover T u b ∧
  IsInfCover T a ⊤ ∧ IsInfCover T b ⊤

end L7Defs

/-- **Theorem 7.5** (v3: **Theorem 7.7**, `thm:hetero`, general form): let `A : ℓ² →L ℓ²` be transitive with
`‖A‖ ≤ 1` and `TVProps A u m ψ`, and let `B` be transitive on a separable infinite-dimensional Hilbert space `H₂`
with `‖B^i‖ ≤ ρ_i` for all `i ≥ 1` and `v ∈ H₂ \ {0}`. Then
`Lat [[A, u ⊗ v^*], [0, B]] = {0, ℓ² ⊕ 0, ℓ² ⊕ H₂}`. -/
def stmt_thm_hetero_gen : Prop :=
  ∀ (H₂ : Type) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [TopologicalSpace.SeparableSpace H₂]
    (A : ell2 →L[ℂ] ell2) (u : ell2) (m : ℕ → ℕ) (ψ : ℕ → ℕ → ell2) (B : H₂ →L[ℂ] H₂) (v : H₂),
    ¬ FiniteDimensional ℂ H₂ → IsTransitive A → ‖A‖ ≤ 1 → TVProps A u m ψ → IsTransitive B → v ≠ 0 →
    (∀ i, 1 ≤ i →
      ‖B ^ i‖ * 2 ^ i * (1 + ratioConst A m (i + 1)) ≤ 1 ∧
      (∀ n, m n = i → ‖B ^ i‖ * 2 ^ i ≤ ‖A ^ i‖) ∧
      ∀ n, 2 ≤ n → m n ≤ i + 2 → ‖B ^ i‖ * 2 ^ i * (1 + ratioConst A m (i + 1) * ‖ψ n 1‖) ≤ 1) →
    Lat (blockOp A ((innerSL ℂ v).smulRight u) B) = {⊥, firstSummand, ⊤}

/-- **Theorem 7.5** (v3: **Theorem 7.7**, `thm:hetero`), for the operator `A` of the construction under `(S_u)`
(when transitive): there exist `m` and `ψ` as in §7 such that for every transitive `B` on a separable
infinite-dimensional `H₂` satisfying the decay bounds `‖B^i‖ ≤ ρ_i` (`i ≥ 1`) and every `v ≠ 0`,
`Lat [[A, (J₁ u) ⊗ v^*], [0, B]] = {0, ℓ² ⊕ 0, ℓ² ⊕ H₂}`. -/
def stmt_thm_hetero_construction : Prop :=
  ∀ (c : A5Data) (u : Blk c.D 1), IsA5Construction c → IsTransitive c.A →
    c.HasP7 → u ∉ Set.range (c.T 1) → c.SatisfiesSu u →
    ∃ (m : ℕ → ℕ) (ψ : ℕ → ℕ → ell2), TVProps c.A (c.J 1 u) m ψ ∧
      ∀ (H₂ : Type) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        [TopologicalSpace.SeparableSpace H₂] (B : H₂ →L[ℂ] H₂) (v : H₂),
        ¬ FiniteDimensional ℂ H₂ → IsTransitive B → v ≠ 0 →
        (∀ i, 1 ≤ i →
          ‖B ^ i‖ * 2 ^ i * (1 + ratioConst c.A m (i + 1)) ≤ 1 ∧
          (∀ n, m n = i → ‖B ^ i‖ * 2 ^ i ≤ ‖c.A ^ i‖) ∧
          ∀ n, 2 ≤ n → m n ≤ i + 2 →
            ‖B ^ i‖ * 2 ^ i * (1 + ratioConst c.A m (i + 1) * ‖ψ n 1‖) ≤ 1) →
        Lat (blockOp c.A ((innerSL ℂ v).smulRight (c.J 1 u)) B) = {⊥, firstSummand, ⊤}

/-- **Proposition 8.5** (`prop:L7`, general form): for any `A` on a separable infinite-dimensional `H` with
`IsKBase A` (`ISP/Spec13.lean`) and any `ψ ∉ ran A^*`, the operator `T = opL7 A ψ` on `H ⊕ ℂ ⊕ H` is quasinilpotent,
has `ker T = uSubL7`, and satisfies `IsL7Lat T uSubL7 y1SubL7 aSubL7 (cSubL7 A ψ) (bSubL7 A ψ)`. -/
def stmt_prop_L7_gen : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (A : H →L[ℂ] H) (ψ : H),
    IsKBase A → ψ ∉ LinearMap.range (ContinuousLinearMap.adjoint A : H →ₗ[ℂ] H) →
    spectralRadius ℂ (opL7 A ψ) = 0 ∧
    uSubL7 = LinearMap.ker (opL7 A ψ : WithLp 2 (WithLp 2 (H × ℂ) × H) →ₗ[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H)) ∧
    IsL7Lat (opL7 A ψ) uSubL7 y1SubL7 aSubL7 (cSubL7 A ψ) (bSubL7 A ψ)

/-- **Proposition 8.5** (`prop:L7`), for the operator `A` of the construction under (S) and (Q) (when transitive):
some `ψ ∉ ran A^*` exists, and for every such `ψ`, `T = opL7 A ψ` on `ℓ² ⊕ ℂ ⊕ ℓ²` is quasinilpotent, has
`ker T = uSubL7`, and has `Lat T = {0, u, y₁, a, 𝒞, b, ℓ² ⊕ ℂ ⊕ ℓ²} ≅ L_7` with the prescribed gap dimensions. -/
def stmt_prop_L7_construction : Prop :=
  ∀ c : A5Data, IsA5Construction c → c.SatisfiesQ → IsTransitive c.A →
    (∃ ψ : ell2, ψ ∉ LinearMap.range (ContinuousLinearMap.adjoint c.A : ell2 →ₗ[ℂ] ell2)) ∧
    ∀ ψ : ell2, ψ ∉ LinearMap.range (ContinuousLinearMap.adjoint c.A : ell2 →ₗ[ℂ] ell2) →
      spectralRadius ℂ (opL7 c.A ψ) = 0 ∧
      uSubL7 = LinearMap.ker (opL7 c.A ψ : WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2) →ₗ[ℂ]
        WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)) ∧
      IsL7Lat (opL7 c.A ψ) uSubL7 y1SubL7 aSubL7 (cSubL7 c.A ψ) (bSubL7 c.A ψ)

end ISP
