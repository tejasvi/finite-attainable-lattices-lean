import ISP.Spec13
import ISP.Spec22
import ISP.SpecNonQn
import ISP.SpecGapReal

/-!
# Lean statements: some short sentences of Sections 7, 8 and 9 of version 4 (no proofs)

Paper: T. S. Tomar, "Attainable lattices after a counterexample to the invariant subspace problem", version 4 (Zenodo
10.5281/zenodo.25511091).

* `stmt_hetero_exists` (**Theorem 7.7**, `thm:hetero`, as an existence statement): "Let `A` be built under `(S_u)`, and
  put `ρ_i = …`. Let `B` be a transitive operator on a separable infinite-dimensional space `H_2` with `‖B^i‖ ≤ ρ_i` for
  all `i ≥ 1` (Lemma 7.1), and let `v ∈ H_2 ∖ {0}`. Then `Lat [[A, u ⊗ v^*], [0, B]] = {0, ℓ² ⊕ 0, ℓ² ⊕ H_2}`". In
  `ISP/Spec19.lean` this is stated for all `A` and `B` with the listed properties. Here: there is such an `A`, and for
  this `A` there is such a `B` on `ℓ²`.
* `stmt_decay_exists` (**Lemma 7.1**, `lem:decay`, first sentence): "Let `ρ_i > 0` for `i ≥ 1`. There is a transitive
  operator `B` on `ℓ²` with `‖B^i‖ ≤ ρ_i` for all `i ≥ 1`."
* `stmt_ex_nonqn_square`, `stmt_ex_nonqn_V` (the example after **Proposition 8.5**): "For example, the four-element
  poset `2² = {0 < p, q < 1}` with `δ(0) = δ(p) = δ(q) = 1` and `δ(1) = ∞` is excluded by Proposition 8.5(i) for every
  bounded operator on `ℓ²`, since `{0, p, q}` is cover-connected and not a chain, whereas `V` with `δ(a) = ∞` and
  `δ(p) = δ(q) = 1` satisfies the necessary condition in (i) but not the sufficient condition in (ii)."
* `stmt_genpos_sum` (**Lemma 9.7(a)**, `lem:genpos`, second sentence): "Such `T` exist by Theorem 8.4; for an
  `n`-element antichain one can take `c_1 A ⊕ … ⊕ c_n A` with `0 < c_1 < … < c_n` and `A` built under (S) and (Q)." Here
  "such `T`" are quasinilpotent operators that realize the poset, with only infinite-dimensional gaps, and are in
  general position.
* `stmt_restriction_real` (the end of Section 9, the paragraph after the proof of (iii) ⇒ (i) in
  Theorem 9.1): "If `k(0) = 0`, no new least
  element is needed. For instance, the assignments in Corollary 9.2(a) and the first one in (b) come from `M = 2²`, and
  Examples 9.3 and 9.4 come from `M = 2³`; so, for `A` built under (S) and (Q), they are attained by restrictions of `A
  ⊕ 2A` and of `A ⊕ 2A ⊕ 3A` to suitable spaces `𝓡`."
* `stmt_doub_cover`, `stmt_gap_cover` (Subsection 9.2, "Doubling"): "We can iterate such steps, giving the value `1` to
  the new covers `(c, 0) ⋖ (c, 1)` and to every other cover `(m, i) ⋖ (m', j)` the value of `m ⋖ m'`; this is a cover of
  `M`, since for `m < m'' < m'` the element `(m, i) ∨ (m'', 0)` would lie strictly between `(m, i)` and `(m', j)`."

Encoding choices.
* "`A` built under (S) and (Q)" is `IsKBase A` (`ISP/Spec13.lean`): `A` is transitive and quasinilpotent, `‖A‖ ≤ 1`, and
  it has the persistent powers and bounded ratios of Section 3. The statements hold for every such `A` on `ℓ²`. That
  there is such an `A` is `stmt_kbase_exists`.
* "Built under `(S_u)`" is `TVProps A u m ψ` (`ISP/Spec16.lean`), as in `stmt_thm_hetero_gen`, and the bounds `‖B^i‖ ≤
  ρ_i` are written as there.
* `c_1 A ⊕ … ⊕ c_n A` is `scaledSum A c` on `PiLp 2 (Fin n → ℓ²)`. The down-sets of an `n`-element antichain are its
  subsets; they are written as functions `f : Fin n → Bool`, with `H_f = {x : x_i = 0 if f i = false}` (`boolSub`).
* "Attained by a restriction of `T` to a space `𝓡`" is `RestrictionRealizes T L δ`: a separable infinite-dimensional
  Hilbert space `R` with a bounded injective `X : R → H` (the inclusion) and a bounded `S` on `R` with `X S = T X` (so
  `S = T|_𝓡`) and `ran T^r ⊆ ran X` for some `r ≥ 1`; `S` is quasinilpotent, and its lattice is `L` with the gap
  dimensions given by `δ`.
* In `stmt_doub_cover` the lattice is a twisted doubling as in `ISP/Spec18.lean`, with any relation `R` for which it is
  a lattice that is mapped homomorphically onto `M`. `stmt_gap_cover` is the same for `L(M; k, κ)` with arbitrary `k`.
-/

namespace ISP

open scoped InnerProductSpace

section Defs

/-- `c_1 A ⊕ … ⊕ c_n A`. -/
noncomputable def scaledSum (A : ell2 →L[ℂ] ell2) {n : ℕ} (c : Fin n → ℝ) :
    PiLp 2 (fun _ : Fin n => ell2) →L[ℂ] PiLp 2 (fun _ : Fin n => ell2) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ell2)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i => ((c i : ℂ) • A) ∘L ContinuousLinearMap.proj i) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ell2)).toContinuousLinearMap

/-- `H_f`: the vectors whose coordinates `i` with `f i = false` vanish. -/
def boolSub (n : ℕ) (f : Fin n → Bool) : Submodule ℂ (PiLp 2 (fun _ : Fin n => ell2)) where
  carrier := {x | ∀ i, f i = false → x i = 0}
  add_mem' {x y} hx hy i hi := by
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a x hx i hi := by
    change a • x i = 0
    rw [hx i hi, smul_zero]

/-- `(L, δ)` is attained by a quasinilpotent restriction of `T` to a space `𝓡`. -/
def RestrictionRealizes {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (L : Type) [Lattice L]
    (δ : L → L → Bool) : Prop :=
  ∃ (R : Type) (_ : NormedAddCommGroup R) (_ : InnerProductSpace ℂ R) (_ : CompleteSpace R) (X : R →L[ℂ] H)
    (S : R →L[ℂ] R),
    TopologicalSpace.SeparableSpace R ∧ ¬ FiniteDimensional ℂ R ∧ Function.Injective X ∧ X ∘L S = T ∘L X ∧
    (∃ r : ℕ, 1 ≤ r ∧ LinearMap.range ((T ^ r : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ LinearMap.range (X : R →ₗ[ℂ] H)) ∧
    spectralRadius ℂ S = 0 ∧
    ∃ e : L ≃o ↥(Lat S), ∀ a b : L, a ⋖ b →
      HasDim ((e b : Submodule ℂ R) ⊓ (e a : Submodule ℂ R)ᗮ) (if δ a b then 1 else ⊤)

/-- The gap dimensions `1, 1, 1, ∞` on `2² = {0 < p, q < 1}`: `∞` at `1`. -/
noncomputable def sqDelta (x : Fin 2 → Bool) : ℕ∞ := if x = ⊤ then ⊤ else 1

end Defs

/-! ### Section 7 -/

/-- **Lemma 7.1**, first sentence. -/
def stmt_decay_exists : Prop :=
  ∀ ρ : ℕ → ℝ, (∀ i, 1 ≤ i → 0 < ρ i) → ∃ B : ell2 →L[ℂ] ell2, IsTransitive B ∧ ∀ i, 1 ≤ i → ‖B ^ i‖ ≤ ρ i

/-- **Theorem 7.7** as an existence statement. -/
def stmt_hetero_exists : Prop :=
  ∃ (A : ell2 →L[ℂ] ell2) (u : ell2) (m : ℕ → ℕ) (ψ : ℕ → ℕ → ell2) (B : ell2 →L[ℂ] ell2),
    IsTransitive A ∧ ‖A‖ ≤ 1 ∧ spectralRadius ℂ A = 0 ∧ TVProps A u m ψ ∧ IsTransitive B ∧
    (∀ i, 1 ≤ i →
      ‖B ^ i‖ * 2 ^ i * (1 + ratioConst A m (i + 1)) ≤ 1 ∧
      (∀ n, m n = i → ‖B ^ i‖ * 2 ^ i ≤ ‖A ^ i‖) ∧
      ∀ n, 2 ≤ n → m n ≤ i + 2 → ‖B ^ i‖ * 2 ^ i * (1 + ratioConst A m (i + 1) * ‖ψ n 1‖) ≤ 1) ∧
    ∀ v : ell2, v ≠ 0 → Lat (blockOp A ((innerSL ℂ v).smulRight u) B) = {⊥, firstSummand, ⊤}

/-! ### Section 8 -/

/-- **The example after Proposition 8.5**, first half: `p` and `q` are in the same cover-connected component of
`δ⁻¹(1) = {0, p, q}` and are not comparable, and `δ` is not the function of the gap dimensions of any bounded operator
on `ℓ²` with lattice `𝒪(2²)`. -/
def stmt_ex_nonqn_square : Prop :=
  Relation.EqvGen (OneCovAdj sqDelta) sqAtom0 sqAtom1 ∧ ¬ (sqAtom0 ≤ sqAtom1 ∨ sqAtom1 ≤ sqAtom0) ∧
    ¬ AttainsGapsL2 (Fin 2 → Bool) sqDelta

/-- **The example after Proposition 8.5**, second half: `V` with `δ(a) = ∞`, `δ(p) = δ(q) = 1` satisfies the condition
in (i) and not the condition in (ii). -/
def stmt_ex_nonqn_V : Prop :=
  ((∃ x, veeDelta x = ⊤) ∧ ∀ x y, Relation.EqvGen (OneCovAdj veeDelta) x y → x ≤ y ∨ y ≤ x) ∧
    ¬ ∀ x y : Vee, veeDelta x = 1 → veeDelta y = 1 → Relation.EqvGen (fun x y : Vee => x ≤ y) x y → x ≤ y ∨ y ≤ x

/-! ### Section 9 -/

/-- There is an operator `A` on `ℓ²` as in the next two statements. -/
def stmt_kbase_exists : Prop := ∃ A : ell2 →L[ℂ] ell2, IsKBase A

/-- **Lemma 9.7(a)**, second sentence: `c_1 A ⊕ … ⊕ c_n A` is quasinilpotent, its closed invariant subspaces are the
sums of the summands, all gaps are infinite-dimensional, and it is in general position. -/
def stmt_genpos_sum : Prop :=
  ∀ A : ell2 →L[ℂ] ell2, IsKBase A → ∀ (n : ℕ) (c : Fin n → ℝ), 1 ≤ n → (∀ i, 0 < c i) → StrictMono c →
    GPSetting (scaledSum A c) (boolSub n) ∧ InGenPos (scaledSum A c) (boolSub n)

/-- **Restrictions of `A ⊕ 2A` and `A ⊕ 2A ⊕ 3A`** (end of Section 9): the assignments of Corollary 9.2(a), of the first
one in Corollary 9.2(b), and of Examples 9.3 and 9.4. -/
def stmt_restriction_real : Prop :=
  ∀ A : ell2 →L[ℂ] ell2, IsKBase A →
    RestrictionRealizes (scaledSum A ![1, 2]) N5 n5Assign ∧
    RestrictionRealizes (scaledSum A ![1, 2]) Lat6 lat6Both ∧
    (∀ instL : Lattice (GapLat gapH2), IsGapLat gapH2 instL →
      @RestrictionRealizes _ _ _ (scaledSum A ![1, 2, 3]) (GapLat gapH2) instL gapAssign) ∧
    ∀ instL : Lattice (GapLat gap16), IsGapLat gap16 instL →
      @RestrictionRealizes _ _ _ (scaledSum A ![1, 2, 3]) (GapLat gap16) instL gapAssign

/-- **Subsection 9.2**: in a twisted doubling of `M` every cover that is not a new cover `(c, 0) ⋖ (c, 1)` lies over a
cover of `M`. -/
def stmt_doub_cover : Prop :=
  ∀ (M : Type) [Lattice M] [BoundedOrder M] (C : Set M) (R : M → M → Prop) (instL : Lattice (DoubCarrier M C))
    (instB : BoundedOrder (DoubCarrier M C)), IsTwistedLat R instL instB →
    ∀ u v : DoubCarrier M C, u ⋖ v → doubProj u ≠ doubProj v → doubProj u ⋖ doubProj v

/-- The same for `L(M; k, κ)`: every cover that is not vertical lies over a cover of `M`. -/
def stmt_gap_cover : Prop :=
  ∀ D : GapDatum, IsGapDatum D → ∀ instL : Lattice (GapLat D), IsGapLat D instL →
    ∀ u v : GapLat D, u ⋖ v → u.val.1 ≠ v.val.1 → u.val.1 ⋖ v.val.1

end ISP
