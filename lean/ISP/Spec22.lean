import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import ISP.Spec20
import ISP.Spec21

/-!
# Lean statements: well-founded posets — Section 11 (Theorems 11.1 and 11.7 / Theorem F, Corollary 11.2,
# Lemmas 11.3–11.6 and 11.8) of version 3 of the paper (no proofs)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 3 (Zenodo
10.5281/zenodo.25404283), §11 "Well-founded posets" (`main.tex` l.1843–2282): Theorem 11.1 (`thm:wellfounded`),
Corollary 11.2 (`cor:omega2`), Lemmas 11.3–11.6 (`lem:wfqn`, `lem:wfpath`, `lem:Aprime`, `lem:Rcomp`),
Theorem 11.7 / Theorem F (`thm:wfiff` / `thmWF`, l.201–206 and l.2179–2183), and Lemma 11.8 (`lem:runblock`).

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec21.lean`).
* A countable well-founded poset is `(P : Type) [PartialOrder P] [Countable P]` with
  `WellFounded ((· < ·) : P → P → Prop)`; a poset in which every nonempty subset has a maximal element is
  `WellFounded ((· > ·) : P → P → Prop)`.
* "Order type less than `ω · 2`" for a chain `S ⊆ P` in a well-founded poset is `ChainTypeLt P S (Ordinal.omega0 * 2)`:
  `S` is a chain and `Ordinal.type (fun a b : S => (a : P) < b) < Ordinal.omega0 * 2`.
* Corollary 11.2 uses `WithTop ℕ` for the poset `ω + 1` (whose down-set lattice `𝒪(ω + 1)` is the chain `ω + 2`).
* Dual test-vector blocks (`(S_u)` and `(S^*_v)`) are packaged in `DualTVProps`, `TVDualBase`, `stmt_tv_dual_supply`,
  and `stmt_A5_dual_exists` (extending `stmt_A5_exists` with `HasP7Jordan`, `v ∈ K_1 \ ran T_1^*`, and
  `SatisfiesSuStar v`).
* For countably infinite well-founded posets, fixing a bijection `P ≃ ℕ` identifies `P` with a partial order `ord`
  on `ℕ` whose potential is `π(p) = p + 1`, together with a well-order `wo : LinearOrder ℕ` (`WellFounded wo.lt`)
  extending `ord`. The block space is `CountSp κ = lp (blk κ) 2`, and `WFBaseData.op` is the sum of the diagonal
  and the norm-convergent off-diagonal coupling sum over `ℕ × ℕ` (`‖c_{qp}‖ ≤ 4^{-(p+1)} 2^{-(q+1)}`).
* Lemma 11.8 (`stmt_runblock`), whose proof in the paper uses Aleman–Bergman on canonical systems, is stated for
  every nonempty countable well-ordered `(α, <)` on `ℓ²(α) = lp (fun _ : α => ℂ) 2` as a named premise for
  Theorem 11.7 / Theorem F.
-/

namespace ISP

open scoped InnerProductSpace

/-! ### Dual test-vector supply -/

/-- Dual test-vector properties of an operator `B'` of Lemma 7.1 and a vector `v ∉ ran B'^*` along exponents `m`
with dual test vectors `φ n t = φ_n^{(t)}` (Lemma 7.6 at finite stages, `ISP/Spec20.lean`). -/
def DualTVProps (B : ell2 →L[ℂ] ell2) (v : ell2) (m : ℕ → ℕ) (φ : ℕ → ℕ → ell2) : Prop :=
  v ∉ Set.range (ContinuousLinearMap.adjoint B) ∧
  (∀ n t, 1 ≤ t → ‖φ n t‖ ≤ ‖φ n 1‖) ∧
  (∀ n t k, 2 ≤ n → 1 ≤ t → t + 1 ≤ m n → n ≤ k →
    ‖(B ^ m k) (φ n t)‖ ≤ 8 / 2 ^ n * ‖B ^ m k‖) ∧
  ∀ n s t, 2 ≤ n → 1 ≤ s → s + 2 ≤ m n → 1 ≤ t → t + 2 ≤ m n → ∀ e : ℝ, 0 < e →
    ∀ᶠ k in Filter.atTop,
      ‖⟪v, (B ^ (m k - s)) (φ n t)⟫_ℂ - (if s = t then (‖B ^ m k‖ : ℂ) else 0)‖ ≤
        (4 / 2 ^ n + e) * ‖B ^ m k‖

/-- An operator `B'` with both forward (`u`) and dual (`v`) test vectors along a common exponent sequence `m`. -/
def TVDualBase (B : ell2 →L[ℂ] ell2) (u v : ell2) : Prop :=
  IsTransitive B ∧ ‖B‖ ≤ 1 ∧ spectralRadius ℂ B = 0 ∧
    ¬ Function.Surjective (ContinuousLinearMap.adjoint B) ∧
    ∃ (m : ℕ → ℕ) (ψ φ : ℕ → ℕ → ell2), TVProps B u m ψ ∧ DualTVProps B v m φ

/-- Supply of operators `B'` with `TVDualBase` and prescribed decay `‖(β B')^a‖ ≤ ρ_a` (Lemmas 7.1, 7.3, 7.6). -/
def stmt_tv_dual_supply : Prop :=
  ∀ ρ : ℕ → ℝ, (∀ a, 0 < ρ a) → ∃ (B : ell2 →L[ℂ] ell2) (u v : ell2) (β : ℝ),
    TVDualBase B u v ∧ 0 < β ∧ β ≤ 1 ∧ ∀ a, 1 ≤ a → ‖((β : ℂ) • B) ^ a‖ ≤ ρ a

/-- Input from the construction of [10] with both `(S_u)` and `(S^*_v)` (used for Theorem 11.1 with infinite
`δ⁻¹(1)` and Theorem 11.7). -/
def stmt_A5_dual_exists : Prop :=
  ∀ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) →
    ∃ (c : A5Data) (u v : Blk c.D 1) (β : ℝ), IsA5Construction c ∧ c.SatisfiesQ ∧ IsTransitive c.A ∧
      c.HasP7 ∧ c.HasP7Jordan ∧ u ∉ Set.range (c.T 1) ∧ c.SatisfiesSu u ∧
      v ∉ LinearMap.range (ContinuousLinearMap.adjoint (c.T 1) : Blk c.D 1 →ₗ[ℂ] Blk c.D 1) ∧
      c.SatisfiesSuStar v ∧ 0 < β ∧ β ≤ 1 ∧ c.DecayParams β ρ

/-! ### Order-type predicate, adjoint duality, and necessity -/

/-- `S ⊆ P` is a chain of order type `< o` (for a well-founded `P`, the induced `<` on `S` is a well-order). -/
def ChainTypeLt (P : Type) [PartialOrder P] (S : Set P) (o : Ordinal.{0}) : Prop :=
  (∀ p ∈ S, ∀ q ∈ S, p ≤ q ∨ q ≤ p) ∧
  ∀ [IsWellOrder S (fun a b => (a : P) < b)],
    Ordinal.type (fun a b : S => (a : P) < b) < o

/-- Passing to adjoints reverses the realized poset (`P` to `Pᵒᵈ`) while preserving quasinilpotence and every
block subspace `K p`. -/
def stmt_realizesCountable_adjoint : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Type) [PartialOrder P] (T : H →L[ℂ] H) (K : P → Submodule ℂ H),
    RealizesCountable T K →
    RealizesCountable (ContinuousLinearMap.adjoint T) (fun p : Pᵒᵈ => K (OrderDual.ofDual p))

/-- **Necessity of Theorem 11.7 / Theorem F** (l.1859–1861, l.2179–2183, l.201–206), for both well-founded and
co-well-founded countable posets (does not use [10] or Aleman–Bergman). -/
def stmt_thm_wf_nec : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞),
    (WellFounded ((· < ·) : P → P → Prop) ∨ WellFounded ((· > ·) : P → P → Prop)) →
    (∀ p, δ p = 1 ∨ δ p = ⊤) →
    (∃ (T : ell2 →L[ℂ] ell2) (M : Set P → Submodule ℂ ell2), spectralRadius ℂ T = 0 ∧ IsDownsetIso T M ∧
      ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
        HasDim (M (insert p S) ⊓ (M S)ᗮ) (δ p)) →
    (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) ∧ (Infinite P ∨ ∃ p, δ p = ⊤)

/-! ### Main results of Section 11 -/

/-- **Theorem 11.1** (`thm:wellfounded`, l.1849–1855) for finite `δ⁻¹(1)` (uses only `stmt_tv_supply`, no dual
test vectors). -/
def stmt_thm_wellfounded_fin : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞),
    WellFounded ((· < ·) : P → P → Prop) → (∀ p, δ p = 1 ∨ δ p = ⊤) →
    Set.Finite {p : P | δ p = 1} →
    (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) →
    (Infinite P ∨ ∃ p, δ p = ⊤) →
    ∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
      spectralRadius ℂ T = 0 ∧ RealizesCountable T K ∧ ∀ p, HasDim (K p) (δ p)

/-- **Theorem 11.1** (`thm:wellfounded`, l.1849–1855) in full, together with its last sentence (all-`∞`
realizations for nonempty countable well-founded and co-well-founded posets). -/
def stmt_thm_wellfounded : Prop :=
  (∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞),
    WellFounded ((· < ·) : P → P → Prop) → (∀ p, δ p = 1 ∨ δ p = ⊤) →
    ChainTypeLt P {p : P | δ p = 1} (Ordinal.omega0 * 2) →
    (Infinite P ∨ ∃ p, δ p = ⊤) →
    ∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
      spectralRadius ℂ T = 0 ∧ RealizesCountable T K ∧ ∀ p, HasDim (K p) (δ p)) ∧
  ∀ (P : Type) [PartialOrder P] [Countable P] [Nonempty P],
    (WellFounded ((· < ·) : P → P → Prop) ∨ WellFounded ((· > ·) : P → P → Prop)) →
    ∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
      spectralRadius ℂ T = 0 ∧ RealizesCountable T K ∧ ∀ p, HasDim (K p) ⊤

/-- **Corollary 11.2** (`cor:omega2`, l.1872–1875): every assignment of dimensions `1` or `∞` to the gaps of the
chain `ω + 2 = 𝒪(ω + 1)` (encoded by `WithTop ℕ`) is attained by a quasinilpotent operator on `ℓ²`. -/
def stmt_cor_omega2 : Prop :=
  ∀ δ : WithTop ℕ → ℕ∞, (∀ p, δ p = 1 ∨ δ p = ⊤) →
    ∃ (T : ell2 →L[ℂ] ell2) (K : WithTop ℕ → Submodule ℂ ell2),
      spectralRadius ℂ T = 0 ∧ RealizesCountable T K ∧ ∀ p, HasDim (K p) (δ p)

/-- Coordinate projection of `ℓ²(α) = lp (fun _ : α => ℂ) 2` onto a subset `Y ⊆ α`. -/
noncomputable def ell2ProjOn {α : Type} (Y : Set α) :
    lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2 := by
  classical
  have hmem : ∀ x : lp (fun _ : α => ℂ) 2, Memℓp (fun γ => if γ ∈ Y then x γ else 0) 2 := fun x => by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [memℓp_gen_iff hp]; simp only [h2]
    have hx := (memℓp_gen_iff hp).mp (lp.memℓp x); simp only [h2] at hx
    exact Summable.of_nonneg_of_le (fun _ => by positivity) (fun γ => by
      split_ifs <;> simp) hx
  refine LinearMap.mkContinuous
    { toFun := fun x => ⟨fun γ => if γ ∈ Y then x γ else 0, hmem x⟩
      map_add' := fun x y => by
        ext γ
        change (if γ ∈ Y then x γ + y γ else 0) = (if γ ∈ Y then x γ else 0) + (if γ ∈ Y then y γ else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext γ
        change (if γ ∈ Y then c * x γ else 0) = c * (if γ ∈ Y then x γ else 0)
        split_ifs <;> simp }
    1 fun x => by
      rw [one_mul]
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]; simp only [h2]
      have hx := (memℓp_gen_iff hp).mp (lp.memℓp x); simp only [h2] at hx
      have hy := (memℓp_gen_iff hp).mp (hmem x); simp only [h2] at hy
      exact Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity)
        (Summable.tsum_le_tsum (fun γ => by change ‖if γ ∈ Y then x γ else 0‖ ^ (2 : ℝ) ≤ _; split_ifs <;> simp)
          hy hx) (by norm_num)

/-- **Lemma 11.8** (`lem:runblock`, l.2185–2196; named premise for Theorem 11.7 / Theorem F): for every nonempty
countable well-ordered `(α, <)` and positive sequences `κ : α → ℝ`, `ρ : ℕ → ℝ`, there exist `0 < m_γ ≤ κ_γ`,
angles `θ_γ`, and a compact quasinilpotent operator `𝔚` on `ℓ²(α)` satisfying (W1)–(W3). -/
def stmt_runblock : Prop :=
  ∀ (α : Type) [LinearOrder α] [Countable α] [Nonempty α],
    WellFounded ((· < ·) : α → α → Prop) →
    ∀ (κ : α → ℝ) (ρ : ℕ → ℝ), (∀ γ, 0 < κ γ) → (∀ n, 1 ≤ n → 0 < ρ n) →
    ∃ (m θ : α → ℝ) (W : lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2),
      (∀ γ, 0 < m γ ∧ m γ ≤ κ γ) ∧
      IsCompactOperator W ∧ spectralRadius ℂ W = 0 ∧
      (∀ γ' γ, γ' < γ → 0 < θ γ - θ γ' ∧ θ γ - θ γ' < (4 : ℝ)⁻¹) ∧
      (∀ γ γ', W (lp.single 2 γ (1 : ℂ)) γ' =
        if γ' < γ then ((Real.sqrt (m γ' * m γ) * Real.sin (θ γ - θ γ') : ℝ) : ℂ) else 0) ∧
      Lat W = {M | ∃ I : Set α, (∀ a b, b ∈ I → a < b → a ∈ I) ∧
        M = (⨆ γ ∈ I, Submodule.span ℂ {lp.single 2 γ (1 : ℂ)}).topologicalClosure} ∧
      ∀ (Y : Set α), (∀ a b c, a ∈ Y → c ∈ Y → a ≤ b → b ≤ c → b ∈ Y) →
        ∀ n, 1 ≤ n →
          ‖(ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) ^ n‖ ≤ ‖W ^ n‖ ∧ ‖W ^ n‖ ≤ ρ n

/-- **Theorem 11.7 / Theorem F** (`thm:wfiff` / `thmWF`, l.201–206 and l.2179–2183), full equivalence for both
well-founded and co-well-founded countable posets. -/
def stmt_thm_wfiff : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞),
    (WellFounded ((· < ·) : P → P → Prop) ∨ WellFounded ((· > ·) : P → P → Prop)) →
    (∀ p, δ p = 1 ∨ δ p = ⊤) →
    ((∃ (T : ell2 →L[ℂ] ell2) (M : Set P → Submodule ℂ ell2), spectralRadius ℂ T = 0 ∧ IsDownsetIso T M ∧
        ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
          HasDim (M (insert p S) ⊓ (M S)ᗮ) (δ p)) ↔
      (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) ∧ (Infinite P ∨ ∃ p, δ p = ⊤))

/-! ### Shared construction data and Lemmas 11.3–11.6 -/

/-- Cast-free extraction of a scalar from `BlockSp b` (zero on `true`). -/
def blockAsC : (b : Bool) → BlockSp b → ℂ
  | false, z => z
  | true, _ => 0

/-- The running maximum `C̄_N = max_{0 ≤ r ≤ N} C_r` of `ratioConst` (`main.tex` l.1372). -/
noncomputable def barRatioConst (A : ell2 →L[ℂ] ell2) (m : ℕ → ℕ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun r => ratioConst A m r)

/-- Shared data of the §11 constructions on `ℕ` (potential `π(p) = p + 1`, well-order `wo` extending `ord`). -/
structure WFBaseData where
  ord : PartialOrder ℕ
  wo : LinearOrder ℕ
  κ : ℕ → Bool
  B : ℕ → ell2 →L[ℂ] ell2
  β : ℕ → ℝ
  u : ℕ → ell2
  m : ℕ → ℕ → ℕ
  ψ : ℕ → ℕ → ℕ → ell2
  coup : ∀ q p : ℕ, BlockSp (κ p) →L[ℂ] BlockSp (κ q)
  ζ : ℕ → ℕ → ℝ

namespace WFBaseData

/-- The diagonal block operator `D_p = diagOp (κ p) (β_p B_p')` on `BlockSp (κ p)`. -/
noncomputable def diag (d : WFBaseData) (p : ℕ) : BlockSp (d.κ p) →L[ℂ] BlockSp (d.κ p) :=
  diagOp (d.κ p) ((d.β p : ℂ) • d.B p)

/-- The operator `T = ⊕_p A_p + ∑_{q < p} c_{qp}` on `CountSp d.κ` (`main.tex` l.1913). -/
noncomputable def op (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) : CountSp d.κ →L[ℂ] CountSp d.κ := by
  classical
  exact lpDiagCLM d.κ d.diag hB +
    ∑' qp : ℕ × ℕ,
      if d.ord.lt qp.1 qp.2 then lpIncl d.κ qp.1 ∘L d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2 else 0

/-- The shared norm and decay hypotheses (eq:wf1)–(eq:wf2) of §11 (`main.tex` l.1903–1914, `K = 4`, `π(p) = p + 1`)
used by Lemmas 11.3, 11.4 and 11.6 across all three cases of §11. -/
def GoodBase (d : WFBaseData) : Prop :=
  WellFounded d.wo.lt ∧
  (∀ q p, d.ord.lt q p → d.wo.lt q p) ∧
  (∀ p, d.κ p = true →
    IsTransitive (d.B p) ∧ ‖d.B p‖ ≤ 1 ∧ spectralRadius ℂ (d.B p) = 0 ∧
    TVProps (d.B p) (d.u p) (d.m p) (d.ψ p) ∧ 0 < d.β p ∧ d.β p ≤ 1) ∧
  (∀ q p, d.ord.lt q p → d.κ q = true →
    ∃ f : BlockSp (d.κ p) →L[ℂ] ℂ, ∀ x, blockAsEll2 (d.κ q) (d.coup q p x) = f x • d.u q) ∧
  (∀ i, d.κ i = true → Antitone (d.ζ i) ∧ ∀ s, 0 < d.ζ i s) ∧
  (∀ p, d.κ p = true → ∀ e, 1 ≤ e →
    ‖((d.β p : ℂ) • d.B p) ^ e‖ ≤ ((4 : ℝ)⁻¹) ^ ((p + 1) * e) ∧
    ∀ i, d.wo.lt i p → d.κ i = true → (if i < p then 1 else i + 1) ≤ e →
      ‖((d.β p : ℂ) • d.B p) ^ e‖ ≤ d.ζ i (4 * (p + 1) ^ 2 * e)) ∧
  ∀ q p, d.ord.lt q p →
    ‖d.coup q p‖ ≤ ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) ∧
    ∀ i, d.wo.lt i p → d.κ i = true → i < p →
      ‖d.coup q p‖ ≤ ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * d.ζ i (4 * (p + 1))

/-- Extra structure of the finite-`Ξ` construction of Theorem 11.1 (`main.tex` l.1886–1914): generating sets,
condition `(†)`, `ζ`-decay with `C̄_{s + |Ξ| + 2}`, and coupling nondegeneracy. -/
def GoodFin (d : WFBaseData) (N : ℕ) : Prop :=
  d.GoodBase ∧
  Set.Finite {q : ℕ | d.κ q = false} ∧ {q : ℕ | d.κ q = false}.ncard ≤ N ∧
  (∀ a b, d.κ a = false → d.κ b = false → d.ord.le a b ∨ d.ord.le b a) ∧
  (∀ p q, d.ord.lt q p → ∃ g, d.ord.le q g ∧ d.ord.lt g p ∧ d.coup g p ≠ 0) ∧
  (∀ q p₁ p₂, d.ord.lt q p₁ → d.ord.lt q p₂ → d.κ p₁ = false → d.κ p₂ = false →
    d.coup q p₁ ≠ 0 → d.coup q p₂ ≠ 0 → p₁ = p₂) ∧
  (∀ q p, d.ord.lt q p → d.κ q = false → d.κ p = true → d.coup q p ≠ 0 →
    ∃ v : ell2, v ∉ Set.range (ContinuousLinearMap.adjoint ((d.β p : ℂ) • d.B p)) ∧
      ∀ x : BlockSp (d.κ p), blockAsC (d.κ q) (d.coup q p x) = ⟪v, blockAsEll2 (d.κ p) x⟫_ℂ) ∧
  ∀ i, d.κ i = true → ∀ s,
    d.ζ i s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((d.β i : ℂ) • d.B i) ^ s‖ ∧
    ∀ M : ℝ, (M = 0 ∨ ∃ n, 2 ≤ n ∧ d.m i n ≤ s + 2 ∧ M = ‖d.ψ i n 1‖) →
      d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + N + 2) * (1 + M) *
        2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1

end WFBaseData

/-- **Lemma 11.3** (`lem:wfqn`, l.1916–1927): `d.op hB` is quasinilpotent. -/
def stmt_wf_qn : Prop :=
  ∀ (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1), d.GoodBase → spectralRadius ℂ (d.op hB) = 0

/-- **Lemma 11.4** (`lem:wfpath`, l.1929–1956): path expansion and `≻ i` tail norm bound on a convex set `V ⊆ ℕ`
for `s_i = 12 (i + 1)²`. -/
def stmt_wf_path : Prop :=
  ∀ (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1), d.GoodBase →
    ∀ (V : Set ℕ), (∀ a b c, a ∈ V → c ∈ V → d.ord.le a b → d.ord.le b c → b ∈ V) →
    ∀ (i : ℕ), i ∈ V → d.κ i = true →
      let T_V : CountSp d.κ →L[ℂ] CountSp d.κ := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
      let s_i : ℕ := 12 * (i + 1) ^ 2
      ∃ (c_i : ℝ) (c_is : ℕ → ℝ), 0 ≤ c_i ∧ (∀ s, 0 ≤ c_is s) ∧
        ∀ x : CountSp d.κ, (∀ q, q ∉ V → x q = 0) →
          ∃ γ : ℕ → ℂ,
            (∀ s, s_i ≤ s → ‖γ s‖ ≤ c_i * ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ‖x‖) ∧
            (∀ s, 1 ≤ s → s < s_i → ‖γ s‖ ≤ c_is s * ‖x‖) ∧
            ∀ m, 2 ≤ m →
              blockAsEll2 (d.κ i) ((T_V ^ m) x i) =
                (((d.β i : ℂ) • d.B i) ^ m) (blockAsEll2 (d.κ i) (x i)) +
                  ∑ s ∈ Finset.Icc 1 m, γ s • ((((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i)) ∧
              (s_i ≤ m →
                ‖lpProjOn d.κ {q | d.wo.lt i q} ((T_V ^ m) x)‖ ≤
                  c_i * ((m : ℝ) + 1) ^ (m + 2) * d.ζ i m * ‖x‖)

/-- Rank-one coupling `z ↦ ⟨z, v⟩ c'` from `ℓ²` to a Hilbert space `K`. -/
noncomputable def rankOneCLM {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (c' : K) (v : ell2) : ell2 →L[ℂ] K :=
  (InnerProductSpace.toDual ℂ ell2 v).smulRight c'

/-- **Lemma 11.5** (`lem:Aprime`, l.2053–2071): abstract graph-exclusion lemma for `[[T_Y, c' ⊗ v^*], [0, A]]` on
`K ⊕ ℓ²` (applies to both the `ω + k` construction and Theorem 11.7). -/
def stmt_wf_Aprime : Prop :=
  ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T_Y : K →L[ℂ] K) (c' : K) (B : ell2 →L[ℂ] ell2) (u v : ell2) (β : ℝ)
    (m : ℕ → ℕ) (ψ φ : ℕ → ℕ → ell2),
    c' ≠ 0 → IsTransitive B → ‖B‖ ≤ 1 → 0 < β → β ≤ 1 →
    TVProps B u m ψ → DualTVProps B v m φ →
    let A : ell2 →L[ℂ] ell2 := (β : ℂ) • B
    Filter.Tendsto (fun n => ‖T_Y ^ m n‖ / ‖A ^ m n‖) Filter.atTop (nhds 0) →
    Summable (fun a => ratioConst A m (a + 1) * ‖T_Y ^ a‖) →
    Filter.Tendsto
      (fun n => ∑' a : ℕ, if m n ≤ a + 2 then ratioConst A m (a + 1) * ‖φ n 1‖ * ‖T_Y ^ a‖ else 0)
      Filter.atTop (nhds 0) →
    ∀ G : Submodule ℂ (WithLp 2 (K × ell2)),
      G ∈ Lat (blockOp T_Y (rankOneCLM c' v) A) →
      G ⊓ firstSummand = ⊥ →
      (G.map (WithLp.sndₗ 2 ℂ K ell2)).topologicalClosure = ⊤ →
      False

/-- **Lemma 11.6** (`lem:Rcomp`, l.2073–2090): `O(‖A_i^{m_n}‖)` bound on the `R`-components of `T_V^{m_n} x`
(with `F` finite of size `≤ k` feeding into `R`; `F = ∅, k = 0` covers Theorem 11.7). -/
def stmt_wf_Rcomp : Prop :=
  ∀ (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1), d.GoodBase →
    ∀ (V R F : Set ℕ) (k : ℕ),
      (∀ a b c, a ∈ V → c ∈ V → d.ord.le a b → d.ord.le b c → b ∈ V) →
      R ⊆ V → F ⊆ V → Disjoint R F →
      (∀ q ∈ R, d.κ q = false) → (∀ q ∈ F, d.κ q = false) →
      Set.Finite F → F.ncard ≤ k →
      (∀ q ∈ R, ∀ p ∈ V, d.ord.lt q p → d.coup q p ≠ 0 → p ∈ R ∨ p ∈ F ∨ d.κ p = true) →
      (∀ q ∈ F, ∀ p ∈ V, d.ord.lt q p → d.coup q p ≠ 0 → p ∈ F ∨ d.κ p = true) →
      (∀ a b, a ∈ F → b ∈ F → d.ord.le a b ∨ d.ord.le b a) →
      ∀ (i : ℕ), i ∈ V → d.κ i = true →
        let T_V : CountSp d.κ →L[ℂ] CountSp d.κ := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
        let S_R : CountSp d.κ →L[ℂ] CountSp d.κ := lpProjOn d.κ R ∘L d.op hB ∘L lpProjOn d.κ R
        let A_i : ell2 →L[ℂ] ell2 := (d.β i : ℂ) • d.B i
        (∀ b, i + 1 ≤ b → ‖S_R ^ b‖ ≤ ((2 : ℝ)⁻¹) ^ b * ‖A_i ^ b‖) →
        (∀ b, i + 1 ≤ b → ‖S_R ^ b‖ * barRatioConst A_i (d.m i) (2 * b + k + 2) ≤ ((2 : ℝ)⁻¹) ^ b) →
        (∀ s, d.ζ i s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖A_i ^ s‖ ∧
          d.ζ i s * barRatioConst A_i (d.m i) (2 * s + 2 * k + 3) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1) →
        ∀ x : CountSp d.κ, (∀ q, q ∉ V → x q = 0) →
          (∀ r q, d.wo.lt q i → d.κ q = true → (T_V ^ r) x q = 0) →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖lpProjOn d.κ R ((T_V ^ d.m i n) x)‖ ≤ C * ‖A_i ^ d.m i n‖

/-- Choice of finite-`Ξ` well-founded construction data from `stmt_tv_supply`. -/
def stmt_wf_fin_data_exists : Prop :=
  stmt_tv_supply → ∀ (ord : PartialOrder ℕ) (κ : ℕ → Bool),
    WellFounded ord.lt →
    Set.Finite {q : ℕ | κ q = false} →
    (∀ a b, κ a = false → κ b = false → ord.le a b ∨ ord.le b a) →
    ∃ (d : WFBaseData) (N : ℕ), d.ord = ord ∧ d.κ = κ ∧ (∀ p, ‖d.diag p‖ ≤ 1) ∧ d.GoodFin N

/-- Realization of `d.ord` by `d.op` in the finite-`Ξ` case of Theorem 11.1. -/
def stmt_wf_fin_realizes : Prop :=
  ∀ (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (N : ℕ), d.GoodFin N →
    @RealizesCountable _ ℕ _ _ d.ord (d.op hB) (countBlockSub d.κ)

end ISP
