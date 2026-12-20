import ISP.Spec16

/-!
# Lean statements: countable posets with finite principal ideals — Section 10 (Theorem 10.1, Lemma 10.2) of
# version 3 of the paper, and Donoghue's weighted shift theorem (no proofs)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 3 (Zenodo
10.5281/zenodo.25404283), §10 "Countable posets" (`main.tex` l.1735–1842): Theorem 10.1 (`thm:countable`) and
Lemma 10.2 (`lem:path`), together with Donoghue's unicellularity theorem (`[Don57]`, used in step (iii) of the
proof of Theorem 10.1).

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec16.lean`).
* A countable poset with finite principal ideals is `(P : Type) [PartialOrder P] [Countable P]` with
  `∀ p : P, Set.Finite {q : P | q ≤ p}`.
* For a family of subspaces `K : P → Submodule ℂ H` and `S : Set P`, the closed span `H_S` (l.1738–1740) is
  `closedSumSub K S = (⨆ p ∈ S, K p).topologicalClosure`, and "`T` realizes `P`" is `RealizesCountable T K`
  (nonzero, closed, pairwise orthogonal, total closed span `⊤`, and `Lat T = {closedSumSub K S : IsLowerSet S}`).
* Donoghue's theorem (`stmt_donoghue`) is stated for the weighted backward shift `bShift w` on `ℓ²` with positive
  nonincreasing square-summable weights `w : ℕ → ℝ`: `Lat (bShift w) = {⊤} ∪ Set.range initSpan`, where
  `initSpan k = {x : ell2 | ∀ n ≥ k, x n = 0}`.
* For infinite countable `P` with finite principal ideals, enumerating `P` as a linear extension identifies `P` with
  a partial order `ord` on `ℕ` satisfying `∀ i j, ord.lt i j → i < j` (every `{0, …, n - 1}` is a down-set, and
  `↓j ⊆ {0, …, j}`). The block space is `CountSp κ = lp (fun n : ℕ => BlockSp (κ n)) 2`.
* In `CountData`, the diagonal blocks are `diagOp (κ j) ((β j : ℂ) • B j)` (uniformly contractive, and `‖A_j^e‖ ≤
  4^{-j e}` for `j ≥ 1`, `e ≥ 1`), and each cover coupling `k ⋖ j` (so `k < j`) is scaled by a weight `w k j > 0`
  so that its operator norm is at most `4^{-j}`; the off-diagonal sum `∑'_j ∑_{k < j} …` converges absolutely in
  operator norm.
* Finite `P` in Theorem 10.1 is covered directly by Theorem 8.4 (`ISP/Spec16.lean`).
-/

namespace ISP

open scoped InnerProductSpace

/-! ### Realization for countable posets and Donoghue's weighted shift theorem -/

/-- The closed span `H_S = \overline{\operatorname{span}}_{p ∈ S} K_p`. -/
def closedSumSub {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : P → Submodule ℂ H) (S : Set P) : Submodule ℂ H :=
  (⨆ p ∈ S, K p).topologicalClosure

/-- `T` realizes a (possibly infinite) poset `P` through subspaces `K_p` (l.1738–1740): the `K_p` are nonzero,
closed, pairwise orthogonal, with dense linear span, and `Lat T = {H_S : S ∈ 𝒪(P)}`. -/
def RealizesCountable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [PartialOrder P]
    (T : H →L[ℂ] H) (K : P → Submodule ℂ H) : Prop :=
  (∀ p, K p ≠ ⊥) ∧ (∀ p, IsClosed (K p : Set H)) ∧ Pairwise (fun p q => K p ⟂ K q) ∧
    (⨆ p, K p).topologicalClosure = ⊤ ∧
    Lat T = {M | ∃ S : Set P, IsLowerSet S ∧ M = closedSumSub K S}

/-- The initial span `{x : ℓ² | ∀ n ≥ k, x n = 0}` of the first `k` coordinates. -/
def initSpan (k : ℕ) : Submodule ℂ ell2 where
  carrier := {x : ell2 | ∀ n, k ≤ n → x n = 0}
  add_mem' hx hy n hn := by simp [hx n hn, hy n hn]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx n hn := by simp [hx n hn]

/-- `Memℓp` transfer under a uniform coordinatewise norm bound `‖y n‖ ≤ M * ‖x n‖` (`M ≥ 0`). -/
private theorem memℓp_of_coord_le {E F : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedAddCommGroup (F n)] {M : ℝ} (hM : 0 ≤ M) {f : ∀ n, E n} {g : ∀ n, F n}
    (hf : Memℓp f 2) (h : ∀ n, ‖g n‖ ≤ M * ‖f n‖) : Memℓp g 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [memℓp_gen_iff hp] at hf ⊢
  simp only [h2] at hf ⊢
  exact Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
    rw [← Real.mul_rpow hM (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (h n) (by norm_num)) (hf.mul_left _)

/-- Norm bound helper for `lp E 2`: if `‖y n‖ ≤ M * ‖x n‖` coordinatewise (`M ≥ 0`), then `‖y‖ ≤ M * ‖x‖`. -/
private theorem lp_norm_le_of_coord {E F : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedAddCommGroup (F n)] {M : ℝ} (hM : 0 ≤ M) (x : lp E 2) (y : lp F 2)
    (h : ∀ n, ‖y n‖ ≤ M * ‖x n‖) : ‖y‖ ≤ M * ‖x‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hx : Summable fun n => ‖x n‖ ^ (2 : ℝ) := by
    have := (memℓp_gen_iff hp).mp (lp.memℓp x); simpa [h2] using this
  have hy : Summable fun n => ‖y n‖ ^ (2 : ℝ) := by
    have := (memℓp_gen_iff hp).mp (lp.memℓp y); simpa [h2] using this
  have hpt : ∀ n, ‖y n‖ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ‖x n‖ ^ (2 : ℝ) := fun n => by
    rw [← Real.mul_rpow hM (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (h n) (by norm_num)
  have hsum : ∑' n, ‖y n‖ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ∑' n, ‖x n‖ ^ (2 : ℝ) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hpt hy (hx.mul_left _)
  rw [lp.norm_eq_tsum_rpow hp y, lp.norm_eq_tsum_rpow hp x, h2]
  calc (∑' n, ‖y n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ (M ^ (2 : ℝ) * ∑' n, ‖x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) hsum (by norm_num)
    _ = (M ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∑' n, ‖x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.mul_rpow (by positivity) (tsum_nonneg fun _ => by positivity)
    _ = M * (∑' n, ‖x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_mul hM]; norm_num

/-- The weighted backward shift `(S_w x)_n = w_n x_{n+1}` on `ℓ²` for bounded real weights `w`. -/
noncomputable def bShift (w : ℕ → ℝ) (hw : BddAbove (Set.range fun n => ‖w n‖)) : ell2 →L[ℂ] ell2 := by
  let M : ℝ := max 0 (sSup (Set.range fun n => ‖w n‖))
  have hM0 : 0 ≤ M := le_max_left _ _
  have hMw : ∀ n, ‖w n‖ ≤ M := fun n => (le_csSup hw ⟨n, rfl⟩).trans (le_max_right _ _)
  have hshift : ∀ x : ell2, Memℓp (fun n => x (n + 1)) 2 := fun x => by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff hp]
    exact (summable_nat_add_iff 1).mpr ((memℓp_gen_iff hp).mp (lp.memℓp x))
  have hwx : ∀ x : ell2, Memℓp (fun n => (w n : ℂ) * x (n + 1)) 2 := fun x =>
    memℓp_of_coord_le hM0 (hshift x) fun n => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hMw n) (norm_nonneg _)
  refine LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => (w n : ℂ) * x (n + 1), hwx x⟩
      map_add' := fun x y => by
        ext n
        change (w n : ℂ) * (x (n + 1) + y (n + 1)) = (w n : ℂ) * x (n + 1) + (w n : ℂ) * y (n + 1)
        ring
      map_smul' := fun c x => by
        ext n
        change (w n : ℂ) * (c * x (n + 1)) = c * ((w n : ℂ) * x (n + 1))
        ring }
    M fun x => ?_
  let sx : ell2 := ⟨fun n => x (n + 1), hshift x⟩
  have h1 : ‖(⟨fun n => (w n : ℂ) * x (n + 1), hwx x⟩ : ell2)‖ ≤ M * ‖sx‖ :=
    lp_norm_le_of_coord hM0 sx _ fun n => by
      change ‖(w n : ℂ) * x (n + 1)‖ ≤ M * ‖x (n + 1)‖
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hMw n) (norm_nonneg _)
  have h2 : ‖sx‖ ≤ ‖x‖ := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp sx, lp.norm_eq_tsum_rpow hp x]
    apply Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) _ (by positivity)
    have hx := (memℓp_gen_iff hp).mp (lp.memℓp x)
    have hsp := hx.sum_add_tsum_nat_add 1
    have h0 : 0 ≤ ∑ i ∈ Finset.range 1, ‖x i‖ ^ (2 : ENNReal).toReal :=
      Finset.sum_nonneg fun _ _ => by positivity
    change ∑' n, ‖x (n + 1)‖ ^ (2 : ENNReal).toReal ≤ ∑' n, ‖x n‖ ^ (2 : ENNReal).toReal
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hM0)

/-- **Donoghue's theorem** (`[Don57]`, used in step (iii) of Theorem 10.1): if `w : ℕ → ℝ` is positive,
nonincreasing and square-summable, then `Lat (bShift w) = {⊤} ∪ {initSpan k : k : ℕ}`. -/
def stmt_donoghue : Prop :=
  ∀ (w : ℕ → ℝ) (hw : BddAbove (Set.range fun n => ‖w n‖)),
    (∀ n, 0 < w n) → Antitone w → Summable (fun n => w n ^ 2) →
    Lat (bShift w hw) = {⊤} ∪ Set.range initSpan

/-! ### Top-level statements of Theorem 10.1 -/

/-- **Theorem 10.1** (version 3, `thm:countable`), necessity (does not use [11]): if a quasinilpotent operator `T` on
`ℓ²` has `Lat T ≅ 𝒪(P)` for a countable poset `P` with finite principal ideals and gap dimensions `δ : P → {1, ∞}`,
then `δ⁻¹(1)` is a chain and either `P` is infinite or `δ⁻¹(∞) ≠ ∅`. -/
def stmt_thm_countable_nec : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞),
    (∀ p : P, Set.Finite {q : P | q ≤ p}) → (∀ p, δ p = 1 ∨ δ p = ⊤) →
    ∀ (T : ell2 →L[ℂ] ell2) (M : Set P → Submodule ℂ ell2), spectralRadius ℂ T = 0 → IsDownsetIso T M →
      (∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
        HasDim (M (insert p S) ⊓ (M S)ᗮ) (δ p)) →
      (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) ∧ (Infinite P ∨ ∃ p, δ p = ⊤)

/-- **Theorem 10.1** (version 3, `thm:countable`), sufficiency, with its last sentence: if `P` is a countable poset
with finite principal ideals, `δ : P → {1, ∞}`, `δ⁻¹(1)` is a chain, and either `P` is infinite or `δ⁻¹(∞) ≠ ∅`,
then some quasinilpotent operator `T` on `ℓ²` realizes `P` through subspaces `K_p` with `dim K_p = δ(p)`. -/
def stmt_thm_countable_suff : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞),
    (∀ p : P, Set.Finite {q : P | q ≤ p}) → (∀ p, δ p = 1 ∨ δ p = ⊤) →
    (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) → (Infinite P ∨ ∃ p, δ p = ⊤) →
    ∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
      spectralRadius ℂ T = 0 ∧ RealizesCountable T K ∧ ∀ p, HasDim (K p) (δ p)

/-- **Theorem 10.1** (version 3, `thm:countable`), full equivalence: for a countable poset `P` with finite principal
ideals and `δ : P → {1, ∞}`, there are a quasinilpotent `T` on `ℓ²` and a lattice isomorphism `S ↦ M_S` of `𝒪(P)`
onto `Lat T` with gap dimensions `δ` iff `δ⁻¹(1)` is a chain and either `P` is infinite or `δ⁻¹(∞) ≠ ∅`. -/
def stmt_thm_countable : Prop :=
  ∀ (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞),
    (∀ p : P, Set.Finite {q : P | q ≤ p}) → (∀ p, δ p = 1 ∨ δ p = ⊤) →
    ((∃ (T : ell2 →L[ℂ] ell2) (M : Set P → Submodule ℂ ell2), spectralRadius ℂ T = 0 ∧ IsDownsetIso T M ∧
        ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
          HasDim (M (insert p S) ⊓ (M S)ᗮ) (δ p)) ↔
      (∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) ∧ (Infinite P ∨ ∃ p, δ p = ⊤))

/-- A countable realization gives a lattice isomorphism `S ↦ H_S` of `𝒪(P)` onto `Lat T` with gap `K_p`. -/
def stmt_realizesCountable_downsetIso : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Type) [PartialOrder P] (T : H →L[ℂ] H) (K : P → Submodule ℂ H), RealizesCountable T K →
    IsDownsetIso T (closedSumSub K) ∧
    ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
      closedSumSub K (insert p S) ⊓ (closedSumSub K S)ᗮ = K p

/-! ### Countable block space, construction data, and Lemma 10.2 -/

/-- The countable Hilbert direct sum `⊕_{n : ℕ} BlockSp (κ n)` (`κ : ℕ → Bool`). -/
abbrev CountSp (κ : ℕ → Bool) : Type := lp (blk κ) 2

/-- Cast-free extraction of an `ℓ²` vector from `BlockSp b` (zero on `false`). -/
noncomputable def blockAsEll2 : (b : Bool) → BlockSp b → ell2
  | true, x => x
  | false, _ => 0

/-- Coordinate inclusion `BlockSp (κ i) → CountSp κ`. -/
noncomputable def lpIncl (κ : ℕ → Bool) (i : ℕ) : BlockSp (κ i) →L[ℂ] CountSp κ := by
  classical
  exact LinearMap.mkContinuous
    { toFun := fun v => lp.single 2 i v
      map_add' := fun x y => by ext j; by_cases h : j = i <;> simp [lp.single_apply, h]
      map_smul' := fun c x => by ext j; by_cases h : j = i <;> simp [lp.single_apply, h] }
    1 fun v => by simp [lp.norm_single]

/-- Coordinate projection `CountSp κ → BlockSp (κ i)`. -/
noncomputable def lpProj (κ : ℕ → Bool) (i : ℕ) : CountSp κ →L[ℂ] BlockSp (κ i) :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun x => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x i

/-- The block subspace `H_q ⊆ CountSp κ`. -/
noncomputable def countBlockSub (κ : ℕ → Bool) (q : ℕ) : Submodule ℂ (CountSp κ) :=
  LinearMap.range (lpIncl κ q : BlockSp (κ q) →ₗ[ℂ] CountSp κ)

/-- Coordinatewise contractive diagonal operator on `CountSp κ`. -/
noncomputable def lpDiagCLM (κ : ℕ → Bool) (f : ∀ j, BlockSp (κ j) →L[ℂ] BlockSp (κ j))
    (hf : ∀ j, ‖f j‖ ≤ 1) : CountSp κ →L[ℂ] CountSp κ :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun j => f j (x j),
          memℓp_of_coord_le zero_le_one (lp.memℓp x) fun j => by
            rw [one_mul]
            exact ((f j).le_opNorm (x j)).trans (by simpa using mul_le_mul_of_nonneg_right (hf j) (norm_nonneg _))⟩
      map_add' := fun x y => by ext j; change f j (x j + y j) = f j (x j) + f j (y j); exact map_add (f j) _ _
      map_smul' := fun c x => by ext j; change f j (c • x j) = c • f j (x j); exact map_smul (f j) _ _ }
    1 fun x =>
      lp_norm_le_of_coord zero_le_one x _ fun j => by
        change ‖f j (x j)‖ ≤ 1 * ‖x j‖
        rw [one_mul]
        exact ((f j).le_opNorm (x j)).trans (by simpa using mul_le_mul_of_nonneg_right (hf j) (norm_nonneg _))

/-- Coordinate projection of `CountSp κ` onto `⊕_{j ∈ V} BlockSp (κ j)`. -/
noncomputable def lpProjOn (κ : ℕ → Bool) (V : Set ℕ) : CountSp κ →L[ℂ] CountSp κ := by
  classical
  exact lpDiagCLM κ (fun j => if j ∈ V then ContinuousLinearMap.id ℂ (BlockSp (κ j)) else 0) fun j => by
    split_ifs
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    · simp

/-- The data of the construction of Theorem 10.1 (`main.tex` l.1763–1780) on a partial order on `ℕ` whose strict
order respects `<` on `ℕ` (a linear extension of a countably infinite poset with finite principal ideals). -/
structure CountData where
  ord : PartialOrder ℕ
  κ : ℕ → Bool
  B : ℕ → ell2 →L[ℂ] ell2
  β : ℕ → ℝ
  u : ℕ → ell2
  m : ℕ → ℕ → ℕ
  ψ : ℕ → ℕ → ℕ → ell2
  v : ℕ → ℕ → ell2
  w : ℕ → ℕ → ℝ
  ζ : ℕ → ℕ → ℝ

namespace CountData

/-- The single scaled coupling operator `c_{k j} : BlockSp (κ j) →L BlockSp (κ k)` on a cover `k ⋖ j`. -/
noncomputable def coup (d : CountData) (k j : ℕ) : BlockSp (d.κ j) →L[ℂ] BlockSp (d.κ k) :=
  (d.w k j : ℂ) • coupOp (d.κ k) (d.κ j) (d.u k) (d.v k j)

/-- The diagonal block operator `D_j = diagOp (κ j) (β_j B_j')` on `BlockSp (κ j)`. -/
noncomputable def diag (d : CountData) (j : ℕ) : BlockSp (d.κ j) →L[ℂ] BlockSp (d.κ j) :=
  diagOp (d.κ j) ((d.β j : ℂ) • d.B j)

/-- The operator `T` of Theorem 10.1 (`main.tex` l.1763–1780) on `CountSp d.κ`: diagonal part plus the norm-convergent
sum of the cover couplings `k ⋖ j` (with `k < j`). -/
noncomputable def op (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1) : CountSp d.κ →L[ℂ] CountSp d.κ := by
  classical
  exact lpDiagCLM d.κ d.diag hB +
    ∑' j : ℕ, ∑ k ∈ Finset.range j,
      if @CovBy ℕ d.ord.toLT k j then lpIncl d.κ k ∘L d.coup k j ∘L lpProj d.κ j else 0

/-- The construction conditions of Theorem 10.1 (`main.tex` l.1763–1778, with `K = 4`). -/
def Good (d : CountData) : Prop :=
  (∀ i j, d.ord.lt i j → i < j) ∧
  (∀ i j, d.κ i = false → d.κ j = false → d.ord.le i j ∨ d.ord.le j i) ∧
  (∀ j, d.κ j = true →
    IsTransitive (d.B j) ∧ ‖d.B j‖ ≤ 1 ∧ spectralRadius ℂ (d.B j) = 0 ∧
    ¬ Function.Surjective (ContinuousLinearMap.adjoint (d.B j)) ∧
    TVProps (d.B j) (d.u j) (d.m j) (d.ψ j) ∧ 0 < d.β j ∧ d.β j ≤ 1) ∧
  (∀ k j, @CovBy ℕ d.ord.toLT k j → 0 < d.w k j) ∧
  (∀ k j, @CovBy ℕ d.ord.toLT k j → d.κ k = true → d.κ j = true → d.v k j ≠ 0) ∧
  (∀ k j, @CovBy ℕ d.ord.toLT k j → d.κ k = false → d.κ j = true →
    d.v k j ∉ Set.range (ContinuousLinearMap.adjoint ((d.β j : ℂ) • d.B j))) ∧
  (∀ k₁ j₁ k₂ j₂, @CovBy ℕ d.ord.toLT k₁ j₁ → @CovBy ℕ d.ord.toLT k₂ j₂ →
    d.κ k₁ = false → d.κ j₁ = false → d.κ k₂ = false → d.κ j₂ = false →
    d.ord.le j₁ k₂ → d.w k₂ j₂ ≤ d.w k₁ j₁) ∧
  (∀ j, d.κ j = true → ∀ e, 1 ≤ e →
    ‖((d.β j : ℂ) • d.B j) ^ e‖ ≤ ((4 : ℝ)⁻¹) ^ (j * e) ∧
    ∀ i, i < j → d.κ i = true → ‖((d.β j : ℂ) • d.B j) ^ e‖ ≤ d.ζ i (4 * (j - i) ^ 2 * e)) ∧
  (∀ k j, @CovBy ℕ d.ord.toLT k j →
    ‖d.coup k j‖ ≤ ((4 : ℝ)⁻¹) ^ j ∧
    ∀ i, i < j → d.κ i = true → ‖d.coup k j‖ ≤ ((4 : ℝ)⁻¹) ^ j * d.ζ i (4 * (j - i))) ∧
  ∀ i, d.κ i = true → Antitone (d.ζ i) ∧ (∀ s, 0 < d.ζ i s) ∧
    ∀ s, d.ζ i s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((d.β i : ℂ) • d.B i) ^ s‖ ∧
      ∀ r, r ≤ s + i + 3 → ∀ M : ℝ,
        (M = 0 ∨ ∃ n, 2 ≤ n ∧ d.m i n ≤ s + 2 ∧ M = ‖d.ψ i n 1‖) →
        d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r * (1 + M) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1

end CountData

/-! ### Internal interfaces for Theorem 10.1 -/

/-- Quasinilpotence of `CountData.op` (l.1778–1780). -/
def stmt_count_qn : Prop :=
  ∀ (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1), d.Good → spectralRadius ℂ (d.op hB) = 0

/-- Transport of a countable realization on `CountSp κ` to `ℓ²`. -/
def stmt_count_transport : Prop :=
  ∀ (ord : PartialOrder ℕ) (κ : ℕ → Bool) (T : CountSp κ →L[ℂ] CountSp κ),
    spectralRadius ℂ T = 0 → @RealizesCountable _ ℕ _ _ ord T (countBlockSub κ) →
    ∃ (T' : ell2 →L[ℂ] ell2) (K : ℕ → Submodule ℂ ell2),
      spectralRadius ℂ T' = 0 ∧ @RealizesCountable _ ℕ _ _ ord T' K ∧
      ∀ p, HasDim (K p) (if κ p then ⊤ else 1)

/-- **Lemma 10.2** (version 3, `lem:path`, l.1782–1807): for a convex set `V ⊆ ℕ`, `T' = P_V T P_V`, an infinite
block `i ∈ V`, and `x ∈ H_V`: `(T'^m x)_i = A_i^m x_i + ∑_{s = 1}^m γ_s(x) A_i^{m − s} u_i` with
`‖γ_s(x)‖ ≤ c_i (s + 1)^s ζ^{(i)}_s ‖x‖`, and `‖(T'^m x)_j‖ ≤ c (m + 1)^{m + 1} ζ^{(i)}_m 2^{-j} ‖x‖` for `j > i`. -/
def stmt_count_path : Prop :=
  ∀ (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1), d.Good →
    ∀ (V : Set ℕ), (∀ a b c, a ∈ V → c ∈ V → d.ord.le a b → d.ord.le b c → b ∈ V) →
    ∀ (i : ℕ), i ∈ V → d.κ i = true →
      let T' : CountSp d.κ →L[ℂ] CountSp d.κ :=
        lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
      ∃ (c_i c_hi : ℝ), 0 ≤ c_i ∧ 0 ≤ c_hi ∧
        ∀ x : CountSp d.κ, (∀ q, q ∉ V → x q = 0) →
          ∃ γ : ℕ → ℂ,
            (∀ s, 1 ≤ s → ‖γ s‖ ≤ c_i * ((s : ℝ) + 1) ^ s * d.ζ i s * ‖x‖) ∧
            ∀ m, 2 ≤ m →
              blockAsEll2 (d.κ i) ((T' ^ m) x i) =
                (((d.β i : ℂ) • d.B i) ^ m) (blockAsEll2 (d.κ i) (x i)) +
                  ∑ s ∈ Finset.Icc 1 m, γ s • ((((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i)) ∧
              ∀ j, i < j → ‖(T' ^ m) x j‖ ≤ c_hi * ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ((2 : ℝ)⁻¹) ^ j * ‖x‖

/-- Choice of countable construction data `CountData` from `stmt_tv_supply` (l.1763–1778). -/
def stmt_count_data_exists : Prop :=
  stmt_tv_supply → ∀ (ord : PartialOrder ℕ) (κ : ℕ → Bool),
    (∀ i j, ord.lt i j → i < j) →
    (∀ i j, κ i = false → κ j = false → ord.le i j ∨ ord.le j i) →
    ∃ d : CountData, d.ord = ord ∧ d.κ = κ ∧ (∀ j, ‖d.diag j‖ ≤ 1) ∧ d.Good

/-- Realization of `d.ord` by `d.op` (sufficiency proof of Theorem 10.1, l.1809–1842). -/
def stmt_count_realizes : Prop :=
  ∀ (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1), d.Good →
    @RealizesCountable _ ℕ _ _ d.ord (d.op hB) (countBlockSub d.κ)

end ISP
