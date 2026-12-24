import ISP.AllCEst

/-!
# The operator of Theorem 10.1 of version 4 on the block space

The blocks are numbered by `ℕ`, and `ord` is a partial order on `ℕ` that has nothing to do with the usual order of the
numbers. The block `k` is `ℓ²` if `κ k = true` (an infinite block) and `ℂ` otherwise.

* `Dat`: the data. `A k` is the operator on an infinite block; on the other blocks the diagonal is `0`. The coupling
  from the block `p` to the block `q`, `q < p`, is `h ↦ ε_{qp} f_p(h) u_q`. Here `f_p = ⟨v_p, ·⟩` and `u_q` are given on
  the infinite blocks, and `f_p(h) = h`, `u_q = 1` on the others (`uB`, `fB`).
* `Dat.op`: the operator `T`, the diagonal part plus the sum of the couplings.
* `Dat.Good`: the bounds. `w k` is the bound for the couplings: `‖c_{qp}‖ ≤ w_q w_p`, and `w_k`, `‖A_k^b‖` are small in
  terms of the numbers `η_j`, `ζ^j` that belong to the blocks `j < k`.
* `triangular`: `T` is triangular for `ord`. `norm_cut_sub_le`: how much the
  compression `T_Z` differs from `T_Λ`, `Λ ⊆ Z`. `norm_off_le`: the bound for the part of `T` outside the diagonal.
-/

set_option linter.unusedSectionVars false

namespace ISP.AllC

open CountOp Filter Topology
open scoped InnerProductSpace

/-- The vector `u_k` as an element of the block; it is `1` on a one-dimensional block. -/
noncomputable def uB : (b : Bool) → ell2 → BlockSp b
  | true, x => x
  | false, _ => (1 : ℂ)

/-- The functional `f_k` on the block: `⟨v_k, ·⟩`, and the identity on a one-dimensional block. -/
noncomputable def fB : (b : Bool) → ell2 → (BlockSp b →L[ℂ] ℂ)
  | true, v => innerSL ℂ v
  | false, _ => ContinuousLinearMap.id ℂ ℂ

/-- The data of the construction. -/
structure Dat where
  ord : PartialOrder ℕ
  /-- `κ k = true` for the infinite blocks. -/
  κ : ℕ → Bool
  A : ℕ → ell2 →L[ℂ] ell2
  u : ℕ → ell2
  v : ℕ → ell2
  /-- The numbers `ε_{qp}`. -/
  e : ℕ → ℕ → ℂ
  ζ : ℕ → ℕ → ℝ
  η : ℕ → ℝ
  w : ℕ → ℝ

namespace Dat

variable (d : Dat)

/-- The diagonal block. -/
noncomputable def diag (k : ℕ) : BlockSp (d.κ k) →L[ℂ] BlockSp (d.κ k) := diagOp (d.κ k) (d.A k)

/-- The coupling from the block `p` to the block `q`. -/
noncomputable def coup (q p : ℕ) : BlockSp (d.κ p) →L[ℂ] BlockSp (d.κ q) :=
  d.e q p • (fB (d.κ p) (d.v p)).smulRight (uB (d.κ q) (d.u q))

/-- The coupling as an operator on the whole space; `0` if not `q < p`. -/
noncomputable def cop (z : ℕ × ℕ) : CountSp d.κ →L[ℂ] CountSp d.κ := by
  classical
  exact if d.ord.lt z.1 z.2 then lpIncl d.κ z.1 ∘L d.coup z.1 z.2 ∘L lpProj d.κ z.2 else 0

/-- The bounds. -/
structure Good : Prop where
  A_le : ∀ k, d.κ k = true → ‖d.A k‖ ≤ 1
  A_η : ∀ k, d.κ k = true → ∀ j < k, ‖d.A k‖ ≤ d.η j / 2
  A_ζ : ∀ k, d.κ k = true → ∀ j < k, d.κ j = true → ∀ b, 1 ≤ b → ‖d.A k ^ b‖ ≤ d.ζ j (4 * (k + 1) ^ 2 * b)
  ζ_anti : ∀ j, d.κ j = true → Antitone (d.ζ j)
  ζ_nonneg : ∀ j s, 0 ≤ d.ζ j s
  η_nonneg : ∀ j, 0 ≤ d.η j
  w_nonneg : ∀ k, 0 ≤ d.w k
  w_le : ∀ k, d.w k ≤ (1 / 4 : ℝ) ^ (k + 1)
  w_η : ∀ k, ∀ j < k, d.w k ≤ (1 / 4 : ℝ) ^ (k + 1) * d.η j
  w_ζ : ∀ k, ∀ j < k, d.κ j = true → d.w k ≤ (1 / 4 : ℝ) ^ (k + 1) * d.ζ j (4 * (k + 1))
  coup_le : ∀ q p, d.ord.lt q p → ‖d.coup q p‖ ≤ d.w q * d.w p

variable {d}

theorem norm_diag_le (hd : d.Good) (k : ℕ) : ‖d.diag k‖ ≤ 1 := by
  unfold diag
  cases h : d.κ k with
  | false => exact (norm_zero (E := ℂ →L[ℂ] ℂ)).trans_le zero_le_one
  | true => exact hd.A_le k h

/-- The operator `T`. -/
noncomputable def op (hd : d.Good) : CountSp d.κ →L[ℂ] CountSp d.κ :=
  lpDiagCLM d.κ d.diag (norm_diag_le hd) + ∑' z, d.cop z

/-! ### Sums of couplings -/

/-- `4^{-(q+1)} 4^{-(p+1)}`. -/
noncomputable def q4 (z : ℕ × ℕ) : ℝ := (1 / 4 : ℝ) ^ (z.1 + 1) * (1 / 4 : ℝ) ^ (z.2 + 1)

theorem q4_nonneg (z : ℕ × ℕ) : 0 ≤ q4 z := by
  unfold q4
  positivity

theorem hasSum_q4 : HasSum q4 (1 / 9) := by
  have h1 : HasSum (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) (1 / 3) := by
    have h2 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left (1 / 4 : ℝ)
    have h3 : (1 / 4 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 3 := by norm_num
    rw [h3] at h2
    exact h2.congr_fun fun k => pow_succ' _ _
  have h4 := h1.mul h1 (h1.summable.mul_of_nonneg h1.summable (fun _ => by positivity) fun _ => by positivity)
  have h5 : (1 / 3 : ℝ) * (1 / 3) = 1 / 9 := by norm_num
  rwa [h5] at h4

theorem norm_cop_le_coup (z : ℕ × ℕ) (h : d.ord.lt z.1 z.2) : ‖d.cop z‖ ≤ ‖d.coup z.1 z.2‖ := by
  classical
  rw [cop, ite_eq_left h]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul (norm_lpIncl_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_lpProj_le _ _)

theorem cop_of_not (z : ℕ × ℕ) (h : ¬ d.ord.lt z.1 z.2) : d.cop z = 0 := by
  classical
  rw [cop, ite_eq_right h]

theorem norm_cop_le (hd : d.Good) (z : ℕ × ℕ) : ‖d.cop z‖ ≤ q4 z := by
  by_cases h : d.ord.lt z.1 z.2
  · exact (norm_cop_le_coup z h).trans ((hd.coup_le _ _ h).trans
      (mul_le_mul (hd.w_le _) (hd.w_le _) (hd.w_nonneg _) (by positivity)))
  · rw [cop_of_not z h, norm_zero]
    exact q4_nonneg z

theorem summable_cop (hd : d.Good) : Summable d.cop := Summable.of_norm_bounded hasSum_q4.summable (norm_cop_le hd)

/-- A sum of operators that are bounded by `δ` times the couplings' weights. -/
theorem norm_tsum_le {E : Type*} [NormedAddCommGroup E] {f : ℕ × ℕ → E} {δ : ℝ} (h : ∀ z, ‖f z‖ ≤ δ * q4 z) :
    ‖∑' z, f z‖ ≤ δ * (1 / 9) :=
  tsum_of_norm_bounded (hasSum_q4.mul_left δ) h

/-! ### The components of `T x` -/

theorem cop_apply (z : ℕ × ℕ) (x : CountSp d.κ) (j : ℕ) (hj : j ≠ z.1) : d.cop z x j = 0 := by
  classical
  rw [cop]
  split_ifs
  · exact lpIncl_apply_ne d.κ hj _
  · rfl

/-- `X T Y` is the sum of the diagonal part `X D Y` and of the `X c Y` for all couplings `c`. -/
theorem comp_op (hd : d.Good) (X Y : CountSp d.κ →L[ℂ] CountSp d.κ) :
    X * d.op hd * Y = X * lpDiagCLM d.κ d.diag (norm_diag_le hd) * Y + ∑' z, X * d.cop z * Y := by
  have h1 : X * (∑' z, d.cop z) * Y = ∑' z, X * d.cop z * Y := by
    have h2 := (summable_cop hd).tsum_mul_left X
    have h3 := ((summable_cop hd).mul_left X).tsum_mul_right Y
    rw [← h2]
    exact h3.symm
  rw [op, mul_add, add_mul, h1]

/-- The projections of the block space. -/
noncomputable abbrev pr (d : Dat) : ProjSys (CountSp d.κ) := countProj d.κ

theorem diag_comm (hd : d.Good) (S : Set ℕ) (x : CountSp d.κ) :
    lpDiagCLM d.κ d.diag (norm_diag_le hd) (lpProjOn d.κ S x) =
      lpProjOn d.κ S (lpDiagCLM d.κ d.diag (norm_diag_le hd) x) := by
  refine lp.ext (funext fun j => ?_)
  rw [lpDiagCLM_apply]
  by_cases hj : j ∈ S
  · rw [lpProjOn_apply_mem _ hj, lpProjOn_apply_mem _ hj, lpDiagCLM_apply]
  · rw [lpProjOn_apply_notMem _ hj, lpProjOn_apply_notMem _ hj, map_zero]

/-- A coupling between blocks that are not both in the given sets is removed by the projections. -/
theorem proj_cop (z : ℕ × ℕ) (S S' : Set ℕ) (h : z.1 ∉ S ∨ z.2 ∉ S') :
    (pr d).P S * d.cop z * (pr d).P S' = 0 := by
  classical
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun j => ?_)
  change lpProjOn d.κ S (d.cop z (lpProjOn d.κ S' x)) j = 0
  by_cases hj : j ∈ S
  · rw [lpProjOn_apply_mem _ hj]
    by_cases hz : j = z.1
    · have h2 : z.2 ∉ S' := h.resolve_left fun h1 => h1 (hz ▸ hj)
      rw [cop]
      split_ifs
      · change lpIncl d.κ z.1 (d.coup z.1 z.2 (lpProjOn d.κ S' x z.2)) j = 0
        rw [lpProjOn_apply_notMem _ h2, map_zero, map_zero]
        rfl
      · rfl
    · exact cop_apply z _ j hz
  · exact lpProjOn_apply_notMem _ hj _

theorem proj_cop_mem (z : ℕ × ℕ) (S S' : Set ℕ) (h : z.1 ∈ S) (h' : z.2 ∈ S') :
    (pr d).P S * d.cop z * (pr d).P S' = d.cop z := by
  classical
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun j => ?_)
  change lpProjOn d.κ S (d.cop z (lpProjOn d.κ S' x)) j = d.cop z x j
  have h1 : d.cop z (lpProjOn d.κ S' x) = d.cop z x := by
    rw [cop]
    split_ifs
    · change lpIncl d.κ z.1 (d.coup z.1 z.2 (lpProjOn d.κ S' x z.2)) = lpIncl d.κ z.1 (d.coup z.1 z.2 (x z.2))
      rw [lpProjOn_apply_mem _ h']
    · rfl
  rw [h1]
  by_cases hj : j ∈ S
  · rw [lpProjOn_apply_mem _ hj]
  · rw [lpProjOn_apply_notMem _ hj, cop_apply z x j fun h2 => hj (h2 ▸ h)]

theorem proj_diag (hd : d.Good) {S S' : Set ℕ} (h : Disjoint S S') :
    (pr d).P S * lpDiagCLM d.κ d.diag (norm_diag_le hd) * (pr d).P S' = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  change lpProjOn d.κ S (lpDiagCLM d.κ d.diag (norm_diag_le hd) (lpProjOn d.κ S' x)) = 0
  rw [diag_comm hd, lpProjOn_lpProjOn_apply, Set.disjoint_iff_inter_eq_empty.1 h]
  exact DFunLike.congr_fun (pr d).empty _

/-- `T` is triangular for the order. -/
theorem triangular (hd : d.Good) : (pr d).Triangular (d.op hd) d.ord := by
  intro A B h
  have h1 : Disjoint B A := Set.disjoint_left.2 fun k hB hA => h k hB k hA (d.ord.le_refl k)
  rw [comp_op, proj_diag hd h1, zero_add]
  have h2 : ∀ z, (pr d).P B * d.cop z * (pr d).P A = 0 := fun z => by
    by_cases hz : z.1 ∈ B ∧ z.2 ∈ A
    · rw [cop_of_not z fun hlt => h _ hz.1 _ hz.2 (@le_of_lt ℕ d.ord.toPreorder _ _ hlt), mul_zero, zero_mul]
    · exact proj_cop z B A (not_and_or.1 hz)
  simp only [h2, tsum_zero]

/-- The part of `T` between disjoint sets of blocks is small. -/
theorem norm_off_le (hd : d.Good) {S S' : Set ℕ} (h : Disjoint S S') :
    ‖(pr d).P S * d.op hd * (pr d).P S'‖ ≤ 1 / 9 := by
  rw [comp_op, proj_diag hd h, zero_add]
  have h1 : ∀ z, ‖(pr d).P S * d.cop z * (pr d).P S'‖ ≤ 1 * q4 z := fun z => by
    rw [one_mul]
    by_cases hz : z.1 ∈ S ∧ z.2 ∈ S'
    · rw [proj_cop_mem z S S' hz.1 hz.2]
      exact norm_cop_le hd z
    · rw [proj_cop z S S' (not_and_or.1 hz), norm_zero]
      exact q4_nonneg z
  exact (norm_tsum_le h1).trans (one_mul _).le

theorem norm_op_le (hd : d.Good) : ‖d.op hd‖ ≤ 2 := by
  have h1 : ‖lpDiagCLM d.κ d.diag (norm_diag_le hd)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    norm_le_of_coord_le d.κ zero_le_one x _ fun j => by
      rw [lpDiagCLM_apply]
      exact ((d.diag j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_diag_le hd j) (norm_nonneg _))
  have h2 : ‖∑' z, d.cop z‖ ≤ 1 * (1 / 9) := norm_tsum_le fun z => by
    rw [one_mul]
    exact norm_cop_le hd z
  exact (norm_add_le _ _).trans (by linarith)

/-- **The tail bound.** `T_Z` and `T_Λ` differ by the diagonal blocks outside `Λ` and the couplings that touch a block
outside `Λ`. -/
theorem norm_cut_sub_le (hd : d.Good) {Z Λ : Set ℕ} (hΛ : Λ ⊆ Z) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiag : ∀ k ∈ Z, k ∉ Λ → ‖d.diag k‖ ≤ δ)
    (hcoup : ∀ q ∈ Z, ∀ p ∈ Z, (q ∉ Λ ∨ p ∉ Λ) → d.ord.lt q p → ‖d.coup q p‖ ≤ δ * q4 (q, p)) :
    ‖(pr d).cut (d.op hd) Z - (pr d).cut (d.op hd) Λ‖ ≤ 2 * δ := by
  set D := lpDiagCLM d.κ d.diag (norm_diag_le hd) with hD
  have hsum : ∀ S : Set ℕ, Summable fun z => (pr d).P S * d.cop z * (pr d).P S := fun S =>
    ((summable_cop hd).mul_left _).mul_right _
  have e1 : (pr d).cut (d.op hd) Z - (pr d).cut (d.op hd) Λ =
      ((pr d).P Z * D * (pr d).P Z - (pr d).P Λ * D * (pr d).P Λ) +
        ∑' z, ((pr d).P Z * d.cop z * (pr d).P Z - (pr d).P Λ * d.cop z * (pr d).P Λ) := by
    rw [ProjSys.cut, ProjSys.cut, comp_op, comp_op, (hsum Z).tsum_sub (hsum Λ)]
    abel
  have h1 : ‖(pr d).P Z * D * (pr d).P Z - (pr d).P Λ * D * (pr d).P Λ‖ ≤ δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hδ fun x => norm_le_of_coord_le d.κ hδ x _ fun j => ?_
    have h2 : ∀ S : Set ℕ, ((pr d).P S * D * (pr d).P S) x = lpProjOn d.κ S (D x) := fun S => by
      change lpProjOn d.κ S (D (lpProjOn d.κ S x)) = _
      rw [hD, diag_comm hd, lpProjOn_lpProjOn_apply, Set.inter_self]
    change ‖(((pr d).P Z * D * (pr d).P Z) x - ((pr d).P Λ * D * (pr d).P Λ) x : CountSp d.κ) j‖ ≤ _
    rw [h2, h2]
    change ‖lpProjOn d.κ Z (D x) j - lpProjOn d.κ Λ (D x) j‖ ≤ _
    by_cases hΛj : j ∈ Λ
    · rw [lpProjOn_apply_mem _ (hΛ hΛj), lpProjOn_apply_mem _ hΛj, sub_self, norm_zero]
      positivity
    · rw [lpProjOn_apply_notMem _ hΛj, sub_zero]
      by_cases hZj : j ∈ Z
      · rw [lpProjOn_apply_mem _ hZj, hD, lpDiagCLM_apply]
        exact ((d.diag j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hdiag j hZj hΛj) (norm_nonneg _))
      · rw [lpProjOn_apply_notMem _ hZj, norm_zero]
        positivity
  have h3 : ‖∑' z, ((pr d).P Z * d.cop z * (pr d).P Z - (pr d).P Λ * d.cop z * (pr d).P Λ)‖ ≤ δ * (1 / 9) := by
    refine norm_tsum_le fun z => ?_
    have h0 := mul_nonneg hδ (q4_nonneg z)
    by_cases hZ : z.1 ∈ Z ∧ z.2 ∈ Z
    · by_cases hL : z.1 ∈ Λ ∧ z.2 ∈ Λ
      · rw [proj_cop_mem z Z Z hZ.1 hZ.2, proj_cop_mem z Λ Λ hL.1 hL.2, sub_self, norm_zero]
        exact h0
      · rw [proj_cop_mem z Z Z hZ.1 hZ.2, proj_cop z Λ Λ (not_and_or.1 hL), sub_zero]
        by_cases hlt : d.ord.lt z.1 z.2
        · exact (norm_cop_le_coup z hlt).trans (hcoup _ hZ.1 _ hZ.2 (not_and_or.1 hL) hlt)
        · rw [cop_of_not z hlt, norm_zero]
          exact h0
    · have hL : z.1 ∉ Λ ∨ z.2 ∉ Λ := (not_and_or.1 hZ).imp (fun h h' => h (hΛ h')) fun h h' => h (hΛ h')
      rw [proj_cop z Z Z (not_and_or.1 hZ), proj_cop z Λ Λ hL, sub_zero, norm_zero]
      exact h0
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The bound for the couplings that touch a block with a number `> j`. -/
theorem coup_le_max (hd : d.Good) {q p j : ℕ} (hlt : d.ord.lt q p) (hj : j < max q p) :
    ‖d.coup q p‖ ≤ d.η j * q4 (q, p) ∧ (d.κ j = true → ‖d.coup q p‖ ≤ d.ζ j (4 * (max q p + 1)) * q4 (q, p)) := by
  have key : ∀ c : ℝ, 0 ≤ c → d.w (max q p) ≤ (1 / 4 : ℝ) ^ (max q p + 1) * c → ‖d.coup q p‖ ≤ c * q4 (q, p) := by
    intro c hc h
    refine (hd.coup_le q p hlt).trans ?_
    unfold q4
    rcases le_total q p with hqp | hqp
    · rw [max_eq_right hqp] at h
      refine (mul_le_mul (hd.w_le q) h (hd.w_nonneg p) (by positivity)).trans (le_of_eq ?_)
      ring
    · rw [max_eq_left hqp] at h
      refine (mul_le_mul h (hd.w_le p) (hd.w_nonneg p) (by positivity)).trans (le_of_eq ?_)
      ring
  exact ⟨key _ (hd.η_nonneg j) (hd.w_η _ j hj), fun hκ => key _ (hd.ζ_nonneg j _) (hd.w_ζ _ j hj hκ)⟩

/-- The compression to one block. -/
theorem cut_single (hd : d.Good) (k : ℕ) (x : CountSp d.κ) :
    (pr d).cut (d.op hd) {k} x = lpIncl d.κ k (d.diag k (x k)) := by
  have h1 : (pr d).cut (d.op hd) {k} = (pr d).P {k} * lpDiagCLM d.κ d.diag (norm_diag_le hd) * (pr d).P {k} := by
    rw [ProjSys.cut, comp_op, add_eq_left]
    have h2 : ∀ z, (pr d).P {k} * d.cop z * (pr d).P {k} = 0 := fun z => by
      by_cases hz : z.1 ∈ ({k} : Set ℕ) ∧ z.2 ∈ ({k} : Set ℕ)
      · have h3 : ¬ d.ord.lt z.1 z.2 := by
          rw [Set.mem_singleton_iff.1 hz.1, Set.mem_singleton_iff.1 hz.2]
          exact @lt_irrefl ℕ d.ord.toPreorder k
        rw [cop_of_not z h3, mul_zero, zero_mul]
      · exact proj_cop z _ _ (not_and_or.1 hz)
    simp only [h2, tsum_zero]
  rw [h1]
  refine lp.ext (funext fun j => ?_)
  change lpProjOn d.κ {k} (lpDiagCLM d.κ d.diag (norm_diag_le hd) (lpProjOn d.κ {k} x)) j = _
  by_cases hj : j = k
  · subst hj
    rw [lpProjOn_apply_mem _ (Set.mem_singleton j), lpDiagCLM_apply, lpProjOn_apply_mem _ (Set.mem_singleton j),
      lpIncl_apply_self]
  · rw [lpProjOn_apply_notMem _ (fun h => hj (Set.mem_singleton_iff.1 h)), lpIncl_apply_ne _ hj]

/-- The powers of a compression to one block. -/
theorem cp_single (hd : d.Good) (k b : ℕ) (x : CountSp d.κ) :
    (pr d).cp (d.op hd) {k} b x = lpIncl d.κ k ((d.diag k ^ b) (x k)) := by
  induction b with
  | zero =>
    rw [ProjSys.cp_zero]
    refine lp.ext (funext fun j => ?_)
    change lpProjOn d.κ {k} x j = lpIncl d.κ k (x k) j
    by_cases hj : j = k
    · subst hj
      rw [lpProjOn_apply_mem _ (Set.mem_singleton j), lpIncl_apply_self]
    · rw [lpProjOn_apply_notMem _ (fun h => hj (Set.mem_singleton_iff.1 h)), lpIncl_apply_ne _ hj]
  | succ b ih =>
    rw [ProjSys.cp_succ]
    change (pr d).cut (d.op hd) {k} ((pr d).cp (d.op hd) {k} b x) = _
    rw [ih, cut_single, lpIncl_apply_self]
    congr 1
    rw [pow_succ']
    rfl

theorem norm_cp_single_le (hd : d.Good) (k b : ℕ) : ‖(pr d).cp (d.op hd) {k} b‖ ≤ ‖d.diag k ^ b‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    rw [cp_single, norm_lpIncl]
    exact ((d.diag k ^ b).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_coord_le d.κ x k) (norm_nonneg _))

/-- The powers of the diagonal blocks. -/
theorem diag_pow_true {k : ℕ} (h : d.κ k = true) (b : ℕ) : ‖d.diag k ^ b‖ ≤ ‖d.A k ^ b‖ := by
  have key : ∀ (c : Bool) (X : ell2 →L[ℂ] ell2), c = true → ‖diagOp c X ^ b‖ ≤ ‖X ^ b‖ := by
    rintro _ X rfl
    exact le_rfl
  exact key _ _ h

theorem diag_pow_false {k : ℕ} (h : d.κ k = false) {b : ℕ} (hb : 1 ≤ b) : d.diag k ^ b = 0 := by
  have key : ∀ (c : Bool) (X : ell2 →L[ℂ] ell2), c = false → diagOp c X ^ b = 0 := by
    rintro _ X rfl
    exact zero_pow (by omega)
  exact key _ _ h

theorem norm_diag_pow_le_one (hd : d.Good) (k b : ℕ) : ‖d.diag k ^ b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  induction b with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ b ih =>
    rw [pow_succ']
    refine ((d.diag k).le_opNorm _).trans ((mul_le_mul (norm_diag_le hd k) ih (norm_nonneg _) zero_le_one).trans ?_)
    rw [one_mul]

end Dat

end ISP.AllC
