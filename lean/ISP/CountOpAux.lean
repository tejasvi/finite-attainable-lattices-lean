import ISP.Spec21

/-!
# Theorem 10.1: coordinate, projection, and subspace API on `CountSp κ`

Basic formulas for the countable Hilbert direct sum `CountSp κ = lp (blk κ) 2` (`κ : ℕ → Bool`):
* `lpIncl`, `lpProj`, `lpDiagCLM`, `lpProjOn` (coordinate values, norms, inner products,
  idempotence, orthogonality, self-adjointness);
* square-summable norm identity `‖x‖^2 = ∑'_j ‖x j‖^2` and convergence of finite coordinate sums
  `∑_{j < N} lpIncl κ j (x j) → x`;
* `countBlockSub κ q` and `closedSumSub (countBlockSub κ) S`: membership by vanishing outside `S`,
  closedness, orthogonal complement, pairwise orthogonality, total span, non-triviality, and
  intersections.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace CountOp

/-! ### Coordinate inclusions, projections, and diagonal operators on `CountSp κ` -/

section Coord

variable (κ : ℕ → Bool)

@[simp]
theorem lpProj_apply (i : ℕ) (x : CountSp κ) : lpProj κ i x = x i := rfl

theorem lp_sum_apply {α : Type*} (s : Finset α) (f : α → CountSp κ) (j : ℕ) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  simpa only [lpProj_apply] using map_sum (lpProj κ j) f s

@[simp]
theorem lpIncl_apply_self (i : ℕ) (v : blk κ i) : lpIncl κ i v i = v := by
  classical
  change lp.single 2 i v i = v
  exact lp.single_apply_self 2 i v

theorem lpIncl_apply_ne {i j : ℕ} (h : j ≠ i) (v : blk κ i) : lpIncl κ i v j = 0 := by
  classical
  change lp.single 2 i v j = 0
  simp [lp.single_apply, h]

theorem lpIncl_injective (i : ℕ) : Function.Injective (lpIncl κ i) := fun x y h => by
  have h1 := congrArg (fun z : CountSp κ => z i) h
  rwa [lpIncl_apply_self, lpIncl_apply_self] at h1

theorem lpProj_lpIncl_self (i : ℕ) :
    lpProj κ i ∘L lpIncl κ i = ContinuousLinearMap.id ℂ (blk κ i) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [lpIncl_apply_self]

theorem lpProj_lpIncl_ne {i j : ℕ} (h : j ≠ i) : lpProj κ j ∘L lpIncl κ i = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [lpIncl_apply_ne κ h]

theorem norm_lpIncl (i : ℕ) (v : blk κ i) : ‖lpIncl κ i v‖ = ‖v‖ := by
  classical
  change ‖lp.single 2 i v‖ = ‖v‖
  simp [lp.norm_single]

theorem norm_lpIncl_le (i : ℕ) : ‖lpIncl κ i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, norm_lpIncl]

theorem norm_coord_le (x : CountSp κ) (i : ℕ) : ‖x i‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x i

theorem norm_lpProj_le (i : ℕ) : ‖lpProj κ i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact norm_coord_le κ x i

theorem lpDiagCLM_apply (f : ∀ j, BlockSp (κ j) →L[ℂ] BlockSp (κ j)) (hf : ∀ j, ‖f j‖ ≤ 1)
    (x : CountSp κ) (j : ℕ) : lpDiagCLM κ f hf x j = f j (x j) := rfl

/-- Norm comparison on `CountSp κ` from a uniform coordinatewise bound `‖y j‖ ≤ M * ‖x j‖`. -/
theorem norm_le_of_coord_le {M : ℝ} (hM : 0 ≤ M) (x y : CountSp κ)
    (h : ∀ j, ‖y j‖ ≤ M * ‖x j‖) : ‖y‖ ≤ M * ‖x‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hx : Summable fun j => ‖x j‖ ^ (2 : ℝ) := by
    have := (memℓp_gen_iff hp).mp (lp.memℓp x); simpa [h2] using this
  have hy : Summable fun j => ‖y j‖ ^ (2 : ℝ) := by
    have := (memℓp_gen_iff hp).mp (lp.memℓp y); simpa [h2] using this
  have hpt : ∀ j, ‖y j‖ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ‖x j‖ ^ (2 : ℝ) := fun j => by
    rw [← Real.mul_rpow hM (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (h j) (by norm_num)
  have hsum : ∑' j, ‖y j‖ ^ (2 : ℝ) ≤ M ^ (2 : ℝ) * ∑' j, ‖x j‖ ^ (2 : ℝ) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hpt hy (hx.mul_left _)
  rw [lp.norm_eq_tsum_rpow hp y, lp.norm_eq_tsum_rpow hp x, h2]
  calc (∑' j, ‖y j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ (M ^ (2 : ℝ) * ∑' j, ‖x j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) hsum (by norm_num)
    _ = (M ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∑' j, ‖x j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.mul_rpow (by positivity) (tsum_nonneg fun _ => by positivity)
    _ = M * (∑' j, ‖x j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_mul hM]; norm_num

theorem norm_sq_eq_tsum (x : CountSp κ) : ‖x‖ ^ 2 = ∑' j, ‖x j‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [lp.norm_eq_tsum_rpow hp x, h2]
  have hnonneg : 0 ≤ ∑' j, ‖x j‖ ^ (2 : ℝ) := tsum_nonneg fun _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

theorem lpProjOn_apply_mem {V : Set ℕ} {j : ℕ} (hj : j ∈ V) (x : CountSp κ) :
    lpProjOn κ V x j = x j := by
  classical
  change (if j ∈ V then ContinuousLinearMap.id ℂ (BlockSp (κ j)) else 0) (x j) = x j
  rw [ite_eq_left hj, ContinuousLinearMap.id_apply]

theorem lpProjOn_apply_notMem {V : Set ℕ} {j : ℕ} (hj : j ∉ V) (x : CountSp κ) :
    lpProjOn κ V x j = 0 := by
  classical
  change (if j ∈ V then ContinuousLinearMap.id ℂ (BlockSp (κ j)) else 0) (x j) = 0
  rw [ite_eq_right hj, zero_apply]

open Classical in
theorem lpProjOn_apply (V : Set ℕ) (x : CountSp κ) (j : ℕ) :
    lpProjOn κ V x j = if j ∈ V then x j else 0 := by
  by_cases hj : j ∈ V
  · rw [ite_eq_left hj, lpProjOn_apply_mem κ hj]
  · rw [ite_eq_right hj, lpProjOn_apply_notMem κ hj]

theorem lpProjOn_lpProjOn_apply (A B : Set ℕ) (x : CountSp κ) :
    lpProjOn κ A (lpProjOn κ B x) = lpProjOn κ (A ∩ B) x := by
  refine lp.ext (funext fun j => ?_)
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B
  · rw [lpProjOn_apply_mem κ hA, lpProjOn_apply_mem κ hB,
      lpProjOn_apply_mem κ (show j ∈ A ∩ B from ⟨hA, hB⟩)]
  · rw [lpProjOn_apply_mem κ hA, lpProjOn_apply_notMem κ hB,
      lpProjOn_apply_notMem κ (show j ∉ A ∩ B from fun h => hB h.2)]
  · rw [lpProjOn_apply_notMem κ hA,
      lpProjOn_apply_notMem κ (show j ∉ A ∩ B from fun h => hA h.1)]
  · rw [lpProjOn_apply_notMem κ hA,
      lpProjOn_apply_notMem κ (show j ∉ A ∩ B from fun h => hA h.1)]

theorem lpProjOn_idem (V : Set ℕ) : lpProjOn κ V ∘L lpProjOn κ V = lpProjOn κ V := by
  refine ContinuousLinearMap.ext fun x => ?_
  change lpProjOn κ V (lpProjOn κ V x) = lpProjOn κ V x
  rw [lpProjOn_lpProjOn_apply, Set.inter_self]

theorem lpProjOn_disjoint_comp {A B : Set ℕ} (h : Disjoint A B) :
    lpProjOn κ A ∘L lpProjOn κ B = 0 := by
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun j => ?_)
  change lpProjOn κ A (lpProjOn κ B x) j = 0
  rw [lpProjOn_lpProjOn_apply, Set.disjoint_iff_inter_eq_empty.1 h]
  exact lpProjOn_apply_notMem κ (Set.notMem_empty j) x

theorem lpProjOn_add_compl (V : Set ℕ) (x : CountSp κ) :
    lpProjOn κ V x + lpProjOn κ Vᶜ x = x := by
  refine lp.ext (funext fun j => ?_)
  change lpProjOn κ V x j + lpProjOn κ Vᶜ x j = x j
  by_cases hj : j ∈ V
  · rw [lpProjOn_apply_mem κ hj, lpProjOn_apply_notMem κ (not_not.2 hj), add_zero]
  · rw [lpProjOn_apply_notMem κ hj, lpProjOn_apply_mem κ hj, zero_add]

theorem norm_lpProjOn_apply_le (V : Set ℕ) (x : CountSp κ) : ‖lpProjOn κ V x‖ ≤ ‖x‖ := by
  have h := norm_le_of_coord_le κ zero_le_one x (lpProjOn κ V x) fun j => by
    rw [one_mul]
    by_cases hj : j ∈ V
    · rw [lpProjOn_apply_mem κ hj]
    · rw [lpProjOn_apply_notMem κ hj, norm_zero]
      exact norm_nonneg _
  rwa [one_mul] at h

theorem norm_lpProjOn_le (V : Set ℕ) : ‖lpProjOn κ V‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact norm_lpProjOn_apply_le κ V x

theorem inner_eq_tsum (x y : CountSp κ) : ⟪x, y⟫_ℂ = ∑' j, ⟪x j, y j⟫_ℂ :=
  lp.inner_eq_tsum x y

theorem inner_lpIncl_left (i : ℕ) (v : blk κ i) (x : CountSp κ) :
    ⟪lpIncl κ i v, x⟫_ℂ = ⟪v, x i⟫_ℂ := by
  rw [inner_eq_tsum, tsum_eq_single i]
  · rw [lpIncl_apply_self]
  · intro j hji
    rw [lpIncl_apply_ne κ hji, inner_zero_left]

theorem inner_lpIncl_right (i : ℕ) (x : CountSp κ) (v : blk κ i) :
    ⟪x, lpIncl κ i v⟫_ℂ = ⟪x i, v⟫_ℂ := by
  rw [inner_eq_tsum, tsum_eq_single i]
  · rw [lpIncl_apply_self]
  · intro j hji
    rw [lpIncl_apply_ne κ hji, inner_zero_right]

theorem inner_lpIncl_lpIncl_same (i : ℕ) (v w : blk κ i) :
    ⟪lpIncl κ i v, lpIncl κ i w⟫_ℂ = ⟪v, w⟫_ℂ := by
  rw [inner_lpIncl_left, lpIncl_apply_self]

theorem inner_lpIncl_lpIncl_ne {i j : ℕ} (hij : i ≠ j) (v : blk κ i) (w : blk κ j) :
    ⟪lpIncl κ i v, lpIncl κ j w⟫_ℂ = 0 := by
  rw [inner_lpIncl_left, lpIncl_apply_ne κ hij, inner_zero_right]

theorem inner_lpProjOn_left (V : Set ℕ) (x y : CountSp κ) :
    ⟪lpProjOn κ V x, y⟫_ℂ = ⟪x, lpProjOn κ V y⟫_ℂ := by
  rw [inner_eq_tsum, inner_eq_tsum]
  refine tsum_congr fun j => ?_
  by_cases hj : j ∈ V
  · rw [lpProjOn_apply_mem κ hj, lpProjOn_apply_mem κ hj]
  · rw [lpProjOn_apply_notMem κ hj, lpProjOn_apply_notMem κ hj, inner_zero_left, inner_zero_right]

theorem adjoint_lpProjOn (V : Set ℕ) :
    ContinuousLinearMap.adjoint (lpProjOn κ V) = lpProjOn κ V :=
  ((ContinuousLinearMap.eq_adjoint_iff (lpProjOn κ V) (lpProjOn κ V)).2
    (inner_lpProjOn_left κ V)).symm

/-- Every vector of `CountSp κ` is the norm limit of its finite coordinate partial sums. -/
theorem tendsto_sum_lpIncl (x : CountSp κ) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, lpIncl κ j (x j)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun N => ‖(∑ j ∈ Finset.range N, lpIncl κ j (x j)) - x‖ ^ 2)
      atTop (𝓝 0) := by
    have htail : Tendsto (fun N => ∑' j, ‖x (j + N)‖ ^ 2) atTop (𝓝 0) :=
      tendsto_sum_nat_add fun j => ‖x j‖ ^ 2
    refine htail.congr fun N => ?_
    symm
    let r : CountSp κ := (∑ j ∈ Finset.range N, lpIncl κ j (x j)) - x
    change ‖r‖ ^ 2 = ∑' j, ‖x (j + N)‖ ^ 2
    rw [norm_sq_eq_tsum]
    have hrc : ∀ j, r j = if j < N then 0 else -x j := fun j => by
      change (∑ i ∈ Finset.range N, lpIncl κ i (x i)) j - x j = _
      rw [lp_sum_apply]
      by_cases hj : j < N
      · rw [ite_eq_left hj, Finset.sum_eq_single j]
        · rw [lpIncl_apply_self, sub_self]
        · intro i _ hij
          exact lpIncl_apply_ne κ (Ne.symm hij) (x i)
        · intro hmem
          exact absurd (Finset.mem_range.2 hj) hmem
      · rw [ite_eq_right hj, Finset.sum_eq_zero, zero_sub]
        intro i hi
        have hij : j ≠ i := by have := Finset.mem_range.1 hi; omega
        exact lpIncl_apply_ne κ hij (x i)
    have hsum_r : Summable fun j => ‖r j‖ ^ 2 := by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      have := (memℓp_gen_iff hp).mp (lp.memℓp r)
      simp only [h2] at this
      exact this.congr fun j => Real.rpow_two ‖r j‖
    have hsp := hsum_r.sum_add_tsum_nat_add N
    have hfin0 : ∑ j ∈ Finset.range N, ‖r j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hrc j, ite_eq_left (Finset.mem_range.1 hj), norm_zero, zero_pow two_ne_zero]
    rw [hfin0, zero_add] at hsp
    rw [← hsp]
    refine tsum_congr fun j => ?_
    have hge : ¬ (j + N < N) := by omega
    rw [hrc (j + N), ite_eq_right hge, norm_neg]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N => Real.sqrt_sq (norm_nonneg _)

end Coord

/-! ### `countBlockSub` and `closedSumSub (countBlockSub κ) S` -/

section Blocks

theorem lpIncl_mem_countBlockSub (κ : ℕ → Bool) (q : ℕ) (v : blk κ q) :
    lpIncl κ q v ∈ countBlockSub κ q :=
  ⟨v, rfl⟩

theorem mem_countBlockSub_iff {κ : ℕ → Bool} {q : ℕ} {x : CountSp κ} :
    x ∈ countBlockSub κ q ↔ ∀ j, j ≠ q → x j = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ j hne
    exact lpIncl_apply_ne κ hne v
  · intro hx
    refine ⟨x q, lp.ext (funext fun j => ?_)⟩
    change lpIncl κ q (x q) j = x j
    by_cases h : j = q
    · subst h
      exact lpIncl_apply_self κ j (x j)
    · rw [lpIncl_apply_ne κ h, hx j h]

/-- Membership in `closedSumSub (countBlockSub κ) S` is vanishing of all coordinates outside `S`. -/
theorem mem_closedSumSub_iff {κ : ℕ → Bool} {S : Set ℕ} {x : CountSp κ} :
    x ∈ closedSumSub (countBlockSub κ) S ↔ ∀ q ∉ S, x q = 0 := by
  constructor
  · intro hx
    let Z : Submodule ℂ (CountSp κ) :=
      ⨅ (q : ℕ) (_ : q ∉ S), LinearMap.ker (lpProj κ q : CountSp κ →ₗ[ℂ] blk κ q)
    have hZ_closed : IsClosed (Z : Set (CountSp κ)) := by
      have hcoe : (Z : Set (CountSp κ)) = ⋂ (q : ℕ) (_ : q ∉ S), (lpProj κ q) ⁻¹' {0} := by
        ext y
        simp only [Z, Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker,
          Set.mem_preimage, Set.mem_singleton_iff]
        rfl
      rw [hcoe]
      exact isClosed_iInter fun q => isClosed_iInter fun _ =>
        isClosed_singleton.preimage (lpProj κ q).continuous
    have hle : (⨆ p ∈ S, countBlockSub κ p) ≤ Z := by
      refine iSup_le fun p => iSup_le fun hp => le_iInf fun q => le_iInf fun hq => ?_
      rintro y ⟨v, rfl⟩
      have hqp : q ≠ p := fun h => hq (h ▸ hp)
      exact lpIncl_apply_ne κ hqp v
    have hcl : closedSumSub (countBlockSub κ) S ≤ Z :=
      Submodule.topologicalClosure_minimal _ hle hZ_closed
    have hmem := hcl hx
    intro q hq
    exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hmem q) hq
  · intro hx
    have hmem : ∀ N, (∑ j ∈ Finset.range N, lpIncl κ j (x j)) ∈
        (closedSumSub (countBlockSub κ) S : Set (CountSp κ)) := fun N => by
      refine Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun j _ => ?_)
      by_cases hj : j ∈ S
      · exact Submodule.mem_iSup_of_mem j
          (Submodule.mem_iSup_of_mem hj (lpIncl_mem_countBlockSub κ j (x j)))
      · rw [hx j hj, map_zero]
        exact Submodule.zero_mem _
    exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (tendsto_sum_lpIncl κ x)
      (Eventually.of_forall hmem)

theorem countBlockSub_eq_closedSumSub_singleton (κ : ℕ → Bool) (q : ℕ) :
    countBlockSub κ q = closedSumSub (countBlockSub κ) {q} := by
  ext x
  rw [mem_countBlockSub_iff, mem_closedSumSub_iff]
  rfl

theorem lpProjOn_eq_self_iff_mem_closedSumSub (κ : ℕ → Bool) (S : Set ℕ) (x : CountSp κ) :
    lpProjOn κ S x = x ↔ x ∈ closedSumSub (countBlockSub κ) S := by
  rw [mem_closedSumSub_iff]
  constructor
  · intro h q hq
    have := congrArg (fun z : CountSp κ => z q) h
    rw [lpProjOn_apply_notMem κ hq] at this
    exact this.symm
  · intro hx
    refine lp.ext (funext fun q => ?_)
    by_cases hq : q ∈ S
    · exact lpProjOn_apply_mem κ hq x
    · rw [lpProjOn_apply_notMem κ hq, hx q hq]

theorem lpProjOn_mem_closedSumSub (κ : ℕ → Bool) (S : Set ℕ) (x : CountSp κ) :
    lpProjOn κ S x ∈ closedSumSub (countBlockSub κ) S := by
  rw [mem_closedSumSub_iff]
  intro q hq
  exact lpProjOn_apply_notMem κ hq x

theorem isClosed_closedSumSub (κ : ℕ → Bool) (S : Set ℕ) :
    IsClosed (closedSumSub (countBlockSub κ) S : Set (CountSp κ)) :=
  Submodule.isClosed_topologicalClosure _

theorem isClosed_countBlockSub (κ : ℕ → Bool) (q : ℕ) :
    IsClosed (countBlockSub κ q : Set (CountSp κ)) := by
  rw [countBlockSub_eq_closedSumSub_singleton]
  exact isClosed_closedSumSub κ {q}

theorem orthogonal_closedSumSub (κ : ℕ → Bool) (S : Set ℕ) :
    (closedSumSub (countBlockSub κ) S)ᗮ = closedSumSub (countBlockSub κ) Sᶜ := by
  ext x
  rw [Submodule.mem_orthogonal, mem_closedSumSub_iff]
  constructor
  · intro hx q hq
    have hq' : q ∈ S := not_not.1 hq
    have hmem : lpIncl κ q (x q) ∈ closedSumSub (countBlockSub κ) S :=
      Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem q
        (Submodule.mem_iSup_of_mem hq' (lpIncl_mem_countBlockSub κ q (x q))))
    have h0 := hx _ hmem
    rw [inner_lpIncl_left] at h0
    exact inner_self_eq_zero.1 h0
  · intro hx u hu
    rw [mem_closedSumSub_iff] at hu
    rw [inner_eq_tsum]
    refine (tsum_congr fun q => ?_).trans tsum_zero
    by_cases hq : q ∈ S
    · rw [hx q (not_not.2 hq), inner_zero_right]
    · rw [hu q hq, inner_zero_left]

theorem pairwise_orthogonal_countBlockSub (κ : ℕ → Bool) :
    Pairwise (fun p q => countBlockSub κ p ⟂ countBlockSub κ q) := by
  intro p q hpq
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro x hx y hy
  rw [mem_countBlockSub_iff] at hx hy
  rw [inner_eq_tsum]
  refine (tsum_congr fun j => ?_).trans tsum_zero
  by_cases hj : j = p
  · rw [hy j (hj ▸ hpq), inner_zero_right]
  · rw [hx j hj, inner_zero_left]

theorem iSup_countBlockSub_closure (κ : ℕ → Bool) :
    (⨆ q, countBlockSub κ q).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ closedSumSub (countBlockSub κ) Set.univ := by
    rw [mem_closedSumSub_iff]
    intro q hq
    exact absurd (Set.mem_univ q) hq
  refine Submodule.topologicalClosure_mono (iSup_le fun q => iSup_le fun _ => le_iSup _ q) hx

theorem countBlockSub_ne_bot (κ : ℕ → Bool) (q : ℕ) : countBlockSub κ q ≠ ⊥ := by
  have hex : ∀ b : Bool, ∃ v : BlockSp b, v ≠ 0 := fun b => by
    cases b
    · exact show ∃ v : ℂ, v ≠ 0 from ⟨1, one_ne_zero⟩
    · exact show ∃ v : ell2, v ≠ 0 from
        ⟨lp.single 2 (0 : ℕ) (1 : ℂ), fun h0 => by
          have := congrArg (fun z : ell2 => z 0) h0
          rw [lp.single_apply_self] at this
          exact one_ne_zero this⟩
  obtain ⟨v, hv⟩ := hex (κ q)
  intro hbot
  have hmem : lpIncl κ q v ∈ (⊥ : Submodule ℂ (CountSp κ)) :=
    hbot ▸ lpIncl_mem_countBlockSub κ q v
  have h0 : lpIncl κ q v = 0 := (Submodule.mem_bot ℂ).1 hmem
  have := congrArg (fun z : CountSp κ => z q) h0
  rw [lpIncl_apply_self] at this
  exact hv this

theorem closedSumSub_inter (κ : ℕ → Bool) (S T : Set ℕ) :
    closedSumSub (countBlockSub κ) S ⊓ closedSumSub (countBlockSub κ) T =
      closedSumSub (countBlockSub κ) (S ∩ T) := by
  ext x
  simp only [Submodule.mem_inf, mem_closedSumSub_iff, Set.mem_inter_iff, not_and_or]
  exact ⟨fun ⟨hS, hT⟩ q hq => hq.elim (hS q) (hT q),
    fun h => ⟨fun q hq => h q (Or.inl hq), fun q hq => h q (Or.inr hq)⟩⟩

end Blocks

end CountOp

end ISP
