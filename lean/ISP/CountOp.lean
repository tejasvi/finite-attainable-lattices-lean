import ISP.CountOpAux
import ISP.DistOp

/-!
# Theorem 10.1: `CountData.op`, coordinate formula, invariance of down-sets, and quasinilpotence

For `d : CountData` satisfying `d.Good` and `hB : ∀ j, ‖d.diag j‖ ≤ 1`:
* Absolute norm summability of the off-diagonal coupling sum `∑'_j ∑_{k < j, k ⋖ j} c_{kj}` in
  `d.op hB`, bounded by `∑'_j j · 4^{-j}`;
* Coordinate formula
  `(d.op hB x) k = d.diag k (x k) + ∑'_j (if k < j ∧ k ⋖ j then d.coup k j (x j) else 0)`
  and invariance of `closedSumSub (countBlockSub d.κ) S` for every `d.ord`-lower set `S`;
* **Quasinilpotence (`ISP.count_qn`)**: splitting `CountSp d.κ` by `P = lpProjOn d.κ {j | j < N}`
  and `Q = lpProjOn d.κ {j | N ≤ j}`, we have `Q ∘ d.op ∘ P = 0`, `‖Q ∘ d.op ∘ Q‖ ≤ 4^{-N} +
  ∑'_{j ≥ N} j · 4^{-j} → 0` as `N → ∞`, and for every `z ≠ 0` choosing `N` with
  `‖Q ∘ d.op ∘ Q‖ < ‖z‖` makes `z - d.op` bijective (solving on `ran Q` via Neumann series and
  downwards from `N - 1` to `0` on `ran P` using quasinilpotence of each `d.diag k`), hence a unit.
-/

namespace ISP

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology

namespace CountOp

/-! ### Accessors for `CountData.Good` and off-diagonal summability -/

section GoodOp

theorem good_lt (d : CountData) (hd : d.Good) : ∀ i j, d.ord.lt i j → i < j := hd.1

theorem good_chain (d : CountData) (hd : d.Good) :
    ∀ i j, d.κ i = false → d.κ j = false → d.ord.le i j ∨ d.ord.le j i := hd.2.1

theorem good_inf (d : CountData) (hd : d.Good) :
    ∀ j, d.κ j = true →
      IsTransitive (d.B j) ∧ ‖d.B j‖ ≤ 1 ∧ spectralRadius ℂ (d.B j) = 0 ∧
      ¬ Function.Surjective (ContinuousLinearMap.adjoint (d.B j)) ∧
      TVProps (d.B j) (d.u j) (d.m j) (d.ψ j) ∧ 0 < d.β j ∧ d.β j ≤ 1 := hd.2.2.1

theorem good_diag_decay (d : CountData) (hd : d.Good) :
    ∀ j, d.κ j = true → ∀ e, 1 ≤ e →
      ‖((d.β j : ℂ) • d.B j) ^ e‖ ≤ ((4 : ℝ)⁻¹) ^ (j * e) ∧
      ∀ i, i < j → d.κ i = true → ‖((d.β j : ℂ) • d.B j) ^ e‖ ≤ d.ζ i (4 * (j - i) ^ 2 * e) :=
  hd.2.2.2.2.2.2.2.1

theorem good_coup (d : CountData) (hd : d.Good) :
    ∀ k j, @CovBy ℕ d.ord.toLT k j →
      ‖d.coup k j‖ ≤ ((4 : ℝ)⁻¹) ^ j ∧
      ∀ i, i < j → d.κ i = true → ‖d.coup k j‖ ≤ ((4 : ℝ)⁻¹) ^ j * d.ζ i (4 * (j - i)) :=
  hd.2.2.2.2.2.2.2.2.1

/-- The `j`-th column sum of the off-diagonal part of `CountData.op`. -/
noncomputable def offDiagTerm (d : CountData) (j : ℕ) : CountSp d.κ →L[ℂ] CountSp d.κ := by
  classical
  exact ∑ k ∈ Finset.range j,
    if @CovBy ℕ d.ord.toLT k j then lpIncl d.κ k ∘L d.coup k j ∘L lpProj d.κ j else 0

theorem op_eq_diag_add_tsum (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1) :
    d.op hB = lpDiagCLM d.κ d.diag hB + ∑' j : ℕ, offDiagTerm d j := by
  classical
  rfl

theorem norm_offDiagTerm_le (d : CountData) (hd : d.Good) (j : ℕ) :
    ‖offDiagTerm d j‖ ≤ (j : ℝ) * ((4 : ℝ)⁻¹) ^ j := by
  classical
  unfold offDiagTerm
  calc ‖∑ k ∈ Finset.range j,
          if @CovBy ℕ d.ord.toLT k j then lpIncl d.κ k ∘L d.coup k j ∘L lpProj d.κ j else 0‖
      ≤ ∑ k ∈ Finset.range j,
          ‖if @CovBy ℕ d.ord.toLT k j then
            lpIncl d.κ k ∘L d.coup k j ∘L lpProj d.κ j else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range j, ((4 : ℝ)⁻¹) ^ j := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs with hcov
        · calc ‖lpIncl d.κ k ∘L d.coup k j ∘L lpProj d.κ j‖
              ≤ ‖lpIncl d.κ k‖ * ‖d.coup k j ∘L lpProj d.κ j‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖lpIncl d.κ k‖ * (‖d.coup k j‖ * ‖lpProj d.κ j‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                  (norm_nonneg (lpIncl d.κ k))
            _ ≤ 1 * (((4 : ℝ)⁻¹) ^ j * 1) :=
                mul_le_mul (norm_lpIncl_le d.κ k)
                  (mul_le_mul (good_coup d hd k j hcov).1 (norm_lpProj_le d.κ j)
                    (norm_nonneg (lpProj d.κ j)) (by positivity))
                  (by positivity) zero_le_one
            _ = ((4 : ℝ)⁻¹) ^ j := by ring
        · rw [norm_zero]
          positivity
    _ = (j : ℝ) * ((4 : ℝ)⁻¹) ^ j := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem summable_nat_mul_inv_four_pow :
    Summable fun j : ℕ => (j : ℝ) * ((4 : ℝ)⁻¹) ^ j := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := (4 : ℝ)⁻¹) (by norm_num)
  exact h.congr fun j => by rw [pow_one]

theorem summable_offDiag (d : CountData) (hd : d.Good) : Summable (offDiagTerm d) :=
  Summable.of_norm_bounded summable_nat_mul_inv_four_pow (norm_offDiagTerm_le d hd)

open Classical in
theorem offDiagTerm_apply_coord (d : CountData) (j : ℕ) (x : CountSp d.κ) (k : ℕ) :
    offDiagTerm d j x k =
      if k < j ∧ @CovBy ℕ d.ord.toLT k j then d.coup k j (x j) else 0 := by
  unfold offDiagTerm
  rw [FunLike.coe_sum, Finset.sum_apply, lp_sum_apply]
  by_cases hkj : k < j
  · rw [Finset.sum_eq_single k]
    · by_cases hcov : @CovBy ℕ d.ord.toLT k j
      · rw [ite_eq_left hcov, ite_eq_left (And.intro hkj hcov)]
        change lpIncl d.κ k (d.coup k j (x j)) k = d.coup k j (x j)
        exact lpIncl_apply_self d.κ k _
      · rw [ite_eq_right hcov, ite_eq_right (show ¬ (k < j ∧ @CovBy ℕ d.ord.toLT k j) from
          fun h => hcov h.2), zero_apply]
        rfl
    · intro k' _ hk'
      split_ifs
      · exact lpIncl_apply_ne d.κ (Ne.symm hk') _
      · rfl
    · intro hmem
      exact absurd (Finset.mem_range.2 hkj) hmem
  · rw [ite_eq_right (show ¬ (k < j ∧ @CovBy ℕ d.ord.toLT k j) from fun h => hkj h.1)]
    refine Finset.sum_eq_zero fun k' hk' => ?_
    have hk'ne : k ≠ k' := by have := Finset.mem_range.1 hk'; omega
    split_ifs
    · exact lpIncl_apply_ne d.κ hk'ne _
    · rfl

open Classical in
theorem op_apply (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    (x : CountSp d.κ) (k : ℕ) :
    d.op hB x k = d.diag k (x k) +
      ∑' j : ℕ, if k < j ∧ @CovBy ℕ d.ord.toLT k j then d.coup k j (x j) else 0 := by
  rw [op_eq_diag_add_tsum, add_apply]
  change d.diag k (x k) + (∑' j : ℕ, offDiagTerm d j) x k = _
  congr 1
  let ev : (CountSp d.κ →L[ℂ] CountSp d.κ) →L[ℂ] BlockSp (d.κ k) :=
    (lpProj d.κ k).comp (ContinuousLinearMap.apply ℂ (CountSp d.κ) x)
  have hsum : HasSum (fun j => offDiagTerm d j x k) ((∑' j : ℕ, offDiagTerm d j) x k) :=
    ((summable_offDiag d hd).hasSum).mapL ev
  rw [← hsum.tsum_eq]
  exact tsum_congr fun j => offDiagTerm_apply_coord d j x k

open Classical in
theorem op_apply_covBy (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    (x : CountSp d.κ) (k : ℕ) :
    d.op hB x k = d.diag k (x k) +
      ∑' j : ℕ, if @CovBy ℕ d.ord.toLT k j then d.coup k j (x j) else 0 := by
  rw [op_apply d hB hd]
  congr 1
  refine tsum_congr fun j => ?_
  by_cases hcov : @CovBy ℕ d.ord.toLT k j
  · have hkj : k < j := good_lt d hd k j hcov.1
    rw [ite_eq_left (And.intro hkj hcov), ite_eq_left hcov]
  · rw [ite_eq_right (show ¬ (k < j ∧ @CovBy ℕ d.ord.toLT k j) from fun h => hcov h.2),
      ite_eq_right hcov]

theorem op_mem_closedSumSub_of_isLowerSet (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {S : Set ℕ} (hS : @IsLowerSet ℕ d.ord.toLE S) {x : CountSp d.κ}
    (hx : x ∈ closedSumSub (countBlockSub d.κ) S) :
    d.op hB x ∈ closedSumSub (countBlockSub d.κ) S := by
  classical
  rw [mem_closedSumSub_iff] at hx ⊢
  intro k hk
  rw [op_apply_covBy d hB hd, hx k hk, map_zero, zero_add]
  refine (tsum_congr fun j => ?_).trans tsum_zero
  split_ifs with hcov
  · have hj : j ∉ S := fun hjS => hk (hS (@CovBy.le ℕ d.ord.toPreorder _ _ hcov) hjS)
    rw [hx j hj, map_zero]
  · rfl

theorem closedSumSub_mem_Lat_op (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {S : Set ℕ} (hS : @IsLowerSet ℕ d.ord.toLE S) :
    closedSumSub (countBlockSub d.κ) S ∈ Lat (d.op hB) :=
  ⟨isClosed_closedSumSub d.κ S, fun _ hx => op_mem_closedSumSub_of_isLowerSet d hB hd hS hx⟩

theorem isLowerSet_lt (d : CountData) (hd : d.Good) (N : ℕ) :
    @IsLowerSet ℕ d.ord.toLE {j : ℕ | j < N} := by
  intro a b hba ha
  rcases @eq_or_lt_of_le ℕ d.ord _ _ hba with rfl | hlt
  · exact ha
  · exact (good_lt d hd b a hlt).trans ha

end GoodOp

/-! ### Quasinilpotence of `CountData.op` -/

section QN

theorem spectralRadius_diag_eq_zero (d : CountData) (hd : d.Good) (j : ℕ) :
    spectralRadius ℂ (d.diag j) = 0 :=
  DistG2.spectralRadius_diagOp_eq_zero_aux (d.κ j) ((d.β j : ℂ) • d.B j) fun h =>
    DistG2.spectralRadius_smul_eq_zero (good_inf d hd j h).2.2.1 _

theorem isUnit_sub_diag (d : CountData) (hd : d.Good) (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    IsUnit (algebraMap ℂ (BlockSp (d.κ j) →L[ℂ] BlockSp (d.κ j)) z - d.diag j) := by
  have hnot : z ∉ spectrum ℂ (d.diag j) := fun hmem =>
    hz (DistG2.eq_zero_of_mem_spectrum (spectralRadius_diag_eq_zero d hd j) hmem)
  rwa [spectrum.mem_iff, not_not] at hnot

theorem norm_diag_le_inv_four_pow (d : CountData) (hd : d.Good) {N j : ℕ} (hj : N ≤ j) :
    ‖d.diag j‖ ≤ ((4 : ℝ)⁻¹) ^ N := by
  have hle : ∀ (b : Bool) (A : ell2 →L[ℂ] ell2), (b = true → ‖A‖ ≤ ((4 : ℝ)⁻¹) ^ N) →
      ‖diagOp b A‖ ≤ ((4 : ℝ)⁻¹) ^ N
    | false, _, _ => by change ‖(0 : ℂ →L[ℂ] ℂ)‖ ≤ _; rw [norm_zero]; positivity
    | true, _, hA => hA rfl
  refine hle (d.κ j) ((d.β j : ℂ) • d.B j) fun htrue => ?_
  have h1 := (good_diag_decay d hd j htrue 1 le_rfl).1
  rw [pow_one, mul_one] at h1
  exact h1.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hj)

/-- Block upper triangularity at cutoff `N`: `Q ∘ T ∘ P = 0`. -/
theorem lpProjOn_ge_op_lt (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good) (N : ℕ)
    (x : CountSp d.κ) :
    lpProjOn d.κ {j | N ≤ j} (d.op hB (lpProjOn d.κ {j | j < N} x)) = 0 := by
  classical
  refine lp.ext (funext fun k => ?_)
  by_cases hk : N ≤ k
  · rw [lpProjOn_apply_mem d.κ (V := {j | N ≤ j}) hk, op_apply d hB hd,
      lpProjOn_apply_notMem d.κ (V := {j | j < N}) (not_lt.2 hk), map_zero, zero_add]
    refine (tsum_congr fun j => ?_).trans tsum_zero
    split_ifs with h
    · rw [lpProjOn_apply_notMem d.κ (V := {j | j < N}) (not_lt.2 (le_trans hk h.1.le)), map_zero]
    · rfl
  · exact lpProjOn_apply_notMem d.κ (V := {j | N ≤ j}) hk _

/-- Norm bound on the high-index compression `Q ∘ T ∘ Q`. -/
theorem norm_tail_comp_le (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good) (N : ℕ) :
    ‖lpProjOn d.κ {j | N ≤ j} ∘L d.op hB ∘L lpProjOn d.κ {j | N ≤ j}‖ ≤
      ((4 : ℝ)⁻¹) ^ N + ∑' j : ℕ, ((j + N : ℕ) : ℝ) * ((4 : ℝ)⁻¹) ^ (j + N) := by
  set Q := lpProjOn d.κ {j | N ≤ j}
  have hsplit : Q ∘L d.op hB ∘L Q =
      Q ∘L lpDiagCLM d.κ d.diag hB ∘L Q + Q ∘L (∑' j : ℕ, offDiagTerm d j) ∘L Q := by
    rw [op_eq_diag_add_tsum, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine norm_le_of_coord_le d.κ (by positivity) x _ fun j => ?_
    change ‖Q (lpDiagCLM d.κ d.diag hB (Q x)) j‖ ≤ _
    by_cases hj : N ≤ j
    · rw [lpProjOn_apply_mem d.κ (V := {m | N ≤ m}) hj, lpDiagCLM_apply,
        lpProjOn_apply_mem d.κ (V := {m | N ≤ m}) hj]
      exact ((d.diag j).le_opNorm (x j)).trans
        (mul_le_mul_of_nonneg_right (norm_diag_le_inv_four_pow d hd hj) (norm_nonneg _))
    · rw [lpProjOn_apply_notMem d.κ (V := {m | N ≤ m}) hj, norm_zero]
      positivity
  · have htail_sum : Summable fun j : ℕ => ((j + N : ℕ) : ℝ) * ((4 : ℝ)⁻¹) ^ (j + N) :=
      (summable_nat_add_iff N).2 summable_nat_mul_inv_four_pow
    refine ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun _ => by positivity) fun x => ?_
    change ‖Q ((∑' j : ℕ, offDiagTerm d j) (Q x))‖ ≤ _
    let ev : (CountSp d.κ →L[ℂ] CountSp d.κ) →L[ℂ] CountSp d.κ :=
      Q.comp (ContinuousLinearMap.apply ℂ (CountSp d.κ) (Q x))
    have hhas : HasSum (fun j => Q (offDiagTerm d j (Q x)))
        (Q ((∑' j : ℕ, offDiagTerm d j) (Q x))) :=
      ((summable_offDiag d hd).hasSum).mapL ev
    have hzero : ∀ j < N, Q (offDiagTerm d j (Q x)) = 0 := fun j hj => by
      have h0 : offDiagTerm d j (Q x) = 0 := by
        refine lp.ext (funext fun k => ?_)
        classical
        rw [offDiagTerm_apply_coord]
        split_ifs
        · rw [lpProjOn_apply_notMem d.κ (V := {m | N ≤ m}) (not_le.2 hj), map_zero]
          rfl
        · rfl
      rw [h0, map_zero]
    have hshift : Q ((∑' j : ℕ, offDiagTerm d j) (Q x)) =
        ∑' j : ℕ, Q (offDiagTerm d (j + N) (Q x)) := by
      rw [← hhas.tsum_eq]
      have hsp := hhas.summable.sum_add_tsum_nat_add N
      have hfin0 : ∑ j ∈ Finset.range N, Q (offDiagTerm d j (Q x)) = 0 :=
        Finset.sum_eq_zero fun j hj => hzero j (Finset.mem_range.1 hj)
      rw [hfin0, zero_add] at hsp
      exact hsp.symm
    rw [hshift, ← tsum_mul_right]
    refine tsum_of_norm_bounded (htail_sum.mul_right ‖x‖).hasSum fun j => ?_
    calc ‖Q (offDiagTerm d (j + N) (Q x))‖
        ≤ ‖offDiagTerm d (j + N) (Q x)‖ := norm_lpProjOn_apply_le d.κ {m | N ≤ m} _
      _ ≤ ‖offDiagTerm d (j + N)‖ * ‖Q x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (((j + N : ℕ) : ℝ) * ((4 : ℝ)⁻¹) ^ (j + N)) * ‖x‖ :=
          mul_le_mul (norm_offDiagTerm_le d hd (j + N))
            (norm_lpProjOn_apply_le d.κ {m | N ≤ m} x) (norm_nonneg _) (by positivity)

/-- If `‖Q ∘ T ∘ Q‖ < ‖z‖` with `z ≠ 0`, then `z - T` is a unit. -/
theorem isUnit_sub_op_of_tail_lt (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    (N : ℕ) {z : ℂ} (hz : z ≠ 0)
    (hlt : ‖lpProjOn d.κ {j | N ≤ j} ∘L d.op hB ∘L lpProjOn d.κ {j | N ≤ j}‖ < ‖z‖) :
    IsUnit (algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z - d.op hB) := by
  set T := d.op hB
  set P := lpProjOn d.κ {j | j < N}
  set Q := lpProjOn d.κ {j | N ≤ j}
  set T_hi := Q ∘L T ∘L Q
  set S := algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z - T
  set S_hi := algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z - T_hi
  have hcompl : ({j : ℕ | j < N} : Set ℕ)ᶜ = {j | N ≤ j} := Set.ext fun _ => Nat.not_lt
  have hPQ : ∀ x, P x + Q x = x := fun x => by
    simpa only [P, Q, hcompl] using lpProjOn_add_compl d.κ {j | j < N} x
  have hQQ : ∀ x, Q (Q x) = Q x := fun x =>
    DFunLike.congr_fun (lpProjOn_idem d.κ {j | N ≤ j}) x
  have hPQ0 : ∀ x, P (Q x) = 0 := fun x => by
    have hdisj : Disjoint ({j : ℕ | j < N}) ({j : ℕ | N ≤ j}) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_le.2 (Set.mem_ofPred.1 h1) (Set.mem_ofPred.1 h2)
    exact DFunLike.congr_fun (lpProjOn_disjoint_comp d.κ hdisj) x
  have hQTP : ∀ x, Q (T (P x)) = 0 := lpProjOn_ge_op_lt d hB hd N
  have hQS : ∀ x, Q (S x) = S_hi (Q x) := fun x => by
    have hQT : Q (T x) = T_hi (Q x) := by
      conv_lhs => rw [← hPQ x]
      rw [map_add, map_add, hQTP x, zero_add]
      change Q (T (Q x)) = Q (T (Q (Q x)))
      rw [hQQ x]
    change Q (z • x - T x) = z • Q x - T_hi (Q x)
    rw [map_sub, map_smul, hQT]
  have hu_hi : IsUnit S_hi := by
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hsmall : ‖z⁻¹ • T_hi‖ < 1 := by
      rw [norm_smul, norm_inv]
      exact (inv_mul_lt_one₀ hzpos).2 hlt
    have h1 : IsUnit (1 - z⁻¹ • T_hi) := IsUnit.one_sub_of_norm_lt_one hsmall
    have huz : IsUnit (algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z) :=
      (Ne.isUnit hz).map (algebraMap ℂ _)
    have heq : S_hi = algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z * (1 - z⁻¹ • T_hi) := by
      refine ContinuousLinearMap.ext fun x => ?_
      change z • x - T_hi x = z • (x - z⁻¹ • T_hi x)
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
    rw [heq]
    exact huz.mul h1
  have hbij_hi : Function.Bijective S_hi := ContinuousLinearMap.isUnit_iff_bijective.1 hu_hi
  have hbij_diag : ∀ k, Function.Bijective
      (algebraMap ℂ (BlockSp (d.κ k) →L[ℂ] BlockSp (d.κ k)) z - d.diag k) := fun k =>
    ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_sub_diag d hd k hz)
  have hS_upper : ∀ (x : CountSp d.κ) (k : ℕ), (∀ j, k < j → x j = 0) →
      S x k = (algebraMap ℂ (BlockSp (d.κ k) →L[ℂ] BlockSp (d.κ k)) z - d.diag k) (x k) := by
    intro x k hx
    classical
    change z • x k - T x k = z • x k - d.diag k (x k)
    rw [op_apply d hB hd]
    have h0 : (∑' j : ℕ, if k < j ∧ @CovBy ℕ d.ord.toLT k j then d.coup k j (x j) else 0) = 0 := by
      refine (tsum_congr fun j => ?_).trans tsum_zero
      split_ifs with h
      · rw [hx j h.1, map_zero]
      · rfl
    rw [h0, add_zero]
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨?_, ?_⟩
  · -- Injectivity of `S`
    intro x₁ x₂ h
    set x := x₁ - x₂
    have hSx : S x = 0 := by rw [map_sub, h, sub_self]
    have hQx : Q x = 0 := hbij_hi.1 (by rw [← hQS x, hSx, map_zero, map_zero])
    have hind : ∀ r : ℕ, ∀ k, N - r ≤ k → x k = 0 := by
      intro r
      induction r with
      | zero =>
        intro k hk
        have h1 := congrArg (fun u : CountSp d.κ => u k) hQx
        have hkN : N ≤ k := by omega
        rwa [lpProjOn_apply_mem d.κ (V := {j | N ≤ j}) hkN] at h1
      | succ r ih =>
        intro k hk
        by_cases hk' : N - r ≤ k
        · exact ih k hk'
        · have habove : ∀ j, k < j → x j = 0 := fun j hkj => ih j (by omega)
          have h0 := hS_upper x k habove
          rw [hSx] at h0
          exact (hbij_diag k).1 (h0.symm.trans (map_zero _).symm)
    exact sub_eq_zero.1 (lp.ext (funext fun k => hind N k (by omega)))
  · -- Surjectivity of `S`
    intro y
    obtain ⟨u, hu⟩ := hbij_hi.2 (Q y)
    have hPu : P u = 0 := by
      have h1 : P (S_hi u) = P (Q y) := congrArg P hu
      rw [hPQ0 y] at h1
      have h2 : P (S_hi u) = z • P u := by
        change P (z • u - Q (T (Q u))) = z • P u
        rw [map_sub, map_smul, hPQ0, sub_zero]
      rw [h2] at h1
      exact (smul_eq_zero.1 h1).resolve_left hz
    have hQu : Q u = u := by
      have := hPQ u
      rwa [hPu, zero_add] at this
    have hQSu : Q (S u) = Q y := by rw [hQS u, hQu, hu]
    have hind : ∀ r : ℕ, ∃ x : CountSp d.κ, ∀ k, N - r ≤ k → S x k = y k := by
      intro r
      induction r with
      | zero =>
        refine ⟨u, fun k hk => ?_⟩
        have h1 := congrArg (fun w : CountSp d.κ => w k) hQSu
        have hkN : N ≤ k := by omega
        rwa [lpProjOn_apply_mem d.κ (V := {j | N ≤ j}) hkN,
          lpProjOn_apply_mem d.κ (V := {j | N ≤ j}) hkN] at h1
      | succ r ih =>
        obtain ⟨x, hx⟩ := ih
        by_cases hr : N ≤ r
        · exact ⟨x, fun k _ => hx k (by omega)⟩
        · set p := N - (r + 1)
          obtain ⟨w, hw⟩ := (hbij_diag p).2 (y p - S x p)
          refine ⟨x + lpIncl d.κ p w, fun k hk => ?_⟩
          rw [map_add]
          change S x k + S (lpIncl d.κ p w) k = y k
          by_cases hkp : k = p
          · rw [hkp]
            have habove : ∀ j, p < j → lpIncl d.κ p w j = 0 := fun j hkj =>
              lpIncl_apply_ne d.κ (by omega) w
            rw [hS_upper (lpIncl d.κ p w) p habove, lpIncl_apply_self, hw, add_sub_cancel]
          · have habove : ∀ j, k < j → lpIncl d.κ p w j = 0 := fun j hkj =>
              lpIncl_apply_ne d.κ (by omega) w
            rw [hS_upper (lpIncl d.κ p w) k habove, lpIncl_apply_ne d.κ hkp, map_zero, add_zero]
            exact hx k (by omega)
    obtain ⟨x, hx⟩ := hind N
    exact ⟨x, lp.ext (funext fun k => hx k (by omega))⟩

end QN

end CountOp

/-- **Theorem 10.1** (construction): `CountData.op` is quasinilpotent under `CountData.Good`. -/
theorem count_qn : stmt_count_qn := by
  intro d hB hd
  refine DistG2.spectralRadius_eq_zero_of_spectrum fun z hz => ?_
  by_contra hz0
  have h1 : Tendsto (fun N : ℕ => ((4 : ℝ)⁻¹) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have h2 : Tendsto (fun N : ℕ => ∑' j : ℕ, ((j + N : ℕ) : ℝ) * ((4 : ℝ)⁻¹) ^ (j + N))
      atTop (𝓝 0) :=
    tendsto_sum_nat_add fun j : ℕ => (j : ℝ) * ((4 : ℝ)⁻¹) ^ j
  have hsum : Tendsto (fun N : ℕ =>
      ((4 : ℝ)⁻¹) ^ N + ∑' j : ℕ, ((j + N : ℕ) : ℝ) * ((4 : ℝ)⁻¹) ^ (j + N)) atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  obtain ⟨N, hN⟩ := (hsum.eventually (Iio_mem_nhds (norm_pos_iff.2 hz0))).exists
  have hlt : ‖lpProjOn d.κ {j | N ≤ j} ∘L d.op hB ∘L lpProjOn d.κ {j | N ≤ j}‖ < ‖z‖ :=
    (CountOp.norm_tail_comp_le d hB hd N).trans_lt hN
  exact spectrum.mem_iff.1 hz (CountOp.isUnit_sub_op_of_tail_lt d hB hd N hz0 hlt)

end ISP
