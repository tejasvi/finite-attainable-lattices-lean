import ISP.RunBlockMass

/-!
# Lemma 11.8 (elementary part): Hilbert–Schmidt kernel operators and compactness of `runW`

Hilbert–Schmidt operator builder `kernelOp` on `ℓ²(α) = lp (fun _ : α => ℂ) 2` via Finset
Cauchy–Schwarz, matrix-entry norm bound `opNorm_le_of_matrix_bound`, construction of `runW`, and
compactness of `runW` via finite-rank row truncations.
-/

namespace ISP

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology

namespace RunBlockElemProof

abbrev Ell2A (α : Type) : Type := lp (fun _ : α => ℂ) 2

/-! ### Hilbert–Schmidt kernel operators on `ℓ²(α)` -/

lemma lp_norm_sq_eq_tsum {α : Type} (x : Ell2A α) : ‖x‖ ^ 2 = ∑' γ : α, ‖x γ‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [lp.norm_eq_tsum_rpow hp x, h2]
  have hnn : 0 ≤ ∑' γ : α, ‖x γ‖ ^ (2 : ℝ) := tsum_nonneg fun _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

lemma lp_summable_norm_sq {α : Type} (x : Ell2A α) : Summable fun γ : α => ‖x γ‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have h := (memℓp_gen_iff hp).mp (lp.memℓp x)
  simp only [h2] at h
  exact h.congr fun γ => Real.rpow_two ‖x γ‖

lemma memℓp_of_summable_norm_sq {α : Type} {f : α → ℂ} (hf : Summable fun γ => ‖f γ‖ ^ 2) :
    Memℓp f 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [memℓp_gen_iff hp]
  simp only [h2]
  exact hf.congr fun γ => (Real.rpow_two ‖f γ‖).symm

/-- Cauchy–Schwarz in `ℓ²(α)`: for nonnegative summable `m` and `x ∈ ℓ²(α)`,
`∑'_γ √(m γ) * ‖x γ‖ ≤ √(∑'_γ m γ) * ‖x‖`. -/
lemma summable_sqrt_mul_norm {α : Type} {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ) (hm : Summable m)
    (x : Ell2A α) :
    Summable (fun γ : α => Real.sqrt (m γ) * ‖x γ‖) ∧
    ∑' γ : α, Real.sqrt (m γ) * ‖x γ‖ ≤ Real.sqrt (∑' γ : α, m γ) * ‖x‖ := by
  have hx := lp_summable_norm_sq x
  have hle : ∀ s : Finset α,
      ∑ γ ∈ s, Real.sqrt (m γ) * ‖x γ‖ ≤ Real.sqrt (∑' γ : α, m γ) * ‖x‖ := by
    intro s
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun γ => Real.sqrt (m γ)) (fun γ => ‖x γ‖)
    have h1 : ∑ γ ∈ s, (Real.sqrt (m γ)) ^ 2 ≤ ∑' γ : α, m γ := by
      have heq : ∑ γ ∈ s, (Real.sqrt (m γ)) ^ 2 = ∑ γ ∈ s, m γ :=
        Finset.sum_congr rfl fun γ _ => Real.sq_sqrt (hm0 γ)
      rw [heq]
      exact hm.sum_le_tsum s fun γ _ => hm0 γ
    have h2 : ∑ γ ∈ s, ‖x γ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum]
      exact hx.sum_le_tsum s fun _ _ => sq_nonneg _
    calc ∑ γ ∈ s, Real.sqrt (m γ) * ‖x γ‖
        ≤ Real.sqrt (∑ γ ∈ s, (Real.sqrt (m γ)) ^ 2) * Real.sqrt (∑ γ ∈ s, ‖x γ‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∑' γ : α, m γ) * Real.sqrt (‖x‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (∑' γ : α, m γ) * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
  have hs : Summable (fun γ : α => Real.sqrt (m γ) * ‖x γ‖) :=
    summable_of_sum_le (c := Real.sqrt (∑' γ : α, m γ) * ‖x‖)
      (fun γ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hle
  exact ⟨hs, hs.tsum_le_of_sum_le hle⟩

/-- Row-wise summability and norm bound for a Hilbert–Schmidt kernel `K`. -/
lemma kernel_row_bound {α : Type} {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ) (hm : Summable m)
    {C : ℝ} (hC : 0 ≤ C) {K : α → α → ℂ}
    (hK : ∀ γ' γ, ‖K γ' γ‖ ≤ C * Real.sqrt (m γ' * m γ)) (x : Ell2A α) (γ' : α) :
    Summable (fun γ => K γ' γ * x γ) ∧
    ‖∑' γ, K γ' γ * x γ‖ ≤ C * Real.sqrt (m γ') * Real.sqrt (∑' a, m a) * ‖x‖ := by
  have hcs := summable_sqrt_mul_norm hm0 hm x
  have hsr : Summable fun γ => K γ' γ * x γ := by
    refine Summable.of_norm_bounded (hcs.1.mul_left (C * Real.sqrt (m γ'))) fun γ => ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hK γ' γ) (norm_nonneg _)).trans_eq
      (by rw [Real.sqrt_mul (hm0 γ')]; ring)
  refine ⟨hsr, ?_⟩
  calc ‖∑' γ, K γ' γ * x γ‖
      ≤ ∑' γ, ‖K γ' γ * x γ‖ := norm_tsum_le_tsum_norm hsr.norm
    _ ≤ ∑' γ, (C * Real.sqrt (m γ')) * (Real.sqrt (m γ) * ‖x γ‖) :=
        hsr.norm.tsum_le_tsum (fun γ => by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hK γ' γ) (norm_nonneg _)).trans_eq
            (by rw [Real.sqrt_mul (hm0 γ')]; ring))
          (hcs.1.mul_left _)
    _ = (C * Real.sqrt (m γ')) * ∑' γ, Real.sqrt (m γ) * ‖x γ‖ := tsum_mul_left
    _ ≤ (C * Real.sqrt (m γ')) * (Real.sqrt (∑' a, m a) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hcs.2 (mul_nonneg hC (Real.sqrt_nonneg _))
    _ = C * Real.sqrt (m γ') * Real.sqrt (∑' a, m a) * ‖x‖ := by ring

/-- Bounded operator on `ℓ²(α)` defined by a kernel `K : α → α → ℂ` satisfying
`‖K γ' γ‖ ≤ C * √(m γ' * m γ)` (`C ≥ 0`, `m ≥ 0` summable). -/
noncomputable def kernelOp {α : Type} {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ) (hm : Summable m)
    {C : ℝ} (hC : 0 ≤ C) (K : α → α → ℂ)
    (hK : ∀ γ' γ, ‖K γ' γ‖ ≤ C * Real.sqrt (m γ' * m γ)) :
    Ell2A α →L[ℂ] Ell2A α := by
  have hL0 : 0 ≤ ∑' a, m a := tsum_nonneg hm0
  have hpt_sq : ∀ (x : Ell2A α) (γ' : α),
      ‖∑' γ, K γ' γ * x γ‖ ^ 2 ≤ C ^ 2 * (∑' a, m a) * ‖x‖ ^ 2 * m γ' := fun x γ' => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (kernel_row_bound hm0 hm hC hK x γ').2 2
    calc ‖∑' γ, K γ' γ * x γ‖ ^ 2
        ≤ C ^ 2 * (Real.sqrt (m γ')) ^ 2 * (Real.sqrt (∑' a, m a)) ^ 2 * ‖x‖ ^ 2 := by
          linarith [show (C * Real.sqrt (m γ') * Real.sqrt (∑' a, m a) * ‖x‖) ^ 2 =
            C ^ 2 * (Real.sqrt (m γ')) ^ 2 * (Real.sqrt (∑' a, m a)) ^ 2 * ‖x‖ ^ 2 by ring]
      _ = C ^ 2 * (∑' a, m a) * ‖x‖ ^ 2 * m γ' := by
          rw [Real.sq_sqrt (hm0 γ'), Real.sq_sqrt hL0]; ring
  have hmem : ∀ x : Ell2A α, Memℓp (fun γ' => ∑' γ, K γ' γ * x γ) 2 := fun x =>
    memℓp_of_summable_norm_sq (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hpt_sq x)
      (hm.mul_left _))
  refine LinearMap.mkContinuous
    { toFun := fun x => ⟨fun γ' => ∑' γ, K γ' γ * x γ, hmem x⟩
      map_add' := fun x y => lp.ext (funext fun γ' => by
        change ∑' γ, K γ' γ * (x γ + y γ) = (∑' γ, K γ' γ * x γ) + ∑' γ, K γ' γ * y γ
        rw [← (kernel_row_bound hm0 hm hC hK x γ').1.tsum_add
          (kernel_row_bound hm0 hm hC hK y γ').1]
        exact tsum_congr fun γ => mul_add _ _ _)
      map_smul' := fun c x => lp.ext (funext fun γ' => by
        change ∑' γ, K γ' γ * (c * x γ) = c * ∑' γ, K γ' γ * x γ
        rw [← tsum_mul_left]
        exact tsum_congr fun γ => by ring) }
    (C * ∑' a, m a) fun x => ?_
  have hsq : ‖(⟨fun γ' => ∑' γ, K γ' γ * x γ, hmem x⟩ : Ell2A α)‖ ^ 2 ≤
      (C * (∑' a, m a) * ‖x‖) ^ 2 := by
    rw [lp_norm_sq_eq_tsum]
    calc ∑' γ', ‖∑' γ, K γ' γ * x γ‖ ^ 2
        ≤ ∑' γ', C ^ 2 * (∑' a, m a) * ‖x‖ ^ 2 * m γ' :=
          (lp_summable_norm_sq (⟨fun γ' => ∑' γ, K γ' γ * x γ, hmem x⟩ : Ell2A α)).tsum_le_tsum
            (hpt_sq x) (hm.mul_left _)
      _ = C ^ 2 * (∑' a, m a) * ‖x‖ ^ 2 * ∑' γ', m γ' := tsum_mul_left
      _ = (C * (∑' a, m a) * ‖x‖) ^ 2 := by ring
  change ‖(⟨fun γ' => ∑' γ, K γ' γ * x γ, hmem x⟩ : Ell2A α)‖ ≤ (C * ∑' a, m a) * ‖x‖
  nlinarith [norm_nonneg (⟨fun γ' => ∑' γ, K γ' γ * x γ, hmem x⟩ : Ell2A α),
    mul_nonneg (mul_nonneg hC hL0) (norm_nonneg x)]

lemma kernelOp_apply {α : Type} {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ) (hm : Summable m)
    {C : ℝ} (hC : 0 ≤ C) (K : α → α → ℂ)
    (hK : ∀ γ' γ, ‖K γ' γ‖ ≤ C * Real.sqrt (m γ' * m γ)) (x : Ell2A α) (γ' : α) :
    kernelOp hm0 hm hC K hK x γ' = ∑' γ, K γ' γ * x γ := rfl

lemma norm_kernelOp_le {α : Type} {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ) (hm : Summable m)
    {C : ℝ} (hC : 0 ≤ C) (K : α → α → ℂ)
    (hK : ∀ γ' γ, ‖K γ' γ‖ ≤ C * Real.sqrt (m γ' * m γ)) :
    ‖kernelOp hm0 hm hC K hK‖ ≤ C * ∑' a, m a := by
  have hL0 : 0 ≤ ∑' a, m a := tsum_nonneg hm0
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hL0) fun x => ?_
  have hsq : ‖kernelOp hm0 hm hC K hK x‖ ^ 2 ≤ (C * (∑' a, m a) * ‖x‖) ^ 2 := by
    rw [lp_norm_sq_eq_tsum]
    have hpt : ∀ γ', ‖kernelOp hm0 hm hC K hK x γ'‖ ^ 2 ≤
        C ^ 2 * (∑' a, m a) * ‖x‖ ^ 2 * m γ' := fun γ' => by
      rw [kernelOp_apply]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (kernel_row_bound hm0 hm hC hK x γ').2 2
      calc ‖∑' γ, K γ' γ * x γ‖ ^ 2
          ≤ C ^ 2 * (Real.sqrt (m γ')) ^ 2 * (Real.sqrt (∑' a, m a)) ^ 2 * ‖x‖ ^ 2 := by
            linarith [show (C * Real.sqrt (m γ') * Real.sqrt (∑' a, m a) * ‖x‖) ^ 2 =
              C ^ 2 * (Real.sqrt (m γ')) ^ 2 * (Real.sqrt (∑' a, m a)) ^ 2 * ‖x‖ ^ 2 by ring]
        _ = C ^ 2 * (∑' a, m a) * ‖x‖ ^ 2 * m γ' := by
            rw [Real.sq_sqrt (hm0 γ'), Real.sq_sqrt hL0]; ring
    calc ∑' γ', ‖kernelOp hm0 hm hC K hK x γ'‖ ^ 2
        ≤ ∑' γ', C ^ 2 * (∑' a, m a) * ‖x‖ ^ 2 * m γ' :=
          (lp_summable_norm_sq _).tsum_le_tsum hpt (hm.mul_left _)
      _ = C ^ 2 * (∑' a, m a) * ‖x‖ ^ 2 * ∑' γ', m γ' := tsum_mul_left
      _ = (C * (∑' a, m a) * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (kernelOp hm0 hm hC K hK x),
    mul_nonneg (mul_nonneg hC hL0) (norm_nonneg x)]

lemma kernelOp_single {α : Type} [DecidableEq α] {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ)
    (hm : Summable m) {C : ℝ} (hC : 0 ≤ C) (K : α → α → ℂ)
    (hK : ∀ γ' γ, ‖K γ' γ‖ ≤ C * Real.sqrt (m γ' * m γ)) (γ γ' : α) :
    kernelOp hm0 hm hC K hK (lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) γ' = K γ' γ := by
  rw [kernelOp_apply, tsum_eq_single γ]
  · simp
  · intro b hb
    simp [lp.single_apply, hb]

/-- Coordinatewise operator norm bound on `Ell2A α` for any CLM whose matrix entries satisfy
`‖T (lp.single 2 γ 1) γ'‖ ≤ C * √(m γ' * m γ)`. -/
lemma opNorm_le_of_matrix_bound {α : Type} [DecidableEq α] {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ)
    (hm : Summable m) {C : ℝ} (hC : 0 ≤ C) (T : Ell2A α →L[ℂ] Ell2A α)
    (hT : ∀ γ' γ, ‖T (lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) γ'‖ ≤
      C * Real.sqrt (m γ' * m γ)) :
    ‖T‖ ≤ C * ∑' a, m a := by
  let K : α → α → ℂ := fun γ' γ => T (lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) γ'
  let S : Ell2A α →L[ℂ] Ell2A α := kernelOp hm0 hm hC K hT
  have hTS : T = S := by
    have hL : ∀ x : Ell2A α,
        HasSum (fun γ : α => x γ • lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) x := fun x => by
      have h1 := lp.hasSum_single (p := 2) (by norm_num : (2 : ENNReal) ≠ ⊤) x
      exact h1.congr_fun fun γ => by
        refine lp.ext (funext fun b => ?_)
        change x γ * (lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) b =
          (lp.single (E := fun _ : α => ℂ) 2 γ (x γ)) b
        by_cases h : b = γ
        · subst h; simp
        · simp [lp.single_apply, h]
    refine ContinuousLinearMap.ext fun x => ?_
    have hTx : HasSum (fun γ : α => T (x γ • lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ))) (T x) :=
      (hL x).mapL T
    have hSx : HasSum (fun γ : α => S (x γ • lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ))) (S x) :=
      (hL x).mapL S
    have heq : ∀ γ : α, T (x γ • lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) =
        S (x γ • lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) := by
      intro γ
      rw [map_smul, map_smul]
      congr 1
      refine lp.ext (funext fun γ' => ?_)
      exact (kernelOp_single hm0 hm hC K hT γ γ').symm
    exact hTx.unique (hSx.congr_fun heq)
  rw [hTS]
  exact norm_kernelOp_le hm0 hm hC K hT

/-! ### The run-block kernel, operator `runW`, and compactness -/

/-- Matrix kernel of the run-block operator `W` on `ℓ²(α)`. -/
noncomputable def runKernel {α : Type} [LinearOrder α] (m : α → ℝ) (γ' γ : α) : ℂ :=
  if γ' < γ then
    ((Real.sqrt (m γ' * m γ) * Real.sin (runThetaVal m γ - runThetaVal m γ') : ℝ) : ℂ)
  else 0

lemma norm_runKernel_le {α : Type} [LinearOrder α] (m : α → ℝ) (γ' γ : α) :
    ‖runKernel m γ' γ‖ ≤ 1 * Real.sqrt (m γ' * m γ) := by
  unfold runKernel
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), one_mul]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  · rw [norm_zero, one_mul]; exact Real.sqrt_nonneg _

/-- The run-block operator `W : ℓ²(α) →L ℓ²(α)`. -/
noncomputable def runW {α : Type} [LinearOrder α] {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ)
    (hm : Summable m) : Ell2A α →L[ℂ] Ell2A α :=
  kernelOp hm0 hm zero_le_one (runKernel m) (norm_runKernel_le m)

lemma runW_apply {α : Type} [LinearOrder α] {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ) (hm : Summable m)
    (x : Ell2A α) (γ' : α) :
    runW hm0 hm x γ' = ∑' γ, runKernel m γ' γ * x γ :=
  kernelOp_apply hm0 hm zero_le_one (runKernel m) (norm_runKernel_le m) x γ'

lemma runW_single {α : Type} [LinearOrder α] {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ) (hm : Summable m)
    (γ γ' : α) :
    runW hm0 hm (lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) γ' = runKernel m γ' γ :=
  kernelOp_single hm0 hm zero_le_one (runKernel m) (norm_runKernel_le m) γ γ'

/-- `runW` is compact: it is the operator-norm limit of finite sums of rank-one operators. -/
lemma isCompactOperator_runW {α : Type} [LinearOrder α] {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ)
    (hm : Summable m) {e : α → ℕ} (he : Function.Injective e) :
    IsCompactOperator (runW hm0 hm) := by
  classical
  let proj : α → (Ell2A α →L[ℂ] ℂ) := fun γ =>
    LinearMap.mkContinuous
      { toFun := fun x => x γ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 fun x => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x γ
  let rowOp : α → (Ell2A α →L[ℂ] Ell2A α) := fun γ' =>
    (ContinuousLinearMap.toSpanSingleton ℂ (lp.single (E := fun _ : α => ℂ) 2 γ' (1 : ℂ))).comp
      (proj γ' ∘L runW hm0 hm)
  have hrow_compact : ∀ γ' : α, IsCompactOperator (rowOp γ') := fun γ' =>
    (isCompactOperator_of_locallyCompactSpace_dom (proj γ' ∘L runW hm0 hm)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (lp.single (E := fun _ : α => ℂ) 2 γ' (1 : ℂ)))
  have hL0 : 0 ≤ ∑' a, m a := tsum_nonneg hm0
  let trunc : ℕ → (Ell2A α →L[ℂ] Ell2A α) := fun N =>
    ∑ j ∈ Finset.range N, if h : ∃ γ : α, e γ = j then rowOp h.choose else 0
  have htrunc_compact : ∀ N, IsCompactOperator (trunc N) := fun N => by
    refine Finset.sum_induction _ (fun T : Ell2A α →L[ℂ] Ell2A α => IsCompactOperator T)
      (fun S T hS hT => hS.add hT) isCompactOperator_zero fun j _ => ?_
    split_ifs with h
    · exact hrow_compact h.choose
    · exact isCompactOperator_zero
  have htrunc_apply : ∀ (N : ℕ) (x : Ell2A α) (γ' : α),
      trunc N x γ' = if e γ' < N then runW hm0 hm x γ' else 0 := by
    intro N x γ'
    unfold trunc
    rw [sum_apply]
    have hsum_coord : ∀ (s : Finset ℕ) (f : ℕ → Ell2A α), (∑ j ∈ s, f j) γ' = ∑ j ∈ s, f j γ' :=
      fun s f => map_sum (proj γ') f s
    rw [hsum_coord]
    by_cases hlt : e γ' < N
    · rw [ite_eq_left hlt, Finset.sum_eq_single (e γ')]
      · have hex : ∃ γ : α, e γ = e γ' := ⟨γ', rfl⟩
        rw [dite_eq_left hex, he hex.choose_spec]
        change (runW hm0 hm x γ') • (lp.single (E := fun _ : α => ℂ) 2 γ' (1 : ℂ)) γ' =
          runW hm0 hm x γ'
        simp
      · intro j _ hjne
        split_ifs with h
        · have hne : γ' ≠ h.choose := fun heq => hjne (heq ▸ h.choose_spec.symm)
          change (runW hm0 hm x h.choose) •
            (lp.single (E := fun _ : α => ℂ) 2 h.choose (1 : ℂ)) γ' = 0
          simp [lp.single_apply, hne]
        · rfl
      · intro hnm; exact absurd (Finset.mem_range.mpr hlt) hnm
    · rw [ite_eq_right hlt]
      refine Finset.sum_eq_zero fun j hj => ?_
      split_ifs with h
      · have hne : γ' ≠ h.choose := fun heq =>
          hlt (heq ▸ h.choose_spec.symm ▸ Finset.mem_range.mp hj)
        change (runW hm0 hm x h.choose) •
          (lp.single (E := fun _ : α => ℂ) 2 h.choose (1 : ℂ)) γ' = 0
        simp [lp.single_apply, hne]
      · rfl
  let mNat : ℕ → ℝ := fun j => if h : ∃ γ : α, e γ = j then m h.choose else 0
  have hmNat_sum : Summable mNat := by
    refine (he.summable_iff (f := mNat) (fun j hj => dite_eq_right hj)).mp ?_
    refine hm.congr fun γ => ?_
    have hex : ∃ a : α, e a = e γ := ⟨γ, rfl⟩
    dsimp only [Function.comp_apply, mNat]
    rw [dite_eq_left hex, he hex.choose_spec]
  have hdiff_le : ∀ N, ‖runW hm0 hm - trunc N‖ ≤
      Real.sqrt ((∑' a, m a) * ∑' k : ℕ, mNat (k + N)) := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hsq : ‖(runW hm0 hm - trunc N) x‖ ^ 2 ≤
        (Real.sqrt ((∑' a, m a) * ∑' k : ℕ, mNat (k + N)) * ‖x‖) ^ 2 := by
      rw [lp_norm_sq_eq_tsum]
      have hcoord : ∀ γ' : α, ‖(runW hm0 hm - trunc N) x γ'‖ ^ 2 ≤
          ((∑' a, m a) * ‖x‖ ^ 2) * (if N ≤ e γ' then m γ' else 0) := by
        intro γ'
        change ‖runW hm0 hm x γ' - trunc N x γ'‖ ^ 2 ≤ _
        rw [htrunc_apply]
        by_cases hlt : e γ' < N
        · rw [ite_eq_left hlt, sub_self, norm_zero, zero_pow two_ne_zero]
          have hnot : ¬ N ≤ e γ' := by omega
          rw [ite_eq_right hnot, mul_zero]
        · have hge : N ≤ e γ' := by omega
          rw [ite_eq_right hlt, sub_zero, ite_eq_left hge, runW_apply]
          have hrow := (kernel_row_bound hm0 hm zero_le_one (norm_runKernel_le m) x γ').2
          rw [one_mul] at hrow
          have hp := pow_le_pow_left₀ (norm_nonneg _) hrow 2
          calc ‖∑' γ, runKernel m γ' γ * x γ‖ ^ 2
              ≤ (Real.sqrt (m γ')) ^ 2 * (Real.sqrt (∑' a, m a)) ^ 2 * ‖x‖ ^ 2 := by
                linarith [show (Real.sqrt (m γ') * Real.sqrt (∑' a, m a) * ‖x‖) ^ 2 =
                  (Real.sqrt (m γ')) ^ 2 * (Real.sqrt (∑' a, m a)) ^ 2 * ‖x‖ ^ 2 by ring]
            _ = ((∑' a, m a) * ‖x‖ ^ 2) * m γ' := by
                rw [Real.sq_sqrt (hm0 γ'), Real.sq_sqrt hL0]; ring
      have htail_sum : Summable fun γ' : α => if N ≤ e γ' then m γ' else 0 :=
        Summable.of_nonneg_of_le (fun γ' => by split_ifs <;> [exact hm0 γ'; exact le_rfl])
          (fun γ' => by split_ifs <;> [exact le_rfl; exact hm0 γ']) hm
      have htail_eq : ∑' γ' : α, (if N ≤ e γ' then m γ' else 0) = ∑' k : ℕ, mNat (k + N) := by
        let g : ℕ → ℝ := fun j => if N ≤ j then mNat j else 0
        have hsupp : Function.support g ⊆ Set.range e := fun j hj => by
          by_contra hnot
          have hnot' : ¬ ∃ γ : α, e γ = j := hnot
          have h0 : g j = 0 := by
            dsimp only [g, mNat]; rw [dite_eq_right hnot']; split_ifs <;> rfl
          exact hj h0
        have hge : ∀ γ' : α, (if N ≤ e γ' then m γ' else 0) = g (e γ') := fun γ' => by
          have hex : ∃ a : α, e a = e γ' := ⟨γ', rfl⟩
          dsimp only [g, mNat]
          rw [dite_eq_left hex, he hex.choose_spec]
        have hg_sum : Summable g :=
          Summable.of_nonneg_of_le (fun j => by
            dsimp only [g, mNat]; split_ifs <;> [exact hm0 _; exact le_rfl; exact le_rfl])
            (fun j => by
              dsimp only [g, mNat]; split_ifs <;> [exact le_rfl; exact le_rfl; exact hm0 _; exact le_rfl])
            hmNat_sum
        rw [tsum_congr hge, he.tsum_eq hsupp]
        have hsp := hg_sum.sum_add_tsum_nat_add N
        have hfin0 : ∑ j ∈ Finset.range N, g j = 0 := Finset.sum_eq_zero fun j hj => by
          have hnot : ¬ N ≤ j := by have := Finset.mem_range.mp hj; omega
          simp [g, hnot]
        rw [hfin0, zero_add] at hsp
        rw [← hsp]
        exact tsum_congr fun k => by simp [g]
      have htsum_nn : 0 ≤ ∑' k : ℕ, mNat (k + N) :=
        tsum_nonneg fun k => by dsimp only [mNat]; split_ifs <;> [exact hm0 _; exact le_rfl]
      calc ∑' γ' : α, ‖(runW hm0 hm - trunc N) x γ'‖ ^ 2
          ≤ ∑' γ' : α, ((∑' a, m a) * ‖x‖ ^ 2) * (if N ≤ e γ' then m γ' else 0) :=
            (lp_summable_norm_sq _).tsum_le_tsum hcoord (htail_sum.mul_left _)
        _ = ((∑' a, m a) * ‖x‖ ^ 2) * ∑' γ' : α, (if N ≤ e γ' then m γ' else 0) := tsum_mul_left
        _ = ((∑' a, m a) * ∑' k : ℕ, mNat (k + N)) * ‖x‖ ^ 2 := by rw [htail_eq]; ring
        _ = (Real.sqrt ((∑' a, m a) * ∑' k : ℕ, mNat (k + N)) * ‖x‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hL0 htsum_nn)]
    nlinarith [norm_nonneg ((runW hm0 hm - trunc N) x),
      mul_nonneg (Real.sqrt_nonneg ((∑' a, m a) * ∑' k : ℕ, mNat (k + N))) (norm_nonneg x)]
  have htend : Tendsto trunc atTop (𝓝 (runW hm0 hm)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htail0 : Tendsto (fun N => ∑' k : ℕ, mNat (k + N)) atTop (𝓝 0) :=
      tendsto_sum_nat_add mNat
    have hsqrt0 : Tendsto (fun N => Real.sqrt ((∑' a, m a) * ∑' k : ℕ, mNat (k + N)))
        atTop (𝓝 0) := by
      have hmul0 : Tendsto (fun N => (∑' a, m a) * ∑' k : ℕ, mNat (k + N)) atTop (𝓝 0) := by
        simpa only [mul_zero] using htail0.const_mul (∑' a, m a)
      have h := (Real.continuous_sqrt.tendsto 0).comp hmul0
      simpa only [Function.comp_def, Real.sqrt_zero] using h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hsqrt0
    rw [norm_sub_rev]
    exact hdiff_le N
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall htrunc_compact)

end RunBlockElemProof

end ISP
