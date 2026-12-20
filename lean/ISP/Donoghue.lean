import ISP.Spec21

/-!
# Donoghue's weighted shift theorem

For positive, nonincreasing, square-summable weights `w : ℕ → ℝ`, the weighted backward shift
`S = bShift w hw` on `ℓ²` satisfies `Lat S = {⊤} ∪ {initSpan k : k : ℕ}`.

Proof. Pass to `N = M^⊥`, which is closed and invariant under the forward shift `F = S^*`. If
`N ≠ ⊥`, let `k₀` be the least index with `v_{k₀} ≠ 0` for some `v ∈ N`. Normalized orbit vectors
`y_m = e_{k₀+m} + z_m ∈ N` satisfy `z_m ∈ tailSpan (k₀ + m + 1)` and `‖z_m‖ ≤ C w_{k₀+m}` (`m ≥ 1`).
For large `m₀`, `K x = ∑_{m ≥ 0} x_{k₀+m₀+m} z_{m₀+m}` has `‖K‖ ≤ 1/2`, so the Neumann series gives
`tailSpan (k₀ + m₀) ⊆ N`; downward induction yields `N = tailSpan k₀ = (initSpan k₀)^⊥`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace DonoghueProof

/-! ### Coordinates, `initSpan`, `tailSpan`, and inner products on `ℓ²` -/

section Ell2

/-- Continuous coordinate evaluation `x ↦ x n` on `ℓ²`. -/
noncomputable def lpEval (n : ℕ) : ell2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => x n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun x => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x n

/-- The `n`-th standard basis vector `e_n` of `ℓ²`. -/
noncomputable abbrev eVec (n : ℕ) : ell2 := lp.single 2 n (1 : ℂ)

theorem eVec_apply_self (n : ℕ) : eVec n n = 1 := by simp [eVec]
theorem eVec_apply_ne {n m : ℕ} (h : m ≠ n) : eVec n m = 0 := by
  rw [eVec, lp.single_apply, Pi.single_eq_of_ne h]

/-- The tail subspace `{x : ℓ² | ∀ n < k, x n = 0}`. -/
def tailSpan (k : ℕ) : Submodule ℂ ell2 where
  carrier := {x : ell2 | ∀ n, n < k → x n = 0}
  add_mem' hx hy n hn := by simp [hx n hn, hy n hn]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx n hn := by simp [hx n hn]

theorem isClosed_coord_vanish (P : ℕ → Prop) : IsClosed {x : ell2 | ∀ n, P n → x n = 0} := by
  have e : {x : ell2 | ∀ n, P n → x n = 0} = ⋂ n : ℕ, ⋂ (_ : P n), {x : ell2 | lpEval n x = 0} :=
    Set.ext fun x => ⟨fun h => Set.mem_iInter.2 fun n => Set.mem_iInter.2 fun hn => h n hn,
      fun h n hn => Set.mem_iInter.1 (Set.mem_iInter.1 h n) hn⟩
  rw [e]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_eq (lpEval n).continuous continuous_const

theorem isClosed_initSpan (k : ℕ) : IsClosed ((initSpan k : Submodule ℂ ell2) : Set ell2) :=
  isClosed_coord_vanish (k ≤ ·)
theorem isClosed_tailSpan (k : ℕ) : IsClosed ((tailSpan k : Submodule ℂ ell2) : Set ell2) :=
  isClosed_coord_vanish (· < k)

theorem summable_norm_sq (x : ell2) : Summable fun n : ℕ => ‖x n‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simpa [h2] using (memℓp_gen_iff hp).mp (lp.memℓp x)

theorem norm_sq_eq_tsum (x : ell2) : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [lp.norm_eq_tsum_rpow hp x, h2]
  have hnn : 0 ≤ ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := tsum_nonneg fun _ => by positivity
  rw [show (((∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2) =
    ((∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hnn]
  norm_num

theorem complex_polar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    (4 : ℂ) * ⟪x, y⟫_ℂ = ((‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 : ℝ) : ℂ) -
      Complex.I * ((‖x + Complex.I • y‖ ^ 2 - ‖x - Complex.I • y‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * RCLike.re ⟪x, y⟫_ℂ := by
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]; ring
  have h2 : ‖x + Complex.I • y‖ ^ 2 - ‖x - Complex.I • y‖ ^ 2 = -4 * RCLike.im ⟪x, y⟫_ℂ := by
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_smul_right]
    change ‖x‖ ^ 2 + 2 * (Complex.I * ⟪x, y⟫_ℂ).re + ‖Complex.I • y‖ ^ 2 -
        (‖x‖ ^ 2 - 2 * (Complex.I * ⟪x, y⟫_ℂ).re + ‖Complex.I • y‖ ^ 2) = -4 * (⟪x, y⟫_ℂ).im
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]; ring
  rw [h1, h2]; apply Complex.ext <;> simp

theorem summable_inner_coords (x y : ell2) : Summable fun n : ℕ => ⟪x n, y n⟫_ℂ :=
  Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
    nlinarith [norm_inner_le_norm (𝕜 := ℂ) (x n) (y n), sq_nonneg (‖x n‖ - ‖y n‖)])
    (((summable_norm_sq x).add (summable_norm_sq y)).div_const 2))
theorem inner_ell2_eq_tsum (x y : ell2) : ⟪x, y⟫_ℂ = ∑' n : ℕ, ⟪x n, y n⟫_ℂ := by
  apply mul_left_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num)
  rw [complex_polar x y, norm_sq_eq_tsum (x + y), norm_sq_eq_tsum (x - y),
    norm_sq_eq_tsum (x + Complex.I • y), norm_sq_eq_tsum (x - Complex.I • y),
    ← (summable_norm_sq (x + y)).tsum_sub (summable_norm_sq (x - y)),
    ← (summable_norm_sq (x + Complex.I • y)).tsum_sub (summable_norm_sq (x - Complex.I • y)),
    Complex.ofReal_tsum, Complex.ofReal_tsum, ← tsum_mul_left]
  have s1 : Summable fun n : ℕ => ((‖(x + y) n‖ ^ 2 - ‖(x - y) n‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ofRealCLM.summable ((summable_norm_sq (x + y)).sub (summable_norm_sq (x - y)))
  have s2 : Summable fun n : ℕ =>
      Complex.I * ((‖(x + Complex.I • y) n‖ ^ 2 - ‖(x - Complex.I • y) n‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofRealCLM.summable
      ((summable_norm_sq (x + Complex.I • y)).sub (summable_norm_sq (x - Complex.I • y)))).mul_left
      Complex.I
  rw [← s1.tsum_sub s2, ← tsum_mul_left]
  exact tsum_congr fun n => (complex_polar (x n) (y n)).symm
theorem inner_eVec_left (n : ℕ) (x : ell2) : ⟪eVec n, x⟫_ℂ = x n := by
  rw [inner_ell2_eq_tsum, tsum_eq_single n]
  · simp [RCLike.inner_apply]
  · intro m hm; rw [eVec_apply_ne hm, inner_zero_left]

theorem tailSpan_eq_initSpan_orth (k : ℕ) : tailSpan k = (initSpan k)ᗮ := by
  ext y; rw [Submodule.mem_orthogonal]
  refine ⟨fun hy x hx => ?_, fun hy n hn => by
    rw [← inner_eVec_left n y]; exact hy (eVec n) fun m hm => eVec_apply_ne (by omega)⟩
  rw [inner_ell2_eq_tsum, show (fun n : ℕ => ⟪x n, y n⟫_ℂ) = fun _ => 0 from funext fun n =>
    if hn : n < k then by rw [hy n hn, inner_zero_right]
    else by rw [hx n (by omega), inner_zero_left], tsum_zero]

theorem tendsto_tsum_tail {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, f (n + N)) atTop (𝓝 0) := by
  have heq : (fun N : ℕ => ∑' n : ℕ, f (n + N)) =
      fun N => (∑' n : ℕ, f n) - ∑ i ∈ Finset.range N, f i := funext fun N =>
    eq_sub_of_add_eq' (hf.sum_add_tsum_nat_add N)
  rw [heq, ← sub_self (∑' n : ℕ, f n)]
  exact tendsto_const_nhds.sub hf.hasSum.tendsto_sum_nat
theorem tsum_tail_norm_sq_le (x : ell2) (K : ℕ) : ∑' r : ℕ, ‖x (r + K)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_sq_eq_tsum x]
  have hsp := (summable_norm_sq x).sum_add_tsum_nat_add K
  linarith [Finset.sum_nonneg (s := Finset.range K) (f := fun i => ‖x i‖ ^ 2) fun _ _ => sq_nonneg _]

/-- Finite partial sums of coordinates converge to `x` when `x ∈ tailSpan K`. -/
theorem tendsto_partial_sum_tailSpan {K : ℕ} {x : ell2} (hx : x ∈ tailSpan K) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, x (K + m) • eVec (K + m)) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun N : ℕ => ∑' n : ℕ, ‖x (n + (N + K))‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_tsum_tail (summable_norm_sq x)).comp (tendsto_add_atTop_nat K)
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (∑' n : ℕ, ‖x (n + (N + K))‖ ^ 2)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq; rw [Real.sqrt_zero] at h; exact h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hsqrt
  rw [Real.le_sqrt (norm_nonneg _) (tsum_nonneg fun _ => sq_nonneg _), norm_sq_eq_tsum]
  set sN : ell2 := ∑ m ∈ Finset.range N, x (K + m) • eVec (K + m)
  have hsN : ∀ i : ℕ, sN i = if K ≤ i ∧ i < K + N then x i else 0 := fun i => by
    have hsum : sN i = ∑ m ∈ Finset.range N, (x (K + m) • eVec (K + m)) i := by
      change lpEval i sN = _; rw [map_sum]; rfl
    rw [hsum]
    by_cases hi : K ≤ i ∧ i < K + N
    · rw [ite_eq_left hi, Finset.sum_eq_single (i - K)]
      · change x (K + (i - K)) * eVec (K + (i - K)) i = x i
        rw [show K + (i - K) = i by omega, eVec_apply_self, mul_one]
      · intro m _ hm; change x (K + m) * eVec (K + m) i = 0; rw [eVec_apply_ne (by omega), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_range.2 (by omega))).elim
    · rw [ite_eq_right hi]
      refine Finset.sum_eq_zero fun m hm => ?_
      have := Finset.mem_range.1 hm
      change x (K + m) * eVec (K + m) i = 0; rw [eVec_apply_ne (by omega), mul_zero]
  have hcoord : ∀ i : ℕ, ‖(sN - x) i‖ ^ 2 = if i < K + N then 0 else ‖x i‖ ^ 2 := fun i => by
    change ‖sN i - x i‖ ^ 2 = _; rw [hsN i]
    by_cases h1 : i < K
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), hx i h1, sub_self, norm_zero, zero_pow two_ne_zero]
    · by_cases h2 : i < K + N
      · rw [ite_eq_left ⟨by omega, h2⟩, ite_eq_left h2, sub_self, norm_zero, zero_pow two_ne_zero]
      · rw [ite_eq_right (by omega), ite_eq_right h2, zero_sub, norm_neg]
  have htail := (summable_norm_sq (sN - x)).sum_add_tsum_nat_add (K + N)
  rw [Finset.sum_eq_zero (fun i hi => by rw [hcoord i, ite_eq_left (Finset.mem_range.1 hi)]),
    zero_add] at htail
  rw [← htail]
  exact le_of_eq (tsum_congr fun n => by rw [hcoord (n + (K + N)), ite_eq_right (by omega), add_comm K N])

end Ell2

/-! ### Forward weighted shift `F = S^*` and orbit estimates -/

section ForwardShift

variable (w : ℕ → ℝ)

theorem bShift_apply (hw : BddAbove (Set.range fun n => ‖w n‖)) (x : ell2) (n : ℕ) :
    (bShift w hw x) n = (w n : ℂ) * x (n + 1) := by simp [bShift]

/-- Coordinatewise forward weighted shift `(F x)_0 = 0`, `(F x)_{n+1} = w_n x_n`. -/
def fShiftFun (x : ell2) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (w n : ℂ) * x n

/-- The bounded forward weighted shift `F = (bShift w)^*` on `ℓ²`. -/
noncomputable def fShift (hw_pos : ∀ n, 0 < w n) (hw_anti : Antitone w) : ell2 →L[ℂ] ell2 := by
  have hle : ∀ n, ‖w n‖ ≤ w 0 := fun n => by
    rw [Real.norm_of_nonneg (hw_pos n).le]; exact hw_anti (Nat.zero_le n)
  have hmem : ∀ x : ell2, Memℓp (fShiftFun w x) 2 := fun x => by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [memℓp_gen_iff hp, ← summable_nat_add_iff 1]; simp only [h2]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((summable_norm_sq x).mul_left (w 0 ^ 2))
    change ‖(w n : ℂ) * x n‖ ^ (2 : ℝ) ≤ w 0 ^ 2 * ‖x n‖ ^ 2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_mul, Complex.norm_real, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hle n) 2) (sq_nonneg _)
  refine LinearMap.mkContinuous
    { toFun := fun x => ⟨fShiftFun w x, hmem x⟩
      map_add' := fun x y => by
        ext n; cases n with
        | zero => change (0 : ℂ) = 0 + 0; rw [add_zero]
        | succ n => change (w n : ℂ) * (x n + y n) = (w n : ℂ) * x n + (w n : ℂ) * y n; ring
      map_smul' := fun c x => by
        ext n; cases n with
        | zero => change (0 : ℂ) = c * 0; rw [mul_zero]
        | succ n => change (w n : ℂ) * (c * x n) = c * ((w n : ℂ) * x n); ring }
    (w 0) fun x => ?_
  set Fx : ell2 := ⟨fShiftFun w x, hmem x⟩
  change ‖Fx‖ ≤ w 0 * ‖x‖
  have hsq : ‖Fx‖ ^ 2 ≤ (w 0 * ‖x‖) ^ 2 := by
    rw [norm_sq_eq_tsum Fx, mul_pow, norm_sq_eq_tsum x, ← tsum_mul_left]
    rw [(summable_norm_sq Fx).tsum_eq_zero_add, show ‖Fx 0‖ ^ 2 = 0 by simp [Fx, fShiftFun], zero_add]
    refine Summable.tsum_le_tsum (fun n => ?_)
      ((summable_nat_add_iff 1).2 (summable_norm_sq Fx)) ((summable_norm_sq x).mul_left _)
    change ‖(w n : ℂ) * x n‖ ^ 2 ≤ w 0 ^ 2 * ‖x n‖ ^ 2
    rw [norm_mul, Complex.norm_real, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hle n) 2) (sq_nonneg _)
  nlinarith [norm_nonneg Fx, mul_nonneg (hw_pos 0).le (norm_nonneg x)]

theorem fShift_apply_zero (hw_pos : ∀ n, 0 < w n) (hw_anti : Antitone w) (x : ell2) :
    (fShift w hw_pos hw_anti x) 0 = 0 := by simp [fShift, fShiftFun]
theorem fShift_apply_succ (hw_pos : ∀ n, 0 < w n) (hw_anti : Antitone w) (x : ell2) (n : ℕ) :
    (fShift w hw_pos hw_anti x) (n + 1) = (w n : ℂ) * x n := by simp [fShift, fShiftFun]

theorem adjoint_bShift (hw : BddAbove (Set.range fun n => ‖w n‖)) (hw_pos : ∀ n, 0 < w n)
    (hw_anti : Antitone w) : ContinuousLinearMap.adjoint (bShift w hw) = fShift w hw_pos hw_anti := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_ell2_eq_tsum, inner_ell2_eq_tsum,
    (summable_inner_coords x (fShift w hw_pos hw_anti y)).tsum_eq_zero_add,
    fShift_apply_zero, inner_zero_right, zero_add]
  refine tsum_congr fun n => ?_
  rw [bShift_apply, fShift_apply_succ]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

theorem fShift_pow_apply (hw_pos : ∀ n, 0 < w n) (hw_anti : Antitone w) (x : ell2) :
    ∀ (m i : ℕ),
      (i < m → ((fShift w hw_pos hw_anti ^ m) x) i = 0) ∧
      (m ≤ i → ((fShift w hw_pos hw_anti ^ m) x) i =
        (∏ j ∈ Finset.range m, (w (i - m + j) : ℂ)) * x (i - m))
  | 0, i => ⟨fun h => (Nat.not_lt_zero _ h).elim, fun _ => by simp⟩
  | m + 1, 0 => ⟨fun _ => by rw [pow_succ', mul_apply_eq_comp, fShift_apply_zero],
      fun h => (Nat.not_succ_le_zero _ h).elim⟩
  | m + 1, i + 1 => by
      rw [pow_succ', mul_apply_eq_comp, fShift_apply_succ]
      refine ⟨fun h => by rw [(fShift_pow_apply hw_pos hw_anti x m i).1 (by omega), mul_zero],
        fun h => ?_⟩
      rw [(fShift_pow_apply hw_pos hw_anti x m i).2 (by omega), Nat.add_sub_add_right,
        Finset.prod_range_succ, show i - m + m = i by omega]; ring

theorem prod_range_le_of_le {f g : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hfg : ∀ j, f j ≤ g j) :
    ∀ n : ℕ, ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j
  | 0 => le_rfl
  | n + 1 => by
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul (prod_range_le_of_le hf hfg n) (hfg n) (hf n)
        (Finset.prod_nonneg fun _ _ => (hf _).trans (hfg _))

/-- Weight-ratio cancellation for positive nonincreasing weights (`m ≥ 1`, `r ≥ 1`). -/
theorem weight_ratio_le (hw_pos : ∀ n, 0 < w n) (hw_anti : Antitone w) {k₀ m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (∏ j ∈ Finset.range m, w (k₀ + r + j)) / (∏ j ∈ Finset.range m, w (k₀ + j)) ≤
      w (k₀ + m) / w k₀ := by
  have hp_pos : ∀ a b, 0 < ∏ j ∈ Finset.range b, w (a + j) := fun a b =>
    Finset.prod_pos fun _ _ => hw_pos _
  have hprod : (∏ j ∈ Finset.range r, w (k₀ + j)) * (∏ j ∈ Finset.range m, w (k₀ + r + j)) =
      (∏ j ∈ Finset.range m, w (k₀ + j)) * (∏ j ∈ Finset.range r, w (k₀ + m + j)) := by
    have h1 := Finset.prod_range_add (fun j => w (k₀ + j)) r m
    have h2 := Finset.prod_range_add (fun j => w (k₀ + j)) m r
    simp_rw [← add_assoc] at h1 h2; rw [← h1, add_comm r m, h2]
  have hratio : (∏ j ∈ Finset.range m, w (k₀ + r + j)) / (∏ j ∈ Finset.range m, w (k₀ + j)) =
      (∏ j ∈ Finset.range r, w (k₀ + m + j)) / (∏ j ∈ Finset.range r, w (k₀ + j)) := by
    rw [div_eq_div_iff (hp_pos k₀ m).ne' (hp_pos k₀ r).ne']; linarith [hprod]
  rw [hratio]
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Finset.prod_range_succ' (fun j => w (k₀ + m + j)),
    Finset.prod_range_succ' (fun j => w (k₀ + j)), add_zero, add_zero]
  have hle_prod := prod_range_le_of_le (f := fun j => w (k₀ + m + (j + 1)))
    (g := fun j => w (k₀ + (j + 1))) (fun _ => (hw_pos _).le) (fun _ => hw_anti (by omega)) r'
  have hden : 0 < ∏ j ∈ Finset.range r', w (k₀ + (j + 1)) := Finset.prod_pos fun _ _ => hw_pos _
  rw [div_le_div_iff₀ (mul_pos hden (hw_pos k₀)) (hw_pos k₀)]
  calc (∏ j ∈ Finset.range r', w (k₀ + m + (j + 1))) * w (k₀ + m) * w k₀
      ≤ (∏ j ∈ Finset.range r', w (k₀ + (j + 1))) * w (k₀ + m) * w k₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_prod (hw_pos _).le) (hw_pos _).le
    _ = w (k₀ + m) * ((∏ j ∈ Finset.range r', w (k₀ + (j + 1))) * w k₀) := by ring

end ForwardShift

/-! ### Orbit tails, Neumann series, and `Lat F` -/

section Main

/-- Properties of the normalized orbit remainders `z m = y m - e (k₀ + m)`. -/
theorem orbit_remainder_props {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n) (hw_anti : Antitone w)
    {k₀ : ℕ} {v : ell2} (hv_tail : v ∈ tailSpan k₀) (hvk₀ : v k₀ ≠ 0) :
    let p : ℕ → ℝ := fun m => ∏ j ∈ Finset.range m, w (k₀ + j)
    let y : ℕ → ell2 := fun m => (v k₀ * (p m : ℂ))⁻¹ • ((fShift w hw_pos hw_anti ^ m) v)
    let z : ℕ → ell2 := fun m => y m - eVec (k₀ + m)
    (∀ m, z m ∈ tailSpan (k₀ + m + 1)) ∧
    ∀ m, 1 ≤ m → ‖z m‖ ≤ (‖v‖ / (‖v k₀‖ * w k₀)) * w (k₀ + m) := by
  intro p y z
  have hp_pos : ∀ m, 0 < p m := fun m => Finset.prod_pos fun _ _ => hw_pos _
  have hz_tail : ∀ m, z m ∈ tailSpan (k₀ + m + 1) := fun m i hi => by
    change y m i - eVec (k₀ + m) i = 0
    by_cases him : i < k₀ + m
    · have hyi : y m i = 0 := by
        change (v k₀ * (p m : ℂ))⁻¹ * ((fShift w hw_pos hw_anti ^ m) v) i = 0
        by_cases h1 : i < m
        · rw [(fShift_pow_apply w hw_pos hw_anti v m i).1 h1, mul_zero]
        · rw [(fShift_pow_apply w hw_pos hw_anti v m i).2 (by omega),
            hv_tail (i - m) (by omega), mul_zero, mul_zero]
      rw [hyi, eVec_apply_ne (by omega), sub_self]
    · have hieq : i = k₀ + m := by omega
      subst hieq
      have hyi : y m (k₀ + m) = 1 := by
        change (v k₀ * (p m : ℂ))⁻¹ * ((fShift w hw_pos hw_anti ^ m) v) (k₀ + m) = 1
        rw [(fShift_pow_apply w hw_pos hw_anti v m (k₀ + m)).2 (by omega), Nat.add_sub_cancel,
          show (∏ j ∈ Finset.range m, (w (k₀ + j) : ℂ)) = (p m : ℂ) by simp [p]]
        have hne : v k₀ * (p m : ℂ) ≠ 0 := mul_ne_zero hvk₀ (Complex.ofReal_ne_zero.2 (hp_pos m).ne')
        calc (v k₀ * (p m : ℂ))⁻¹ * ((p m : ℂ) * v k₀)
            = (v k₀ * (p m : ℂ))⁻¹ * (v k₀ * (p m : ℂ)) := by ring
          _ = 1 := inv_mul_cancel₀ hne
      rw [hyi, eVec_apply_self, sub_self]
  refine ⟨hz_tail, fun m hm => ?_⟩
  set C : ℝ := ‖v‖ / (‖v k₀‖ * w k₀)
  have hvk0 : 0 < ‖v k₀‖ := norm_pos_iff.2 hvk₀
  have hC0 : 0 ≤ C := div_nonneg (norm_nonneg v) (mul_pos hvk0 (hw_pos k₀)).le
  have hcoord : ∀ r : ℕ, ‖z m (k₀ + m + r)‖ ≤ (w (k₀ + m) / (‖v k₀‖ * w k₀)) * ‖v (k₀ + r)‖ := fun r => by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [add_zero, hz_tail m (k₀ + m) (by omega), norm_zero]
      exact mul_nonneg (div_nonneg (hw_pos _).le (mul_pos hvk0 (hw_pos k₀)).le) (norm_nonneg _)
    · have hzm : z m (k₀ + m + r) = y m (k₀ + m + r) := by
        change y m (k₀ + m + r) - eVec (k₀ + m) (k₀ + m + r) = _; rw [eVec_apply_ne (by omega), sub_zero]
      rw [hzm]
      change ‖(v k₀ * (p m : ℂ))⁻¹ * ((fShift w hw_pos hw_anti ^ m) v) (k₀ + m + r)‖ ≤ _
      rw [(fShift_pow_apply w hw_pos hw_anti v m (k₀ + m + r)).2 (by omega),
        show k₀ + m + r - m = k₀ + r by omega, norm_mul, norm_inv, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (hp_pos m).le,
        show ‖∏ j ∈ Finset.range m, (w (k₀ + r + j) : ℂ)‖ = ∏ j ∈ Finset.range m, w (k₀ + r + j) by
          rw [norm_prod]
          exact Finset.prod_congr rfl fun j _ => by
            rw [Complex.norm_real, Real.norm_of_nonneg (hw_pos _).le]]
      have hrat := weight_ratio_le w hw_pos hw_anti (k₀ := k₀) hm hr
      have heq1 : (‖v k₀‖ * p m)⁻¹ * ((∏ j ∈ Finset.range m, w (k₀ + r + j)) * ‖v (k₀ + r)‖) =
          ((∏ j ∈ Finset.range m, w (k₀ + r + j)) / p m) * (‖v (k₀ + r)‖ / ‖v k₀‖) := by
        field_simp [p, (hp_pos m).ne', hvk0.ne']
      rw [heq1]
      refine (mul_le_mul_of_nonneg_right hrat (div_nonneg (norm_nonneg _) hvk0.le)).trans (le_of_eq ?_)
      field_simp [hvk0.ne', (hw_pos k₀).ne']
  have hsq : ‖z m‖ ^ 2 ≤ (C * w (k₀ + m)) ^ 2 := by
    rw [norm_sq_eq_tsum (z m)]
    have hsp := (summable_norm_sq (z m)).sum_add_tsum_nat_add (k₀ + m)
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [hz_tail m i (by have := Finset.mem_range.1 hi; omega), norm_zero, zero_pow two_ne_zero]),
      zero_add] at hsp
    rw [← hsp]
    have h1 : ∑' r : ℕ, ‖z m (r + (k₀ + m))‖ ^ 2 ≤
        (w (k₀ + m) / (‖v k₀‖ * w k₀)) ^ 2 * ∑' r : ℕ, ‖v (r + k₀)‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun r => ?_)
        ((summable_nat_add_iff (k₀ + m)).2 (summable_norm_sq (z m)))
        (((summable_nat_add_iff k₀).2 (summable_norm_sq v)).mul_left _)
      rw [add_comm r (k₀ + m), add_comm r k₀, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcoord r) 2
    calc ∑' r : ℕ, ‖z m (r + (k₀ + m))‖ ^ 2
        ≤ (w (k₀ + m) / (‖v k₀‖ * w k₀)) ^ 2 * ∑' r : ℕ, ‖v (r + k₀)‖ ^ 2 := h1
      _ ≤ (w (k₀ + m) / (‖v k₀‖ * w k₀)) ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (tsum_tail_norm_sq_le v k₀) (sq_nonneg _)
      _ = (C * w (k₀ + m)) ^ 2 := by dsimp only [C]; ring
  nlinarith [norm_nonneg (z m), mul_nonneg hC0 (hw_pos (k₀ + m)).le]

/-- Perturbation step: if `e (K₀ + m) + z m ∈ N` with `z m ∈ tailSpan (K₀ + m + 1)` and
`∑' m, ‖z m‖ ^ 2 ≤ 1 / 4`, then `tailSpan K₀ ≤ N`. -/
theorem tailSpan_le_of_small_pert {N : Submodule ℂ ell2} (hNc : IsClosed (N : Set ell2))
    {K₀ : ℕ} {z : ℕ → ell2} (hz_mem : ∀ m, eVec (K₀ + m) + z m ∈ N)
    (hz_tail : ∀ m, z m ∈ tailSpan (K₀ + m + 1))
    (hz_sum : Summable fun m : ℕ => ‖z m‖ ^ 2) (hz_le : ∑' m : ℕ, ‖z m‖ ^ 2 ≤ 1 / 4) :
    tailSpan K₀ ≤ N := by
  have hK_summable : ∀ x : ell2, Summable fun m : ℕ => ‖x (K₀ + m) • z m‖ := fun x => by
    have hle : ∀ m, ‖x (K₀ + m) • z m‖ ≤ (‖x (m + K₀)‖ ^ 2 + ‖z m‖ ^ 2) / 2 := fun m => by
      rw [norm_smul, add_comm m K₀]; nlinarith [sq_nonneg (‖x (K₀ + m)‖ - ‖z m‖)]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
      ((((summable_nat_add_iff K₀).2 (summable_norm_sq x)).add hz_sum).div_const 2)
  have hK_bound : ∀ x : ell2, ‖∑' m : ℕ, x (K₀ + m) • z m‖ ≤ (1 / 2) * ‖x‖ := fun x => by
    refine (norm_tsum_le_tsum_norm (hK_summable x)).trans ?_
    refine le_of_tendsto (hK_summable x).hasSum.tendsto_sum_nat (Eventually.of_forall fun L => ?_)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L)
      (fun m => ‖x (K₀ + m)‖) (fun m => ‖z m‖)
    have hxL : ∑ m ∈ Finset.range L, ‖x (K₀ + m)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 := ((summable_nat_add_iff K₀).2 (summable_norm_sq x)).sum_le_tsum (Finset.range L)
        (fun _ _ => sq_nonneg _)
      simpa only [add_comm _ K₀] using h1.trans (tsum_tail_norm_sq_le x K₀)
    have hzL : ∑ m ∈ Finset.range L, ‖z m‖ ^ 2 ≤ 1 / 4 :=
      (hz_sum.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans hz_le
    have hsq : (∑ m ∈ Finset.range L, ‖x (K₀ + m) • z m‖) ^ 2 ≤ ((1 / 2) * ‖x‖) ^ 2 := by
      simp only [norm_smul]
      calc (∑ m ∈ Finset.range L, ‖x (K₀ + m)‖ * ‖z m‖) ^ 2
          ≤ (∑ m ∈ Finset.range L, ‖x (K₀ + m)‖ ^ 2) * (∑ m ∈ Finset.range L, ‖z m‖ ^ 2) := hcs
        _ ≤ ‖x‖ ^ 2 * (1 / 4) := mul_le_mul hxL hzL (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = ((1 / 2) * ‖x‖) ^ 2 := by ring
    have hnn : 0 ≤ ∑ m ∈ Finset.range L, ‖x (K₀ + m) • z m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith [norm_nonneg x]
  let K : ell2 →L[ℂ] ell2 := LinearMap.mkContinuous
    { toFun := fun x => ∑' m : ℕ, x (K₀ + m) • z m
      map_add' := fun x₁ x₂ => by
        simpa only [lp.coeFn_add, Pi.add_apply, add_smul] using
          ((hK_summable x₁).of_norm).tsum_add ((hK_summable x₂).of_norm)
      map_smul' := fun c x => by
        have h := (c • ContinuousLinearMap.id ℂ ell2).map_tsum ((hK_summable x).of_norm)
        simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply,
          smul_apply, ContinuousLinearMap.id_apply] using h.symm }
    (1 / 2) hK_bound
  have hK_norm : ‖K‖ ≤ 1 / 2 := ContinuousLinearMap.opNorm_le_bound K (by norm_num) hK_bound
  have hK_mem : ∀ x : ell2, K x ∈ tailSpan K₀ := fun x i hi => by
    change lpEval i (∑' m : ℕ, x (K₀ + m) • z m) = 0
    rw [(lpEval i).map_tsum (hK_summable x).of_norm]
    have h0 : (fun m : ℕ => lpEval i (x (K₀ + m) • z m)) = fun _ => 0 := funext fun m => by
      change x (K₀ + m) * z m i = 0; rw [hz_tail m i (by omega), mul_zero]
    rw [h0, tsum_zero]
  have h1K_mem : ∀ x ∈ tailSpan K₀, x + K x ∈ N := fun x hx => by
    have hsum : Tendsto (fun L => ∑ m ∈ Finset.range L, x (K₀ + m) • (eVec (K₀ + m) + z m))
        atTop (𝓝 (x + K x)) := by
      have heq : (fun L => ∑ m ∈ Finset.range L, x (K₀ + m) • (eVec (K₀ + m) + z m)) =
          fun L => (∑ m ∈ Finset.range L, x (K₀ + m) • eVec (K₀ + m)) +
            (∑ m ∈ Finset.range L, x (K₀ + m) • z m) := funext fun L => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => smul_add _ _ _
      rw [heq]; exact (tendsto_partial_sum_tailSpan hx).add ((hK_summable x).of_norm.hasSum.tendsto_sum_nat)
    exact hNc.mem_of_tendsto hsum (Eventually.of_forall fun L => N.sum_mem fun m _ => N.smul_mem _ (hz_mem m))
  intro u hu
  have hnorm_neg : ‖-K‖ ≤ 1 / 2 := by rw [norm_neg]; exact hK_norm
  have hterm_le : ∀ r : ℕ, ‖((-K) ^ r) u‖ ≤ ((1 / 2 : ℝ) ^ r) * ‖u‖ := fun r => by
    refine (((-K) ^ r).le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' (-K) hr).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_neg r)
  have hsum_u : Summable fun r : ℕ => ((-K) ^ r) u :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖u‖))
  set u' : ell2 := ∑' r : ℕ, ((-K) ^ r) u
  have hpow_mem : ∀ r : ℕ, ((-K) ^ r) u ∈ tailSpan K₀ := fun r => by
    cases r with
    | zero => rw [pow_zero, one_apply_eq_self]; exact hu
    | succ r => rw [pow_succ', mul_apply_eq_comp, neg_apply]; exact (tailSpan K₀).neg_mem (hK_mem _)
  have hu'_mem : u' ∈ tailSpan K₀ :=
    (isClosed_tailSpan K₀).mem_of_tendsto hsum_u.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun L => (tailSpan K₀).sum_mem fun r _ => hpow_mem r)
  have hinv : u' + K u' = u := by
    have hsp := hsum_u.tsum_eq_zero_add
    have heq : (∑' r : ℕ, ((-K) ^ (r + 1)) u) = -(K u') := by
      calc ∑' r : ℕ, ((-K) ^ (r + 1)) u
          = ∑' r : ℕ, (-K) (((-K) ^ r) u) := tsum_congr fun r => by rw [pow_succ', mul_apply_eq_comp]
        _ = (-K) u' := ((-K).map_tsum hsum_u).symm
        _ = -(K u') := rfl
    rw [pow_zero, one_apply_eq_self, heq, ← sub_eq_add_neg] at hsp
    exact (eq_add_of_sub_eq hsp.symm).symm
  rw [← hinv]; exact h1K_mem u' hu'_mem

/-- Every nonzero closed `F`-invariant subspace equals `tailSpan k₀` for its least active coordinate
`k₀`. -/
theorem fShift_lat_eq_tailSpan {w : ℕ → ℝ} (hw_pos : ∀ n, 0 < w n) (hw_anti : Antitone w)
    (hw_sum : Summable fun n => w n ^ 2) {N : Submodule ℂ ell2}
    (hN : N ∈ Lat (fShift w hw_pos hw_anti)) (hN0 : N ≠ ⊥) :
    ∃ k₀ : ℕ, N = tailSpan k₀ := by
  classical
  set F := fShift w hw_pos hw_anti
  have hex : ∃ k : ℕ, ∃ v ∈ N, v k ≠ 0 := by
    obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
    by_contra h; push Not at h; apply hv0; ext k; exact h k v hvN
  let k₀ : ℕ := Nat.find hex
  have hN_le : N ≤ tailSpan k₀ := fun u hu j hj => by
    by_contra h0; exact Nat.find_min hex hj ⟨u, hu, h0⟩
  obtain ⟨v, hvN, hvk₀⟩ := Nat.find_spec hex
  let p : ℕ → ℝ := fun m => ∏ j ∈ Finset.range m, w (k₀ + j)
  let y : ℕ → ell2 := fun m => (v k₀ * (p m : ℂ))⁻¹ • (F ^ m) v
  let z : ℕ → ell2 := fun m => y m - eVec (k₀ + m)
  have hyN : ∀ m, y m ∈ N := fun m => N.smul_mem _ <| by
    induction m with
    | zero => rw [pow_zero, one_apply_eq_self]; exact hvN
    | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hN.2 _ ih
  obtain ⟨hz_tail, hz_norm⟩ := orbit_remainder_props hw_pos hw_anti (hN_le hvN) hvk₀
  set C : ℝ := ‖v‖ / (‖v k₀‖ * w k₀)
  have hw_tail : Summable fun n : ℕ => (C * w (k₀ + n)) ^ 2 := by
    refine (((summable_nat_add_iff k₀).2 hw_sum).mul_left (C ^ 2)).congr fun n => ?_
    rw [add_comm n k₀, mul_pow]
  obtain ⟨m₀, hm₀1, hm₀_lt⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_tsum_tail hw_tail).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  have hle_z : ∀ m : ℕ, ‖z (m₀ + m)‖ ^ 2 ≤ (C * w (k₀ + (m + m₀))) ^ 2 := fun m => by
    rw [add_comm m m₀]; exact pow_le_pow_left₀ (norm_nonneg _) (hz_norm (m₀ + m) (by omega)) 2
  have hz_sum : Summable fun m : ℕ => ‖z (m₀ + m)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle_z ((summable_nat_add_iff m₀).2 hw_tail)
  have htail_m₀ : tailSpan (k₀ + m₀) ≤ N :=
    tailSpan_le_of_small_pert hN.1 (K₀ := k₀ + m₀) (z := fun m => z (m₀ + m))
      (fun m => by
        rw [show eVec (k₀ + m₀ + m) + z (m₀ + m) = y (m₀ + m) by simp [z, add_assoc]]
        exact hyN (m₀ + m))
      (fun m => by simpa only [add_assoc] using hz_tail (m₀ + m)) hz_sum
      ((Summable.tsum_le_tsum hle_z hz_sum ((summable_nat_add_iff m₀).2 hw_tail)).trans hm₀_lt.le)
  have hstep_down : ∀ m : ℕ, tailSpan (k₀ + m + 1) ≤ N → tailSpan (k₀ + m) ≤ N := fun m hm x hx => by
    have he_mem : eVec (k₀ + m) ∈ N := by
      rw [show eVec (k₀ + m) = y m - z m by simp [z]]; exact N.sub_mem (hyN m) (hm (hz_tail m))
    set x' : ell2 := x - x (k₀ + m) • eVec (k₀ + m)
    have hx' : x' ∈ tailSpan (k₀ + m + 1) := fun i hi => by
      change x i - x (k₀ + m) * eVec (k₀ + m) i = 0
      by_cases h1 : i < k₀ + m
      · rw [hx i h1, eVec_apply_ne (by omega), mul_zero, sub_self]
      · rw [show i = k₀ + m by omega, eVec_apply_self, mul_one, sub_self]
    rw [show x = x' + x (k₀ + m) • eVec (k₀ + m) from (sub_add_cancel _ _).symm]
    exact N.add_mem (hm hx') (N.smul_mem _ he_mem)
  have hdown : ∀ d ≤ m₀, tailSpan (k₀ + (m₀ - d)) ≤ N := fun d => by
    induction d with
    | zero => intro _; simpa using htail_m₀
    | succ d ih =>
        intro hd; have hprev := ih (by omega)
        rw [show m₀ - d = (m₀ - (d + 1)) + 1 by omega, ← add_assoc] at hprev
        exact hstep_down (m₀ - (d + 1)) hprev
  exact ⟨k₀, le_antisymm hN_le (by simpa using hdown m₀ le_rfl)⟩

end Main
end DonoghueProof

/-- **Donoghue's weighted shift theorem** (`[Don57]`): for positive nonincreasing square-summable
weights `w : ℕ → ℝ`, `Lat (bShift w hw) = {⊤} ∪ Set.range initSpan`. -/
theorem donoghue : stmt_donoghue := by
  intro w hw hw_pos hw_anti hw_sum
  ext M; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨fun hM => ?_, fun h => ?_⟩
  · set N := Mᗮ
    have hN_lat : N ∈ Lat (DonoghueProof.fShift w hw_pos hw_anti) :=
      ⟨Submodule.isClosed_orthogonal M, fun y hy => by
        rw [← DonoghueProof.adjoint_bShift w hw hw_pos hw_anti, Submodule.mem_orthogonal]
        intro x hx; rw [ContinuousLinearMap.adjoint_inner_right]
        exact Submodule.inner_right_of_mem_orthogonal (hM.2 x hx) hy⟩
    have hMcl : Mᗮᗮ = M := by
      rw [Submodule.orthogonal_orthogonal_eq_closure, hM.1.submodule_topologicalClosure_eq]
    by_cases hN0 : N = ⊥
    · left; rw [← hMcl, show Mᗮ = ⊥ from hN0, Submodule.bot_orthogonal_eq_top]
    · right
      obtain ⟨k₀, hk₀⟩ := DonoghueProof.fShift_lat_eq_tailSpan hw_pos hw_anti hw_sum hN_lat hN0
      have hIcl : (initSpan k₀)ᗮᗮ = initSpan k₀ := by
        rw [Submodule.orthogonal_orthogonal_eq_closure,
          (DonoghueProof.isClosed_initSpan k₀).submodule_topologicalClosure_eq]
      exact ⟨k₀, by rw [← hIcl, ← DonoghueProof.tailSpan_eq_initSpan_orth k₀, ← hk₀, hMcl]⟩
  · rcases h with rfl | ⟨k, rfl⟩
    · exact ⟨isClosed_univ, fun _ _ => Submodule.mem_top⟩
    · exact ⟨DonoghueProof.isClosed_initSpan k, fun x hx n hn => by
        rw [DonoghueProof.bShift_apply, hx (n + 1) (by omega), mul_zero]⟩

end ISP
