import ISP.RunElemA
import ISP.AllCData
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# A run block for every countable chain, by a choice of the entries

Let `Ξ` be a countable chain, `κ_q > 0`, and let `e : Ξ → ℕ` be injective. The operator is `W = tri w w`, so
`W_{rq} = w_r w_q` for `r < q`, where `w_q = v_{e(q)}` and the positive numbers `v_0, v_1, …` are chosen one after the
other. Let `F_n = {q : e(q) < n}` and let `W_n = tri w_n w_n` be the part of `W` on `F_n`; it depends on `v_0, …,
v_{n-1}` only.

* `exists_const`: there is a constant `C` such that for all `r < t` in `F_n` and all `x` supported in `F_n` with
  `‖x‖ ≤ 1`, `|x_t| ≥ 1/(n+1)` there is a polynomial `p` with `p(0) = 0`, `cost p ≤ C` and `‖p(W_n) x - e_r‖ < 1/(n+1)`.
  For one `x` this follows from `reach`; the set of these `x` is compact, so finitely many polynomials suffice. `cst` is
  such a constant `C_n`.
* `exists_weights`: the numbers `v_j > 0` can be chosen so small that `v_j ≤ κ_j` for given `κ_j > 0`, and
  `v_j ≤ 2^{-(j+1)} / ((n+1) (1 + C_n))` for all `n ≤ j`. There is no circle, because `C_n` depends on `v_0, …, v_{n-1}`
  only.
* `single_mem`: let `M` be a closed invariant subspace of `W`, `x ∈ M`, `x_t ≠ 0` and `r < t`. Then `e_r ∈ M`. For large
  `n` take `p` for the part of `x` in `F_n`. Since `p(0) = 0`, `p(W_n) x` does not depend on the rest of `x`, and
  `‖p(W) - p(W_n)‖ ≤ C_n ‖W - W_n‖ ≤ 2/(n+1)`. So `p(W) x ∈ M` is close to `e_r`.
* `lat_eq`: the closed invariant subspaces of `W` are the `ℓ²(D)`, `D` a down-set.
* `W` is compact as a limit of operators of finite rank. A nonzero spectral value would be an eigenvalue, and the line
  of an eigenvector would be `ℓ²(D)` for a set `D` with one element, but the diagonal entries of `W` are `0`. So `W` is
  quasinilpotent (`spectralRadius_eq_zero`).
-/

set_option linter.unusedSectionVars false

namespace ISP.RunElem

open WFThmFProof RunBlockElemProof Polynomial Filter Topology
open scoped InnerProductSpace

variable {Ξ : Type} [LinearOrder Ξ]

/-! ### Compactness -/

theorem continuous_coord (q : Ξ) : Continuous fun x : E Ξ => x q :=
  ((innerSL ℂ (eAlpha q : E Ξ)).continuous).congr fun x => inner_single_left q x

/-- An operator whose range is supported in a finite set is compact. -/
theorem isCompact_of_supp {F : Finset Ξ} {T : E Ξ →L[ℂ] E Ξ} (h : ∀ x, ∀ q ∉ F, T x q = 0) : IsCompactOperator T := by
  classical
  have h1 : T = ∑ q ∈ F, (ContinuousLinearMap.toSpanSingleton ℂ (eAlpha q : E Ξ)).comp
      ((innerSL ℂ (eAlpha q : E Ξ)).comp T) := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun p => ?_)
    rw [_root_.sum_apply, ← inner_single_left p (T x), ← inner_single_left p, inner_sum]
    have h2 : ∀ q : Ξ, ⟪(eAlpha p : E Ξ), ((ContinuousLinearMap.toSpanSingleton ℂ (eAlpha q : E Ξ)).comp
        ((innerSL ℂ (eAlpha q : E Ξ)).comp T)) x⟫_ℂ = T x q * (eAlpha q : E Ξ) p := fun q => by
      change ⟪(eAlpha p : E Ξ), ⟪(eAlpha q : E Ξ), T x⟫_ℂ • (eAlpha q : E Ξ)⟫_ℂ = _
      rw [inner_smul_right, inner_single_left, inner_single_left]
    simp only [h2, inner_single_left]
    by_cases hp : p ∈ F
    · rw [Finset.sum_eq_single p (fun q _ hq => by rw [eAlpha_apply_ne hq.symm, mul_zero]) (fun h3 => absurd hp h3),
        eAlpha_apply_self, mul_one]
    · rw [h x p hp, Finset.sum_eq_zero fun q hq => by
        rw [eAlpha_apply_ne (fun h3 => hp (by rw [h3]; exact hq)), mul_zero]]
  rw [h1]
  refine Finset.sum_induction _ (fun T : E Ξ →L[ℂ] E Ξ => IsCompactOperator T) (fun S T hS hT => hS.add hT)
    isCompactOperator_zero fun q _ => ?_
  exact (isCompactOperator_of_locallyCompactSpace_dom ((innerSL ℂ (eAlpha q : E Ξ)).comp T)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ (eAlpha q : E Ξ))

/-- Finitely many polynomials suffice, for two given blocks `r`, `t`. -/
theorem const_pair {F : Finset Ξ} {T : E Ξ →L[ℂ] E Ξ} {r t : Ξ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : E Ξ, (∀ q ∉ F, x q = 0) → x t ≠ 0 → eAlpha r ∈ cyc T x) :
    ∃ C : ℝ, ∀ x : E Ξ, (∀ q ∉ F, x q = 0) → ‖x‖ ≤ 1 → ε ≤ ‖x t‖ →
      ∃ q : ℂ[X], cost (X * q) ≤ C ∧ ‖aeval T (X * q) x - eAlpha r‖ < ε := by
  let P : E Ξ →L[ℂ] E Ξ := ell2ProjOn (F : Set Ξ)
  have hP : IsCompactOperator P := isCompact_of_supp (F := F) fun x q hq => proj_notMem hq
  let K : Set (E Ξ) := closure (P '' Metric.closedBall 0 1) ∩ ({x | ∀ q, q ∉ F → x q = 0} ∩ {x | ε ≤ ‖x t‖})
  have hK : IsCompact K := by
    refine (hP.isCompact_closure_image_closedBall 1).inter_right (IsClosed.inter ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_eq (continuous_coord q) continuous_const
    · exact isClosed_le continuous_const (continuous_coord t).norm
  let U : ℂ[X] → Set (E Ξ) := fun q => {x | ‖aeval T (X * q) x - eAlpha r‖ < ε}
  have hU : ∀ q, IsOpen (U q) := fun q =>
    isOpen_lt (((aeval T (X * q)).continuous.sub continuous_const).norm) continuous_const
  have hKU : K ⊆ ⋃ q, U q := fun x hx => by
    have hxt : x t ≠ 0 := fun h1 => by
      have h2 : ε ≤ ‖x t‖ := hx.2.2
      rw [h1, norm_zero] at h2
      exact not_lt.2 h2 hε
    obtain ⟨q, hq⟩ := h x hx.2.1 hxt
    refine Set.mem_iUnion.2 ⟨q, ?_⟩
    change ‖aeval T (X * q) x - eAlpha r‖ < ε
    rw [hq, sub_self, norm_zero]
    exact hε
  obtain ⟨f, hf⟩ := hK.elim_finite_subcover U hU hKU
  refine ⟨∑ q ∈ f, cost (X * q), fun x hxF hx1 hxt => ?_⟩
  have hxP : P x = x := lp.ext (funext fun q => by
    by_cases hq : q ∈ F
    · exact proj_mem hq
    · exact (proj_notMem hq).trans (hxF q hq).symm)
  have hxK : x ∈ K := ⟨subset_closure ⟨x, mem_closedBall_zero_iff.2 hx1, hxP⟩, hxF, hxt⟩
  obtain ⟨q, hq⟩ := Set.mem_iUnion.1 (hf hxK)
  obtain ⟨hqf, hxq⟩ := Set.mem_iUnion.1 hq
  exact ⟨q, Finset.single_le_sum (f := fun q => cost (X * q)) (fun q _ => cost_nonneg _) hqf, hxq⟩

/-- The property of the constant `C_n`, for the operator `tri s s`. -/
def GoodC (F : Finset Ξ) (s : E Ξ) (ε C : ℝ) : Prop :=
  ∀ r ∈ F, ∀ t ∈ F, r < t → ∀ x : E Ξ, (∀ q ∉ F, x q = 0) → ‖x‖ ≤ 1 → ε ≤ ‖x t‖ →
    ∃ q : ℂ[X], cost (X * q) ≤ C ∧ ‖aeval (tri s s) (X * q) x - eAlpha r‖ < ε

theorem exists_const {F : Finset Ξ} {s : E Ξ} (hs0 : ∀ q ∉ F, s q = 0) (hs : ∀ q ∈ F, s q ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ GoodC F s ε C := by
  classical
  have h1 : ∀ z : Ξ × Ξ, ∃ C : ℝ, z.1 ∈ F → z.1 < z.2 → ∀ x : E Ξ, (∀ q ∉ F, x q = 0) → ‖x‖ ≤ 1 → ε ≤ ‖x z.2‖ →
      ∃ q : ℂ[X], cost (X * q) ≤ C ∧ ‖aeval (tri s s) (X * q) x - eAlpha z.1‖ < ε := fun z => by
    by_cases hz : z.1 ∈ F ∧ z.1 < z.2
    · obtain ⟨C, hC⟩ := const_pair (F := F) (T := tri s s) (r := z.1) (t := z.2) hε fun x hx hxt =>
        reach hs0 hs hx hz.1 hxt hz.2
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨0, fun h2 h3 => absurd ⟨h2, h3⟩ hz⟩
  choose C hC using h1
  refine ⟨∑ z ∈ F ×ˢ F, |C z|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun r hr t ht hrt x hx hx1 hxt => ?_⟩
  obtain ⟨q, h2, h3⟩ := hC (r, t) hr hrt x hx hx1 hxt
  exact ⟨q, h2.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun z => |C z|) (fun _ _ => abs_nonneg _)
    (Finset.mk_mem_product hr ht))), h3⟩

open Classical in
/-- A constant as in `exists_const`; `0` if there is none. -/
noncomputable def cst (F : Finset Ξ) (s : E Ξ) (ε : ℝ) : ℝ :=
  if h : ∃ C : ℝ, 0 ≤ C ∧ GoodC F s ε C then h.choose else 0

theorem cst_nonneg (F : Finset Ξ) (s : E Ξ) (ε : ℝ) : 0 ≤ cst F s ε := by
  unfold cst
  split_ifs with h
  · exact h.choose_spec.1
  · exact le_rfl

theorem cst_good {F : Finset Ξ} {s : E Ξ} (hs0 : ∀ q ∉ F, s q = 0) (hs : ∀ q ∈ F, s q ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    GoodC F s ε (cst F s ε) := by
  have h := exists_const hs0 hs hε
  unfold cst
  rw [dite_eq_left h]
  exact h.choose_spec.2

/-! ### The choice of the weights -/

section Weights

variable {e : Ξ → ℕ} (he : Function.Injective e)

/-- `F_n = {q : e(q) < n}`. -/
noncomputable def fin (n : ℕ) : Finset Ξ := ((Set.finite_lt_nat n).preimage he.injOn).toFinset

theorem mem_fin {n : ℕ} {q : Ξ} : q ∈ fin he n ↔ e q < n := by
  rw [fin, Set.Finite.mem_toFinset]
  rfl

/-- `w_n`: the part of the weights on `F_n`. -/
noncomputable def cutv (v : ℕ → ℝ) (n : ℕ) : E Ξ := ∑ q ∈ fin he n, ((v (e q) : ℝ) : ℂ) • eAlpha q

theorem cutv_apply (v : ℕ → ℝ) (n : ℕ) (p : Ξ) : cutv he v n p = if e p < n then ((v (e p) : ℝ) : ℂ) else 0 := by
  classical
  rw [cutv, ← inner_single_left p, inner_sum]
  simp only [inner_smul_right, inner_single_left]
  split_ifs with h
  · rw [Finset.sum_eq_single p (fun q _ hq => by rw [eAlpha_apply_ne hq.symm, mul_zero])
      (fun h3 => absurd ((mem_fin he).2 h) h3), eAlpha_apply_self, mul_one]
  · refine Finset.sum_eq_zero fun q hq => ?_
    rw [eAlpha_apply_ne (fun h3 => h (by rw [h3]; exact (mem_fin he).1 hq)), mul_zero]

theorem cutv_congr {v v' : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, v k = v' k) : cutv he v n = cutv he v' n :=
  Finset.sum_congr rfl fun q hq => by rw [h _ ((mem_fin he).1 hq)]

/-- The number `1 / ((n + 1) (1 + C_n))`. -/
noncomputable def tol (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 / (((n : ℝ) + 1) * (1 + cst (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1))))

theorem tol_pos (v : ℕ → ℝ) (n : ℕ) : 0 < tol he v n := by
  have := cst_nonneg (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1))
  unfold tol
  positivity

theorem tol_le_one (v : ℕ → ℝ) (n : ℕ) : tol he v n ≤ 1 := by
  have h1 := cst_nonneg (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1))
  unfold tol
  rw [div_le_one (by positivity)]
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem exists_weights (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) :
    ∃ v : ℕ → ℝ, ∀ n, 0 < v n ∧ v n ≤ κ n ∧ ∀ k ≤ n, v n ≤ tol he v k * (1 / 2 : ℝ) ^ (n + 1) := by
  refine AllC.exists_seq (fun n v x => 0 < x ∧ x ≤ κ n ∧ ∀ k ≤ n, x ≤ tol he v k * (1 / 2 : ℝ) ^ (n + 1))
    (fun n v v' x h ⟨h1, h2, h3⟩ => ⟨h1, h2, fun k hk => ?_⟩) fun n v _ => ?_
  · have h4 : tol he v k = tol he v' k := by
      unfold tol
      rw [cutv_congr he fun j hj => h j (hj.trans_le hk)]
    rw [← h4]
    exact h3 k hk
  · obtain ⟨r, h1, -, h3⟩ := AllC.exists_low (n + 1) (fun k => min (κ n) (tol he v k * (1 / 2 : ℝ) ^ (n + 1)))
      fun k _ => lt_min (hκ n) (mul_pos (tol_pos he v k) (by positivity))
    exact ⟨r, h1, (h3 0 (Nat.succ_pos n)).trans (min_le_left _ _), fun k hk =>
      (h3 k (Nat.lt_succ_of_le hk)).trans (min_le_right _ _)⟩

/-! ### Norms -/

include he in
theorem sum_quarter_le (s : Finset Ξ) : ∑ q ∈ s, (1 / 4 : ℝ) ^ (e q + 1) ≤ 1 := by
  classical
  have h1 : ∑ q ∈ s, (1 / 4 : ℝ) ^ (e q + 1) = ∑ j ∈ s.image e, (1 / 4 : ℝ) ^ (j + 1) :=
    (Finset.sum_image (f := fun j => (1 / 4 : ℝ) ^ (j + 1)) fun _ _ _ _ h => he h).symm
  have h2 : HasSum (fun j : ℕ => (1 / 4 : ℝ) ^ (j + 1)) (1 / 4 * (1 - 1 / 4)⁻¹) :=
    ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)).congr_fun fun j => pow_succ' _ _
  rw [h1]
  exact (sum_le_hasSum _ (fun _ _ => by positivity) h2).trans (by norm_num)

theorem sq_half (δ : ℝ) (j : ℕ) : (δ * (1 / 2 : ℝ) ^ (j + 1)) ^ 2 = δ ^ 2 * (1 / 4 : ℝ) ^ (j + 1) := by
  rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
  norm_num

include he in
theorem norm_le_of_weights {a : E Ξ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ q, ‖a q‖ ≤ δ * (1 / 2 : ℝ) ^ (e q + 1)) :
    ‖a‖ ≤ δ := by
  refine le_of_sq_le_sq ?_ hδ
  rw [lp_norm_sq_eq_tsum]
  refine (lp_summable_norm_sq a).tsum_le_of_sum_le fun s => ?_
  refine (Finset.sum_le_sum fun q _ => (pow_le_pow_left₀ (norm_nonneg _) (h q) 2).trans (sq_half _ _).le).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) (sum_quarter_le he s)

end Weights

/-! ### The lattice -/

section Lattice

variable {e : Ξ → ℕ} (he : Function.Injective e) {v : ℕ → ℝ} (hv0 : ∀ n, 0 < v n)
  (hv : ∀ n, ∀ k ≤ n, v n ≤ tol he v k * (1 / 2 : ℝ) ^ (n + 1)) {w : E Ξ} (hw : ∀ q, w q = ((v (e q) : ℝ) : ℂ))
include hv0 hv hw

theorem norm_w_le : ‖w‖ ≤ 1 := norm_le_of_weights he zero_le_one fun q => by
  rw [hw, Complex.norm_real, Real.norm_of_nonneg (hv0 _).le]
  exact (hv _ 0 (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_right (tol_le_one he v 0) (by positivity))

omit hw in
theorem norm_cutv_le (n : ℕ) : ‖cutv he v n‖ ≤ 1 := norm_le_of_weights he zero_le_one fun q => by
  rw [cutv_apply]
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (hv0 _).le]
    exact (hv _ 0 (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_right (tol_le_one he v 0) (by positivity))
  · rw [norm_zero]
    positivity

theorem norm_tail_le (n : ℕ) : ‖w - cutv he v n‖ ≤ tol he v n :=
  norm_le_of_weights he (tol_pos he v n).le fun q => by
    change ‖w q - cutv he v n q‖ ≤ _
    rw [cutv_apply, hw]
    split_ifs with h
    · rw [sub_self, norm_zero]
      exact mul_nonneg (tol_pos he v n).le (by positivity)
    · rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (hv0 _).le]
      exact hv _ n (not_lt.1 h)

theorem norm_diff_le (n : ℕ) : ‖tri w w - tri (cutv he v n) (cutv he v n)‖ ≤ 2 * tol he v n := by
  refine (norm_tri_sub_le _ _).trans ?_
  have h1 := norm_w_le he hv0 hv hw
  have h2 := norm_cutv_le he hv0 hv n
  rw [mul_comm]
  exact mul_le_mul (by linarith) (norm_tail_le he hv0 hv hw n) (norm_nonneg _) (by norm_num)

/-- **The main step.** -/
theorem single_mem {M : Submodule ℂ (E Ξ)} (hM : M ∈ Lat (tri w w)) {x : E Ξ} (hx : x ∈ M) {r t : Ξ} (hxt : x t ≠ 0)
    (hrt : r < t) : eAlpha r ∈ M := by
  -- it suffices to treat vectors of norm at most `1`
  wlog hx1 : ‖x‖ ≤ 1 generalizing x
  · have hx0 : 0 < ‖x‖ := one_pos.trans (not_le.1 hx1)
    refine this (x := ((‖x‖⁻¹ : ℝ) : ℂ) • x) (M.smul_mem _ hx) ?_ ?_
    · change ((‖x‖⁻¹ : ℝ) : ℂ) * x t ≠ 0
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_pos.2 hx0).ne') hxt
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hx0.le), inv_mul_cancel₀ hx0.ne']
  set W := tri w w with hW
  have hW1 : ‖W‖ ≤ 1 := by
    have h1 := norm_w_le he hv0 hv hw
    exact (norm_tri_le _ _).trans ((mul_le_mul h1 h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le)
  have key : ∀ᶠ n : ℕ in atTop, ∃ z ∈ M, ‖z - eAlpha r‖ ≤ 3 * (1 / ((n : ℝ) + 1)) := by
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop (e r), eventually_gt_atTop (e t),
      hlim.eventually_le_const (norm_pos_iff.2 hxt)] with n hnr hnt hnx
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    set s := cutv he v n with hs
    set C := cst (fin he n) s (1 / ((n : ℝ) + 1)) with hC
    have hs0 : ∀ q ∉ fin he n, s q = 0 := fun q hq => by
      rw [hs, cutv_apply, ite_eq_right fun h => hq ((mem_fin he).2 h)]
    have hsne : ∀ q ∈ fin he n, s q ≠ 0 := fun q hq => by
      rw [hs, cutv_apply, ite_eq_left ((mem_fin he).1 hq)]
      exact Complex.ofReal_ne_zero.2 (hv0 _).ne'
    have hs1 : ‖tri s s‖ ≤ 1 := by
      have h1 := norm_cutv_le he hv0 hv n
      exact (norm_tri_le _ _).trans ((mul_le_mul h1 h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le)
    let y : E Ξ := ell2ProjOn (fin he n : Set Ξ) x
    have hyt : y t = x t := proj_mem ((mem_fin he).2 hnt)
    obtain ⟨q, hq1, hq2⟩ := cst_good hs0 hsne hε r ((mem_fin he).2 hnr) t ((mem_fin he).2 hnt) hrt y
      (fun p hp => proj_notMem hp) ((norm_proj_le _ _).trans hx1) (by rw [hyt]; exact hnx)
    -- the part of `x` outside `F_n` does not matter
    have hTxy : tri s s x = tri s s y := lp.ext (funext fun p => by
      rw [tri_apply, tri_apply]
      congr 1
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun j => ?_
      by_cases hj : j ∈ fin he n
      · rw [show y j = x j from proj_mem hj]
      · have h1 : ell2ProjOn (Set.Ioi p) s j = 0 := by
          by_cases h2 : j ∈ Set.Ioi p
          · rw [proj_mem h2, hs0 j hj]
          · exact proj_notMem h2
        rw [h1, inner_zero_left, inner_zero_left])
    have hpxy : aeval (tri s s) (X * q) x = aeval (tri s s) (X * q) y := by
      rw [mul_comm, map_mul, aeval_X]
      change aeval (tri s s) q (tri s s x) = aeval (tri s s) q (tri s s y)
      rw [hTxy]
    refine ⟨aeval W (X * q) x, aeval_mem hM.2 _ hx, ?_⟩
    have h1 : aeval W (X * q) x - eAlpha r = (aeval W (X * q) - aeval (tri s s) (X * q)) x +
        (aeval (tri s s) (X * q) y - eAlpha r) := by
      rw [sub_apply, hpxy]
      abel
    have h2 : ‖(aeval W (X * q) - aeval (tri s s) (X * q)) x‖ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx1).trans ?_)
      refine (norm_aeval_sub_le hW1 hs1 _).trans ?_
      have hC0 : 0 ≤ C := cst_nonneg _ _ _
      refine (mul_le_mul hq1 (norm_diff_le he hv0 hv hw n) (norm_nonneg _) hC0).trans ?_
      have h3 : tol he v n = 1 / ((n : ℝ) + 1) * (1 / (1 + C)) := by
        rw [tol, one_div_mul_one_div]
      rw [h3]
      have h4 : C * (1 / (1 + C)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by linarith)]
        linarith
      calc C * (2 * (1 / ((n : ℝ) + 1) * (1 / (1 + C)))) = 2 * (1 / ((n : ℝ) + 1)) * (C * (1 / (1 + C))) := by ring
        _ ≤ 2 * (1 / ((n : ℝ) + 1)) := mul_le_of_le_one_right (by positivity) h4
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    linarith [hq2.le]
  refine hM.1.closure_subset (Metric.mem_closure_iff.2 fun δ hδ => ?_)
  have hlim : Tendsto (fun n : ℕ => 3 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
    rwa [mul_zero] at h1
  obtain ⟨n, ⟨z, hz, h1⟩, h2⟩ := (key.and (hlim.eventually_lt_const hδ)).exists
  refine ⟨z, hz, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact h1.trans_lt h2

/-- **The lattice of `W`.** -/
theorem lat_eq : Lat (tri w w) = {M | ∃ D : Set Ξ, IsLowerSet D ∧ M = ell2Sub D} := by
  refine Set.ext fun M => ⟨fun hM => ?_, ?_⟩
  · let D : Set Ξ := {t | ∃ x ∈ M, x t ≠ 0}
    have hbelow : ∀ t ∈ D, ∀ r, r < t → eAlpha r ∈ M := fun t ⟨x, hx, hxt⟩ r hrt =>
      single_mem he hv0 hv hw hM hx hxt hrt
    have hD : IsLowerSet D := fun t r hrt ht => by
      rcases lt_or_eq_of_le hrt with h | h
      · exact ⟨eAlpha r, hbelow t ht r h, by rw [eAlpha_apply_self]; exact one_ne_zero⟩
      · rw [h]
        exact ht
    have hsub : ∀ A : Set Ξ, (∀ q ∈ A, eAlpha q ∈ M) → ell2Sub A ≤ M := fun A hA =>
      Submodule.topologicalClosure_minimal _ (iSup₂_le fun q hq =>
        (Submodule.span_singleton_le_iff_mem _ _).2 (hA q hq)) hM.1
    refine ⟨D, hD, le_antisymm (fun x hx => mem_ell2Sub_iff.2 fun q hq =>
        by_contra fun h => hq (show q ∈ D from ⟨x, hx, h⟩))
      (hsub D fun t ht => ?_)⟩
    -- `t` is not the largest element, or it is
    by_cases hmax : ∃ t' ∈ D, t < t'
    · obtain ⟨t', ht', htt'⟩ := hmax
      exact hbelow t' ht' t htt'
    · push Not at hmax
      obtain ⟨x, hx, hxt⟩ := ht
      have h1 : x - x t • eAlpha t ∈ M := by
        refine hsub (Set.Iio t) (fun r hr => hbelow t ⟨x, hx, hxt⟩ r hr) (mem_ell2Sub_iff.2 fun q hq => ?_)
        change x q - x t * (eAlpha t : E Ξ) q = 0
        rcases lt_or_eq_of_le (not_lt.1 hq) with h | h
        · rw [eAlpha_apply_ne h.ne', mul_zero, sub_zero]
          exact by_contra fun h2 => not_lt.2 (hmax q ⟨x, hx, h2⟩) h
        · rw [← h, eAlpha_apply_self, mul_one, sub_self]
      have h2 := M.smul_mem (x t)⁻¹ (M.sub_mem hx h1)
      rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hxt, one_smul] at h2
  · rintro ⟨D, hD, rfl⟩
    refine ⟨isClosed_ell2Sub D, fun x hx => mem_ell2Sub_iff.2 fun r hr => ?_⟩
    rw [tri_apply, inner_zero, mul_zero]
    intro q
    by_cases hq : r < q
    · exact Or.inr (mem_ell2Sub_iff.1 hx q fun h => hr (hD hq.le h))
    · exact Or.inl (proj_notMem hq)

/-! ### Compact and quasinilpotent -/

omit hv0 hv hw in
theorem tol_tendsto : Tendsto (fun n => 2 * tol he v n) atTop (𝓝 0) := by
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => by linarith [tol_pos he v n]) (fun n => mul_le_mul_of_nonneg_left ?_ zero_le_two) h1
  have h2 := cst_nonneg (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1))
  unfold tol
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) (by linarith))

theorem isCompact_tri : IsCompactOperator (tri w w) := by
  have h1 : Tendsto (fun n => tri (cutv he v n) (cutv he v n)) atTop (𝓝 (tri w w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tol_tendsto he (v := v))
    rw [norm_sub_rev]
    exact norm_diff_le he hv0 hv hw n
  refine isCompactOperator_of_tendsto h1 (Eventually.of_forall fun n =>
    isCompact_of_supp (F := fin he n) fun x q hq => ?_)
  rw [tri_apply, cutv_apply, ite_eq_right fun h => hq ((mem_fin he).2 h), zero_mul]

theorem spectralRadius_eq_zero : spectralRadius ℂ (tri w w) = 0 := by
  refine DistG2.spectralRadius_eq_zero_of_spectrum fun μ hμ => ?_
  by_contra hμ0
  rcases (isCompact_tri he hv0 hv hw).hasEigenvalue_or_mem_resolventSet hμ0 with h | h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have hWx : tri w w x = μ • x := hx.apply_eq_smul
    have hx0 : x ≠ 0 := hx.2
    have hM : Submodule.span ℂ {x} ∈ Lat (tri w w) := by
      refine ⟨Submodule.closed_of_finiteDimensional _, fun y hy => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [map_smul, hWx]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
    rw [lat_eq he hv0 hv hw] at hM
    obtain ⟨D, -, hD⟩ := hM
    obtain ⟨t, ht⟩ : ∃ t, x t ≠ 0 := by
      by_contra h1
      push Not at h1
      exact hx0 (lp.ext (funext h1))
    have htD : t ∈ D := by
      by_contra h1
      have h2 : x ∈ ell2Sub D := hD ▸ Submodule.mem_span_singleton_self x
      exact ht (mem_ell2Sub_iff.1 h2 t h1)
    have h3 : (eAlpha t : E Ξ) ∈ Submodule.span ℂ {x} := by
      rw [hD]
      exact single_mem_ell2Sub htD
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h3
    have h4 : tri w w (eAlpha t) = μ • eAlpha t := by rw [← hc, map_smul, hWx, smul_comm]
    have h5 : tri w w (eAlpha t) t = μ * (eAlpha t : E Ξ) t := by
      rw [h4]
      rfl
    rw [eAlpha_apply_self, mul_one, tri_apply, inner_zero, mul_zero] at h5
    · exact hμ0 h5.symm
    · intro q
      by_cases hq : t < q
      · exact Or.inr (eAlpha_apply_ne hq.ne')
      · exact Or.inl (proj_notMem hq)
  · exact hμ h

end Lattice

end ISP.RunElem
