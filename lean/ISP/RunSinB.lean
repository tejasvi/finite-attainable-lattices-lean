import ISP.RunSinA

/-!
# A run block with prescribed factors `c_{rq}` and prescribed decay of the powers

Let `Ξ` be a countable chain, `c` a kernel as in `ISP/RunSinA.lean`, `ρ_n > 0`, and let `e : Ξ → ℕ` be injective. The
operator is `W = kop c w w`, so `W_{rq} = w_r w_q c_{rq}` for `r < q`, where `w_q = v_{e(q)}`. The numbers `v_0, v_1, …`
are chosen one after the other as in `ISP/RunElemB.lean`; the kernel is given before them. The proofs follow that file.

* `exists_weights`: the choice of the numbers `v_j`. They also satisfy `2 n ‖w - w_n‖ ≤ ρ_n`, where `w_n` is the part of
  `w` on `F_n = {q : e(q) < n}`.
* `lat_eq`, `isCompact_kop`, `spectralRadius_eq_zero`: the closed invariant subspaces of `W` are the `ℓ²(D)`, `D` a
  down-set, and `W` is compact and quasinilpotent.
* `norm_pow_le`: `‖W ^ n‖ ≤ ρ_n` for `n ≥ 1`. The part `W_n` of `W` on `F_n` is strictly triangular on at most `n`
  points, so `W_n ^ n = 0`, and `‖W ^ n - W_n ^ n‖ ≤ n ‖W - W_n‖`.
-/

set_option linter.unusedSectionVars false

namespace ISP.RunSin

open RunElem WFThmFProof RunBlockElemProof Polynomial Filter Topology
open scoped InnerProductSpace

variable {Ξ : Type} [LinearOrder Ξ]

/-! ### The constants -/

/-- The property of the constant `C_n`, for the operator `kop k s s`. -/
def GoodC (k : Ker Ξ) (F : Finset Ξ) (s : E Ξ) (ε C : ℝ) : Prop :=
  ∀ r ∈ F, ∀ t ∈ F, r < t → ∀ x : E Ξ, (∀ q ∉ F, x q = 0) → ‖x‖ ≤ 1 → ε ≤ ‖x t‖ →
    ∃ q : ℂ[X], cost (X * q) ≤ C ∧ ‖aeval (kop k s s) (X * q) x - eAlpha r‖ < ε

theorem exists_const (k : Ker Ξ) {F : Finset Ξ} {s : E Ξ} (hs0 : ∀ q ∉ F, s q = 0) (hs : ∀ q ∈ F, s q ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ GoodC k F s ε C := by
  classical
  have h1 : ∀ z : Ξ × Ξ, ∃ C : ℝ, z.1 ∈ F → z.1 < z.2 → ∀ x : E Ξ, (∀ q ∉ F, x q = 0) → ‖x‖ ≤ 1 → ε ≤ ‖x z.2‖ →
      ∃ q : ℂ[X], cost (X * q) ≤ C ∧ ‖aeval (kop k s s) (X * q) x - eAlpha z.1‖ < ε := fun z => by
    by_cases hz : z.1 ∈ F ∧ z.1 < z.2
    · obtain ⟨C, hC⟩ := const_pair (F := F) (T := kop k s s) (r := z.1) (t := z.2) hε fun x hx hxt =>
        reach k hs0 hs hx hz.1 hxt hz.2
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨0, fun h2 h3 => absurd ⟨h2, h3⟩ hz⟩
  choose C hC using h1
  refine ⟨∑ z ∈ F ×ˢ F, |C z|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun r hr t ht hrt x hx hx1 hxt => ?_⟩
  obtain ⟨q, h2, h3⟩ := hC (r, t) hr hrt x hx hx1 hxt
  exact ⟨q, h2.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun z => |C z|) (fun _ _ => abs_nonneg _)
    (Finset.mk_mem_product hr ht))), h3⟩

open Classical in
/-- A constant as in `exists_const`; `0` if there is none. -/
noncomputable def cst (k : Ker Ξ) (F : Finset Ξ) (s : E Ξ) (ε : ℝ) : ℝ :=
  if h : ∃ C : ℝ, 0 ≤ C ∧ GoodC k F s ε C then h.choose else 0

theorem cst_nonneg (k : Ker Ξ) (F : Finset Ξ) (s : E Ξ) (ε : ℝ) : 0 ≤ cst k F s ε := by
  unfold cst
  split_ifs with h
  · exact h.choose_spec.1
  · exact le_rfl

theorem cst_good (k : Ker Ξ) {F : Finset Ξ} {s : E Ξ} (hs0 : ∀ q ∉ F, s q = 0) (hs : ∀ q ∈ F, s q ≠ 0) {ε : ℝ}
    (hε : 0 < ε) :
    GoodC k F s ε (cst k F s ε) := by
  have h := exists_const k hs0 hs hε
  unfold cst
  rw [dite_eq_left h]
  exact h.choose_spec.2

/-! ### The choice of the weights -/

section Weights

variable (k : Ker Ξ) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) {e : Ξ → ℕ} (he : Function.Injective e)

/-- The number `min(1, ρ_n) / (2 (n + 1) (1 + C_n))`. It bounds `‖w - w_n‖`, so `‖W - W_n‖` is at most twice this
number, and `n ‖W - W_n‖ ≤ ρ_n` and `C_n ‖W - W_n‖ ≤ 2 / (n + 1)`. -/
noncomputable def tol (ρ : ℕ → ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  min 1 (ρ n) / (2 * (((n : ℝ) + 1) * (1 + cst k (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1)))))

include hρ in
theorem tol_pos (v : ℕ → ℝ) (n : ℕ) : 0 < tol k he ρ v n := by
  have := cst_nonneg k (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1))
  have h1 : 0 < min 1 (ρ n) := lt_min one_pos (hρ n)
  unfold tol
  positivity

theorem tol_le (v : ℕ → ℝ) (n : ℕ) : tol k he ρ v n ≤
    1 / ((n : ℝ) + 1) * (1 / (1 + cst k (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1)))) := by
  have h1 := cst_nonneg k (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1))
  rw [one_div_mul_one_div]
  unfold tol
  refine div_le_div₀ zero_le_one (min_le_left _ _) (by positivity) ?_
  exact le_mul_of_one_le_left (by positivity) one_le_two

include hρ in
theorem tol_le_one (v : ℕ → ℝ) (n : ℕ) : tol k he ρ v n ≤ 1 := by
  have h1 := cst_nonneg k (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1))
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact (tol_le k he v n).trans ((mul_le_mul ((div_le_one (by positivity)).2 (by linarith))
    ((div_le_one (by positivity)).2 (by linarith)) (by positivity) zero_le_one).trans (one_mul _).le)

include hρ in
theorem two_mul_tol_le (v : ℕ → ℝ) (n : ℕ) : (n : ℝ) * (2 * tol k he ρ v n) ≤ ρ n := by
  have h1 := cst_nonneg k (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1))
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : 0 < min 1 (ρ n) := lt_min one_pos (hρ n)
  refine le_trans ?_ (min_le_right 1 (ρ n))
  unfold tol
  rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
  have h4 : (n : ℝ) * 2 ≤ 2 * (((n : ℝ) + 1) * (1 + cst k (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1)))) := by nlinarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h4 h3.le

include hρ in
theorem exists_weights (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n) :
    ∃ v : ℕ → ℝ, ∀ n, 0 < v n ∧ v n ≤ κ n ∧ ∀ j ≤ n, v n ≤ tol k he ρ v j * (1 / 2 : ℝ) ^ (n + 1) := by
  refine AllC.exists_seq (fun n v x => 0 < x ∧ x ≤ κ n ∧ ∀ j ≤ n, x ≤ tol k he ρ v j * (1 / 2 : ℝ) ^ (n + 1))
    (fun n v v' x h ⟨h1, h2, h3⟩ => ⟨h1, h2, fun j hj => ?_⟩) fun n v _ => ?_
  · have h4 : tol k he ρ v j = tol k he ρ v' j := by
      unfold tol
      rw [cutv_congr he fun i hi => h i (hi.trans_le hj)]
    rw [← h4]
    exact h3 j hj
  · obtain ⟨r, h1, -, h3⟩ := AllC.exists_low (n + 1) (fun j => min (κ n) (tol k he ρ v j * (1 / 2 : ℝ) ^ (n + 1)))
      fun j _ => lt_min (hκ n) (mul_pos (tol_pos k hρ he v j) (by positivity))
    exact ⟨r, h1, (h3 0 (Nat.succ_pos n)).trans (min_le_left _ _), fun j hj =>
      (h3 j (Nat.lt_succ_of_le hj)).trans (min_le_right _ _)⟩

end Weights

/-! ### The lattice -/

section Lattice

variable (k : Ker Ξ) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) {e : Ξ → ℕ} (he : Function.Injective e) {v : ℕ → ℝ}
  (hv0 : ∀ n, 0 < v n)
  (hv : ∀ n, ∀ j ≤ n, v n ≤ tol k he ρ v j * (1 / 2 : ℝ) ^ (n + 1)) {w : E Ξ} (hw : ∀ q, w q = ((v (e q) : ℝ) : ℂ))
include hρ hv0 hv hw

theorem norm_w_le : ‖w‖ ≤ 1 := norm_le_of_weights he zero_le_one fun q => by
  rw [hw, Complex.norm_real, Real.norm_of_nonneg (hv0 _).le]
  exact (hv _ 0 (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_right (tol_le_one k hρ he v 0) (by positivity))

omit hw in
theorem norm_cutv_le (n : ℕ) : ‖cutv he v n‖ ≤ 1 := norm_le_of_weights he zero_le_one fun q => by
  rw [cutv_apply]
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (hv0 _).le]
    exact (hv _ 0 (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_right (tol_le_one k hρ he v 0) (by positivity))
  · rw [norm_zero]
    positivity

theorem norm_tail_le (n : ℕ) : ‖w - cutv he v n‖ ≤ tol k he ρ v n :=
  norm_le_of_weights he (tol_pos k hρ he v n).le fun q => by
    change ‖w q - cutv he v n q‖ ≤ _
    rw [cutv_apply, hw]
    split_ifs with h
    · rw [sub_self, norm_zero]
      exact mul_nonneg (tol_pos k hρ he v n).le (by positivity)
    · rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (hv0 _).le]
      exact hv _ n (not_lt.1 h)

theorem norm_diff_le (n : ℕ) : ‖kop k w w - kop k (cutv he v n) (cutv he v n)‖ ≤ 2 * tol k he ρ v n := by
  refine (norm_kop_sub_le k _ _).trans ?_
  have h1 := norm_w_le k hρ he hv0 hv hw
  have h2 := norm_cutv_le k hρ he hv0 hv n
  rw [mul_comm]
  exact mul_le_mul (by linarith) (norm_tail_le k hρ he hv0 hv hw n) (norm_nonneg _) (by norm_num)

/-- **The main step.** -/
theorem single_mem {M : Submodule ℂ (E Ξ)} (hM : M ∈ Lat (kop k w w)) {x : E Ξ} (hx : x ∈ M) {r t : Ξ} (hxt : x t ≠ 0)
    (hrt : r < t) : eAlpha r ∈ M := by
  -- it suffices to treat vectors of norm at most `1`
  wlog hx1 : ‖x‖ ≤ 1 generalizing x
  · have hx0 : 0 < ‖x‖ := one_pos.trans (not_le.1 hx1)
    refine this (x := ((‖x‖⁻¹ : ℝ) : ℂ) • x) (M.smul_mem _ hx) ?_ ?_
    · change ((‖x‖⁻¹ : ℝ) : ℂ) * x t ≠ 0
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_pos.2 hx0).ne') hxt
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hx0.le), inv_mul_cancel₀ hx0.ne']
  set W := kop k w w with hW
  have hW1 : ‖W‖ ≤ 1 := by
    have h1 := norm_w_le k hρ he hv0 hv hw
    exact (norm_kop_le k _ _).trans ((mul_le_mul h1 h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le)
  have key : ∀ᶠ n : ℕ in atTop, ∃ z ∈ M, ‖z - eAlpha r‖ ≤ 3 * (1 / ((n : ℝ) + 1)) := by
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop (e r), eventually_gt_atTop (e t),
      hlim.eventually_le_const (norm_pos_iff.2 hxt)] with n hnr hnt hnx
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    set s := cutv he v n with hs
    set C := cst k (fin he n) s (1 / ((n : ℝ) + 1)) with hC
    have hs0 : ∀ q ∉ fin he n, s q = 0 := fun q hq => by
      rw [hs, cutv_apply, ite_eq_right fun h => hq ((mem_fin he).2 h)]
    have hsne : ∀ q ∈ fin he n, s q ≠ 0 := fun q hq => by
      rw [hs, cutv_apply, ite_eq_left ((mem_fin he).1 hq)]
      exact Complex.ofReal_ne_zero.2 (hv0 _).ne'
    have hs1 : ‖kop k s s‖ ≤ 1 := by
      have h1 := norm_cutv_le k hρ he hv0 hv n
      exact (norm_kop_le k _ _).trans ((mul_le_mul h1 h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le)
    let y : E Ξ := ell2ProjOn (fin he n : Set Ξ) x
    have hyt : y t = x t := proj_mem ((mem_fin he).2 hnt)
    obtain ⟨q, hq1, hq2⟩ := cst_good k hs0 hsne hε r ((mem_fin he).2 hnr) t ((mem_fin he).2 hnt) hrt y
      (fun p hp => proj_notMem hp) ((norm_proj_le _ _).trans hx1) (by rw [hyt]; exact hnx)
    -- the part of `x` outside `F_n` does not matter
    have hTxy : kop k s s x = kop k s s y := lp.ext (funext fun p => by
      rw [kop_apply, kop_apply]
      congr 1
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun j => ?_
      by_cases hj : j ∈ fin he n
      · rw [show y j = x j from proj_mem hj]
      · have h1 : row k p s j = 0 := by
          by_cases h2 : p < j
          · rw [row_lt k h2, hs0 j hj, mul_zero]
          · exact row_not k h2
        rw [h1, inner_zero_left, inner_zero_left])
    have hpxy : aeval (kop k s s) (X * q) x = aeval (kop k s s) (X * q) y := by
      rw [mul_comm, map_mul, aeval_X]
      change aeval (kop k s s) q (kop k s s x) = aeval (kop k s s) q (kop k s s y)
      rw [hTxy]
    refine ⟨aeval W (X * q) x, aeval_mem hM.2 _ hx, ?_⟩
    have h1 : aeval W (X * q) x - eAlpha r = (aeval W (X * q) - aeval (kop k s s) (X * q)) x +
        (aeval (kop k s s) (X * q) y - eAlpha r) := by
      rw [sub_apply, hpxy]
      abel
    have h2 : ‖(aeval W (X * q) - aeval (kop k s s) (X * q)) x‖ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx1).trans ?_)
      refine (norm_aeval_sub_le hW1 hs1 _).trans ?_
      have hC0 : 0 ≤ C := cst_nonneg k _ _ _
      refine (mul_le_mul hq1 (norm_diff_le k hρ he hv0 hv hw n) (norm_nonneg _) hC0).trans ?_
      have h3 : tol k he ρ v n ≤ 1 / ((n : ℝ) + 1) * (1 / (1 + C)) := tol_le k he v n
      have h4 : C * (1 / (1 + C)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by linarith)]
        linarith
      calc C * (2 * tol k he ρ v n) ≤ C * (2 * (1 / ((n : ℝ) + 1) * (1 / (1 + C)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 zero_le_two) hC0
        _ = 2 * (1 / ((n : ℝ) + 1)) * (C * (1 / (1 + C))) := by ring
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
theorem lat_eq : Lat (kop k w w) = {M | ∃ D : Set Ξ, IsLowerSet D ∧ M = ell2Sub D} := by
  refine Set.ext fun M => ⟨fun hM => ?_, ?_⟩
  · let D : Set Ξ := {t | ∃ x ∈ M, x t ≠ 0}
    have hbelow : ∀ t ∈ D, ∀ r, r < t → eAlpha r ∈ M := fun t ⟨x, hx, hxt⟩ r hrt =>
      single_mem k hρ he hv0 hv hw hM hx hxt hrt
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
    rw [kop_apply, inner_zero, mul_zero]
    intro q
    by_cases hq : r < q
    · exact Or.inr (mem_ell2Sub_iff.1 hx q fun h => hr (hD hq.le h))
    · exact Or.inl (row_not k hq)

/-! ### Compact and quasinilpotent -/

omit hv0 hv hw in
theorem tol_tendsto : Tendsto (fun n => 2 * tol k he ρ v n) atTop (𝓝 0) := by
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => by linarith [tol_pos k hρ he v n])
    (fun n => mul_le_mul_of_nonneg_left ?_ zero_le_two) h1
  have h2 := cst_nonneg k (fin he n) (cutv he v n) (1 / ((n : ℝ) + 1))
  exact (tol_le k he v n).trans (mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith)))

theorem isCompact_kop : IsCompactOperator (kop k w w) := by
  have h1 : Tendsto (fun n => kop k (cutv he v n) (cutv he v n)) atTop (𝓝 (kop k w w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tol_tendsto k hρ he (v := v))
    rw [norm_sub_rev]
    exact norm_diff_le k hρ he hv0 hv hw n
  refine isCompactOperator_of_tendsto h1 (Eventually.of_forall fun n =>
    isCompact_of_supp (F := fin he n) fun x q hq => ?_)
  rw [kop_apply, cutv_apply, ite_eq_right fun h => hq ((mem_fin he).2 h), zero_mul]

theorem spectralRadius_eq_zero : spectralRadius ℂ (kop k w w) = 0 := by
  refine DistG2.spectralRadius_eq_zero_of_spectrum fun μ hμ => ?_
  by_contra hμ0
  rcases (isCompact_kop k hρ he hv0 hv hw).hasEigenvalue_or_mem_resolventSet hμ0 with h | h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have hWx : kop k w w x = μ • x := hx.apply_eq_smul
    have hx0 : x ≠ 0 := hx.2
    have hM : Submodule.span ℂ {x} ∈ Lat (kop k w w) := by
      refine ⟨Submodule.closed_of_finiteDimensional _, fun y hy => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [map_smul, hWx]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
    rw [lat_eq k hρ he hv0 hv hw] at hM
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
    have h4 : kop k w w (eAlpha t) = μ • eAlpha t := by rw [← hc, map_smul, hWx, smul_comm]
    have h5 : kop k w w (eAlpha t) t = μ * (eAlpha t : E Ξ) t := by
      rw [h4]
      rfl
    rw [eAlpha_apply_self, mul_one, kop_apply, inner_zero, mul_zero] at h5
    · exact hμ0 h5.symm
    · intro q
      by_cases hq : t < q
      · exact Or.inr (eAlpha_apply_ne hq.ne')
      · exact Or.inl (row_not k hq)
  · exact hμ h

/-- **The decay of the powers.** The part `W_n` of `W` on `F_n` satisfies `W_n ^ n = 0`. -/
theorem norm_pow_le {n : ℕ} (hn : 1 ≤ n) : ‖kop k w w ^ n‖ ≤ ρ n := by
  have hcard : (fin he n).card ≤ n := by
    have h1 := Finset.card_le_card_of_injOn (s := fin he n) (t := Finset.range n) e
      (fun q hq => Finset.mem_coe.2 (Finset.mem_range.2 ((mem_fin he).1 (Finset.mem_coe.1 hq)))) he.injOn
    rwa [Finset.card_range] at h1
  have h0 : kop k (cutv he v n) (cutv he v n) ^ n = 0 := pow_eq_zero k (F := fin he n) (fun q hq => by
    rw [cutv_apply, ite_eq_right fun h => hq ((mem_fin he).2 h)]) hn hcard
  have h1 := norm_w_le k hρ he hv0 hv hw
  have h2 := norm_cutv_le k hρ he hv0 hv n
  have h3 := Base41.norm_pow_sub_pow_le
    ((norm_kop_le k w w).trans ((mul_le_mul h1 h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le))
    ((norm_kop_le k (cutv he v n) (cutv he v n)).trans
      ((mul_le_mul h2 h2 (norm_nonneg _) zero_le_one).trans (one_mul _).le)) n
  rw [h0, sub_zero] at h3
  refine h3.trans ((mul_le_mul_of_nonneg_left (norm_diff_le k hρ he hv0 hv hw n) (Nat.cast_nonneg n)).trans ?_)
  exact two_mul_tol_le k hρ he v n

end Lattice

end ISP.RunSin
