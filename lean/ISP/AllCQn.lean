import ISP.AllCOp
import ISP.FunctorStep3c
import ISP.AddTopAux

/-!
# The operator of Theorem 10.1 of version 4 is quasinilpotent (Lemma 10.3)

The numbers `η_n` are chosen so that a power of `T` is small whatever the couplings are. `EtaOK κ A n η` says: there are
`m ≥ 1`, `r` and `z` such that `‖A_k^b‖ ≤ z` for the infinite blocks `k ≤ n` and all `b ≥ 1`, `b ≥ r`, and `m`, `z`, `η`
satisfy three inequalities. It concerns the diagonal blocks `A_0, …, A_n` only.

* `spectralRadius_op`: if the bounds `Good` and `EtaOK` hold for all `n`, then `T` is quasinilpotent. For `F = {0, …,
  n}` the estimate for finite sets of blocks (`norm_cp_fin_le`) bounds `T_F^m`, and `T - T_F` is small by the choice of
  `η_n`.
* `exists_eta`: if the diagonal blocks are quasinilpotent, there is `η > 0` with `EtaOK κ A n η`.

The paper estimates resolvents instead.
-/

namespace ISP.AllC

open Filter Topology

/-- The condition on `η_n`. -/
def EtaOK (κ : ℕ → Bool) (A : ℕ → ell2 →L[ℂ] ell2) (n : ℕ) (η : ℝ) : Prop :=
  ∃ (m r : ℕ) (z : ℝ), 1 ≤ m ∧ 0 ≤ z ∧ (n + 1) + r * (n + 1) ≤ m ∧
    (∀ k ≤ n, κ k = true → ∀ b, 1 ≤ b → r ≤ b → ‖A k ^ b‖ ≤ z) ∧
    ((m : ℝ) + 2) ^ (n + 1) * z ≤ (1 / ((n : ℝ) + 2)) ^ m / 2 ∧
    (m : ℝ) * 2 ^ m * (2 * η) ≤ (1 / ((n : ℝ) + 2)) ^ m / 2

namespace Dat

variable {d : Dat}

theorem norm_op_pow_le (hd : d.Good) {n : ℕ} (hη : EtaOK d.κ d.A n (d.η n)) :
    ∃ m : ℕ, 1 ≤ m ∧ ‖d.op hd ^ m‖ ≤ (1 / ((n : ℝ) + 2)) ^ m := by
  obtain ⟨m, r, z, hm, hz, hmr, hA, h1, h2⟩ := hη
  refine ⟨m, hm, ?_⟩
  set F : Finset ℕ := Finset.range (n + 1) with hF
  have hcard : F.card = n + 1 := Finset.card_range _
  have hoff : ∀ (A : Set ℕ) (k : ℕ), k ∉ A → ‖(pr d).P A * d.op hd * (pr d).P {k}‖ ≤ 1 := fun A k hk =>
    (norm_off_le hd (Set.disjoint_singleton_right.2 hk)).trans (by norm_num)
  have h3 : ‖(pr d).cp (d.op hd) F m‖ ≤ ((m : ℝ) + 2) ^ (n + 1) * z := by
    refine (pr d).norm_cp_fin_le (d.op hd) (triangular hd) (a := fun _ => 1) (fun _ => zero_le_one)
      (Nat.cast_nonneg r) hz hoff (n + 1) F hcard (fun k _ b => (norm_cp_single_le hd k b).trans
        (norm_diag_pow_le_one hd k b)) (fun k hk b hb hrb => ?_) m ?_
    · refine (norm_cp_single_le hd k b).trans ?_
      rw [one_mul] at hrb
      rcases Bool.eq_false_or_eq_true (d.κ k) with hκ | hκ
      · exact (diag_pow_true hκ b).trans
          (hA k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hκ b hb (by exact_mod_cast hrb))
      · rw [diag_pow_false hκ hb, norm_zero]
        exact hz
    · rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
      exact_mod_cast hmr
  have hu : (pr d).cut (d.op hd) Set.univ = d.op hd := by
    have h4 : (pr d).P Set.univ = 1 := ContinuousLinearMap.ext fun x =>
      lp.ext (funext fun j => CountOp.lpProjOn_apply_mem d.κ (Set.mem_univ j) x)
    rw [ProjSys.cut, h4, one_mul, mul_one]
  have h5 : ‖(pr d).cut (d.op hd) Set.univ - (pr d).cut (d.op hd) F‖ ≤ 2 * d.η n := by
    refine norm_cut_sub_le hd (Set.subset_univ _) (hd.η_nonneg n) (fun k _ hk => ?_) fun q _ p _ hqp hlt => ?_
    · have hk' : n < k := by
        by_contra h
        exact hk (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
      have h6 : ‖d.diag k‖ ≤ d.η n / 2 := by
        rcases Bool.eq_false_or_eq_true (d.κ k) with hκ | hκ
        · have h7 := diag_pow_true hκ 1
          rw [pow_one, pow_one] at h7
          exact h7.trans (hd.A_η k hκ n hk')
        · have h7 := diag_pow_false hκ le_rfl
          rw [pow_one] at h7
          rw [h7, norm_zero]
          exact div_nonneg (hd.η_nonneg n) zero_le_two
      linarith [hd.η_nonneg n]
    · have hmax : n < max q p := by
        by_contra h
        have h8 := max_le_iff.1 (not_lt.1 h)
        rcases hqp with h9 | h9
        · exact h9 (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
        · exact h9 (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
      exact (coup_le_max hd hlt hmax).1
  rw [hu] at h5
  have hcut : ‖(pr d).cut (d.op hd) F‖ ≤ 2 := by
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul ((pr d).norm_le _) (norm_op_le hd)
      (norm_nonneg _) zero_le_one)) ((pr d).norm_le _) (norm_nonneg _) (by norm_num)).trans (le_of_eq ?_))
    norm_num
  have h6 := Base41.norm_pow_sub_pow_le' (by norm_num : (1 : ℝ) ≤ 2) (norm_op_le hd) hcut m
  rw [(pr d).cp_eq_pow _ _ hm] at h3
  have h7 : ‖d.op hd ^ m‖ ≤ ‖(pr d).cut (d.op hd) F ^ m‖ + ‖d.op hd ^ m - (pr d).cut (d.op hd) F ^ m‖ := by
    have := norm_add_le ((pr d).cut (d.op hd) F ^ m) (d.op hd ^ m - (pr d).cut (d.op hd) F ^ m)
    rwa [add_sub_cancel] at this
  have h8 : (m : ℝ) * 2 ^ m * ‖d.op hd - (pr d).cut (d.op hd) F‖ ≤ (m : ℝ) * 2 ^ m * (2 * d.η n) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  linarith

/-- **Lemma 10.3**: `T` is quasinilpotent. (The lemma also has `‖T‖ ≤ 10/9`; `norm_op_le` has the bound `2`.) -/
theorem spectralRadius_op (hd : d.Good) (hη : ∀ n, EtaOK d.κ d.A n (d.η n)) : spectralRadius ℂ (d.op hd) = 0 := by
  refine Functor.spectralRadius_eq_zero_of_forall' (d.op hd) fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  obtain ⟨m, hm, h⟩ := norm_op_pow_le hd (hη n)
  refine ⟨m - 1, ?_⟩
  rw [Nat.sub_add_cancel hm]
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ m)
  rw [one_div]
  exact inv_le_of_inv_le₀ hε (by linarith)

end Dat

/-- The number `η` exists. -/
theorem exists_eta (κ : ℕ → Bool) (A : ℕ → ell2 →L[ℂ] ell2) (n : ℕ)
    (hA : ∀ k ≤ n, κ k = true → spectralRadius ℂ (A k) = 0) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ EtaOK κ A n η := by
  set N := n + 1 with hN
  set e : ℝ := 1 / ((n : ℝ) + 2) with he
  have he0 : 0 < e := by positivity
  have he1 : e < 1 := by
    rw [he, div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  -- the powers of the blocks
  have h1 : ∀ᶠ b in atTop, ∀ k ∈ Finset.range N, κ k = true → ‖A k ^ b‖ ≤ (e ^ (4 * N)) ^ b := by
    refine (Filter.eventually_all_finset _).2 fun k hk => ?_
    cases hκ : κ k with
    | false => exact Eventually.of_forall fun _ h => absurd h (by simp)
    | true =>
      filter_upwards [AddTopAux.norm_pow_le_of_spectralRadius (A k)
        (hA k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hκ) (pow_pos he0 (4 * N))] with b hb _
      exact hb
  -- the polynomial factor
  have h2 : ∀ᶠ r : ℕ in atTop, (4 * (N : ℝ)) ^ N * ((r : ℝ) ^ N * (e ^ (2 * N)) ^ r) ≤ 1 / 2 := by
    have h3 := (tendsto_pow_const_mul_const_pow_of_lt_one N (by positivity : 0 ≤ e ^ (2 * N))
      (pow_lt_one₀ he0.le he1 (by omega))).const_mul ((4 * (N : ℝ)) ^ N)
    rw [mul_zero] at h3
    exact (h3.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h => h.le
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 h1
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 h2
  set r := max 1 (max r₀ r₁) with hr
  have hr1 : 1 ≤ r := le_max_left _ _
  have hrr0 : r₀ ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hrr1 : r₁ ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  set m := N + r * N with hm
  have hm1 : 1 ≤ m := by omega
  have hNr : N ≤ r * N := Nat.le_mul_of_pos_left N hr1
  have hm2 : m ≤ 2 * N * r := by
    rw [hm]
    nlinarith
  set z : ℝ := e ^ (4 * N * r) with hz
  have hz1 : ((m : ℝ) + 2) ^ N * z ≤ e ^ m / 2 := by
    have h4 : (m : ℝ) + 2 ≤ 4 * N * r := by
      have : m + 2 ≤ 4 * N * r := by nlinarith
      exact_mod_cast this
    have h5 : ((m : ℝ) + 2) ^ N ≤ (4 * (N : ℝ)) ^ N * (r : ℝ) ^ N := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h4 N
    have h6 : z = (e ^ (2 * N)) ^ r * e ^ (2 * N * r) := by
      rw [hz, ← pow_mul, ← pow_add]
      congr 1
      ring
    have h7 : e ^ (2 * N * r) ≤ e ^ m := pow_le_pow_of_le_one he0.le he1.le hm2
    calc ((m : ℝ) + 2) ^ N * z ≤ (4 * (N : ℝ)) ^ N * (r : ℝ) ^ N * ((e ^ (2 * N)) ^ r * e ^ (2 * N * r)) := by
          rw [h6]
          exact mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = (4 * (N : ℝ)) ^ N * ((r : ℝ) ^ N * (e ^ (2 * N)) ^ r) * e ^ (2 * N * r) := by ring
      _ ≤ 1 / 2 * e ^ m := mul_le_mul (hr₁ r hrr1) h7 (by positivity) (by norm_num)
      _ = e ^ m / 2 := by ring
  have hc : (0 : ℝ) < m * 2 ^ m * 4 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    positivity
  refine ⟨min 1 (e ^ m / (m * 2 ^ m * 4)), lt_min one_pos (by positivity), min_le_left _ _, m, r, z, hm1, by positivity,
    le_rfl, fun k hk hκ b _ hrb => ?_, hz1, ?_⟩
  · refine (hr₀ b (hrr0.trans hrb) k (Finset.mem_range.2 (by omega)) hκ).trans ?_
    rw [← pow_mul, hz]
    exact pow_le_pow_of_le_one he0.le he1.le (Nat.mul_le_mul_left _ hrb)
  · have h8 := min_le_right (1 : ℝ) (e ^ m / (m * 2 ^ m * 4))
    rw [le_div_iff₀ hc] at h8
    linarith

end ISP.AllC
