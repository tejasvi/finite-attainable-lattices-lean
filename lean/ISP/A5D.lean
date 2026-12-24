import ISP.A5C

/-!
# Transitivity of the limit operator

`no_pair`: if `⟨q(T) v, w⟩ = 0` for all polynomials `q` divisible by `z²`, then `v = 0` or `w = 0`. The proof is that of
`ISP/Base41N.lean`. It is shorter here, since there is one block: two vectors are linked if and only if both are not
`0`.

* For a suitable `n` and `x, y ∈ E_{n+1}` some `U` in the unit ball of `z² ℂ[z]` at `S_{n+1}` satisfies
  `ϖ ≤ Re ⟨U x, y⟩ + k (‖x - v₀‖² + ‖y - w₀‖²)`, where `v₀, w₀ ∈ E_n` are close to `v` and `w`.
* `step_two`: this estimate passes from `E_m` to `E_{m+1}`, with an error of at most `(λ_m - λ_{m+1}) (‖x‖² + ‖y‖²)`,
  and `U` can be taken to be `q(S_{m+1})`, hence close to `q(T)`.
* In the limit `x → v`, `y → w` the terms `⟨q(T) v, w⟩ = 0` remain, which contradicts the choice of `ϖ`.

`isTransitive`: so the only closed subspaces that are invariant under `T` are `0` and `H`.
-/

set_option linter.unusedSectionVars false

namespace ISP.A5C

open Polynomial Filter Topology Base41

variable {𝒯 : Tw} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Em 𝒯 H)

theorem Em.tendsto_P (v : H) : Tendsto (fun m => e.ι m (e.P m v)) atTop (𝓝 v) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := e.dense v (ε / 2) (by linarith)
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨y, hy⟩ := hn m hm
  have h1 : e.ι m (e.P m v) - v = e.ι m (e.P m (v - e.ι m y)) + (e.ι m y - v) := by
    rw [map_sub, map_sub, e.P_ι]
    abel
  have h2 : ‖e.ι m (e.P m (v - e.ι m y))‖ < ε / 2 := by
    rw [(e.ι m).norm_map]
    refine lt_of_le_of_lt (e.norm_P_le m _) ?_
    rwa [norm_sub_rev]
  rw [dist_eq_norm, h1]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- Vectors close to nonzero vectors are not `0`, and with one block two vectors that are not `0` are linked. -/
theorem Em.exists_linked {v w : H} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z z' : (𝒯.L n).E, ‖e.ι n z - v‖ < 4 * r → ‖e.ι n z' - w‖ < 4 * r →
      Linked (𝒯.L n).lev z z' := by
  have h1 := norm_pos_iff.2 hv
  have h2 := norm_pos_iff.2 hw
  refine ⟨min ‖v‖ ‖w‖ / 4, by positivity, 0, fun n _ z z' hz hz' => ?_⟩
  have h3 : 4 * (min ‖v‖ ‖w‖ / 4) = min ‖v‖ ‖w‖ := by ring
  rw [h3] at hz hz'
  have hz0 : z ≠ 0 := fun h => by
    rw [h, map_zero, zero_sub, norm_neg] at hz
    exact absurd (min_le_left _ _) (not_le.2 hz)
  have hz0' : z' ≠ 0 := fun h => by
    rw [h, map_zero, zero_sub, norm_neg] at hz'
    exact absurd (min_le_right _ _) (not_le.2 hz')
  exact ⟨(), z', by rwa [pr_unit (𝒯.L n).lev], by rw [pr_unit (𝒯.L n).lev]; rfl, inner_self_ne_zero.2 hz0'⟩

/-- The energy inequality for the distance to a vector of `E_m`. -/
theorem Em.energy_sub (m : ℕ) (x : (𝒯.L (m + 1)).E) (a : (𝒯.L m).E) :
    ‖e.ι m (lm (𝒯.K m).V x) - e.ι m a‖ ^ 2 + ‖e.ι m (lp' (𝒯.K m).V x) - e.ι m a‖ ^ 2 ≤
      2 * ‖e.ι (m + 1) x - e.ι m a‖ ^ 2 := by
  have h1 := energy (𝒯.K m).V (x - 𝒯.J m a)
  have h2 : lm (𝒯.K m).V (𝒯.J m a) = a := lm_jmp _ a
  have h3 : lp' (𝒯.K m).V (𝒯.J m a) = a := lp'_jmp _ a
  rw [map_sub, map_sub, h2, h3] at h1
  rw [← map_sub, ← map_sub, ← e.ι_J m a, ← map_sub, (e.ι _).norm_map, (e.ι _).norm_map, (e.ι _).norm_map]
  exact h1

/-- The estimate at the level `m`. -/
def Em.Est (v₀ w₀ : H) (ϖ k lam₁ : ℝ) (m : ℕ) (x y : (𝒯.L m).E) (U : (𝒯.L m).E →L[ℂ] (𝒯.L m).E) : Prop :=
  ϖ ≤ (inner ℂ y (U x)).re + k * (‖e.ι m x - v₀‖ ^ 2 + ‖e.ι m y - w₀‖ ^ 2) +
    (lam₁ - 𝒯.lam m) * (‖x‖ ^ 2 + ‖y‖ ^ 2)

theorem Em.step_two {ϖ k lam₁ : ℝ} (hk : 0 ≤ k) {m : ℕ} (hlam : 𝒯.lam m ≤ lam₁) (a b : (𝒯.L m).E)
    (h : ∀ x y : (𝒯.L m).E, ∃ U ∈ (𝒯.L m).lev.WW (Fintype.card (Unit × Bool)),
      e.Est (e.ι m a) (e.ι m b) ϖ k lam₁ m x y U) (x y : (𝒯.L (m + 1)).E) :
    ∃ U ∈ (𝒯.L (m + 1)).lev.WW (Fintype.card (Unit × Bool)), e.Est (e.ι m a) (e.ι m b) ϖ k lam₁ (m + 1) x y U ∧
      ∃ q : ℂ[X], X ^ Fintype.card (Unit × Bool) ∣ q ∧ ‖e.hat (m + 1) U - aeval e.T q‖ ≤ 1 / ((m : ℝ) + 2) := by
  set V := (𝒯.K m).V with hV
  obtain ⟨U₁, hU₁, h1⟩ := h (lm V x) (lm V y)
  obtain ⟨U₂, hU₂, h2⟩ := h (lp' V x) (lp' V y)
  obtain ⟨C, hC, hCl, hlift⟩ := (𝒯.good m).lift
  obtain ⟨q, q1, q2, q3, q4⟩ := hlift U₁ hU₁ U₂ hU₂
  have hB : 0 < Fintype.card (Unit × Bool) := Fintype.card_pos
  have hq0 : q.coeff 0 = 0 := X_pow_dvd_iff.1 q1 0 hB
  refine ⟨aeval (𝒯.L (m + 1)).S q, q3, ?_, q, q1, (e.cert (m + 1) hq0 q2).trans hCl⟩
  -- the mean of the two estimates
  set Δ := cj V (dl ((𝒯.K m).n + 1) U₁ U₂) with hΔ
  have h3 : (inner ℂ y (Δ x)).re =
      1 / 2 * ((inner ℂ (lm V y) (U₁ (lm V x))).re + (inner ℂ (lp' V y) (U₂ (lp' V x))).re) := by
    rw [hΔ, average V U₁ U₂ x y]
    have h4 : (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h4, Complex.re_ofReal_mul, Complex.add_re]
  have h4 : (inner ℂ y (Δ x)).re - 𝒯.lam m / 2 * (‖x‖ * ‖y‖) ≤ (inner ℂ y (aeval (𝒯.L (m + 1)).S q x)).re := by
    have h5 : inner ℂ y (Δ x) - inner ℂ y (aeval (𝒯.L (m + 1)).S q x) =
        -inner ℂ y ((aeval (𝒯.L (m + 1)).S q - Δ) x) := by
      rw [sub_apply, inner_sub_right]
      ring
    have h6 : ‖inner ℂ y ((aeval (𝒯.L (m + 1)).S q - Δ) x)‖ ≤ ‖y‖ * (𝒯.lam m / 2 * ‖x‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right q4 (norm_nonneg _))) (norm_nonneg _))
    have h7 := (Complex.re_le_norm (inner ℂ y (Δ x) - inner ℂ y (aeval (𝒯.L (m + 1)).S q x)))
    rw [h5, norm_neg, ← h5, Complex.sub_re] at h7
    nlinarith
  have e1 := energy V x
  have e2 := energy V y
  have e3 := e.energy_sub m x a
  have e4 := e.energy_sub m y b
  have h5 := (𝒯.good m).half
  have h6 : ‖x‖ * ‖y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have h7 := 𝒯.lam_pos m
  unfold Em.Est at h1 h2 ⊢
  have h8 : k * ((‖e.ι m (lm V x) - e.ι m a‖ ^ 2 + ‖e.ι m (lp' V x) - e.ι m a‖ ^ 2) +
      (‖e.ι m (lm V y) - e.ι m b‖ ^ 2 + ‖e.ι m (lp' V y) - e.ι m b‖ ^ 2)) ≤
      k * (2 * (‖e.ι (m + 1) x - e.ι m a‖ ^ 2 + ‖e.ι (m + 1) y - e.ι m b‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hk
  have h9 : (lam₁ - 𝒯.lam m) * ((‖lm V x‖ ^ 2 + ‖lp' V x‖ ^ 2) + (‖lm V y‖ ^ 2 + ‖lp' V y‖ ^ 2)) ≤
      (lam₁ - 𝒯.lam m) * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h10 : 𝒯.lam m / 2 * (‖x‖ * ‖y‖) ≤ (𝒯.lam m - 𝒯.lam (m + 1)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    mul_le_mul (by linarith) h6 (by positivity) (by linarith)
  nlinarith

/-- **Pairs of vectors.** -/
theorem Em.no_pair {v w : H}
    (hvw : ∀ q : ℂ[X], X ^ Fintype.card (Unit × Bool) ∣ q → inner ℂ w (aeval e.T q v) = 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    False := by
  obtain ⟨r, hr, n₀, hlink⟩ := e.exists_linked hv hw
  -- the level `n`
  obtain ⟨n₁, hn₁⟩ := e.dense v (r / 4) (by linarith)
  obtain ⟨n₂, hn₂⟩ := e.dense w (r / 4) (by linarith)
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (max (1 / r) (max (‖v‖ ^ 2 + ‖w‖ ^ 2) (max (‖v‖ + 2 * r) (‖w‖ + 2 * r))))
  set n := n₀ + n₁ + n₂ + n₃ with hn
  have hn3 : (n₃ : ℝ) ≤ n := by exact_mod_cast (show n₃ ≤ n by omega)
  have hbig : max (1 / r) (max (‖v‖ ^ 2 + ‖w‖ ^ 2) (max (‖v‖ + 2 * r) (‖w‖ + 2 * r))) < (n : ℝ) :=
    lt_of_lt_of_le hn₃ hn3
  have b1 := lt_of_le_of_lt (le_max_left _ _) hbig
  have b2 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hbig
  have b3 := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hbig
  have b4 := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hbig
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hη : 1 / ((n : ℝ) + 1) ≤ r := by
    rw [div_lt_iff₀ hr] at b1
    rw [div_le_iff₀ hn0]
    nlinarith
  obtain ⟨a, ha⟩ := hn₁ n (by omega)
  obtain ⟨b, hb⟩ := hn₂ n (by omega)
  obtain ⟨ϖ, hϖ, hlam, hdet⟩ := (𝒯.good n).test
  set k := ϖ / r ^ 2 with hk
  have hk0 : 0 ≤ k := by positivity
  have hkr : k * r ^ 2 = ϖ := by rw [hk]; field_simp
  set lam₁ := 𝒯.lam (n + 1) with hlam₁
  -- the estimate at the level `n + 1`
  have hone : ∀ x y : (𝒯.L (n + 1)).E, ∃ U ∈ (𝒯.L (n + 1)).lev.WW (Fintype.card (Unit × Bool)),
      e.Est (e.ι n a) (e.ι n b) ϖ k lam₁ (n + 1) x y U := by
    intro x y
    by_cases hxy : r ^ 2 ≤ ‖e.ι (n + 1) x - e.ι n a‖ ^ 2 + ‖e.ι (n + 1) y - e.ι n b‖ ^ 2
    · refine ⟨0, (𝒯.L (n + 1)).lev.zero_mem_WW _, ?_⟩
      unfold Em.Est
      rw [sub_self, zero_mul, add_zero, zero_apply, inner_zero_right, Complex.zero_re, zero_add, ← hkr]
      exact mul_le_mul_of_nonneg_left hxy hk0
    · have hxy' := not_le.1 hxy
      have hx1 : ‖e.ι (n + 1) x - e.ι n a‖ < r := by
        refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
        nlinarith [sq_nonneg ‖e.ι (n + 1) y - e.ι n b‖]
      have hy1 : ‖e.ι (n + 1) y - e.ι n b‖ < r := by
        refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
        nlinarith [sq_nonneg ‖e.ι (n + 1) x - e.ι n a‖]
      have hdist : ∀ (x : (𝒯.L (n + 1)).E) (a : (𝒯.L n).E) (v : H), ‖e.ι n a - v‖ < r / 4 →
          ‖e.ι (n + 1) x - e.ι n a‖ < r → ‖x‖ ≤ ‖v‖ + 2 * r ∧
            (∀ z, ‖lm (𝒯.K n).V x - z‖ < 1 / ((n : ℝ) + 1) → ‖e.ι n z - v‖ < 4 * r) ∧
            ∀ z, ‖lp' (𝒯.K n).V x - z‖ < 1 / ((n : ℝ) + 1) → ‖e.ι n z - v‖ < 4 * r := by
        intro x a v ha hx
        have h1 : ‖x - 𝒯.J n a‖ < r := by
          rw [← (e.ι (n + 1)).norm_map, map_sub, e.ι_J]
          exact hx
        have h2 := norm_lm_le (𝒯.K n).V (x - 𝒯.J n a)
        have h3 : lm (𝒯.K n).V (𝒯.J n a) = a := lm_jmp _ a
        have h4 : lp' (𝒯.K n).V (𝒯.J n a) = a := lp'_jmp _ a
        rw [map_sub, map_sub, h3, h4] at h2
        have h5 : ∀ (u z : (𝒯.L n).E), ‖u - a‖ ≤ 3 / 2 * ‖x - 𝒯.J n a‖ → ‖u - z‖ < 1 / ((n : ℝ) + 1) →
            ‖e.ι n z - v‖ < 4 * r := fun u z hu hz => by
          have h6 : e.ι n z - v = -(e.ι n (u - z)) + e.ι n (u - a) + (e.ι n a - v) := by
            rw [map_sub, map_sub]
            abel
          have h7 : ‖e.ι n z - v‖ ≤ ‖u - z‖ + ‖u - a‖ + ‖e.ι n a - v‖ := by
            rw [h6]
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
            rw [norm_neg, (e.ι n).norm_map, (e.ι n).norm_map]
          linarith
        refine ⟨?_, fun z hz => h5 _ z h2.1 hz, fun z hz => h5 _ z h2.2 hz⟩
        have h6 : e.ι (n + 1) x = (e.ι (n + 1) x - e.ι n a) + (e.ι n a - v) + v := by abel
        have h7 : ‖x‖ ≤ ‖e.ι (n + 1) x - e.ι n a‖ + ‖e.ι n a - v‖ + ‖v‖ := by
          rw [← (e.ι (n + 1)).norm_map x]
          conv_lhs => rw [h6]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        linarith
      obtain ⟨c1, c2, -⟩ := hdist x a v ha hx1
      obtain ⟨d1, -, d2⟩ := hdist y b w hb hy1
      obtain ⟨U, hU, h1⟩ := hdet x y (by linarith) (by linarith) fun z z' hz hz' =>
        hlink n (by omega) z z' (c2 z hz) (d2 z' hz')
      refine ⟨U, hU, ?_⟩
      unfold Em.Est
      rw [sub_self, zero_mul, add_zero]
      have : 0 ≤ k * (‖e.ι (n + 1) x - e.ι n a‖ ^ 2 + ‖e.ι (n + 1) y - e.ι n b‖ ^ 2) := by positivity
      linarith
  -- the estimate at all later levels
  have hlam_anti : ∀ m ≥ n + 1, 𝒯.lam m ≤ lam₁ := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      have h1 := (𝒯.good m).half
      have h2 := 𝒯.lam_pos m
      linarith
  have hall : ∀ m ≥ n + 1, ∀ x y : (𝒯.L m).E, ∃ U ∈ (𝒯.L m).lev.WW (Fintype.card (Unit × Bool)),
      e.Est (e.ι n a) (e.ι n b) ϖ k lam₁ m x y U := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact hone
    | succ m hm ih =>
      obtain ⟨a', ha', -⟩ := e.exists_up (show n ≤ m by omega) a
      obtain ⟨b', hb', -⟩ := e.exists_up (show n ≤ m by omega) b
      intro x y
      rw [← ha', ← hb'] at ih ⊢
      obtain ⟨U, hU, h1, -⟩ := e.step_two hk0 (hlam_anti m hm) a' b' ih x y
      exact ⟨U, hU, h1⟩
  have hlate : ∀ m ≥ n + 1, ϖ ≤ (‖e.ι (m + 1) (e.P (m + 1) v) - v‖ * ‖w‖ + ‖v‖ * ‖e.ι (m + 1) (e.P (m + 1) w) - w‖ +
      1 / ((m : ℝ) + 2) * ‖v‖ * ‖w‖) + k * (‖e.ι (m + 1) (e.P (m + 1) v) - e.ι n a‖ ^ 2 +
        ‖e.ι (m + 1) (e.P (m + 1) w) - e.ι n b‖ ^ 2) + lam₁ * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    intro m hm
    obtain ⟨a', ha', -⟩ := e.exists_up (show n ≤ m by omega) a
    obtain ⟨b', hb', -⟩ := e.exists_up (show n ≤ m by omega) b
    have ih := hall m hm
    rw [← ha', ← hb'] at ih
    set x := e.P (m + 1) v with hx
    set y := e.P (m + 1) w with hy
    obtain ⟨U, hU, h1, q, hq, h2⟩ := e.step_two hk0 (hlam_anti m hm) a' b' ih x y
    rw [ha', hb'] at h1
    unfold Em.Est at h1
    have hx1 : ‖x‖ ≤ ‖v‖ := e.norm_P_le _ v
    have hy1 : ‖y‖ ≤ ‖w‖ := e.norm_P_le _ w
    have hhat : ‖e.hat (m + 1) U‖ ≤ 1 := (e.norm_hat_le _ _).trans hU.1
    have h3 : (inner ℂ y (U x)).re ≤ ‖e.ι (m + 1) x - v‖ * ‖w‖ + ‖v‖ * ‖e.ι (m + 1) y - w‖ +
        1 / ((m : ℝ) + 2) * ‖v‖ * ‖w‖ := by
      have h4 : inner ℂ y (U x) = inner ℂ (e.ι (m + 1) y) (e.hat (m + 1) U (e.ι (m + 1) x - v)) +
          inner ℂ (e.ι (m + 1) y - w) (e.hat (m + 1) U v) + inner ℂ w ((e.hat (m + 1) U - aeval e.T q) v) := by
        rw [← (e.ι (m + 1)).inner_map_map y, ← e.hat_self, map_sub, inner_sub_right, inner_sub_left, sub_apply,
          inner_sub_right, hvw q hq]
        ring
      have h5 : ‖inner ℂ (e.ι (m + 1) y) (e.hat (m + 1) U (e.ι (m + 1) x - v))‖ ≤ ‖e.ι (m + 1) x - v‖ * ‖w‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [(e.ι _).norm_map, mul_comm]
        refine mul_le_mul ?_ hy1 (norm_nonneg _) (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hhat)
      have h6 : ‖inner ℂ (e.ι (m + 1) y - w) (e.hat (m + 1) U v)‖ ≤ ‖v‖ * ‖e.ι (m + 1) y - w‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hhat)
      have h7 : ‖inner ℂ w ((e.hat (m + 1) U - aeval e.T q) v)‖ ≤ 1 / ((m : ℝ) + 2) * ‖v‖ * ‖w‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      rw [h4]
      refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) h7))
      exact add_le_add h5 h6
    have h8 : (lam₁ - 𝒯.lam (m + 1)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ lam₁ * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
      have h9 := 𝒯.lam_pos (m + 1)
      have h10 := 𝒯.lam_pos (n + 1)
      refine mul_le_mul (by linarith) ?_ (by positivity) h10.le
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx1 2) (pow_le_pow_left₀ (norm_nonneg _) hy1 2)
    linarith
  -- the limit
  have t1 : Tendsto (fun m => e.ι (m + 1) (e.P (m + 1) v)) atTop (𝓝 v) := (e.tendsto_P v).comp (tendsto_add_atTop_nat 1)
  have t2 : Tendsto (fun m => e.ι (m + 1) (e.P (m + 1) w)) atTop (𝓝 w) := (e.tendsto_P w).comp (tendsto_add_atTop_nat 1)
  have t3 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simp only [one_div]
    exact h1.inv_tendsto_atTop
  have t4 := ((((t1.sub_const v).norm.mul_const ‖w‖).add ((t2.sub_const w).norm.const_mul ‖v‖)).add
    ((t3.mul_const ‖v‖).mul_const ‖w‖)).add
      ((((t1.sub_const (e.ι n a)).norm.pow 2).add ((t2.sub_const (e.ι n b)).norm.pow 2)).const_mul k)
  have t5 := t4.add_const (lam₁ * (‖v‖ ^ 2 + ‖w‖ ^ 2))
  have hfin := ge_of_tendsto t5 (by
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    exact hlate m hm)
  rw [sub_self, sub_self, norm_zero, zero_mul, mul_zero, zero_mul, zero_mul, add_zero, add_zero, zero_add] at hfin
  have f1 : ‖v - e.ι n a‖ ^ 2 ≤ (r / 4) ^ 2 := by
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) ha.le 2
  have f2 : ‖w - e.ι n b‖ ^ 2 ≤ (r / 4) ^ 2 := by
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) hb.le 2
  have f3 : k * (‖v - e.ι n a‖ ^ 2 + ‖w - e.ι n b‖ ^ 2) ≤ ϖ / 8 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add f1 f2) hk0).trans (le_of_eq ?_)
    rw [← hkr]
    ring
  have f4 : lam₁ * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ϖ / 4 := by
    have h1 : lam₁ * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ϖ / (4 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) :=
      mul_le_mul hlam (by linarith) (by positivity) (by positivity)
    refine h1.trans (le_of_eq ?_)
    field_simp
  linarith

theorem Em.isTransitive : IsTransitive e.T := by
  refine Set.ext fun M => ⟨fun hM => ?_, ?_⟩
  · by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    obtain ⟨v, hvM, hv⟩ := (Submodule.ne_bot_iff M).1 hne.1
    have : CompleteSpace M := hM.1.completeSpace_coe
    have h1 : Mᗮ ≠ ⊥ := fun h => hne.2 (M.orthogonal_eq_bot_iff.1 h)
    obtain ⟨w, hwM, hw⟩ := (Submodule.ne_bot_iff _).1 h1
    refine e.no_pair (fun q _ => ?_) hv hw
    have h2 : aeval e.T q v ∈ M := by
      have h3 : ∀ k : ℕ, (e.T ^ k) v ∈ M := fun k => by
        induction k with
        | zero => exact hvM
        | succ k ih => rw [pow_succ_apply]; exact hM.2 _ ih
      rw [aeval_eq_sum_range, sum_apply]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h3 k)
    exact Submodule.inner_left_of_mem_orthogonal h2 hwM
  · rintro (rfl | rfl)
    · refine ⟨isClosed_singleton, fun x hx => ?_⟩
      rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
      exact Submodule.zero_mem _
    · exact ⟨isClosed_univ, fun _ _ => Submodule.mem_top⟩

end ISP.A5C
