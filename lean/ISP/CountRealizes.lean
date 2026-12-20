import ISP.CountRealizesAux

/-!
# Theorem 10.1, Steps (ii) and (iii), and `ISP.count_realizes_of`

Completes the sufficiency proof of Theorem 10.1 (`main.tex` l.1807–1842), given `stmt_count_path`
(Lemma 10.2) and `stmt_donoghue` (Donoghue's weighted backward shift theorem):
* **Step (ii) (`all_infinite_vanish`)**: by strong induction on `i : ℕ`, applying
  `CountReal.kill_infinite_block` to `M'` on the convex set `U = Sᶜ` (using Step (i) to kill the
  finitely supported weak limit `y`), every vector in `M'` vanishes on all infinite blocks.
* **Step (iii) (`donoghue_kill_oneDim`)**: if `M' ≠ ⊥`, the set `R` of 1-dimensional blocks in `U`
  where `M'` is nonzero is infinite (by Step (i)), has no infinite lower covers in `U`, and is
  closed downwards under 1-dimensional covers in `U`. Enumerating `R` strictly increasingly as
  `f = Nat.nth (· ∈ R)` yields a cover chain `f n ⋖ f (n + 1)` with positive, nonincreasing,
  square-summable weights `w n = d.w (f n) (f (n + 1)) ≤ 4^{-(n+1)}`. Projection along `f` is an
  isometry on `M'` sending `M'` onto a nonzero closed `bShift w`-invariant subspace `N ⊆ ℓ²`
  meeting every `initSpan k` trivially, contradicting `stmt_donoghue`.
* **Assembly (`ISP.count_realizes_of`)**: `M' = ⊥` implies `M = H_S`, giving
  `RealizesCountable (d.op hB) (countBlockSub d.κ)`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace CountReal

open CountOp DistG57

/-! ### Step (ii): all infinite-block coordinates vanish on `M'` -/

section StepTwo

theorem all_infinite_vanish (hPath : stmt_count_path) {d : CountData} {hB : ∀ j, ‖d.diag j‖ ≤ 1}
    (hd : d.Good) {S : Set ℕ} (hS_low : @IsLowerSet ℕ d.ord.toLE S)
    {M' : Submodule ℂ (CountSp d.κ)} (hM'_cl : IsClosed (M' : Set (CountSp d.κ)))
    (hM'_supp : ∀ x ∈ M', ∀ q ∈ S, x q = 0)
    (hM'_inv : ∀ x ∈ M', (lpProjOn d.κ Sᶜ ∘L d.op hB ∘L lpProjOn d.κ Sᶜ) x ∈ M')
    (hNoFin : ∀ N : ℕ, ∀ x ∈ M', (∀ q, N ≤ q → x q = 0) → x = 0) :
    ∀ i : ℕ, d.κ i = true → ∀ x ∈ M', x i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hiS : i ∈ S
    · exact fun x hx => hM'_supp x hx i hiS
    · refine kill_infinite_block hPath hd (isConvex_compl d hS_low) hM'_cl
        (fun x hx q hq => hM'_supp x hx q (not_not.1 hq)) hM'_inv hiS hi ?_ ?_
      · intro y hyM hy_high
        exact hNoFin (i + 1) y hyM fun q hq => hy_high q (by omega)
      · intro i' _ hi'i hi'κ
        exact ih i' hi'i hi'κ

end StepTwo

/-! ### Step (iii): 1-dimensional blocks vanish via Donoghue's theorem -/

section StepThree

theorem ell2_norm_sq_eq_tsum (y : ell2) : ‖y‖ ^ 2 = ∑' n, ‖y n‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [lp.norm_eq_tsum_rpow hp y, h2]
  have hnonneg : 0 ≤ ∑' n, ‖y n‖ ^ (2 : ℝ) := tsum_nonneg fun _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

theorem eq_of_covBy_false_false (d : CountData) (hd : d.Good) {a b₁ b₂ : ℕ}
    (hb₁ : @CovBy ℕ d.ord.toLT a b₁) (hb₂ : @CovBy ℕ d.ord.toLT a b₂)
    (hκ₁ : d.κ b₁ = false) (hκ₂ : d.κ b₂ = false) : b₁ = b₂ := by
  by_contra hne
  rcases good_chain d hd b₁ b₂ hκ₁ hκ₂ with h12 | h21
  · exact hb₂.2 hb₁.1 (@lt_of_le_of_ne ℕ d.ord b₁ b₂ h12 hne)
  · exact hb₁.2 hb₂.1 (@lt_of_le_of_ne ℕ d.ord b₂ b₁ h21 (Ne.symm hne))

theorem donoghue_kill_oneDim (hDon : stmt_donoghue) {d : CountData} {hB : ∀ j, ‖d.diag j‖ ≤ 1}
    (hd : d.Good) {S : Set ℕ} (hS_low : @IsLowerSet ℕ d.ord.toLE S)
    {M' : Submodule ℂ (CountSp d.κ)} (hM'_cl : IsClosed (M' : Set (CountSp d.κ)))
    (hM'_supp : ∀ x ∈ M', ∀ q ∈ S, x q = 0)
    (hM'_inv : ∀ x ∈ M', (lpProjOn d.κ Sᶜ ∘L d.op hB ∘L lpProjOn d.κ Sᶜ) x ∈ M')
    (hNoFin : ∀ N : ℕ, ∀ x ∈ M', (∀ q, N ≤ q → x q = 0) → x = 0)
    (hInf0 : ∀ i : ℕ, d.κ i = true → ∀ x ∈ M', x i = 0) :
    M' = ⊥ := by
  classical
  by_contra hM'_ne
  have hproj_M' : ∀ x ∈ M', lpProjOn d.κ Sᶜ x = x := fun x hx =>
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ Sᶜ x).2
      (mem_closedSumSub_iff.2 fun q hq => hM'_supp x hx q (not_not.1 hq))
  have hT'_mem : ∀ x ∈ M', lpProjOn d.κ Sᶜ (d.op hB x) ∈ M' := fun x hx => by
    have h := hM'_inv x hx
    change lpProjOn d.κ Sᶜ (d.op hB (lpProjOn d.κ Sᶜ x)) ∈ M' at h
    rwa [hproj_M' x hx] at h
  set R : Set ℕ := {k : ℕ | k ∉ S ∧ d.κ k = false ∧ ∃ x ∈ M', x k ≠ 0}
  have hsupp_R : ∀ x ∈ M', ∀ j ∉ R, x j = 0 := fun x hx j hj => by
    by_contra hxj
    have hjS : j ∉ S := fun hS => hxj (hM'_supp x hx j hS)
    have hjκ : d.κ j = false := by
      cases h : d.κ j with
      | false => rfl
      | true => exact absurd (hInf0 j h x hx) hxj
    exact hj ⟨hjS, hjκ, x, hx, hxj⟩
  -- `R` is infinite (otherwise `M'` would be finitely supported).
  have hR_inf : R.Infinite := by
    intro hfin
    let s : Finset ℕ := hfin.toFinset
    let N : ℕ := s.sup id + 1
    have hltN : ∀ k ∈ R, k < N := fun k hk =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (hfin.mem_toFinset.2 hk))
    apply hM'_ne
    refine (Submodule.eq_bot_iff M').2 fun x hx => hNoFin N x hx fun q hq => ?_
    exact hsupp_R x hx q fun hqR => not_lt_of_ge hq (hltN q hqR)
  -- (a) No element of `R` has an infinite lower cover in `Sᶜ`.
  have hno_inf_cov : ∀ k ∈ R, ∀ l ∉ S, @CovBy ℕ d.ord.toLT l k → d.κ l = false := by
    intro k hk l hlS hlk
    cases hlκ : d.κ l with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hxk⟩ := hk.2.2
      have h0 : d.op hB x l = 0 := by
        have h1 := hInf0 l hlκ _ (hT'_mem x hx)
        rwa [lpProjOn_apply_mem d.κ hlS] at h1
      rw [op_apply_covBy d hB hd, hInf0 l hlκ x hx, map_zero, zero_add] at h0
      have hts : (∑' j : ℕ, if @CovBy ℕ d.ord.toLT l j then d.coup l j (x j) else 0) =
          d.coup l k (x k) := by
        rw [tsum_eq_single k]
        · rw [ite_eq_left hlk]
        · intro j hjk
          split_ifs with hlj
          · by_cases hxj : x j = 0
            · rw [hxj, map_zero]
            · have hjκ : d.κ j = false := by
                cases h : d.κ j with
                | false => rfl
                | true => exact absurd (hInf0 j h x hx) hxj
              exact absurd (eq_of_covBy_false_false d hd hlj hlk hjκ hk.2.1) hjk
          · rfl
      rw [hts] at h0
      have h1 := congrArg (toEll2 hlκ) h0
      rw [CountData.coup, smul_apply, map_smul, toEll2_coupOp_true_false hlκ hk.2.1, map_zero] at h1
      have hwne : (d.w l k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (good_w_pos d hd l k hlk).ne'
      have hcne : toComplex hk.2.1 (x k) ≠ 0 := fun h =>
        hxk ((toComplex hk.2.1).injective (by rwa [map_zero]))
      have hune : d.u l ≠ 0 := u_ne_zero_of_tvProps (good_inf d hd l hlκ).2.2.2.2.1
      exfalso
      rcases smul_eq_zero.1 h1 with hw0 | h2
      · exact hwne hw0
      · rcases smul_eq_zero.1 h2 with hc0 | hu0
        · exact hcne hc0
        · exact hune hu0
  -- (b) `R` is closed downwards under 1-dimensional covers in `Sᶜ`.
  have hcov_mem_R : ∀ k ∈ R, ∀ k' ∉ S, d.κ k' = false → @CovBy ℕ d.ord.toLT k' k → k' ∈ R := by
    intro k hk k' hk'S hk'κ hk'k
    obtain ⟨x, hx, hxk⟩ := hk.2.2
    refine ⟨hk'S, hk'κ, lpProjOn d.κ Sᶜ (d.op hB x), hT'_mem x hx, ?_⟩
    rw [lpProjOn_apply_mem d.κ hk'S, op_apply_covBy d hB hd]
    have hdiag : d.diag k' (x k') = 0 := by
      apply (toComplex hk'κ).injective
      rw [CountData.diag, toComplex_diagOp hk'κ, map_zero]
    rw [hdiag, zero_add]
    have hts : (∑' j : ℕ, if @CovBy ℕ d.ord.toLT k' j then d.coup k' j (x j) else 0) =
        d.coup k' k (x k) := by
      rw [tsum_eq_single k]
      · rw [ite_eq_left hk'k]
      · intro j hjk
        split_ifs with hkj
        · by_cases hxj : x j = 0
          · rw [hxj, map_zero]
          · have hjκ : d.κ j = false := by
              cases h : d.κ j with
              | false => rfl
              | true => exact absurd (hInf0 j h x hx) hxj
            exact absurd (eq_of_covBy_false_false d hd hkj hk'k hjκ hk.2.1) hjk
        · rfl
    rw [hts]
    intro h0
    have h1 := congrArg (toComplex hk'κ) h0
    rw [CountData.coup, smul_apply, map_smul, toComplex_coupOp_false_false hk'κ hk.2.1, map_zero,
      smul_eq_mul] at h1
    have hwne : (d.w k' k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (good_w_pos d hd k' k hk'k).ne'
    have hc0 : toComplex hk.2.1 (x k) = 0 := (mul_eq_zero.1 h1).resolve_left hwne
    exact hxk ((toComplex hk.2.1).injective (by rwa [map_zero]))
  -- Enumerate `R` strictly increasingly as `f = Nat.nth (· ∈ R)`.
  let f : ℕ → ℕ := Nat.nth (· ∈ R)
  have hf_mono : StrictMono f := Nat.nth_strictMono hR_inf
  have hf_mem : ∀ n, f n ∈ R := Nat.nth_mem_of_infinite hR_inf
  have hf_range : Set.range f = R := Nat.range_nth_of_infinite hR_inf
  have hf_false : ∀ n, d.κ (f n) = false := fun n => (hf_mem n).2.1
  have hf_cov : ∀ n, @CovBy ℕ d.ord.toLT (f n) (f (n + 1)) := by
    intro n
    have hlt_nat : f n < f (n + 1) := hf_mono (Nat.lt_succ_self n)
    have hord_lt : d.ord.lt (f n) (f (n + 1)) := by
      rcases good_chain d hd (f n) (f (n + 1)) (hf_false n) (hf_false (n + 1)) with h1 | h2
      · exact @lt_of_le_of_ne ℕ d.ord _ _ h1 (ne_of_lt hlt_nat)
      · rcases @eq_or_lt_of_le ℕ d.ord _ _ h2 with h | hlt
        · exact absurd h (ne_of_gt hlt_nat)
        · exact absurd (good_lt d hd _ _ hlt) (not_lt_of_ge hlt_nat.le)
    obtain ⟨q, hfnq, hqcov⟩ := exists_covBy_of_ord_lt d hd hord_lt
    have hqS : q ∉ S := fun hq => (hf_mem n).1 (hS_low hfnq hq)
    have hqκ : d.κ q = false := hno_inf_cov (f (n + 1)) (hf_mem (n + 1)) q hqS hqcov
    have hqR : q ∈ R := hcov_mem_R (f (n + 1)) (hf_mem (n + 1)) q hqS hqκ hqcov
    obtain ⟨m, hfm⟩ := hf_range.symm ▸ hqR
    have hnm : n ≤ m := by
      have hle_nat : f n ≤ f m := by
        rcases @eq_or_lt_of_le ℕ d.ord _ _ (hfm ▸ hfnq) with h | hlt
        · exact le_of_eq h
        · exact (good_lt d hd _ _ hlt).le
      exact hf_mono.le_iff_le.1 hle_nat
    have hmn1 : m < n + 1 := hf_mono.lt_iff_lt.1 (good_lt d hd _ _ (hfm ▸ hqcov.1))
    have hmeq : m = n := by omega
    rw [← hfm, hmeq] at hqcov
    exact hqcov
  -- Weights `w n = d.w (f n) (f (n + 1))` satisfy Donoghue's hypotheses.
  let w : ℕ → ℝ := fun n => d.w (f n) (f (n + 1))
  have hw_pos : ∀ n, 0 < w n := fun n => good_w_pos d hd (f n) (f (n + 1)) (hf_cov n)
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun n =>
    good_w_anti d hd _ _ _ _ (hf_cov n) (hf_cov (n + 1))
      (hf_false n) (hf_false (n + 1)) (hf_false (n + 1)) (hf_false (n + 2)) (d.ord.le_refl _)
  have hw_le : ∀ n, w n ≤ ((4 : ℝ)⁻¹) ^ (n + 1) := by
    intro n
    have h1 : w n = ‖d.coup (f n) (f (n + 1)) ((toComplex (hf_false (n + 1))).symm 1)‖ := by
      rw [← (toComplex (hf_false n)).norm_map, CountData.coup, smul_apply, map_smul,
        toComplex_coupOp_false_false (hf_false n) (hf_false (n + 1)),
        LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hw_pos n).le]
    have hnorm1 : ‖(toComplex (hf_false (n + 1))).symm (1 : ℂ)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_one]
    calc w n ≤ ‖d.coup (f n) (f (n + 1))‖ * ‖(toComplex (hf_false (n + 1))).symm 1‖ := by
          rw [h1]; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖d.coup (f n) (f (n + 1))‖ := by rw [hnorm1, mul_one]
      _ ≤ ((4 : ℝ)⁻¹) ^ (f (n + 1)) := (good_coup d hd _ _ (hf_cov n)).1
      _ ≤ ((4 : ℝ)⁻¹) ^ (n + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (hf_mono.id_le (n + 1))
  have hw_bdd : BddAbove (Set.range fun n => ‖w n‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (hw_pos n).le]
    exact (hw_le n).trans (pow_le_one₀ (by positivity) (by norm_num))
  have hw_sq : Summable fun n => w n ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) summable_inv_four_pow
    have hle1 : ((4 : ℝ)⁻¹) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    calc w n ^ 2 ≤ (((4 : ℝ)⁻¹) ^ (n + 1)) ^ 2 := pow_le_pow_left₀ (hw_pos n).le (hw_le n) 2
      _ = ((4 : ℝ)⁻¹) ^ (n + 1) * ((4 : ℝ)⁻¹) ^ (n + 1) := sq _
      _ ≤ ((4 : ℝ)⁻¹) ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = ((4 : ℝ)⁻¹) ^ (n + 1) := mul_one _
      _ ≤ ((4 : ℝ)⁻¹) ^ n := pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)
  -- Coordinate projection `π : CountSp d.κ →L[ℂ] ell2` along `f`.
  have hmem_pi : ∀ x : CountSp d.κ, Memℓp (fun n => toComplex (hf_false n) (x (f n))) 2 := by
    intro x
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [memℓp_gen_iff hp]
    simp only [h2]
    have hx := (memℓp_gen_iff hp).mp (lp.memℓp x)
    simp only [h2] at hx
    exact (hx.comp_injective hf_mono.injective).congr fun n => by
      simp only [Function.comp_def, (toComplex (hf_false n)).norm_map]
  let π : CountSp d.κ →L[ℂ] ell2 :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun n => toComplex (hf_false n) (x (f n)), hmem_pi x⟩
        map_add' := fun x y => by
          ext n
          exact map_add (toComplex (hf_false n)) (x (f n)) (y (f n))
        map_smul' := fun c x => by
          ext n
          exact map_smul (toComplex (hf_false n)) c (x (f n)) }
      1 fun x => by
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ell2_norm_sq_eq_tsum,
          norm_sq_eq_tsum]
        have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        have h2 : (2 : ENNReal).toReal = 2 := by norm_num
        have hsum_x : Summable fun j => ‖x j‖ ^ 2 := by
          have := (memℓp_gen_iff hp).mp (lp.memℓp x); simp only [h2] at this
          exact this.congr fun j => Real.rpow_two ‖x j‖
        have hsum_π : Summable fun n => ‖toComplex (hf_false n) (x (f n))‖ ^ 2 :=
          (hsum_x.comp_injective hf_mono.injective).congr fun n => by
            simp only [Function.comp_def, (toComplex (hf_false n)).norm_map]
        refine le_of_tendsto hsum_π.hasSum.tendsto_sum_nat (Eventually.of_forall fun k => ?_)
        calc ∑ n ∈ Finset.range k, ‖toComplex (hf_false n) (x (f n))‖ ^ 2
            = ∑ n ∈ Finset.range k, ‖x (f n)‖ ^ 2 :=
              Finset.sum_congr rfl fun n _ => by rw [(toComplex (hf_false n)).norm_map]
          _ = ∑ j ∈ (Finset.range k).image f, ‖x j‖ ^ 2 :=
              (Finset.sum_image (f := fun j => ‖x j‖ ^ 2)
                fun a _ b _ h => hf_mono.injective h).symm
          _ ≤ ∑' j, ‖x j‖ ^ 2 := hsum_x.sum_le_tsum _ fun _ _ => sq_nonneg _
  have hπ_apply : ∀ (x : CountSp d.κ) (n : ℕ), π x n = toComplex (hf_false n) (x (f n)) :=
    fun _ _ => rfl
  -- `π` is isometric on `M'`.
  have hπ_iso : ∀ x ∈ M', ‖π x‖ = ‖x‖ := fun x hx => by
    refine le_antisymm ?_ ?_
    · calc ‖π x‖ ≤ ‖π‖ * ‖x‖ := π.le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right
            (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg x)
        _ = ‖x‖ := one_mul _
    · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_tsum, ell2_norm_sq_eq_tsum]
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      have hsum_x : Summable fun j => ‖x j‖ ^ 2 := by
        have := (memℓp_gen_iff hp).mp (lp.memℓp x); simp only [h2] at this
        exact this.congr fun j => Real.rpow_two ‖x j‖
      have hsum_π : Summable fun n => ‖π x n‖ ^ 2 := by
        have := (memℓp_gen_iff hp).mp (lp.memℓp (π x)); simp only [h2] at this
        exact this.congr fun n => Real.rpow_two ‖π x n‖
      refine le_of_tendsto hsum_x.hasSum.tendsto_sum_nat (Eventually.of_forall fun k => ?_)
      have hsub : (Finset.range k).filter (fun j => j ∈ R) ⊆ (Finset.range k).image f := by
        intro j hj
        obtain ⟨hjk, hjR⟩ := Finset.mem_filter.1 hj
        obtain ⟨n, rfl⟩ := hf_range.symm ▸ hjR
        exact Finset.mem_image.2 ⟨n, Finset.mem_range.2
          (lt_of_le_of_lt (hf_mono.id_le n) (Finset.mem_range.1 hjk)), rfl⟩
      calc ∑ j ∈ Finset.range k, ‖x j‖ ^ 2
          = ∑ j ∈ (Finset.range k).filter (fun j => j ∈ R), ‖x j‖ ^ 2 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hjR
            · rfl
            · rw [hsupp_R x hx j hjR, norm_zero, zero_pow two_ne_zero]
        _ ≤ ∑ j ∈ (Finset.range k).image f, ‖x j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        _ = ∑ n ∈ Finset.range k, ‖x (f n)‖ ^ 2 :=
            Finset.sum_image (f := fun j => ‖x j‖ ^ 2) fun a _ b _ h => hf_mono.injective h
        _ = ∑ n ∈ Finset.range k, ‖π x n‖ ^ 2 :=
            Finset.sum_congr rfl fun n _ => by rw [hπ_apply, (toComplex (hf_false n)).norm_map]
        _ ≤ ∑' n, ‖π x n‖ ^ 2 := hsum_π.sum_le_tsum _ fun _ _ => sq_nonneg _
  -- `π` intertwines `T'_U` on `M'` with `bShift w hw_bdd`.
  have hπ_shift : ∀ x ∈ M', π (lpProjOn d.κ Sᶜ (d.op hB x)) = bShift w hw_bdd (π x) := by
    intro x hx
    ext n
    rw [hπ_apply, lpProjOn_apply_mem d.κ (hf_mem n).1, op_apply_covBy d hB hd]
    have hdiag : d.diag (f n) (x (f n)) = 0 := by
      apply (toComplex (hf_false n)).injective
      rw [CountData.diag, toComplex_diagOp (hf_false n), map_zero]
    rw [hdiag, zero_add]
    have hts : (∑' j : ℕ, if @CovBy ℕ d.ord.toLT (f n) j then d.coup (f n) j (x j) else 0) =
        d.coup (f n) (f (n + 1)) (x (f (n + 1))) := by
      rw [tsum_eq_single (f (n + 1))]
      · rw [ite_eq_left (hf_cov n)]
      · intro j hj
        split_ifs with hfnj
        · by_cases hxj : x j = 0
          · rw [hxj, map_zero]
          · have hjκ : d.κ j = false := by
              cases h : d.κ j with
              | false => rfl
              | true => exact absurd (hInf0 j h x hx) hxj
            exact absurd (eq_of_covBy_false_false d hd hfnj (hf_cov n) hjκ (hf_false (n + 1))) hj
        · rfl
    rw [hts, CountData.coup, smul_apply, map_smul,
      toComplex_coupOp_false_false (hf_false n) (hf_false (n + 1)), smul_eq_mul]
    rfl
  -- `N = M'.map π` is a closed `bShift w`-invariant subspace of `ℓ²`.
  let N : Submodule ℂ ell2 := M'.map (π : CountSp d.κ →ₗ[ℂ] ell2)
  have hN_cl : IsClosed (N : Set ell2) := by
    refine IsSeqClosed.isClosed fun yseq y hyseq hy_lim => ?_
    have hex : ∀ m, ∃ x ∈ M', π x = yseq m := fun m => hyseq m
    choose xseq hxseq hxseq_π using hex
    have hxcauchy : CauchySeq xseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hy_lim.cauchySeq ε hε
      refine ⟨M, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← hπ_iso _ (M'.sub_mem (hxseq m) (hxseq n)), map_sub, hxseq_π, hxseq_π,
        ← dist_eq_norm]
      exact hM m hm n hn
    obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hxcauchy
    have hxM : x ∈ M' := hM'_cl.mem_of_tendsto hx_lim (Eventually.of_forall hxseq)
    have hxπ : π x = y := tendsto_nhds_unique ((π.continuous.tendsto x).comp hx_lim)
      (hy_lim.congr fun m => (hxseq_π m).symm)
    exact ⟨x, hxM, hxπ⟩
  have hN_lat : N ∈ Lat (bShift w hw_bdd) := by
    refine ⟨hN_cl, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact ⟨lpProjOn d.κ Sᶜ (d.op hB x), hT'_mem x hx, hπ_shift x hx⟩
  have hN_ne : N ≠ ⊥ := by
    obtain ⟨x, hx, hxf0⟩ := (hf_mem 0).2.2
    refine (Submodule.ne_bot_iff N).2 ⟨π x, ⟨x, hx, rfl⟩, fun h0 => ?_⟩
    have h0' := congrArg (fun z : ell2 => z 0) h0
    rw [hπ_apply] at h0'
    exact hxf0 ((toComplex (hf_false 0)).injective (h0'.trans (map_zero _).symm))
  have hN_no_init : ∀ k : ℕ, ∀ y ∈ N, y ∈ initSpan k → y = 0 := by
    rintro k y ⟨x, hx, rfl⟩ hy
    have hx0 : x = 0 := by
      refine hNoFin (f k) x hx fun j hj => ?_
      by_cases hjR : j ∈ R
      · obtain ⟨n, rfl⟩ := hf_range.symm ▸ hjR
        have hkn : k ≤ n := hf_mono.le_iff_le.1 hj
        have h0 : π x n = 0 := hy n hkn
        rw [hπ_apply] at h0
        exact (toComplex (hf_false n)).injective (h0.trans (map_zero _).symm)
      · exact hsupp_R x hx j hjR
    rw [hx0, map_zero]
  -- Contradict Donoghue's theorem.
  have hDon_eq := hDon w hw_bdd hw_pos hw_anti hw_sq
  have hmem : N ∈ ({⊤} ∪ Set.range initSpan : Set (Submodule ℂ ell2)) := hDon_eq ▸ hN_lat
  let e₀ : ell2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  have he₀_ne : e₀ ≠ 0 := fun h0 => by
    have := congrArg (fun z : ell2 => z 0) h0
    rw [lp.single_apply_self] at this
    exact one_ne_zero this
  have he₀_init : ∀ k, 1 ≤ k → e₀ ∈ initSpan k := fun k hk n hn => by
    change (lp.single 2 (0 : ℕ) (1 : ℂ) : ell2) n = 0
    have hne : n ≠ 0 := by omega
    simp [lp.single_apply, hne]
  rcases hmem with htop | ⟨k, hk⟩
  · have htop' : N = ⊤ := Set.mem_singleton_iff.1 htop
    exact he₀_ne (hN_no_init 1 e₀ (htop' ▸ Submodule.mem_top) (he₀_init 1 le_rfl))
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · apply hN_ne
      rw [← hk]
      refine (Submodule.eq_bot_iff _).2 fun y hy => lp.ext (funext fun n => hy n (Nat.zero_le n))
    · exact he₀_ne (hN_no_init k e₀ (hk ▸ he₀_init k hkpos) (he₀_init k hkpos))

end StepThree

end CountReal

/-- **Theorem 10.1** (sufficiency): `CountData.op` realizes `d.ord` through `countBlockSub d.κ`,
given Lemma 10.2 (`stmt_count_path`) and Donoghue's theorem (`stmt_donoghue`). -/
theorem count_realizes_of (hPath : stmt_count_path) (hDon : stmt_donoghue) :
    stmt_count_realizes := by
  intro d hB hd
  refine ⟨CountOp.countBlockSub_ne_bot d.κ, CountOp.isClosed_countBlockSub d.κ,
    CountOp.pairwise_orthogonal_countBlockSub d.κ, CountOp.iSup_countBlockSub_closure d.κ, ?_⟩
  ext M
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hM
    set S : Set ℕ := {p : ℕ | closedSumSub (countBlockSub d.κ) {q | d.ord.le q p} ≤ M}
    have hS_low : @IsLowerSet ℕ d.ord.toLE S := by
      intro a b hba ha
      change closedSumSub (countBlockSub d.κ) {q | d.ord.le q b} ≤ M
      have hsub : {q : ℕ | d.ord.le q b} ⊆ {q : ℕ | d.ord.le q a} := fun q hqb =>
        d.ord.le_trans q b a hqb hba
      exact (Submodule.topologicalClosure_mono
        (iSup₂_le fun q hq => le_iSup₂ (f := fun r (_ : d.ord.le r a) => countBlockSub d.κ r)
          q (hsub hq))).trans ha
    have hHS_le : closedSumSub (countBlockSub d.κ) S ≤ M := by
      refine Submodule.topologicalClosure_minimal _ ?_ hM.1
      refine iSup_le fun p => iSup_le fun hp => ?_
      exact (le_iSup₂ (f := fun r (_ : d.ord.le r p) => countBlockSub d.κ r) p
        (d.ord.le_refl p)).trans ((Submodule.le_topologicalClosure _).trans hp)
    set M' : Submodule ℂ (CountSp d.κ) := M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ
    have hM'_cl : IsClosed (M' : Set (CountSp d.κ)) :=
      hM.1.inter (Submodule.isClosed_orthogonal _)
    have hM'_supp : ∀ x ∈ M', ∀ q ∈ S, x q = 0 := fun x hx q hq => by
      have hxU : x ∈ closedSumSub (countBlockSub d.κ) Sᶜ := by
        rw [← CountOp.orthogonal_closedSumSub]
        exact hx.2
      exact CountOp.mem_closedSumSub_iff.1 hxU q (not_not.2 hq)
    have hM'_inv : ∀ x ∈ M',
        (lpProjOn d.κ Sᶜ ∘L d.op hB ∘L lpProjOn d.κ Sᶜ) x ∈ M' := by
      intro x hx
      have hprojU : lpProjOn d.κ Sᶜ x = x :=
        (CountOp.lpProjOn_eq_self_iff_mem_closedSumSub d.κ Sᶜ x).2
          (CountOp.mem_closedSumSub_iff.2 fun q hq => hM'_supp x hx q (not_not.1 hq))
      change lpProjOn d.κ Sᶜ (d.op hB (lpProjOn d.κ Sᶜ x)) ∈ M'
      rw [hprojU]
      refine ⟨?_, ?_⟩
      · have heq : lpProjOn d.κ Sᶜ (d.op hB x) = d.op hB x - lpProjOn d.κ S (d.op hB x) :=
          eq_sub_of_add_eq' (CountOp.lpProjOn_add_compl d.κ S (d.op hB x))
        rw [heq]
        exact M.sub_mem (hM.2 x hx.1) (hHS_le (CountOp.lpProjOn_mem_closedSumSub d.κ S _))
      · rw [CountOp.orthogonal_closedSumSub]
        exact CountOp.lpProjOn_mem_closedSumSub d.κ Sᶜ _
    have hNoFin := CountReal.no_finite_support hPath hd hM rfl hS_low hHS_le rfl hM'_inv
    have hInf0 := CountReal.all_infinite_vanish hPath hd hS_low hM'_cl hM'_supp hM'_inv hNoFin
    have hM'_bot := CountReal.donoghue_kill_oneDim hDon hd hS_low hM'_cl hM'_supp hM'_inv
      hNoFin hInf0
    refine ⟨S, hS_low, le_antisymm ?_ hHS_le⟩
    intro x hx
    have hxS : lpProjOn d.κ S x ∈ M := hHS_le (CountOp.lpProjOn_mem_closedSumSub d.κ S x)
    have hxU_mem : lpProjOn d.κ Sᶜ x ∈ M' := by
      refine ⟨?_, ?_⟩
      · have heq : lpProjOn d.κ Sᶜ x = x - lpProjOn d.κ S x :=
          eq_sub_of_add_eq' (CountOp.lpProjOn_add_compl d.κ S x)
        rw [heq]
        exact M.sub_mem hx hxS
      · rw [CountOp.orthogonal_closedSumSub]
        exact CountOp.lpProjOn_mem_closedSumSub d.κ Sᶜ x
    rw [hM'_bot, Submodule.mem_bot] at hxU_mem
    have hx_eq : x = lpProjOn d.κ S x := by
      have := CountOp.lpProjOn_add_compl d.κ S x
      rw [hxU_mem, add_zero] at this
      exact this.symm
    rw [hx_eq]
    exact CountOp.lpProjOn_mem_closedSumSub d.κ S x
  · rintro ⟨S, hS, rfl⟩
    exact CountOp.closedSumSub_mem_Lat_op d hB hd hS

end ISP
