import ISP.WFOmegaSuccOne

/-!
# Theorem 11.1 (`ω + k` case): `T_K` power bound and `stmt_wf_Aprime` hypotheses

On an interval `Y = Y_R ∪ Y_F` (`Y_R ⊆ ctx.R`, `Y_F ⊆ ctx.F`), restricts the compressed operator
`T_Y = P_Y T P_Y` to the Hilbert subspace `K = ↥(closedSumSub (countBlockSub d.κ) Y)` as `T_K`:
* `exists_TK_pow_bound`: proves `‖T_K ^ a‖ ≤ C_Y * w (a - ctx.k - 1)` for all `a ≥ ctx.k + 1`
  (directly when `ctx.k = 0`, and via `T_K = S_K + X_K + N_K` with `N_K ^ ctx.k = 0` when
  `1 ≤ ctx.k`);
* `TK_aprime_hyps`: discharges all three decay/summability hypotheses of `stmt_wf_Aprime` for any
  infinite block `p`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFOmegaProof

open CountOp DistG57 CountReal WFFinProof

/-- Restriction of a bounded operator preserving `H_Y` to the Hilbert subspace `↥H_Y`. -/
noncomputable def restrictToSub {κ : ℕ → Bool} (Y : Set ℕ) (X : CountSp κ →L[ℂ] CountSp κ)
    (hX : ∀ x : CountSp κ, X x ∈ closedSumSub (countBlockSub κ) Y) :
    ↥(closedSumSub (countBlockSub κ) Y) →L[ℂ] ↥(closedSumSub (countBlockSub κ) Y) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨X x.1, hX x.1⟩
      map_add' := fun x y => Subtype.ext (map_add X x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul X c x.1) }
    ‖X‖ fun x => by
      change ‖X x.1‖ ≤ ‖X‖ * ‖x.1‖
      exact X.le_opNorm x.1

theorem restrictToSub_coe {κ : ℕ → Bool} (Y : Set ℕ) (X : CountSp κ →L[ℂ] CountSp κ)
    (hX : ∀ x, X x ∈ closedSumSub (countBlockSub κ) Y) (x : ↥(closedSumSub (countBlockSub κ) Y)) :
    (restrictToSub Y X hX x : CountSp κ) = X x.1 := rfl

theorem restrictToSub_pow_coe {κ : ℕ → Bool} (Y : Set ℕ) (X : CountSp κ →L[ℂ] CountSp κ)
    (hX : ∀ x, X x ∈ closedSumSub (countBlockSub κ) Y) :
    ∀ (m : ℕ) (x : ↥(closedSumSub (countBlockSub κ) Y)),
      ((restrictToSub Y X hX ^ m) x : CountSp κ) = (X ^ m) x.1
  | 0, x => by rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
  | m + 1, x => by
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, restrictToSub_coe,
        restrictToSub_pow_coe Y X hX m x]

theorem norm_restrictToSub_pow_le {κ : ℕ → Bool} (Y : Set ℕ) (X : CountSp κ →L[ℂ] CountSp κ)
    (hX : ∀ x, X x ∈ closedSumSub (countBlockSub κ) Y) (m : ℕ) :
    ‖restrictToSub Y X hX ^ m‖ ≤ ‖X ^ m‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [← Submodule.norm_coe, restrictToSub_pow_coe]
  exact (X ^ m).le_opNorm x.1

/-- Block upper-triangular power expansion for `T = S + X + N` with `S*N = N*S = N*X = X*S = X*X = 0`. -/
private theorem pow_add3_eq {R : Type*} [Ring R] {S X N : R}
    (hSN : S * N = 0) (hNS : N * S = 0) (hNX : N * X = 0) (hXS : X * S = 0) (hXX : X * X = 0) :
    ∀ a, 1 ≤ a → (S + X + N) ^ a = S ^ a + N ^ a + ∑ t ∈ Finset.range a, S ^ t * X * N ^ (a - 1 - t) := by
  intro a
  induction a with
  | zero => intro h; exact absurd h (by omega)
  | succ a ih =>
    intro _
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Nat.zero_add, pow_one, pow_one, pow_one, Finset.range_one, Finset.sum_singleton,
        pow_zero, one_mul, Nat.sub_self, pow_zero, mul_one]
      abel
    · have hzero_left : ∀ (t : ℕ) (U : R), X * (S ^ t * X * U) = 0 ∧ N * (S ^ t * X * U) = 0 := by
        intro t U
        rcases t with _ | t
        · rw [pow_zero, one_mul]
          exact ⟨by rw [← mul_assoc, hXX, zero_mul], by rw [← mul_assoc, hNX, zero_mul]⟩
        · rw [pow_succ']
          exact ⟨by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hXS, zero_mul, zero_mul, zero_mul],
            by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hNS, zero_mul, zero_mul, zero_mul]⟩
      have hSNa : S * N ^ a = 0 := by
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [pow_succ', ← mul_assoc, hSN, zero_mul]
      have hXSa : X * S ^ a = 0 := by
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [pow_succ', ← mul_assoc, hXS, zero_mul]
      have hNSa : N * S ^ a = 0 := by
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rw [pow_succ', ← mul_assoc, hNS, zero_mul]
      rw [pow_succ', ih ha, add_mul, add_mul, mul_add, mul_add, mul_add, mul_add,
        mul_add, mul_add, hSNa, hXSa, hNSa, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hsumX : (∑ t ∈ Finset.range a, X * (S ^ t * X * N ^ (a - 1 - t))) = 0 :=
        Finset.sum_eq_zero fun t _ => (hzero_left t _).1
      have hsumN : (∑ t ∈ Finset.range a, N * (S ^ t * X * N ^ (a - 1 - t))) = 0 :=
        Finset.sum_eq_zero fun t _ => (hzero_left t _).2
      rw [hsumX, hsumN, Finset.sum_range_succ']
      have hpow_S : S * S ^ a = S ^ (a + 1) := (pow_succ' S a).symm
      have hpow_N : N * N ^ a = N ^ (a + 1) := (pow_succ' N a).symm
      have hsumS : (∑ t ∈ Finset.range a, S * (S ^ t * X * N ^ (a - 1 - t))) =
          ∑ t ∈ Finset.range a, S ^ (t + 1) * X * N ^ (a - (t + 1)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hexp : a - 1 - t = a - (t + 1) := by omega
        rw [← mul_assoc, ← mul_assoc, ← pow_succ', hexp]
      rw [hpow_S, hpow_N, hsumS, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
      abel

/-- Norm bound for `(S + X + N) ^ a` when `N ^ k = 0` (`k ≥ 1`) and `‖S ^ m‖ ≤ w (m - 1)` for
antitone `w`. -/
private theorem norm_pow_add3_le {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {S X N : K →L[ℂ] K} {k : ℕ} (hk : 1 ≤ k) {w : ℕ → ℝ}
    (hSN : S * N = 0) (hNS : N * S = 0) (hNX : N * X = 0) (hXS : X * S = 0) (hXX : X * X = 0)
    (hN_nilp : N ^ k = 0) (hw_anti : Antitone w) (hS_bd : ∀ m, 1 ≤ m → ‖S ^ m‖ ≤ w (m - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, k + 1 ≤ a → ‖(S + X + N) ^ a‖ ≤ C * w (a - k - 1) := by
  have hN_ge : ∀ m, k ≤ m → N ^ m = 0 := fun m hm => by
    have : m = k + (m - k) := by omega
    rw [this, pow_add, hN_nilp, zero_mul]
  let M_N : ℝ := ∑ j ∈ Finset.range k, ‖N ^ j‖
  have hMN : 0 ≤ M_N := Finset.sum_nonneg fun _ _ => ContinuousLinearMap.opNorm_nonneg _
  refine ⟨1 + ‖X‖ * M_N, by positivity, fun a ha => ?_⟩
  rw [pow_add3_eq hSN hNS hNX hXS hXX a (by omega), hN_ge a (by omega), add_zero]
  have hSa : ‖S ^ a‖ ≤ w (a - k - 1) := (hS_bd a (by omega)).trans (hw_anti (by omega))
  have hfilt : ∑ t ∈ Finset.range a, S ^ t * X * N ^ (a - 1 - t) =
      ∑ j ∈ Finset.range k, S ^ (a - 1 - j) * X * N ^ j := by
    have h1 : ∑ t ∈ Finset.range a, S ^ t * X * N ^ (a - 1 - t) =
        ∑ t ∈ Finset.Ico (a - k) a, S ^ t * X * N ^ (a - 1 - t) := by
      symm
      refine Finset.sum_subset (fun t ht => Finset.mem_range.2 (Finset.mem_Ico.1 ht).2)
        fun t ht hnot => ?_
      have hlt : t < a - k := by
        have := Finset.mem_range.1 ht
        by_contra hge
        exact hnot (Finset.mem_Ico.2 ⟨not_lt.1 hge, this⟩)
      rw [hN_ge (a - 1 - t) (by omega), mul_zero]
    rw [h1]
    refine Finset.sum_bij (fun t _ => a - 1 - t) (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ h => ?_)
      (fun j hj => ⟨a - 1 - j, ?_, ?_⟩) (fun t ht => ?_)
    · have := Finset.mem_Ico.1 ht; exact Finset.mem_range.2 (by omega)
    · have := Finset.mem_Ico.1 ht₁; have := Finset.mem_Ico.1 ht₂; omega
    · have := Finset.mem_range.1 hj; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · have := Finset.mem_range.1 hj; omega
    · have := Finset.mem_Ico.1 ht
      have heq : a - 1 - (a - 1 - t) = t := by omega
      rw [heq]
  have hsum_le : ‖∑ t ∈ Finset.range a, S ^ t * X * N ^ (a - 1 - t)‖ ≤
      ‖X‖ * M_N * w (a - k - 1) := by
    rw [hfilt]
    calc ‖∑ j ∈ Finset.range k, S ^ (a - 1 - j) * X * N ^ j‖
        ≤ ∑ j ∈ Finset.range k, ‖S ^ (a - 1 - j) * X * N ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range k, w (a - k - 1) * ‖X‖ * ‖N ^ j‖ := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjk : j < k := Finset.mem_range.1 hj
          have hSj : ‖S ^ (a - 1 - j)‖ ≤ w (a - k - 1) :=
            (hS_bd (a - 1 - j) (by omega)).trans (hw_anti (by omega))
          calc ‖S ^ (a - 1 - j) * X * N ^ j‖
              ≤ ‖S ^ (a - 1 - j) * X‖ * ‖N ^ j‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (‖S ^ (a - 1 - j)‖ * ‖X‖) * ‖N ^ j‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
                  (ContinuousLinearMap.opNorm_nonneg _)
            _ ≤ (w (a - k - 1) * ‖X‖) * ‖N ^ j‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hSj (ContinuousLinearMap.opNorm_nonneg _))
                  (ContinuousLinearMap.opNorm_nonneg _)
      _ = w (a - k - 1) * ‖X‖ * M_N := (Finset.mul_sum _ _ _).symm
      _ = ‖X‖ * M_N * w (a - k - 1) := by ring
  calc ‖S ^ a + ∑ t ∈ Finset.range a, S ^ t * X * N ^ (a - 1 - t)‖
      ≤ ‖S ^ a‖ + ‖∑ t ∈ Finset.range a, S ^ t * X * N ^ (a - 1 - t)‖ := norm_add_le _ _
    _ ≤ w (a - k - 1) + ‖X‖ * M_N * w (a - k - 1) := add_le_add hSa hsum_le
    _ = (1 + ‖X‖ * M_N) * w (a - k - 1) := by ring

/-- On `Y = Y_R ∪ Y_F` (`Y_R ⊆ ctx.R`, `Y_F ⊆ ctx.F`), the compressed operator `T_K` on `↥H_Y`
satisfies `‖T_K ^ a‖ ≤ C_Y * w (a - ctx.k - 1)` for every `a ≥ ctx.k + 1`. -/
theorem exists_TK_pow_bound {ctx : WFOmegaCtx} {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1}
    (hd : ctx.GoodOmega d) {Y_R Y_F : Set ℕ} (hYR : Y_R ⊆ ctx.R) (hYF : Y_F ⊆ ctx.F) :
    let Y : Set ℕ := Y_R ∪ Y_F
    let T_Y : CountSp d.κ →L[ℂ] CountSp d.κ := lpProjOn d.κ Y ∘L d.op hB ∘L lpProjOn d.κ Y
    let T_K := restrictToSub Y T_Y fun _ => lpProjOn_mem_closedSumSub d.κ Y _
    ∃ C_Y : ℝ, 0 ≤ C_Y ∧ ∀ a, ctx.k + 1 ≤ a → ‖T_K ^ a‖ ≤ C_Y * hd.w (a - ctx.k - 1) := by
  classical
  intro Y T_Y T_K
  have hdisj : Disjoint Y_R Y_F := ctx.disjoint_R_F.mono hYR hYF
  set P_R := lpProjOn d.κ Y_R
  set P_F := lpProjOn d.κ Y_F
  set P_Y := lpProjOn d.κ Y
  have hPY : ∀ x, P_Y x = P_R x + P_F x := fun x => lp.ext (funext fun q => by
    change P_Y x q = P_R x q + P_F x q
    by_cases hqR : q ∈ Y_R
    · have hqF : q ∉ Y_F := Set.disjoint_left.1 hdisj hqR
      rw [lpProjOn_apply_mem d.κ (Or.inl hqR), lpProjOn_apply_mem d.κ hqR,
        lpProjOn_apply_notMem d.κ hqF, add_zero]
    · by_cases hqF : q ∈ Y_F
      · rw [lpProjOn_apply_mem d.κ (Or.inr hqF), lpProjOn_apply_notMem d.κ hqR,
          lpProjOn_apply_mem d.κ hqF, zero_add]
      · rw [lpProjOn_apply_notMem d.κ (fun h => h.elim hqR hqF),
          lpProjOn_apply_notMem d.κ hqR, lpProjOn_apply_notMem d.κ hqF, add_zero])
  have hP_FR_zero : ∀ x, P_F (d.op hB (P_R x)) = 0 := fun x => lp.ext (funext fun q => by
    by_cases hqF : q ∈ Y_F
    · obtain ⟨a, rfl⟩ := hYF hqF
      have hκa : d.κ (ctx.f a) = false := hd.κ_eq ▸ ctx.κ_f a
      rw [lpProjOn_apply_mem d.κ hqF, wf_op_apply d hB hd.base]
      have hdiag : d.diag (ctx.f a) (P_R x (ctx.f a)) = 0 := by
        apply (toComplex hκa).injective; rw [WFBaseData.diag, toComplex_diagOp hκa, map_zero]
      rw [hdiag, zero_add]
      refine (tsum_congr fun r => ?_).trans tsum_zero
      split_ifs with hlt
      · have hrR : r ∉ Y_R := fun hr => by
          obtain ⟨j, rfl⟩ := hYR hr
          exact @lt_irrefl ℕ ctx.ord.toPreorder _
            (@lt_trans ℕ ctx.ord.toPreorder _ _ _ (ctx.hrf j a) (hd.ord_eq ▸ hlt))
        rw [lpProjOn_apply_notMem d.κ hrR, map_zero]
      · rfl
    · exact lpProjOn_apply_notMem d.κ hqF _)
  have hPR_mem : ∀ x, P_R x ∈ closedSumSub (countBlockSub d.κ) Y := fun x =>
    mem_closedSumSub_iff.2 fun q hq => lpProjOn_apply_notMem d.κ (fun h => hq (Or.inl h)) x
  have hPF_mem : ∀ x, P_F x ∈ closedSumSub (countBlockSub d.κ) Y := fun x =>
    mem_closedSumSub_iff.2 fun q hq => lpProjOn_apply_notMem d.κ (fun h => hq (Or.inr h)) x
  let S_Y := P_R ∘L d.op hB ∘L P_R
  let X_Y := P_R ∘L d.op hB ∘L P_F
  let N_Y := P_F ∘L d.op hB ∘L P_F
  let S_K := restrictToSub Y S_Y fun x => hPR_mem _
  let X_K := restrictToSub Y X_Y fun x => hPR_mem _
  let N_K := restrictToSub Y N_Y fun x => hPF_mem _
  have hT_eq : T_K = S_K + X_K + N_K := by
    refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    change P_Y (d.op hB (P_Y x.1)) = S_Y x.1 + X_Y x.1 + N_Y x.1
    rw [hPY x.1, map_add, hPY, map_add, map_add, hP_FR_zero x.1, zero_add]
    rfl
  rcases Nat.eq_zero_or_pos ctx.k with hk0 | hkpos
  · have hPF0 : ∀ z, P_F z = 0 := fun z => lp.ext (funext fun q =>
      lpProjOn_apply_notMem d.κ (fun h => by obtain ⟨a, _⟩ := hYF h; exact absurd a.2 (by omega)) z)
    have hT_eq_S : T_K = S_K := ContinuousLinearMap.ext fun x => Subtype.ext (by
      change P_Y (d.op hB (P_Y x.1)) = P_R (d.op hB (P_R x.1))
      rw [hPY, hPY, hPF0, hPF0, add_zero, add_zero])
    refine ⟨1, zero_le_one, fun a ha => ?_⟩
    rw [hT_eq_S, hk0, Nat.sub_zero, one_mul]
    exact (norm_restrictToSub_pow_le Y S_Y _ a).trans (SR_subset_pow_le hd hB hYR (by omega))
  · have hRF0 : ∀ z, P_R (P_F z) = 0 := fun z =>
      DFunLike.congr_fun (lpProjOn_disjoint_comp d.κ hdisj) z
    have hFR0 : ∀ z, P_F (P_R z) = 0 := fun z =>
      DFunLike.congr_fun (lpProjOn_disjoint_comp d.κ hdisj.symm) z
    have hSN : S_K * N_K = 0 := ContinuousLinearMap.ext fun x => Subtype.ext (by
      change P_R (d.op hB (P_R (P_F (d.op hB (P_F x.1))))) = 0; rw [hRF0, map_zero, map_zero])
    have hNS : N_K * S_K = 0 := ContinuousLinearMap.ext fun x => Subtype.ext (by
      change P_F (d.op hB (P_F (P_R (d.op hB (P_R x.1))))) = 0; rw [hFR0, map_zero, map_zero])
    have hNX : N_K * X_K = 0 := ContinuousLinearMap.ext fun x => Subtype.ext (by
      change P_F (d.op hB (P_F (P_R (d.op hB (P_F x.1))))) = 0; rw [hFR0, map_zero, map_zero])
    have hXS : X_K * S_K = 0 := ContinuousLinearMap.ext fun x => Subtype.ext (by
      change P_R (d.op hB (P_F (P_R (d.op hB (P_R x.1))))) = 0; rw [hFR0, map_zero, map_zero])
    have hXX : X_K * X_K = 0 := ContinuousLinearMap.ext fun x => Subtype.ext (by
      change P_R (d.op hB (P_F (P_R (d.op hB (P_F x.1))))) = 0; rw [hFR0, map_zero, map_zero])
    have hN_nilp : N_K ^ ctx.k = 0 := by
      have hind : ∀ m : ℕ, ∀ x, (1 ≤ m → ∀ q ∉ Y_F, (N_Y ^ m) x q = 0) ∧
          ∀ a : Fin ctx.k, ctx.k - m ≤ a.1 → (N_Y ^ m) x (ctx.f a) = 0 := by
        intro m
        induction m with
        | zero =>
          intro x
          exact ⟨fun h => absurd h (by omega), fun a ha => absurd ha (by omega)⟩
        | succ m ih =>
          intro x
          refine ⟨fun _ q hq => by rw [pow_succ', mul_apply_eq_comp]; exact lpProjOn_apply_notMem d.κ hq _,
            fun a ha => ?_⟩
          rw [pow_succ', mul_apply_eq_comp]
          change P_F (d.op hB (P_F ((N_Y ^ m) x))) (ctx.f a) = 0
          by_cases haF : ctx.f a ∈ Y_F
          · have hκa : d.κ (ctx.f a) = false := hd.κ_eq ▸ ctx.κ_f a
            rw [lpProjOn_apply_mem d.κ haF, wf_op_apply d hB hd.base]
            have hdiag : d.diag (ctx.f a) (P_F ((N_Y ^ m) x) (ctx.f a)) = 0 := by
              apply (toComplex hκa).injective; rw [WFBaseData.diag, toComplex_diagOp hκa, map_zero]
            rw [hdiag, zero_add]
            refine (tsum_congr fun q => ?_).trans tsum_zero
            split_ifs with hlt
            · by_cases hqF : q ∈ Y_F
              · obtain ⟨b, rfl⟩ := hYF hqF
                have hab : a < b := by
                  by_contra h
                  exact @not_lt_of_ge ℕ ctx.ord.toPreorder _ _ (ctx.hf_le (not_lt.1 h))
                    (hd.ord_eq ▸ hlt)
                rw [lpProjOn_apply_mem d.κ hqF, (ih x).2 b (by omega), map_zero]
              · rw [lpProjOn_apply_notMem d.κ hqF, map_zero]
            · rfl
          · exact lpProjOn_apply_notMem d.κ haF _
      refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
      refine (restrictToSub_pow_coe Y N_Y (fun z => hPF_mem _) ctx.k x).trans ?_
      refine lp.ext (funext fun q => ?_)
      by_cases hqF : q ∈ Y_F
      · obtain ⟨a, rfl⟩ := hYF hqF
        exact (hind ctx.k x.1).2 a (by omega)
      · exact (hind ctx.k x.1).1 hkpos q hqF
    rw [hT_eq]
    exact norm_pow_add3_le hkpos hSN hNS hNX hXS hXX hN_nilp hd.w_anti fun m hm =>
      (norm_restrictToSub_pow_le Y S_Y _ m).trans (SR_subset_pow_le hd hB hYR hm)

/-- Discharges all three decay/summability hypotheses of `stmt_wf_Aprime` from `‖T_K^a‖ ≤ C_Y w (a - k - 1)`. -/
theorem TK_aprime_hyps {ctx : WFOmegaCtx} {d : WFBaseData} (hd : ctx.GoodOmega d)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (T_K : K →L[ℂ] K)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hTK : ∀ a, ctx.k + 1 ≤ a → ‖T_K ^ a‖ ≤ C_Y * hd.w (a - ctx.k - 1))
    {p : ℕ} (hp : d.κ p = true) :
    let A : ell2 →L[ℂ] ell2 := (d.β p : ℂ) • d.B p
    Tendsto (fun n => ‖T_K ^ d.m p n‖ / ‖A ^ d.m p n‖) atTop (𝓝 0) ∧
    Summable (fun a => ratioConst A (d.m p) (a + 1) * ‖T_K ^ a‖) ∧
    Tendsto
      (fun n => ∑' a : ℕ, if d.m p n ≤ a + 2 then
        ratioConst A (d.m p) (a + 1) * ‖hd.φ p n 1‖ * ‖T_K ^ a‖ else 0)
      atTop (𝓝 0) := by
  intro A
  have hinf := gb_inf d hd.base p hp
  have htv := hinf.2.2.2.1
  have hβ := hinf.2.2.2.2.1
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  have hApos : ∀ n, 0 < ‖A ^ d.m p n‖ := fun n => norm_smul_pow_pos hβ (hBpos n).1
  refine ⟨?_, ?_, ?_⟩
  · have hlim : Tendsto (fun n => C_Y * ratioConst A (d.m p) ctx.k * (2 ^ (d.m p n - ctx.k) : ℝ)⁻¹)
        atTop (𝓝 0) := by
      have hm_sub : Tendsto (fun n => d.m p n - ctx.k) atTop atTop := by
        rw [tendsto_atTop]
        intro b
        obtain ⟨N, hN⟩ := eventually_atTop.1 (htv.1.eventually_ge_atTop (b + ctx.k))
        exact eventually_atTop.2 ⟨N, fun n hn => by have := hN n hn; omega⟩
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_two_pow.comp hm_sub).const_mul (C_Y * ratioConst A (d.m p) ctx.k)
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (norm_nonneg _) (hApos n).le)
      ?_ hlim
    filter_upwards [htv.1.eventually_ge_atTop (ctx.k + p + 1)] with n hn
    set b := d.m p n - ctx.k
    have hbp : p + 1 ≤ b := by omega
    have h1 := hTK (d.m p n) (by omega)
    have h2 := hd.w_pow_A p hp b hbp
    have h3 := norm_pow_sub_div_le_ratioConst hβ htv.2.2.1 (show ctx.k ≤ d.m p n by omega)
    calc ‖T_K ^ d.m p n‖ / ‖A ^ d.m p n‖
        ≤ (C_Y * hd.w (b - 1)) / ‖A ^ d.m p n‖ := div_le_div_of_nonneg_right h1 (hApos n).le
      _ ≤ (C_Y * (((2 : ℝ)⁻¹) ^ b * ‖A ^ b‖)) / ‖A ^ d.m p n‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCY) (hApos n).le
      _ = C_Y * (‖A ^ (d.m p n - ctx.k)‖ / ‖A ^ d.m p n‖) * (2 ^ b : ℝ)⁻¹ := by
          rw [inv_pow]; ring
      _ ≤ C_Y * ratioConst A (d.m p) ctx.k * (2 ^ b : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCY) (by positivity)
  · rw [← summable_nat_add_iff (ctx.k + p + 1)]
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (ratioConst_nonneg_wf d hd.base hp _) (norm_nonneg _))
      (fun j => ?_) (summable_inv_two_pow.mul_left C_Y)
    set a := j + (ctx.k + p + 1)
    set b := a - ctx.k
    have hbp : p + 1 ≤ b := by omega
    have hrat := (hd.w_pow_ratio p hp b hbp).1
    have hC_le : ratioConst A (d.m p) (a + 1) ≤ barRatioConst A (d.m p) (2 * b + ctx.k + 2) :=
      ratioConst_le_barRatioConst A (d.m p) (by omega)
    have hpow_le : (2 ^ b : ℝ)⁻¹ ≤ (2 ^ j : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    calc ratioConst A (d.m p) (a + 1) * ‖T_K ^ a‖
        ≤ barRatioConst A (d.m p) (2 * b + ctx.k + 2) * (C_Y * hd.w (b - 1)) :=
          mul_le_mul hC_le (hTK a (by omega)) (norm_nonneg _)
            (barRatioConst_nonneg_wf d hd.base hp _)
      _ = C_Y * (hd.w (b - 1) * barRatioConst A (d.m p) (2 * b + ctx.k + 2)) := by ring
      _ ≤ C_Y * ((2 : ℝ)⁻¹) ^ b := mul_le_mul_of_nonneg_left hrat hCY
      _ = C_Y * (2 ^ b : ℝ)⁻¹ := by rw [inv_pow]
      _ ≤ C_Y * (2 ^ j : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hpow_le hCY
  · let tail2 : ℕ → ℝ := fun r => ∑' j : ℕ, (2 ^ (j + r) : ℝ)⁻¹
    have hlim : Tendsto (fun n => C_Y * tail2 (d.m p n - (ctx.k + 2))) atTop (𝓝 0) := by
      have hm_sub : Tendsto (fun n => d.m p n - (ctx.k + 2)) atTop atTop := by
        rw [tendsto_atTop]
        intro b
        obtain ⟨N, hN⟩ := eventually_atTop.1 (htv.1.eventually_ge_atTop (b + (ctx.k + 2)))
        exact eventually_atTop.2 ⟨N, fun n hn => by have := hN n hn; omega⟩
      have ht0 : Tendsto tail2 atTop (𝓝 0) := tendsto_sum_nat_add fun s : ℕ => (2 ^ s : ℝ)⁻¹
      simpa only [Function.comp_def, mul_zero] using (ht0.comp hm_sub).const_mul C_Y
    refine squeeze_zero' (Eventually.of_forall fun n => tsum_nonneg fun a => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (ratioConst_nonneg_wf d hd.base hp _) (norm_nonneg _))
          (norm_nonneg _)
      · exact le_rfl) ?_ hlim
    filter_upwards [eventually_ge_atTop 2, htv.1.eventually_ge_atTop (ctx.k + p + 3)] with n hn2 hmn
    set K0 : ℕ := d.m p n - 2
    have hsum_rhs : Summable fun j : ℕ => C_Y * (2 ^ (j + (d.m p n - (ctx.k + 2))) : ℝ)⁻¹ :=
      ((summable_nat_add_iff _).2 summable_inv_two_pow).mul_left C_Y
    have hterm_le : ∀ j : ℕ,
        (if d.m p n ≤ j + K0 + 2 then
          ratioConst A (d.m p) (j + K0 + 1) * ‖hd.φ p n 1‖ * ‖T_K ^ (j + K0)‖ else 0) ≤
        C_Y * (2 ^ (j + (d.m p n - (ctx.k + 2))) : ℝ)⁻¹ := fun j => by
      set a := j + K0
      set b := a - ctx.k
      have hbp : p + 1 ≤ b := by omega
      have hmb : d.m p n ≤ b + ctx.k + 3 := by omega
      have hrat := (hd.w_pow_ratio p hp b hbp).2 n hn2 hmb
      have hC_le : ratioConst A (d.m p) (a + 1) ≤ barRatioConst A (d.m p) (2 * b + ctx.k + 2) :=
        ratioConst_le_barRatioConst A (d.m p) (by omega)
      have hb_eq : b = j + (d.m p n - (ctx.k + 2)) := by omega
      split_ifs
      · calc ratioConst A (d.m p) (a + 1) * ‖hd.φ p n 1‖ * ‖T_K ^ a‖
            ≤ barRatioConst A (d.m p) (2 * b + ctx.k + 2) * ‖hd.φ p n 1‖ * (C_Y * hd.w (b - 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)) (hTK a (by omega))
                (norm_nonneg _)
                (mul_nonneg (barRatioConst_nonneg_wf d hd.base hp _) (norm_nonneg _))
          _ = C_Y * (hd.w (b - 1) * barRatioConst A (d.m p) (2 * b + ctx.k + 2) * ‖hd.φ p n 1‖) := by
              ring
          _ ≤ C_Y * ((2 : ℝ)⁻¹) ^ b := mul_le_mul_of_nonneg_left hrat hCY
          _ = C_Y * (2 ^ (j + (d.m p n - (ctx.k + 2))) : ℝ)⁻¹ := by rw [inv_pow, hb_eq]
      · positivity
    have hsum_lhs : Summable fun a : ℕ =>
        if d.m p n ≤ a + 2 then ratioConst A (d.m p) (a + 1) * ‖hd.φ p n 1‖ * ‖T_K ^ a‖ else 0 := by
      rw [← summable_nat_add_iff K0]
      exact Summable.of_nonneg_of_le (fun j => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (ratioConst_nonneg_wf d hd.base hp _) (norm_nonneg _))
            (norm_nonneg _)
        · exact le_rfl) hterm_le hsum_rhs
    have hsp := hsum_lhs.sum_add_tsum_nat_add K0
    have hfin0 : ∑ a ∈ Finset.range K0,
        (if d.m p n ≤ a + 2 then ratioConst A (d.m p) (a + 1) * ‖hd.φ p n 1‖ * ‖T_K ^ a‖ else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have hlt : ¬ (d.m p n ≤ a + 2) := by have := Finset.mem_range.1 ha; omega
        rw [ite_eq_right hlt]
    rw [hfin0, zero_add] at hsp
    rw [← hsp, ← tsum_mul_left]
    exact ((summable_nat_add_iff K0).2 hsum_lhs).tsum_le_tsum hterm_le hsum_rhs

end WFOmegaProof

end ISP
