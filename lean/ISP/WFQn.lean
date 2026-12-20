import ISP.WFOpAux

/-!
# Lemma 11.3 (`ISP.wf_qn`): quasinilpotence of `WFBaseData.op`

Transfinite induction along the well-order `d.wo` proving `spectralRadius ℂ (d.op hB) = 0`:
* algebraic 2×2 block-upper-triangular resolvent lemma for complementary projections;
* single-block quasinilpotence on `{p}` and high-potential norm bound `‖compOp d hB R‖ ≤ 4^{-n}`;
* successor step (adding one block) and limit step (splitting off the finite-potential down-set
  `D_n` inside a strictly smaller initial segment).
-/

namespace ISP

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology

namespace WFQnProof

/-! ### Spectral radius helpers and 2×2 block-upper-triangular resolvent -/

/-- Monotonicity of quasinilpotence under power-norm domination `‖A^{k+1}‖ ≤ ‖B^{k+1}‖`. -/
lemma spectralRadius_eq_zero_of_pow_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {A : E →L[ℂ] E} {B : F →L[ℂ] F} (hle : ∀ k : ℕ, ‖A ^ (k + 1)‖ ≤ ‖B ^ (k + 1)‖)
    (hB : spectralRadius ℂ B = 0) : spectralRadius ℂ A = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  have hG := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius B
  rw [hB] at hG
  have h2 : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (‖B ^ n‖ ^ (1 / (n : ℝ))) < ENNReal.ofReal (ε : ℝ) :=
    (tendsto_order.1 hG).2 _ (ENNReal.ofReal_pos.2 hε')
  obtain ⟨n, hn, hn1⟩ := (h2.and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [ENNReal.ofReal_lt_ofReal_iff hε'] at hn
  have hBk : ‖B ^ (k + 1)‖ ≤ (ε : ℝ) ^ (k + 1) := by
    have hx : 0 ≤ ‖B ^ (k + 1)‖ := norm_nonneg _
    calc ‖B ^ (k + 1)‖ = (‖B ^ (k + 1)‖ ^ (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) := by
          rw [one_div, Real.rpow_inv_natCast_pow hx (Nat.succ_ne_zero k)]
      _ ≤ (ε : ℝ) ^ (k + 1) := pow_le_pow_left₀ (Real.rpow_nonneg hx _) hn.le (k + 1)
  have hAk : ‖A ^ (k + 1)‖₊ ≤ ε ^ (k + 1) := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow]
    exact (hle k).trans hBk
  have e : (1 / ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
  have hA : (‖A ^ (k + 1)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1)) ≤ (ε : ℝ≥0∞) := by
    calc (‖A ^ (k + 1)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1))
        ≤ ((ε : ℝ≥0∞) ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) := by
          gcongr
          exact_mod_cast hAk
      _ = (ε : ℝ≥0∞) := by rw [e, ENNReal.pow_rpow_inv_natCast (Nat.succ_ne_zero k)]
  have h1' : (‖(1 : E →L[ℂ] E)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1)) ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ (by positivity)
    rw [ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact ContinuousLinearMap.norm_id_le
  calc spectralRadius ℂ A
      ≤ (‖A ^ (k + 1)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1)) *
          (‖(1 : E →L[ℂ] E)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1)) :=
        spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A k
    _ ≤ (ε : ℝ≥0∞) * 1 := mul_le_mul' hA h1'
    _ = ε := mul_one _

lemma isUnit_sub_of_spectralRadius_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} (hA : spectralRadius ℂ A = 0) {z : ℂ} (hz : z ≠ 0) :
    IsUnit (algebraMap ℂ (E →L[ℂ] E) z - A) := by
  have hnot : z ∉ spectrum ℂ A := fun hmem => hz (DistG2.eq_zero_of_mem_spectrum hA hmem)
  rwa [spectrum.mem_iff, not_not] at hnot

/-- Algebraic 2×2 block-upper-triangular resolvent lemma: if `P, Q` are complementary projections
with `Q ∘ X ∘ P = 0` and both `z - P X P` and `z - Q X Q` are units, then `z - X` is a unit. -/
lemma isUnit_sub_of_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P Q X : E →L[ℂ] E} (hPQ : P + Q = 1) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hUT : Q * X * P = 0) {z : ℂ}
    (huP : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - P * X * P))
    (huQ : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - Q * X * Q)) :
    IsUnit (algebraMap ℂ (E →L[ℂ] E) z - X) := by
  obtain ⟨uP, huP_eq⟩ := huP
  obtain ⟨uQ, huQ_eq⟩ := huQ
  set Z := algebraMap ℂ (E →L[ℂ] E) z
  have hZP : Z * P = P * Z := Algebra.commutes z P
  have hZQ : Z * Q = Q * Z := Algebra.commutes z Q
  have hPcomm : (Z - P * X * P) * P = P * (Z - P * X * P) := by
    rw [sub_mul, mul_sub, hZP, mul_assoc (P * X) P P, hPP,
      ← mul_assoc P (P * X) P, ← mul_assoc P P X, hPP]
  have hQcomm : (Z - Q * X * Q) * Q = Q * (Z - Q * X * Q) := by
    rw [sub_mul, mul_sub, hZQ, mul_assoc (Q * X) Q Q, hQQ,
      ← mul_assoc Q (Q * X) Q, ← mul_assoc Q Q X, hQQ]
  set RP : E →L[ℂ] E := ↑uP⁻¹
  set RQ : E →L[ℂ] E := ↑uQ⁻¹
  have hRP_l : RP * (Z - P * X * P) = 1 := by rw [← huP_eq]; exact uP.inv_mul
  have hRP_r : (Z - P * X * P) * RP = 1 := by rw [← huP_eq]; exact uP.mul_inv
  have hRQ_l : RQ * (Z - Q * X * Q) = 1 := by rw [← huQ_eq]; exact uQ.inv_mul
  have hRQ_r : (Z - Q * X * Q) * RQ = 1 := by rw [← huQ_eq]; exact uQ.mul_inv
  have hRP_P : P * RP = RP * P := by
    calc P * RP = (RP * (Z - P * X * P)) * P * RP := by rw [hRP_l, one_mul]
      _ = RP * ((Z - P * X * P) * P) * RP := by simp only [mul_assoc]
      _ = RP * (P * (Z - P * X * P)) * RP := by rw [hPcomm]
      _ = RP * P * ((Z - P * X * P) * RP) := by simp only [mul_assoc]
      _ = RP * P := by rw [hRP_r, mul_one]
  have hRQ_Q : Q * RQ = RQ * Q := by
    calc Q * RQ = (RQ * (Z - Q * X * Q)) * Q * RQ := by rw [hRQ_l, one_mul]
      _ = RQ * ((Z - Q * X * Q) * Q) * RQ := by simp only [mul_assoc]
      _ = RQ * (Q * (Z - Q * X * Q)) * RQ := by rw [hQcomm]
      _ = RQ * Q * ((Z - Q * X * Q) * RQ) := by simp only [mul_assoc]
      _ = RQ * Q := by rw [hRQ_r, mul_one]
  have hXP : X * P = P * X * P := by
    calc X * P = (P + Q) * X * P := by rw [hPQ, one_mul]
      _ = P * X * P + Q * X * P := by rw [add_mul, add_mul]
      _ = P * X * P := by rw [hUT, add_zero]
  have hQX : Q * X = Q * X * Q := by
    calc Q * X = Q * X * (P + Q) := by rw [hPQ, mul_one]
      _ = Q * X * P + Q * X * Q := by rw [mul_add]
      _ = Q * X * Q := by rw [hUT, zero_add]
  have hXQ : X * Q = P * X * Q + Q * X * Q := by
    calc X * Q = (P + Q) * X * Q := by rw [hPQ, one_mul]
      _ = P * X * Q + Q * X * Q := by rw [add_mul, add_mul]
  have hPX : P * X = P * X * P + P * X * Q := by
    calc P * X = P * X * (P + Q) := by rw [hPQ, mul_one]
      _ = P * X * P + P * X * Q := by rw [mul_add]
  set R : E →L[ℂ] E := RP * P + RQ * Q + RP * P * X * Q * RQ
  have h1 : (Z - X) * (RP * P) = P := by
    have hp0 : Z * P - P * X * P = (Z - P * X * P) * P := by
      rw [sub_mul, mul_assoc (P * X) P P, hPP]
    calc (Z - X) * (RP * P) = (Z - X) * P * RP := by rw [← hRP_P, ← mul_assoc]
      _ = (Z * P - X * P) * RP := by rw [sub_mul]
      _ = (Z * P - P * X * P) * RP := by rw [hXP]
      _ = (Z - P * X * P) * P * RP := by rw [hp0]
      _ = (Z - P * X * P) * RP * P := by rw [mul_assoc, hRP_P, ← mul_assoc]
      _ = P := by rw [hRP_r, one_mul]
  have h2 : (Z - X) * (RQ * Q) = Q - P * X * Q * RQ := by
    have hq2 : Z * Q - (P * X * Q + Q * X * Q) = (Z - Q * X * Q) * Q - P * X * Q := by
      rw [sub_mul, mul_assoc (Q * X) Q Q, hQQ]; abel
    calc (Z - X) * (RQ * Q) = (Z - X) * Q * RQ := by rw [← hRQ_Q, ← mul_assoc]
      _ = (Z * Q - X * Q) * RQ := by rw [sub_mul]
      _ = (Z * Q - (P * X * Q + Q * X * Q)) * RQ := congrArg (· * RQ) (congrArg (Z * Q - ·) hXQ)
      _ = ((Z - Q * X * Q) * Q - P * X * Q) * RQ := by rw [hq2]
      _ = (Z - Q * X * Q) * RQ * Q - P * X * Q * RQ := by
          rw [sub_mul, mul_assoc, hRQ_Q, ← mul_assoc]
      _ = Q - P * X * Q * RQ := by rw [hRQ_r, one_mul]
  have h3 : (Z - X) * (RP * P * X * Q * RQ) = P * X * Q * RQ := by
    calc (Z - X) * (RP * P * X * Q * RQ) = ((Z - X) * (RP * P)) * (X * Q * RQ) := by
          simp only [mul_assoc]
      _ = P * (X * Q * RQ) := by rw [h1]
      _ = P * X * Q * RQ := by simp only [mul_assoc]
  have hright : (Z - X) * R = 1 := by
    simp only [R, mul_add, h1, h2, h3]
    calc P + (Q - P * X * Q * RQ) + P * X * Q * RQ = P + Q := by abel
      _ = 1 := hPQ
  have h4 : (RQ * Q) * (Z - X) = Q := by
    have hq1 : Q * Z - Q * X * Q = Q * (Z - Q * X * Q) := by
      rw [mul_sub, ← mul_assoc Q (Q * X), ← mul_assoc Q Q, hQQ]
    calc (RQ * Q) * (Z - X) = RQ * (Q * (Z - X)) := by rw [mul_assoc]
      _ = RQ * (Q * Z - Q * X) := by rw [mul_sub]
      _ = RQ * (Q * Z - Q * X * Q) := congrArg (RQ * ·) (congrArg (Q * Z - ·) hQX)
      _ = RQ * (Q * (Z - Q * X * Q)) := by rw [hq1]
      _ = RQ * ((Z - Q * X * Q) * Q) := by rw [← hQcomm]
      _ = (RQ * (Z - Q * X * Q)) * Q := by rw [← mul_assoc]
      _ = Q := by rw [hRQ_l, one_mul]
  have h5 : (RP * P) * (Z - X) = P - RP * P * X * Q := by
    have hp1 : P * Z - (P * X * P + P * X * Q) = P * (Z - P * X * P) - P * X * Q := by
      rw [mul_sub, ← mul_assoc P (P * X), ← mul_assoc P P, hPP]; abel
    calc (RP * P) * (Z - X) = RP * (P * (Z - X)) := by rw [mul_assoc]
      _ = RP * (P * Z - P * X) := by rw [mul_sub]
      _ = RP * (P * Z - (P * X * P + P * X * Q)) := congrArg (RP * ·) (congrArg (P * Z - ·) hPX)
      _ = RP * (P * (Z - P * X * P) - P * X * Q) := by rw [hp1]
      _ = RP * ((Z - P * X * P) * P) - RP * (P * X * Q) := by rw [mul_sub, ← hPcomm]
      _ = (RP * (Z - P * X * P)) * P - RP * P * X * Q := by simp only [mul_assoc]
      _ = P - RP * P * X * Q := by rw [hRP_l, one_mul]
  have h6 : (RP * P * X * Q * RQ) * (Z - X) = RP * P * X * Q := by
    calc (RP * P * X * Q * RQ) * (Z - X) = (RP * P * X) * (Q * RQ * (Z - X)) := by
          simp only [mul_assoc]
      _ = (RP * P * X) * ((RQ * Q) * (Z - X)) := by rw [hRQ_Q]
      _ = (RP * P * X) * Q := by rw [h4]
      _ = RP * P * X * Q := by simp only [mul_assoc]
  have hleft : R * (Z - X) = 1 := by
    simp only [R, add_mul, h4, h5, h6]
    calc P - RP * P * X * Q + Q + RP * P * X * Q = P + Q := by abel
      _ = 1 := hPQ
  exact ⟨⟨Z - X, R, hright, hleft⟩, rfl⟩

/-! ### Single-block quasinilpotence, high-potential norm bound, and transfinite induction -/

lemma spectralRadius_diag_eq_zero (d : WFBaseData) (hd : d.GoodBase) (p : ℕ) :
    spectralRadius ℂ (d.diag p) = 0 :=
  DistG2.spectralRadius_diagOp_eq_zero_aux (d.κ p) ((d.β p : ℂ) • d.B p) fun h =>
    DistG2.spectralRadius_smul_eq_zero (good_inf d hd h).2.2.1 _

lemma compOp_singleton_eq (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1)
    (hd : d.GoodBase) (p : ℕ) :
    compOp d hB {p} = lpIncl d.κ p ∘L d.diag p ∘L lpProj d.κ p := by
  classical
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun q => ?_)
  change lpProjOn d.κ {p} (d.op hB (lpProjOn d.κ {p} x)) q =
    lpIncl d.κ p (d.diag p (x p)) q
  by_cases hqp : q = p
  · subst hqp
    rw [CountOp.lpProjOn_apply_mem d.κ (Set.mem_singleton q), CountOp.lpIncl_apply_self,
      op_apply d hB hd, CountOp.lpProjOn_apply_mem d.κ (Set.mem_singleton q)]
    have h0 : (∑' r : ℕ, if d.ord.lt q r then d.coup q r (lpProjOn d.κ {q} x r) else 0) = 0 := by
      refine (tsum_congr fun r => ?_).trans tsum_zero
      split_ifs with hlt
      · have hne : r ∉ ({q} : Set ℕ) := fun hr => ord_lt_irrefl d q (hr ▸ hlt)
        rw [CountOp.lpProjOn_apply_notMem d.κ hne, map_zero]
      · rfl
    rw [h0, add_zero]
  · have hqnot : q ∉ ({p} : Set ℕ) := hqp
    rw [CountOp.lpProjOn_apply_notMem d.κ hqnot, CountOp.lpIncl_apply_ne d.κ hqp]

lemma spectralRadius_compOp_singleton (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1)
    (hd : d.GoodBase) (p : ℕ) : spectralRadius ℂ (compOp d hB {p}) = 0 := by
  have hform := compOp_singleton_eq d hB hd p
  have hpow : ∀ k : ℕ, ‖(compOp d hB {p}) ^ (k + 1)‖ ≤ ‖(d.diag p) ^ (k + 1)‖ := by
    intro k
    have heq : (compOp d hB {p}) ^ (k + 1) =
        lpIncl d.κ p ∘L (d.diag p ^ (k + 1)) ∘L lpProj d.κ p := by
      induction k with
      | zero => simpa only [zero_add, pow_one] using hform
      | succ k ih =>
        rw [pow_succ' (compOp d hB {p}) (k + 1), ih, hform, pow_succ' (d.diag p) (k + 1)]
        change (lpIncl d.κ p ∘L d.diag p ∘L lpProj d.κ p) ∘L
            (lpIncl d.κ p ∘L (d.diag p ^ (k + 1)) ∘L lpProj d.κ p) =
          lpIncl d.κ p ∘L (d.diag p ∘L (d.diag p ^ (k + 1))) ∘L lpProj d.κ p
        simp only [ContinuousLinearMap.comp_assoc]
        have hpi : lpProj d.κ p ∘L lpIncl d.κ p = ContinuousLinearMap.id ℂ (BlockSp (d.κ p)) :=
          CountOp.lpProj_lpIncl_self d.κ p
        rw [← ContinuousLinearMap.comp_assoc (lpProj d.κ p) (lpIncl d.κ p), hpi,
          ContinuousLinearMap.id_comp]
    rw [heq]
    calc ‖lpIncl d.κ p ∘L (d.diag p ^ (k + 1)) ∘L lpProj d.κ p‖
        ≤ ‖lpIncl d.κ p‖ * ‖(d.diag p ^ (k + 1)) ∘L lpProj d.κ p‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖lpIncl d.κ p‖ * (‖d.diag p ^ (k + 1)‖ * ‖lpProj d.κ p‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ 1 * (‖d.diag p ^ (k + 1)‖ * 1) :=
          mul_le_mul (CountOp.norm_lpIncl_le d.κ p)
            (mul_le_mul_of_nonneg_left (CountOp.norm_lpProj_le d.κ p)
              (ContinuousLinearMap.opNorm_nonneg _))
            (by positivity) zero_le_one
      _ = ‖d.diag p ^ (k + 1)‖ := by ring
  exact spectralRadius_eq_zero_of_pow_le hpow (spectralRadius_diag_eq_zero d hd p)

lemma norm_diag_le_inv_four_succ (d : WFBaseData) (hd : d.GoodBase) {n p : ℕ} (hp : n ≤ p) :
    ‖d.diag p‖ ≤ ((4 : ℝ)⁻¹) ^ (n + 1) := by
  by_cases hκ : d.κ p = true
  · have h1 := (good_diag_decay d hd hκ (e := 1) le_rfl).1
    rw [pow_one, mul_one] at h1
    have hdiag : ‖d.diag p‖ = ‖(d.β p : ℂ) • d.B p‖ := by
      unfold WFBaseData.diag
      generalize d.κ p = b at hκ ⊢
      subst hκ; rfl
    rw [hdiag]
    exact h1.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hp))
  · have hκf : d.κ p = false := Bool.eq_false_iff.mpr hκ
    have h0 : d.diag p = 0 := by
      unfold WFBaseData.diag
      generalize d.κ p = b at hκf ⊢
      subst hκf; rfl
    rw [h0, norm_zero]; positivity

/-- If every block in `R` has index `≥ n`, then `‖compOp d hB R‖ ≤ 4^{-n}`. -/
lemma norm_compOp_le_of_ge (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    {R : Set ℕ} {n : ℕ} (hR : ∀ p ∈ R, n ≤ p) :
    ‖compOp d hB R‖ ≤ ((4 : ℝ)⁻¹) ^ n := by
  set Q := lpProjOn d.κ R
  have hsplit : compOp d hB R =
      Q ∘L lpDiagCLM d.κ d.diag hB ∘L Q + Q ∘L (∑' qp : ℕ × ℕ, offTerm d qp) ∘L Q := by
    rw [compOp, op_eq_diag_add_tsum, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rw [hsplit]
  have hdiag : ‖Q ∘L lpDiagCLM d.κ d.diag hB ∘L Q‖ ≤ ((4 : ℝ)⁻¹) ^ (n + 1) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine CountOp.norm_le_of_coord_le d.κ (by positivity) x _ fun p => ?_
    change ‖Q (lpDiagCLM d.κ d.diag hB (Q x)) p‖ ≤ _
    by_cases hp : p ∈ R
    · rw [CountOp.lpProjOn_apply_mem d.κ hp, CountOp.lpDiagCLM_apply,
        CountOp.lpProjOn_apply_mem d.κ hp]
      exact ((d.diag p).le_opNorm (x p)).trans
        (mul_le_mul_of_nonneg_right (norm_diag_le_inv_four_succ d hd (hR p hp)) (norm_nonneg _))
    · rw [CountOp.lpProjOn_apply_notMem d.κ hp, norm_zero]; positivity
  have hoff : ‖Q ∘L (∑' qp : ℕ × ℕ, offTerm d qp) ∘L Q‖ ≤ (3 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ n := by
    let f : ℕ → ℝ := fun q => ((2 : ℝ)⁻¹) ^ (q + 1)
    let g : ℕ → ℝ := fun p => if n ≤ p then ((4 : ℝ)⁻¹) ^ (p + 1) else 0
    have hg0 : ∀ p, 0 ≤ g p := fun p => by dsimp only [g]; split_ifs <;> positivity
    have hg : Summable g :=
      Summable.of_nonneg_of_le hg0
        (fun p => by dsimp only [g]; split_ifs <;> [exact le_rfl; positivity]) summable_inv_four_succ
    have hprod := summable_prod_mul (f := f) (g := g)
      (fun _ => by positivity) hg0 summable_inv_two_succ hg
    have htsum_le : ∑' qp : ℕ × ℕ, f qp.1 * g qp.2 ≤ (3 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ n := by
      refine hprod.2.trans_eq ?_
      rw [tsum_inv_two_succ, one_mul, tsum_inv_four_ge n]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    change ‖Q ((∑' qp : ℕ × ℕ, offTerm d qp) (Q x))‖ ≤ _
    let ev : (CountSp d.κ →L[ℂ] CountSp d.κ) →L[ℂ] CountSp d.κ :=
      Q.comp (ContinuousLinearMap.apply ℂ (CountSp d.κ) (Q x))
    have hhas : HasSum (fun qp : ℕ × ℕ => Q (offTerm d qp (Q x)))
        (Q ((∑' qp : ℕ × ℕ, offTerm d qp) (Q x))) :=
      (summable_offTerm d hd).hasSum.mapL ev
    have hterm : ∀ qp : ℕ × ℕ, ‖Q (offTerm d qp (Q x))‖ ≤ (f qp.1 * g qp.2) * ‖x‖ := by
      intro qp
      by_cases hpR : qp.2 ∈ R
      · have hnp : n ≤ qp.2 := hR qp.2 hpR
        calc ‖Q (offTerm d qp (Q x))‖
            ≤ ‖offTerm d qp (Q x)‖ := CountOp.norm_lpProjOn_apply_le d.κ R _
          _ ≤ ‖offTerm d qp‖ * ‖Q x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (((2 : ℝ)⁻¹) ^ (qp.1 + 1) * ((4 : ℝ)⁻¹) ^ (qp.2 + 1)) * ‖x‖ :=
              mul_le_mul (norm_offTerm_le d hd qp) (CountOp.norm_lpProjOn_apply_le d.κ R x)
                (norm_nonneg _) (by positivity)
          _ = (f qp.1 * g qp.2) * ‖x‖ := by simp [f, g, hnp]
      · have h0 : offTerm d qp (Q x) = 0 := by
          classical
          unfold offTerm
          split_ifs
          · change lpIncl d.κ qp.1 (d.coup qp.1 qp.2 (Q x qp.2)) = 0
            rw [CountOp.lpProjOn_apply_notMem d.κ hpR, map_zero, map_zero]
          · rfl
        rw [h0, map_zero, norm_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (hg0 qp.2)) (norm_nonneg _)
    have hbound : ‖Q ((∑' qp : ℕ × ℕ, offTerm d qp) (Q x))‖ ≤
        (∑' qp : ℕ × ℕ, f qp.1 * g qp.2) * ‖x‖ := by
      rw [← hhas.tsum_eq, ← tsum_mul_right]
      exact tsum_of_norm_bounded (hprod.1.mul_right ‖x‖).hasSum hterm
    exact hbound.trans (mul_le_mul_of_nonneg_right htsum_le (norm_nonneg _))
  calc ‖Q ∘L lpDiagCLM d.κ d.diag hB ∘L Q + Q ∘L (∑' qp : ℕ × ℕ, offTerm d qp) ∘L Q‖
      ≤ ‖Q ∘L lpDiagCLM d.κ d.diag hB ∘L Q‖ + ‖Q ∘L (∑' qp : ℕ × ℕ, offTerm d qp) ∘L Q‖ :=
        norm_add_le _ _
    _ ≤ ((4 : ℝ)⁻¹) ^ (n + 1) + (3 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ n := add_le_add hdiag hoff
    _ ≤ ((4 : ℝ)⁻¹) ^ n := by
        rw [pow_succ]
        have hpos : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ n := by positivity
        linarith

/-- Resolvent split along a `d.ord`-lower subset `D ⊆ I`. -/
lemma qn_of_lower_split (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    {D I : Set ℕ} (hD : @IsLowerSet ℕ d.ord.toLE D) (hDI : D ⊆ I)
    {z : ℂ} (huD : IsUnit (algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z - compOp d hB D))
    (huR : IsUnit (algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z - compOp d hB (I \ D))) :
    IsUnit (algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z - compOp d hB I) := by
  set P := lpProjOn d.κ D
  set Q := lpProjOn d.κ Dᶜ
  have hPQ : P + Q = 1 := by
    ext x q
    exact congrArg (fun y : CountSp d.κ => y q) (CountOp.lpProjOn_add_compl d.κ D x)
  have hPP : P * P = P := CountOp.lpProjOn_idem d.κ D
  have hQQ : Q * Q = Q := CountOp.lpProjOn_idem d.κ Dᶜ
  have hQP0 : Q * P = 0 := CountOp.lpProjOn_disjoint_comp d.κ disjoint_compl_left
  have hP_I : P * lpProjOn d.κ I = P := by
    ext x q
    change lpProjOn d.κ D (lpProjOn d.κ I x) q = lpProjOn d.κ D x q
    rw [CountOp.lpProjOn_lpProjOn_apply, Set.inter_eq_left.mpr hDI]
  have hI_P : lpProjOn d.κ I * P = P := by
    ext x q
    change lpProjOn d.κ I (lpProjOn d.κ D x) q = lpProjOn d.κ D x q
    rw [CountOp.lpProjOn_lpProjOn_apply, Set.inter_eq_right.mpr hDI]
  have hQ_I : Q * lpProjOn d.κ I = lpProjOn d.κ (I \ D) := by
    ext x q
    change lpProjOn d.κ Dᶜ (lpProjOn d.κ I x) q = lpProjOn d.κ (I \ D) x q
    rw [CountOp.lpProjOn_lpProjOn_apply, Set.sdiff_eq, Set.inter_comm]
  have hI_Q : lpProjOn d.κ I * Q = lpProjOn d.κ (I \ D) := by
    ext x q
    change lpProjOn d.κ I (lpProjOn d.κ Dᶜ x) q = lpProjOn d.κ (I \ D) x q
    rw [CountOp.lpProjOn_lpProjOn_apply, Set.sdiff_eq]
  have hTP : d.op hB * P = compOp d hB D :=
    (op_comp_lpProjOn_of_isLowerSet d hB hd hD).symm
  have hUT : Q * compOp d hB I * P = 0 := by
    have h1 : compOp d hB I * P = compOp d hB D := by
      calc (lpProjOn d.κ I * d.op hB * lpProjOn d.κ I) * P
          = lpProjOn d.κ I * d.op hB * (lpProjOn d.κ I * P) := by simp only [mul_assoc]
        _ = lpProjOn d.κ I * (d.op hB * P) := by rw [hI_P, mul_assoc]
        _ = lpProjOn d.κ I * (P * d.op hB * P) := by rw [hTP]; rfl
        _ = (lpProjOn d.κ I * P) * d.op hB * P := by simp only [mul_assoc]
        _ = P * d.op hB * P := by rw [hI_P]
    rw [mul_assoc, h1]
    change Q * (P * d.op hB * P) = 0
    rw [← mul_assoc, ← mul_assoc, hQP0, zero_mul, zero_mul]
  have hPXP : P * compOp d hB I * P = compOp d hB D := by
    change P * (lpProjOn d.κ I * d.op hB * lpProjOn d.κ I) * P = P * d.op hB * P
    rw [← mul_assoc, ← mul_assoc, hP_I, mul_assoc, mul_assoc, hI_P, ← mul_assoc]
  have hQXQ : Q * compOp d hB I * Q = compOp d hB (I \ D) := by
    change Q * (lpProjOn d.κ I * d.op hB * lpProjOn d.κ I) * Q =
      lpProjOn d.κ (I \ D) * d.op hB * lpProjOn d.κ (I \ D)
    rw [← mul_assoc, ← mul_assoc, hQ_I, mul_assoc, mul_assoc, hI_Q, ← mul_assoc]
  exact isUnit_sub_of_split hPQ hPP hQQ hUT (hPXP.symm ▸ huD) (hQXQ.symm ▸ huR)

/-- Successor step of transfinite induction: adding one maximal block `p` preserves quasinilpotence. -/
lemma qn_insert (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    {I : Set ℕ} {p : ℕ} (hI : @IsLowerSet ℕ d.ord.toLE I) (hpI : p ∉ I)
    (hqn : spectralRadius ℂ (compOp d hB I) = 0) :
    spectralRadius ℂ (compOp d hB (insert p I)) = 0 := by
  refine DistG2.spectralRadius_eq_zero_of_spectrum fun z hz => ?_
  by_contra hz0
  have hdiff : insert p I \ I = {p} := by
    ext q
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hqI, hqnot⟩
      · rfl
      · exact (hqnot hqI).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hpI⟩
  have huI := isUnit_sub_of_spectralRadius_zero hqn hz0
  have huP : IsUnit (algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z - compOp d hB (insert p I \ I)) := by
    rw [hdiff]
    exact isUnit_sub_of_spectralRadius_zero (spectralRadius_compOp_singleton d hB hd p) hz0
  exact spectrum.mem_iff.1 hz (qn_of_lower_split d hB hd hI (Set.subset_insert p I) huI huP)

/-- Every nonempty finite set of naturals has a maximum with respect to a linear order `wo`. -/
lemma exists_wo_max (wo : LinearOrder ℕ) {s : Finset ℕ} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ a ∈ s, wo.le a m := by
  let _ : LinearOrder ℕ := wo
  exact ⟨s.max' hs, Finset.max'_mem s hs, fun a ha => Finset.le_max' s a ha⟩

/-- Limit step of transfinite induction: if `I` is a `wo`-initial segment with no `wo`-maximum and
every strict initial segment `{q | wo.lt q p}` (`p ∈ I`) is quasinilpotent, then `compOp d hB I` is
quasinilpotent. -/
lemma qn_limit (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    {I : Set ℕ} (hI : ∀ a b, b ∈ I → d.wo.lt a b → a ∈ I)
    (hnomax : ∀ a ∈ I, ∃ b ∈ I, d.wo.lt a b)
    (hprev : ∀ p ∈ I, spectralRadius ℂ (compOp d hB {q | d.wo.lt q p}) = 0) :
    spectralRadius ℂ (compOp d hB I) = 0 := by
  classical
  refine DistG2.spectralRadius_eq_zero_of_spectrum fun z hz => ?_
  by_contra hz0
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have htend : Tendsto (fun n : ℕ => ((4 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hzpos)).exists
  let X : Finset ℕ := (Finset.range n).filter (· ∈ I)
  let D : Set ℕ := {q | ∃ p ∈ X, d.ord.le q p}
  have hDI : D ⊆ I := by
    rintro q ⟨p, hpX, hqp⟩
    have hpI : p ∈ I := (Finset.mem_filter.mp hpX).2
    rcases ord_eq_or_lt d hqp with rfl | hlt
    · exact hpI
    · exact hI q p hpI (good_wo_lt d hd hlt)
  have hD_lower : @IsLowerSet ℕ d.ord.toLE D := by
    rintro a b hab ⟨p, hpX, hap⟩
    exact ⟨p, hpX, d.ord.le_trans b a p hab hap⟩
  have hD_qn : spectralRadius ℂ (compOp d hB D) = 0 := by
    by_cases hXne : X.Nonempty
    · obtain ⟨m, hmX, hmmax⟩ := exists_wo_max d.wo hXne
      have hmI : m ∈ I := (Finset.mem_filter.mp hmX).2
      obtain ⟨m', hm'I, hmm'⟩ := hnomax m hmI
      have hsub : D ⊆ {q | d.wo.lt q m'} := by
        rintro q ⟨p, hpX, hqp⟩
        exact wo_lt_of_le_of_lt d (d.wo.le_trans _ _ _ (good_wo_le d hd hqp) (hmmax p hpX)) hmm'
      have hlt_lower : @IsLowerSet ℕ d.ord.toLE {q | d.wo.lt q m'} := by
        intro a b hab ha
        exact wo_lt_of_le_of_lt d (good_wo_le d hd hab) ha
      refine spectralRadius_eq_zero_of_pow_le (fun k => ?_) (hprev m' hm'I)
      rw [compOp_pow_of_subset_lower d hB hd hD_lower hlt_lower hsub k]
      have hnorm := ContinuousLinearMap.opNorm_comp_le ((compOp d hB {q | d.wo.lt q m'}) ^ (k + 1))
        (lpProjOn d.κ D)
      exact hnorm.trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (CountOp.norm_lpProjOn_le d.κ D)
          (ContinuousLinearMap.opNorm_nonneg _))
    · have hDempty : D = ∅ := by
        ext q
        simp only [D, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨p, hpX, _⟩
        rw [Finset.not_nonempty_iff_eq_empty.mp hXne] at hpX
        exact Finset.notMem_empty p hpX
      rw [hDempty, compOp_empty]
      exact spectrum.spectralRadius_zero
  have hR_ge : ∀ p ∈ I \ D, n ≤ p := by
    rintro p ⟨hpI, hpD⟩
    by_contra hlt
    exact hpD ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpI⟩, d.ord.le_refl p⟩
  have hR_lt : ‖compOp d hB (I \ D)‖ < ‖z‖ := (norm_compOp_le_of_ge d hB hd hR_ge).trans_lt hn
  have huR : IsUnit (algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z - compOp d hB (I \ D)) := by
    have hsmall : ‖z⁻¹ • compOp d hB (I \ D)‖ < 1 := by
      rw [norm_smul, norm_inv]
      exact (inv_mul_lt_one₀ hzpos).2 hR_lt
    have h1 : IsUnit (1 - z⁻¹ • compOp d hB (I \ D)) := IsUnit.one_sub_of_norm_lt_one hsmall
    have huz : IsUnit (algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z) :=
      (Ne.isUnit hz0).map (algebraMap ℂ _)
    have heq : algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z - compOp d hB (I \ D) =
        algebraMap ℂ (CountSp d.κ →L[ℂ] CountSp d.κ) z * (1 - z⁻¹ • compOp d hB (I \ D)) := by
      ext x q
      change (z • x - compOp d hB (I \ D) x) q = (z • (x - z⁻¹ • compOp d hB (I \ D) x)) q
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
    rw [heq]
    exact huz.mul h1
  exact spectrum.mem_iff.1 hz
    (qn_of_lower_split d hB hd hD_lower hDI (isUnit_sub_of_spectralRadius_zero hD_qn hz0) huR)

lemma qn_ltSeg (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase) :
    ∀ p : ℕ, spectralRadius ℂ (compOp d hB {q | d.wo.lt q p}) = 0 := by
  intro p
  induction p using (good_wf d hd).induction with
  | h p ih =>
    by_cases hmax : ∃ m, d.wo.lt m p ∧ ∀ a, d.wo.lt a p → d.wo.le a m
    · rcases hmax with ⟨m, hmp, hmmax⟩
      have heq : {q | d.wo.lt q p} = insert m {q | d.wo.lt q m} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · intro hqp
          exact wo_eq_or_lt d (hmmax q hqp)
        · rintro (rfl | hqm)
          · exact hmp
          · exact wo_lt_trans d hqm hmp
      rw [heq]
      have hlower : @IsLowerSet ℕ d.ord.toLE {q | d.wo.lt q m} := fun a b hab ha =>
        wo_lt_of_le_of_lt d (good_wo_le d hd hab) ha
      exact qn_insert d hB hd hlower (wo_lt_irrefl d m) (ih m hmp)
    · refine qn_limit d hB hd
        (fun a b hb hab => wo_lt_trans d hab hb)
        (fun a ha => ?_)
        (fun q hq => ih q hq)
      by_contra hnone
      apply hmax
      refine ⟨a, ha, fun c hc => ?_⟩
      by_contra hnotle
      exact hnone ⟨c, hc, wo_lt_of_not_le d hnotle⟩

end WFQnProof

/-- **Lemma 11.3** (`lem:wfqn`): `WFBaseData.op` is quasinilpotent under `GoodBase`. -/
theorem wf_qn : stmt_wf_qn := by
  intro d hB hd
  rw [← WFQnProof.compOp_univ d hB]
  by_cases hmax : ∃ m : ℕ, ∀ a : ℕ, d.wo.le a m
  · rcases hmax with ⟨m, hmmax⟩
    have heq : (Set.univ : Set ℕ) = insert m {q | d.wo.lt q m} := by
      ext q
      simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_ofPred_eq, true_iff]
      exact WFQnProof.wo_eq_or_lt d (hmmax q)
    rw [heq]
    have hlower : @IsLowerSet ℕ d.ord.toLE {q | d.wo.lt q m} := fun a b hab ha =>
      WFQnProof.wo_lt_of_le_of_lt d (WFQnProof.good_wo_le d hd hab) ha
    exact WFQnProof.qn_insert d hB hd hlower (WFQnProof.wo_lt_irrefl d m)
      (WFQnProof.qn_ltSeg d hB hd m)
  · refine WFQnProof.qn_limit d hB hd
      (fun _ _ _ _ => Set.mem_univ _)
      (fun a _ => ?_)
      (fun p _ => WFQnProof.qn_ltSeg d hB hd p)
    by_contra hnone
    apply hmax
    refine ⟨a, fun c => ?_⟩
    by_contra hnotle
    exact hnone ⟨c, Set.mem_univ c, WFQnProof.wo_lt_of_not_le d hnotle⟩

end ISP
