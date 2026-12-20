import ISP.WFPathBounds
import ISP.WFQn

/-!
# Lemma 11.4 (`ISP.wf_path`): path expansion and `≻ i` tail norm bound on `CountSp d.κ`

For a convex set `V ⊆ ℕ`, compressed operator `T_V = P_V T P_V`, infinite block `i ∈ V`,
threshold `s_i = 12 (i + 1)²`, and `x ∈ H_V`:
* `(T_V^m x)_i = A_i^m x_i + ∑_{s=1}^m γ_s(x) A_i^{m-s} u_i` with `γ_s(x)` independent of `m`,
  `‖γ_s(x)‖ ≤ c_i (s + 1)^{s+1} ζ^{(i)}_s ‖x‖` for `s ≥ s_i`, and `‖γ_s(x)‖ ≤ c_{i,s} ‖x‖` for
  `1 ≤ s < s_i`;
* for `m ≥ s_i`, `‖P_{≻ i} (T_V^m x)‖ ≤ c_i (m + 1)^{m+2} ζ^{(i)}_m ‖x‖`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFPathProof

open WFQnProof

/-! ### Path scalar functional `pathScalar` and total coefficient `γTotal` -/

/-- Scalar contribution of a single `(L + 1)`-coupling path `a : Fin (L + 2) → ℕ` ending at `i`. -/
noncomputable def pathScalar (d : WFBaseData) (hd : d.GoodBase) (V : Set ℕ)
    (i : ℕ) (hi : d.κ i = true) (L : ℕ) (e' : Fin (L + 1) → ℕ)
    (a : Fin (L + 2) → ℕ) (x : CountSp d.κ) : ℂ := by
  classical
  exact if h : a (Fin.last (L + 1)) = i ∧ i ∈ V ∧ a (Fin.castSucc (Fin.last L)) ∈ V ∧
      d.ord.lt i (a (Fin.castSucc (Fin.last L))) then
    coupFun d hd h.2.2.2 hi
      (pathWordOp d V L e' (fun r => a r.castSucc) x (a (Fin.castSucc (Fin.last L))))
  else 0

lemma blockAsEll2_pathWordOp_eq_pathScalar (d : WFBaseData) (hd : d.GoodBase) (V : Set ℕ)
    {i L e_last : ℕ} (hi : d.κ i = true) (e' : Fin (L + 1) → ℕ)
    (a : Fin (L + 2) → ℕ) (x : CountSp d.κ) :
    blockAsEll2 (d.κ i) (pathWordOp d V (L + 1) (Fin.snoc e' e_last) a x i) =
      pathScalar d hd V i hi L e' a x • (((d.β i : ℂ) • d.B i) ^ e_last) (d.u i) := by
  classical
  unfold pathScalar
  by_cases hai : a (Fin.last (L + 1)) = i
  · by_cases hcond : i ∈ V ∧ a (Fin.castSucc (Fin.last L)) ∈ V ∧
        d.ord.lt i (a (Fin.castSucc (Fin.last L)))
    · have hfull : a (Fin.last (L + 1)) = i ∧ i ∈ V ∧ a (Fin.castSucc (Fin.last L)) ∈ V ∧
          d.ord.lt i (a (Fin.castSucc (Fin.last L))) := ⟨hai, hcond⟩
      rw [dite_eq_left hfull]
      have hcond' : a (Fin.last (L + 1)) ∈ V ∧ a (Fin.castSucc (Fin.last L)) ∈ V ∧
          d.ord.lt (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L))) := by
        rwa [hai]
      conv_lhs => unfold pathWordOp
      rw [ite_eq_left hcond']
      have hcs : (fun r : Fin (L + 1) => (Fin.snoc e' e_last : Fin (L + 2) → ℕ) r.castSucc) = e' :=
        funext fun r => by simp
      have hlast : (Fin.snoc e' e_last : Fin (L + 2) → ℕ) (Fin.last (L + 1)) = e_last := by simp
      rw [hcs, hlast]
      have heval : ((lpIncl d.κ (a (Fin.last (L + 1))) ∘L
          (d.diag (a (Fin.last (L + 1))) ^ e_last) ∘L
          d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L))) ∘L
          lpProj d.κ (a (Fin.castSucc (Fin.last L)))) ∘L
          pathWordOp d V L e' (fun r => a r.castSucc)) x i =
          (d.diag i ^ e_last) (d.coup i (a (Fin.castSucc (Fin.last L)))
            (pathWordOp d V L e' (fun r => a r.castSucc) x (a (Fin.castSucc (Fin.last L))))) := by
        generalize hq : a (Fin.last (L + 1)) = q at hai ⊢
        subst hai
        exact CountOp.lpIncl_apply_self d.κ q _
      rw [heval, WFBaseData.diag, blockAsEll2_diagOp_pow (d.κ i) hi,
        blockAsEll2_coup_eq_smul d hd hcond.2.2 hi, map_smul]
    · have hnot : ¬ (a (Fin.last (L + 1)) = i ∧ i ∈ V ∧ a (Fin.castSucc (Fin.last L)) ∈ V ∧
          d.ord.lt i (a (Fin.castSucc (Fin.last L)))) := fun h => hcond h.2
      rw [dite_eq_right hnot, zero_smul]
      have hnot' : ¬ (a (Fin.last (L + 1)) ∈ V ∧ a (Fin.castSucc (Fin.last L)) ∈ V ∧
          d.ord.lt (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L)))) := by
        rwa [hai]
      conv_lhs => unfold pathWordOp
      rw [ite_eq_right hnot']
      change blockAsEll2 (d.κ i) 0 = 0
      rw [← blockAsEll2CLM_apply, map_zero]
  · have hnot : ¬ (a (Fin.last (L + 1)) = i ∧ i ∈ V ∧ a (Fin.castSucc (Fin.last L)) ∈ V ∧
        d.ord.lt i (a (Fin.castSucc (Fin.last L)))) := fun h => hai h.1
    rw [dite_eq_right hnot, zero_smul, pathWordOp_coord_ne d V (L + 1) _ a x (Ne.symm hai),
      ← blockAsEll2CLM_apply, map_zero]

lemma norm_pathScalar_mul_u (d : WFBaseData) (hd : d.GoodBase) (V : Set ℕ)
    {i L : ℕ} (hi : d.κ i = true) (e' : Fin (L + 1) → ℕ)
    (a : Fin (L + 2) → ℕ) (x : CountSp d.κ) :
    ‖pathScalar d hd V i hi L e' a x‖ * ‖d.u i‖ ≤
      ‖pathWordOp d V (L + 1) (Fin.snoc e' 0) a x‖ := by
  classical
  unfold pathScalar
  split_ifs with h
  · rcases h with ⟨hai, hiV, hpV, hlt⟩
    have hcond' : a (Fin.last (L + 1)) ∈ V ∧ a (Fin.castSucc (Fin.last L)) ∈ V ∧
        d.ord.lt (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L))) := by
      rw [hai]; exact ⟨hiV, hpV, hlt⟩
    conv_rhs => unfold pathWordOp
    rw [ite_eq_left hcond']
    have hcs : (fun r : Fin (L + 1) => (Fin.snoc e' 0 : Fin (L + 2) → ℕ) r.castSucc) = e' :=
      funext fun r => by simp
    have hlast : (Fin.snoc e' 0 : Fin (L + 2) → ℕ) (Fin.last (L + 1)) = 0 := by simp
    rw [hcs, hlast, pow_zero]
    have hnorm : ‖((lpIncl d.κ (a (Fin.last (L + 1))) ∘L
        (1 : BlockSp (d.κ (a (Fin.last (L + 1)))) →L[ℂ] BlockSp (d.κ (a (Fin.last (L + 1))))) ∘L
        d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L))) ∘L
        lpProj d.κ (a (Fin.castSucc (Fin.last L)))) ∘L
        pathWordOp d V L e' (fun r => a r.castSucc)) x‖ =
        ‖d.coup i (a (Fin.castSucc (Fin.last L)))
          (pathWordOp d V L e' (fun r => a r.castSucc) x (a (Fin.castSucc (Fin.last L))))‖ := by
      generalize hq : a (Fin.last (L + 1)) = q at hai ⊢
      subst hai
      change ‖lpIncl d.κ q (d.coup q (a (Fin.castSucc (Fin.last L)))
        (pathWordOp d V L e' (fun r => a r.castSucc) x (a (Fin.castSucc (Fin.last L)))))‖ = _
      exact CountOp.norm_lpIncl d.κ q _
    rw [hnorm, norm_coupFun_mul_u d hd hlt hi]
  · rw [norm_zero, zero_mul]; exact norm_nonneg _

lemma norm_pathScalar_le_uncond (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (V : Set ℕ) {i L : ℕ} (hi : d.κ i = true) (e' : Fin (L + 1) → ℕ)
    (a : Fin (L + 2) → ℕ) (x : CountSp d.κ) :
    ‖pathScalar d hd V i hi L e' a x‖ ≤ (1 / ‖d.u i‖) * coupWeight (L + 1) a * ‖x‖ := by
  have hu : 0 < ‖d.u i‖ :=
    norm_pos_iff.mpr (u_ne_zero_of_tvProps (good_inf d hd hi).2.2.2.1)
  have h1 := norm_pathScalar_mul_u d hd V hi e' a x
  have h2 : ‖pathWordOp d V (L + 1) (Fin.snoc e' 0) a x‖ ≤ coupWeight (L + 1) a * ‖x‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_pathWordOp_le_coupWeight d hB hd V (L + 1) _ a)
        (norm_nonneg _))
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hu]
  exact h1.trans h2

lemma summable_pathScalar (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (V : Set ℕ) {i L : ℕ} (hi : d.κ i = true) (e' : Fin (L + 1) → ℕ) (x : CountSp d.κ) :
    Summable (fun a : Fin (L + 2) → ℕ => pathScalar d hd V i hi L e' a x) := by
  have hdom : Summable fun a : Fin (L + 2) → ℕ => (1 / ‖d.u i‖) * coupWeight (L + 1) a * ‖x‖ :=
    (((summable_coupWeight L).1.mul_left (1 / ‖d.u i‖)).mul_right ‖x‖)
  exact Summable.of_norm_bounded hdom fun a => norm_pathScalar_le_uncond d hB hd V hi e' a x

lemma norm_tsum_pathScalar_le_uncond (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (V : Set ℕ) {i L : ℕ} (hi : d.κ i = true) (e' : Fin (L + 1) → ℕ) (x : CountSp d.κ) :
    ‖∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L e' a x‖ ≤ (1 / ‖d.u i‖) * ‖x‖ := by
  have hsum := summable_pathScalar d hB hd V hi e' x
  have hdom : Summable fun a : Fin (L + 2) → ℕ => (1 / ‖d.u i‖) * coupWeight (L + 1) a * ‖x‖ :=
    ((summable_coupWeight L).1.mul_left (1 / ‖d.u i‖)).mul_right ‖x‖
  calc ‖∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L e' a x‖
      ≤ ∑' a : Fin (L + 2) → ℕ, ‖pathScalar d hd V i hi L e' a x‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' a : Fin (L + 2) → ℕ, (1 / ‖d.u i‖) * coupWeight (L + 1) a * ‖x‖ :=
        hsum.norm.tsum_le_tsum (fun a => norm_pathScalar_le_uncond d hB hd V hi e' a x) hdom
    _ = (1 / ‖d.u i‖) * (∑' a : Fin (L + 2) → ℕ, coupWeight (L + 1) a) * ‖x‖ := by
        rw [tsum_mul_right, tsum_mul_left]
    _ ≤ (1 / ‖d.u i‖) * 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (summable_coupWeight L).2 (by positivity)) (norm_nonneg _)
    _ = (1 / ‖d.u i‖) * ‖x‖ := by ring

lemma norm_tsum_pathScalar_le_zeta (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (V : Set ℕ) {i L s : ℕ} (hi : d.κ i = true) (hs : 12 * (i + 1) ^ 2 ≤ s)
    {e' : Fin (L + 1) → ℕ} (hsum_e : (∑ r : Fin (L + 1), e' r) + (L + 1) = s) (x : CountSp d.κ) :
    ‖∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L e' a x‖ ≤
      (1 / ‖d.u i‖) * d.ζ i s * ‖x‖ := by
  have hu : 0 < ‖d.u i‖ :=
    norm_pos_iff.mpr (u_ne_zero_of_tvProps (good_inf d hd hi).2.2.2.1)
  have hζpos : 0 < d.ζ i s := (good_zeta d hd hi).2 s
  have hpt : ∀ a : Fin (L + 2) → ℕ,
      ‖pathScalar d hd V i hi L e' a x‖ ≤
        (1 / ‖d.u i‖) * coupWeight (L + 1) a * d.ζ i s * ‖x‖ := by
    intro a
    by_cases hvalid : a (Fin.last (L + 1)) = i ∧ ValidWFPath d V (L + 1) a
    · have hsum' : (∑ r : Fin (L + 2), Fin.snoc e' 0 r) + (L + 1) = s := by
        rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]
        simpa only [Fin.snoc_castSucc] using hsum_e
      have hsrc : ∀ r : Fin (L + 1), d.wo.lt i (a r.castSucc) := fun r => by
        rw [← hvalid.1]
        exact validWFPath_strictAnti_wo d hd hvalid.2 (Fin.castSucc_lt_last r)
      have hgt : ∀ r : Fin (L + 2), 1 ≤ (Fin.snoc e' 0 : Fin (L + 2) → ℕ) r → d.wo.lt i (a r) := by
        intro r
        refine Fin.lastCases ?_ (fun j _ => hsrc j) r
        intro hlast
        have h0 : (Fin.snoc e' 0 : Fin (L + 2) → ℕ) (Fin.last (L + 1)) = 0 := by simp
        rw [h0] at hlast
        omega
      have hop := norm_pathWordOp_le_coupWeight_mul_zeta d hB hd V hi (Nat.succ_pos L) hs
        hsum' hsrc hgt
      have h1 := norm_pathScalar_mul_u d hd V hi e' a x
      have h2 : ‖pathWordOp d V (L + 1) (Fin.snoc e' 0) a x‖ ≤
          coupWeight (L + 1) a * d.ζ i s * ‖x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
      have h3 : ‖pathScalar d hd V i hi L e' a x‖ ≤
          coupWeight (L + 1) a * d.ζ i s * ‖x‖ / ‖d.u i‖ :=
        (le_div_iff₀ hu).mpr (h1.trans h2)
      exact h3.trans_eq (by ring)
    · have h0 : pathScalar d hd V i hi L e' a x = 0 := by
        by_cases hai : a (Fin.last (L + 1)) = i
        · have hnv : ¬ ValidWFPath d V (L + 1) a := fun hv => hvalid ⟨hai, hv⟩
          have hmul := norm_pathScalar_mul_u d hd V hi e' a x
          rw [pathWordOp_eq_zero_of_not_valid d V (L + 1) _ a hnv, zero_apply,
            norm_zero] at hmul
          have hle0 : ‖pathScalar d hd V i hi L e' a x‖ ≤ 0 :=
            nonpos_of_mul_nonpos_left hmul hu
          exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
        · classical
          unfold pathScalar
          exact dite_eq_right (fun h => hai h.1)
      rw [h0, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (coupWeight_nonneg _ _)) hζpos.le)
        (norm_nonneg _)
  have hsum := summable_pathScalar d hB hd V hi e' x
  have hdom : Summable fun a : Fin (L + 2) → ℕ =>
      (1 / ‖d.u i‖) * coupWeight (L + 1) a * d.ζ i s * ‖x‖ :=
    (((summable_coupWeight L).1.mul_left (1 / ‖d.u i‖)).mul_right (d.ζ i s)).mul_right ‖x‖
  calc ‖∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L e' a x‖
      ≤ ∑' a : Fin (L + 2) → ℕ, ‖pathScalar d hd V i hi L e' a x‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' a : Fin (L + 2) → ℕ, (1 / ‖d.u i‖) * coupWeight (L + 1) a * d.ζ i s * ‖x‖ :=
        hsum.norm.tsum_le_tsum hpt hdom
    _ = (1 / ‖d.u i‖) * (∑' a : Fin (L + 2) → ℕ, coupWeight (L + 1) a) * d.ζ i s * ‖x‖ := by
        rw [tsum_mul_right, tsum_mul_right, tsum_mul_left]
    _ ≤ (1 / ‖d.u i‖) * 1 * d.ζ i s * ‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (summable_coupWeight L).2 (by positivity)) hζpos.le)
          (norm_nonneg _)
    _ = (1 / ‖d.u i‖) * d.ζ i s * ‖x‖ := by ring

/-- Total `s`-th scalar coefficient `γ_s(x)` (independent of `m`). -/
noncomputable def γTotal (d : WFBaseData) (hd : d.GoodBase) (V : Set ℕ)
    (i : ℕ) (hi : d.κ i = true) (s : ℕ) (x : CountSp d.κ) : ℂ :=
  ∑ L ∈ Finset.range s, ∑ e' ∈ expTuples L (s - (L + 1)),
    ∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L e' a x

lemma card_sum_expTuples_le (s : ℕ) :
    (∑ L ∈ Finset.range s, ((expTuples L (s - (L + 1))).card : ℝ)) ≤ ((s : ℝ) + 1) ^ (s + 1) := by
  calc ∑ L ∈ Finset.range s, ((expTuples L (s - (L + 1))).card : ℝ)
      ≤ ∑ _L ∈ Finset.range s, ((s : ℝ) + 1) ^ s := by
        refine Finset.sum_le_sum fun L hL => ?_
        have hLs : L < s := Finset.mem_range.mp hL
        have h1 : (expTuples L (s - (L + 1))).card ≤ (s + 1) ^ s := by
          calc (expTuples L (s - (L + 1))).card
              ≤ (s - (L + 1) + 1) ^ (L + 1) := card_expTuples_le L (s - (L + 1))
            _ ≤ (s + 1) ^ (L + 1) := Nat.pow_le_pow_left (by omega) _
            _ ≤ (s + 1) ^ s := Nat.pow_le_pow_right (Nat.succ_pos s) hLs
        exact_mod_cast h1
    _ = (s : ℝ) * ((s : ℝ) + 1) ^ s := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((s : ℝ) + 1) * ((s : ℝ) + 1) ^ s :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ((s : ℝ) + 1) ^ (s + 1) := (pow_succ' ((s : ℝ) + 1) s).symm

lemma norm_γTotal_le_uncond (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (V : Set ℕ) {i : ℕ} (hi : d.κ i = true) (s : ℕ) (x : CountSp d.κ) :
    ‖γTotal d hd V i hi s x‖ ≤ ((1 / ‖d.u i‖) * ((s : ℝ) + 1) ^ (s + 1)) * ‖x‖ := by
  unfold γTotal
  calc ‖∑ L ∈ Finset.range s, ∑ e' ∈ expTuples L (s - (L + 1)),
          ∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L e' a x‖
      ≤ ∑ L ∈ Finset.range s, ∑ e' ∈ expTuples L (s - (L + 1)),
          ‖∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L e' a x‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ L ∈ Finset.range s, ((expTuples L (s - (L + 1))).card : ℝ) * ((1 / ‖d.u i‖) * ‖x‖) := by
        refine Finset.sum_le_sum fun L _ => ?_
        calc ∑ e' ∈ expTuples L (s - (L + 1)),
              ‖∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L e' a x‖
            ≤ ∑ _e' ∈ expTuples L (s - (L + 1)), ((1 / ‖d.u i‖) * ‖x‖) :=
              Finset.sum_le_sum fun e' _ => norm_tsum_pathScalar_le_uncond d hB hd V hi e' x
          _ = ((expTuples L (s - (L + 1))).card : ℝ) * ((1 / ‖d.u i‖) * ‖x‖) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∑ L ∈ Finset.range s, ((expTuples L (s - (L + 1))).card : ℝ)) * ((1 / ‖d.u i‖) * ‖x‖) := by
        rw [Finset.sum_mul]
    _ ≤ ((s : ℝ) + 1) ^ (s + 1) * ((1 / ‖d.u i‖) * ‖x‖) :=
        mul_le_mul_of_nonneg_right (card_sum_expTuples_le s) (by positivity)
    _ = ((1 / ‖d.u i‖) * ((s : ℝ) + 1) ^ (s + 1)) * ‖x‖ := by ring

lemma norm_γTotal_le_zeta (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (V : Set ℕ) {i s : ℕ} (hi : d.κ i = true) (hs : 12 * (i + 1) ^ 2 ≤ s) (x : CountSp d.κ) :
    ‖γTotal d hd V i hi s x‖ ≤ (1 / ‖d.u i‖) * ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ‖x‖ := by
  have hζpos : 0 < d.ζ i s := (good_zeta d hd hi).2 s
  unfold γTotal
  calc ‖∑ L ∈ Finset.range s, ∑ e' ∈ expTuples L (s - (L + 1)),
          ∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L e' a x‖
      ≤ ∑ L ∈ Finset.range s, ∑ e' ∈ expTuples L (s - (L + 1)),
          ‖∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L e' a x‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ L ∈ Finset.range s,
          ((expTuples L (s - (L + 1))).card : ℝ) * ((1 / ‖d.u i‖) * d.ζ i s * ‖x‖) := by
        refine Finset.sum_le_sum fun L hL => ?_
        have hLs : L < s := Finset.mem_range.mp hL
        calc ∑ e' ∈ expTuples L (s - (L + 1)),
              ‖∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L e' a x‖
            ≤ ∑ _e' ∈ expTuples L (s - (L + 1)), ((1 / ‖d.u i‖) * d.ζ i s * ‖x‖) :=
              Finset.sum_le_sum fun e' he' => by
                have hsum_e : (∑ r : Fin (L + 1), e' r) + (L + 1) = s := by
                  have h1 := mem_expTuples.mp he'; omega
                exact norm_tsum_pathScalar_le_zeta d hB hd V hi hs hsum_e x
          _ = ((expTuples L (s - (L + 1))).card : ℝ) * ((1 / ‖d.u i‖) * d.ζ i s * ‖x‖) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    _ = (∑ L ∈ Finset.range s, ((expTuples L (s - (L + 1))).card : ℝ)) *
          ((1 / ‖d.u i‖) * d.ζ i s * ‖x‖) := by rw [Finset.sum_mul]
    _ ≤ ((s : ℝ) + 1) ^ (s + 1) * ((1 / ‖d.u i‖) * d.ζ i s * ‖x‖) :=
        mul_le_mul_of_nonneg_right (card_sum_expTuples_le s) (by positivity)
    _ = (1 / ‖d.u i‖) * ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ‖x‖ := by ring

/-! ### `i`-coordinate expansion and `≻ i` tail norm bound -/

/-- Coordinate `i` expansion of `((compOp d hB V) ^ m) x`. -/
lemma coord_i_expansion (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (V : Set ℕ) {i : ℕ} (hiV : i ∈ V) (hi : d.κ i = true) (x : CountSp d.κ)
    {m : ℕ} (hm : 2 ≤ m) :
    blockAsEll2 (d.κ i) (((compOp d hB V) ^ m) x i) =
      (((d.β i : ℂ) • d.B i) ^ m) (blockAsEll2 (d.κ i) (x i)) +
        ∑ s ∈ Finset.Icc 1 m,
          γTotal d hd V i hi s x • (((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i) := by
  let D := diagPart d hB V
  let C := offPart d V
  let ev : (CountSp d.κ →L[ℂ] CountSp d.κ) →L[ℂ] ell2 :=
    (blockAsEll2CLM (d.κ i) ∘L lpProj d.κ i).comp (ContinuousLinearMap.apply ℂ (CountSp d.κ) x)
  have hev : ∀ A : CountSp d.κ →L[ℂ] CountSp d.κ, ev A = blockAsEll2 (d.κ i) (A x i) := fun _ =>
    blockAsEll2CLM_apply (d.κ i) _
  rw [← hev, compOp_eq_diagPart_add_offPart, add_pow_eq_sum_wordOp D C m,
    Finset.sum_range_succ', map_add, add_comm]
  congr 1
  · -- `L = 0` term
    have h0 : expTuples 0 m = {fun _ => m} := by
      ext e
      simp only [mem_expTuples, Finset.mem_singleton]
      exact ⟨fun h => funext fun r => by fin_cases r; simpa using h, fun h => by rw [h]; simp⟩
    rw [Nat.sub_zero, h0, Finset.sum_singleton, hev]
    change blockAsEll2 (d.κ i) ((D ^ m) x i) = _
    rw [diagPart_pow_apply, ite_eq_right (by omega : m ≠ 0), ite_eq_left hiV,
      WFBaseData.diag, blockAsEll2_diagOp_pow (d.κ i) hi]
  · -- `L + 1` terms (`L ∈ Finset.range m`)
    have hword : ∀ (L : ℕ) (e : Fin (L + 2) → ℕ),
        ev (wordOp D C (L + 1) e) =
          (∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L (fun r => e r.castSucc) a x) •
            (((d.β i : ℂ) • d.B i) ^ (e (Fin.last (L + 1)))) (d.u i) := by
      intro L e
      have hhas := (hasSum_pathWordOp d hB hd V L e).1.mapL ev
      have hsnoc : Fin.snoc (fun r : Fin (L + 1) => e r.castSucc) (e (Fin.last (L + 1))) = e :=
        funext fun r => Fin.lastCases (by simp) (fun j => by simp) r
      have hterm : ∀ a : Fin (L + 2) → ℕ,
          ev (pathWordOp d V (L + 1) e a) =
            pathScalar d hd V i hi L (fun r => e r.castSucc) a x •
              (((d.β i : ℂ) • d.B i) ^ (e (Fin.last (L + 1)))) (d.u i) := by
        intro a
        rw [hev]
        have h := blockAsEll2_pathWordOp_eq_pathScalar d hd V hi (e_last := e (Fin.last (L + 1)))
          (fun r => e r.castSucc) a x
        rwa [hsnoc] at h
      rw [← hhas.tsum_eq, tsum_congr hterm]
      exact ((summable_pathScalar d hB hd V hi (fun r => e r.castSucc) x).hasSum.smul_const
        ((((d.β i : ℂ) • d.B i) ^ (e (Fin.last (L + 1)))) (d.u i))).tsum_eq
    rw [map_sum]
    simp_rw [map_sum, hword]
    have hlhs :
        ∑ L ∈ Finset.range m, ∑ e ∈ expTuples (L + 1) (m - (L + 1)),
          (∑' a : Fin (L + 2) → ℕ, pathScalar d hd V i hi L (fun r => e r.castSucc) a x) •
            (((d.β i : ℂ) • d.B i) ^ (e (Fin.last (L + 1)))) (d.u i) =
        ∑ p ∈ (Finset.range m).sigma (fun L => expTuples (L + 1) (m - (L + 1))),
          (∑' a : Fin (p.1 + 2) → ℕ, pathScalar d hd V i hi p.1 (fun r => p.2 r.castSucc) a x) •
            (((d.β i : ℂ) • d.B i) ^ (p.2 (Fin.last (p.1 + 1)))) (d.u i) := by
      rw [Finset.sum_sigma]
    have hrhs :
        ∑ s ∈ Finset.Icc 1 m,
          γTotal d hd V i hi s x • (((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i) =
        ∑ q ∈ (Finset.Icc 1 m).sigma (fun s =>
            (Finset.range s).sigma (fun L => expTuples L (s - (L + 1)))),
          (∑' a : Fin (q.2.1 + 2) → ℕ, pathScalar d hd V i hi q.2.1 q.2.2 a x) •
            (((d.β i : ℂ) • d.B i) ^ (m - q.1)) (d.u i) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_sigma]
      unfold γTotal
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun L _ => Finset.sum_smul
    rw [hlhs, hrhs]
    refine Finset.sum_bij
      (fun p _ => ⟨m - p.2 (Fin.last (p.1 + 1)), ⟨p.1, fun r => p.2 r.castSucc⟩⟩)
      ?_ ?_ ?_ ?_
    · rintro ⟨L, e⟩ hLe
      rw [Finset.mem_sigma] at hLe
      dsimp only at hLe ⊢
      have hLm : L < m := Finset.mem_range.mp hLe.1
      have hesum := mem_expTuples.mp hLe.2
      rw [Fin.sum_univ_castSucc] at hesum
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_range, mem_expTuples]
      dsimp only
      refine ⟨⟨by omega, Nat.sub_le _ _⟩, by omega, by omega⟩
    · rintro ⟨L₁, e₁⟩ h₁ ⟨L₂, e₂⟩ h₂ heq
      rw [Finset.mem_sigma] at h₁ h₂
      dsimp only at h₁ h₂ heq
      have hL1m : L₁ < m := Finset.mem_range.mp h₁.1
      have hL2m : L₂ < m := Finset.mem_range.mp h₂.1
      have hs1 := mem_expTuples.mp h₁.2
      have hs2 := mem_expTuples.mp h₂.2
      rw [Fin.sum_univ_castSucc] at hs1 hs2
      have hsub : m - e₁ (Fin.last (L₁ + 1)) = m - e₂ (Fin.last (L₂ + 1)) :=
        congrArg Sigma.fst heq
      have hpair : (⟨L₁, fun r => e₁ r.castSucc⟩ : Σ L, Fin (L + 1) → ℕ) =
          ⟨L₂, fun r => e₂ r.castSucc⟩ := eq_of_heq (Sigma.ext_iff.mp heq).2
      have hLeq : L₁ = L₂ := congrArg Sigma.fst hpair
      subst hLeq
      have hcs : (fun r : Fin (L₁ + 1) => e₁ r.castSucc) = (fun r : Fin (L₁ + 1) => e₂ r.castSucc) :=
        eq_of_heq (Sigma.ext_iff.mp hpair).2
      have hlast : e₁ (Fin.last (L₁ + 1)) = e₂ (Fin.last (L₁ + 1)) := by omega
      refine Sigma.ext rfl (heq_of_eq (funext fun r => ?_))
      exact Fin.lastCases hlast (fun j => congrFun hcs j) r
    · rintro ⟨s, ⟨L, e'⟩⟩ hq
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_range, mem_expTuples] at hq
      dsimp only at hq
      rcases hq with ⟨⟨hs1, hsm⟩, hLs, he'sum⟩
      refine ⟨⟨L, Fin.snoc e' (m - s)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          mem_expTuples.mpr ?_⟩, ?_⟩
      · dsimp only
        rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        simp only [Fin.snoc_castSucc, he'sum]
        omega
      · dsimp only
        have hs_eq : m - (Fin.snoc e' (m - s) : Fin (L + 2) → ℕ) (Fin.last (L + 1)) = s := by
          rw [Fin.snoc_last]; omega
        refine Sigma.ext hs_eq ?_
        have hcs : (fun r : Fin (L + 1) => (Fin.snoc e' (m - s) : Fin (L + 2) → ℕ) r.castSucc) = e' :=
          funext fun r => by simp
        exact heq_of_eq (Sigma.ext rfl (heq_of_eq hcs))
    · rintro ⟨L, e⟩ hLe
      rw [Finset.mem_sigma] at hLe
      dsimp only at hLe ⊢
      have hLm : L < m := Finset.mem_range.mp hLe.1
      have hesum := mem_expTuples.mp hLe.2
      rw [Fin.sum_univ_castSucc] at hesum
      have hexp : e (Fin.last (L + 1)) = m - (m - e (Fin.last (L + 1))) := by omega
      rw [← hexp]

/-- Tail norm bound on `{q | d.wo.lt i q}` for `m ≥ 12 (i + 1)²`. -/
lemma norm_tail_gt_le (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (V : Set ℕ) {i m : ℕ} (hi : d.κ i = true) (hm : 12 * (i + 1) ^ 2 ≤ m) (x : CountSp d.κ) :
    ‖lpProjOn d.κ {q | d.wo.lt i q} (((compOp d hB V) ^ m) x)‖ ≤
      2 * ((m : ℝ) + 1) ^ (m + 2) * d.ζ i m * ‖x‖ := by
  let D := diagPart d hB V
  let C := offPart d V
  let Q := lpProjOn d.κ {q | d.wo.lt i q}
  have hanti : Antitone (d.ζ i) := (good_zeta d hd hi).1
  have hζpos : 0 < d.ζ i m := (good_zeta d hd hi).2 m
  have hm1 : 1 ≤ m := by
    have : 1 ≤ (i + 1) ^ 2 := Nat.one_le_pow 2 (i + 1) (Nat.succ_pos i)
    omega
  rw [compOp_eq_diagPart_add_offPart, add_pow_eq_sum_wordOp D C m,
    Finset.sum_range_succ', add_apply, map_add, sum_apply, map_sum, add_comm]
  have hdiag : ‖Q ((∑ e ∈ expTuples 0 (m - 0), wordOp D C 0 e) x)‖ ≤ d.ζ i m * ‖x‖ := by
    have h0 : expTuples 0 (m - 0) = {fun _ => m} := by
      ext e
      simp only [Nat.sub_zero, mem_expTuples, Finset.mem_singleton]
      exact ⟨fun h => funext fun r => by fin_cases r; simpa using h, fun h => by rw [h]; simp⟩
    rw [h0, Finset.sum_singleton]
    refine CountOp.norm_le_of_coord_le d.κ hζpos.le x _ fun q => ?_
    by_cases hwo : d.wo.lt i q
    · rw [CountOp.lpProjOn_apply_mem d.κ (V := {r | d.wo.lt i r}) hwo]
      change ‖((D ^ m) x) q‖ ≤ _
      rw [diagPart_pow_apply, ite_eq_right (by omega : m ≠ 0)]
      split_ifs with hqV
      · refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        by_cases hκ : d.κ q = true
        · rw [WFBaseData.diag, norm_diagOp_pow_of_true _ hκ]
          have hcond : (if i < q then 1 else i + 1) ≤ m := by
            clear hwo
            have hsq : i + 1 ≤ (i + 1) ^ 2 := Nat.le_self_pow (by decide) _
            by_cases hiq : i < q
            · rw [ite_eq_left hiq]; exact hm1
            · rw [ite_eq_right hiq]; omega
          have harg : m ≤ 4 * (q + 1) ^ 2 * m := by
            have h4 : 1 ≤ 4 * (q + 1) ^ 2 :=
              Nat.mul_pos (by omega : 0 < 4) (Nat.pow_pos (Nat.succ_pos q))
            exact Nat.le_mul_of_pos_left m h4
          exact ((good_diag_decay d hd hκ hm1).2 i hwo hi hcond).trans (hanti harg)
        · have hκf : d.κ q = false := Bool.eq_false_iff.mpr hκ
          rw [WFBaseData.diag, diagOp_pow_of_false _ hκf _ hm1, norm_zero]
          exact hζpos.le
      · rw [norm_zero]; exact mul_nonneg hζpos.le (norm_nonneg _)
    · rw [CountOp.lpProjOn_apply_notMem d.κ (V := {r | d.wo.lt i r}) hwo, norm_zero]
      exact mul_nonneg hζpos.le (norm_nonneg _)
  have hoff_term : ∀ (L : ℕ) (hL : L ∈ Finset.range m)
      (e : Fin (L + 2) → ℕ) (he : e ∈ expTuples (L + 1) (m - (L + 1))),
      ‖Q (wordOp D C (L + 1) e x)‖ ≤ d.ζ i m * ‖x‖ := by
    intro L hL e he
    have hLm : L < m := Finset.mem_range.mp hL
    have hesum : (∑ r : Fin (L + 2), e r) + (L + 1) = m := by
      have h1 : ∑ r : Fin (L + 2), e r = m - (L + 1) := mem_expTuples.mp he
      omega
    let ev : (CountSp d.κ →L[ℂ] CountSp d.κ) →L[ℂ] CountSp d.κ :=
      Q.comp (ContinuousLinearMap.apply ℂ (CountSp d.κ) x)
    have hhas := (hasSum_pathWordOp d hB hd V L e).1.mapL ev
    have hpt : ∀ a : Fin (L + 2) → ℕ,
        ‖Q (pathWordOp d V (L + 1) e a x)‖ ≤ coupWeight (L + 1) a * d.ζ i m * ‖x‖ := by
      intro a
      by_cases hcond : d.wo.lt i (a (Fin.last (L + 1))) ∧ ValidWFPath d V (L + 1) a
      · have hall : ∀ r : Fin (L + 2), d.wo.lt i (a r) := fun r => by
          by_cases hrl : r = Fin.last (L + 1)
          · rw [hrl]; exact hcond.1
          · have hlt : r < Fin.last (L + 1) := lt_of_le_of_ne (Fin.le_last r) hrl
            exact wo_lt_trans d hcond.1 (validWFPath_strictAnti_wo d hd hcond.2 hlt)
        have hop := norm_pathWordOp_le_coupWeight_mul_zeta d hB hd V hi (Nat.succ_pos L) hm
          hesum (fun r => hall r.castSucc) (fun r _ => hall r)
        calc ‖Q (pathWordOp d V (L + 1) e a x)‖
            ≤ ‖pathWordOp d V (L + 1) e a x‖ := CountOp.norm_lpProjOn_apply_le d.κ _ _
          _ ≤ ‖pathWordOp d V (L + 1) e a‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (coupWeight (L + 1) a * d.ζ i m) * ‖x‖ :=
              mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      · have h0 : Q (pathWordOp d V (L + 1) e a x) = 0 := by
          by_cases hwo : d.wo.lt i (a (Fin.last (L + 1)))
          · have hnv : ¬ ValidWFPath d V (L + 1) a := fun hv => hcond ⟨hwo, hv⟩
            rw [pathWordOp_eq_zero_of_not_valid d V (L + 1) e a hnv, zero_apply, map_zero]
          · refine lp.ext (funext fun r => ?_)
            by_cases hr : r = a (Fin.last (L + 1))
            · subst hr; exact CountOp.lpProjOn_apply_notMem d.κ (V := {q | d.wo.lt i q}) hwo _
            · rw [CountOp.lpProjOn_apply, pathWordOp_coord_ne d V (L + 1) e a x hr]
              split_ifs <;> rfl
        rw [h0, norm_zero]
        exact mul_nonneg (mul_nonneg (coupWeight_nonneg _ _) hζpos.le) (norm_nonneg _)
    have hdom : Summable fun a : Fin (L + 2) → ℕ => coupWeight (L + 1) a * d.ζ i m * ‖x‖ :=
      ((summable_coupWeight L).1.mul_right (d.ζ i m)).mul_right ‖x‖
    have hbound : ‖Q (wordOp D C (L + 1) e x)‖ ≤
        (∑' a : Fin (L + 2) → ℕ, coupWeight (L + 1) a) * d.ζ i m * ‖x‖ := by
      have hev_eq : Q (wordOp D C (L + 1) e x) = ev (wordOp (diagPart d hB V) (offPart d V) (L + 1) e) :=
        rfl
      rw [hev_eq, ← hhas.tsum_eq, ← tsum_mul_right, ← tsum_mul_right]
      exact tsum_of_norm_bounded hdom.hasSum hpt
    exact hbound.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (summable_coupWeight L).2 hζpos.le) (norm_nonneg _))
  have hoff : ‖∑ L ∈ Finset.range m,
      Q ((∑ e ∈ expTuples (L + 1) (m - (L + 1)), wordOp D C (L + 1) e) x)‖ ≤
      ((m : ℝ) + 1) ^ (m + 2) * d.ζ i m * ‖x‖ := by
    have hcard_sum : (∑ L ∈ Finset.range m, ((expTuples (L + 1) (m - (L + 1))).card : ℝ)) ≤
        ((m : ℝ) + 1) ^ (m + 2) := by
      calc ∑ L ∈ Finset.range m, ((expTuples (L + 1) (m - (L + 1))).card : ℝ)
          ≤ ∑ _L ∈ Finset.range m, ((m : ℝ) + 1) ^ (m + 1) := by
            refine Finset.sum_le_sum fun L hL => ?_
            have hLm : L < m := Finset.mem_range.mp hL
            have h1 : (expTuples (L + 1) (m - (L + 1))).card ≤ (m + 1) ^ (m + 1) := by
              calc (expTuples (L + 1) (m - (L + 1))).card
                  ≤ (m - (L + 1) + 1) ^ (L + 2) := card_expTuples_le (L + 1) (m - (L + 1))
                _ ≤ (m + 1) ^ (L + 2) := Nat.pow_le_pow_left (by omega) _
                _ ≤ (m + 1) ^ (m + 1) := Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)
            exact_mod_cast h1
        _ = (m : ℝ) * ((m : ℝ) + 1) ^ (m + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ((m : ℝ) + 1) ^ (m + 2) := (pow_succ' ((m : ℝ) + 1) (m + 1)).symm
    calc ‖∑ L ∈ Finset.range m,
            Q ((∑ e ∈ expTuples (L + 1) (m - (L + 1)), wordOp D C (L + 1) e) x)‖
        ≤ ∑ L ∈ Finset.range m,
            ∑ e ∈ expTuples (L + 1) (m - (L + 1)), ‖Q (wordOp D C (L + 1) e x)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => by
            rw [sum_apply, map_sum]; exact norm_sum_le _ _)
      _ ≤ ∑ L ∈ Finset.range m,
            ((expTuples (L + 1) (m - (L + 1))).card : ℝ) * (d.ζ i m * ‖x‖) := by
          refine Finset.sum_le_sum fun L hL => ?_
          calc ∑ e ∈ expTuples (L + 1) (m - (L + 1)), ‖Q (wordOp D C (L + 1) e x)‖
              ≤ ∑ _e ∈ expTuples (L + 1) (m - (L + 1)), (d.ζ i m * ‖x‖) :=
                Finset.sum_le_sum fun e he => hoff_term L hL e he
            _ = ((expTuples (L + 1) (m - (L + 1))).card : ℝ) * (d.ζ i m * ‖x‖) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      _ = (∑ L ∈ Finset.range m, ((expTuples (L + 1) (m - (L + 1))).card : ℝ)) *
            (d.ζ i m * ‖x‖) := by rw [Finset.sum_mul]
      _ ≤ ((m : ℝ) + 1) ^ (m + 2) * (d.ζ i m * ‖x‖) :=
          mul_le_mul_of_nonneg_right hcard_sum (by positivity)
      _ = ((m : ℝ) + 1) ^ (m + 2) * d.ζ i m * ‖x‖ := by ring
  have hdiag' : d.ζ i m * ‖x‖ ≤ ((m : ℝ) + 1) ^ (m + 2) * d.ζ i m * ‖x‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)) hζpos.le)
      (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add (hdiag.trans hdiag') hoff).trans_eq (by ring))

end WFPathProof

/-- **Lemma 11.4** (`lem:wfpath`): path expansion at an infinite block `i ∈ V` and `≻ i` tail norm
bound for `s_i = 12 (i + 1)²`. -/
theorem wf_path : stmt_wf_path := by
  intro d hB hd V _hV i hiV hi
  refine ⟨max (1 / ‖d.u i‖) 2, fun s => (1 / ‖d.u i‖) * ((s : ℝ) + 1) ^ (s + 1),
    le_trans (by norm_num) (le_max_right _ _), fun _ => by positivity, fun x _hx => ?_⟩
  refine ⟨fun s => WFPathProof.γTotal d hd V i hi s x, ?_, fun s _ _ =>
    WFPathProof.norm_γTotal_le_uncond d hB hd V hi s x, fun m hm =>
      ⟨WFPathProof.coord_i_expansion d hB hd V hiV hi x hm, ?_⟩⟩
  · intro s hs
    have hζpos : 0 < d.ζ i s := (WFQnProof.good_zeta d hd hi).2 s
    exact (WFPathProof.norm_γTotal_le_zeta d hB hd V hi hs x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hζpos.le) (norm_nonneg _))
  · intro hms
    have hζpos : 0 < d.ζ i m := (WFQnProof.good_zeta d hd hi).2 m
    exact (WFPathProof.norm_tail_gt_le d hB hd V hi hms x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hζpos.le) (norm_nonneg _))

end ISP
