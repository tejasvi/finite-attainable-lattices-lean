import ISP.WFPathAux

/-!
# Lemma 11.4: zero-π telescoping bound, coupling weights, and single-path norm bounds

* Exact rational telescoping bound `∑_{d ∈ S} 1/d² ≤ 5969/3600`, yielding the exact threshold
  `s_i = 12 (i + 1)²` without `π`;
* `u ≠ 0` from `TVProps` and norm-controlled scalar extraction `coupFun` for couplings into
  infinite blocks;
* coupling weights `coupWeight L a` with exact summability `∑' a, coupWeight L a ≤ 1`, and unified
  operator-norm bounds for `pathWordOp d V (L + 1) e a`:
  - unconditional: `‖pathWordOp d V (L + 1) e a‖ ≤ coupWeight (L + 1) a`;
  - for `s ≥ 12 (i + 1)²` and descending paths above `i` (at all vertices with nontrivial exponents
    and all coupling sources): `‖pathWordOp d V (L + 1) e a‖ ≤ coupWeight (L + 1) a * d.ζ i s`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFPathProof

open WFQnProof

/-! ### Exact zero-π telescoping bound `∑ 1/d² ≤ 5969 / 3600` -/

/-- Exact rational telescoping bound `∑_{d=1}^N 1/d² ≤ 5969/3600 - 1/N` for `N ≥ 6`. -/
lemma sum_inv_sq_le_5969_sub_inv : ∀ N : ℕ, 6 ≤ N →
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 5969 / 3600 - 1 / (N : ℝ) := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 5
    · subst hk
      have hset : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide
      rw [hset]
      norm_num
    · have hk6 : 6 ≤ k := by omega
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hih := ih hk6
      have hpos1 : (0 : ℝ) < (k : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiff : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hkey : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 + 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hpos1]
        nlinarith
      linarith

lemma sum_inv_sq_le_5969_div_3600 (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d) :
    ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 5969 / 3600 := by
  let N := max 6 (S.sup id)
  have hN6 : 6 ≤ N := le_max_left _ _
  have hsub : S ⊆ Finset.Icc 1 N := fun d hd =>
    Finset.mem_Icc.mpr ⟨hS d hd, (Finset.le_sup (f := id) hd).trans (le_max_right _ _)⟩
  calc ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ^ 2
      ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 5969 / 3600 - 1 / (N : ℝ) := sum_inv_sq_le_5969_sub_inv N hN6
    _ ≤ 5969 / 3600 := by
        have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith

/-! ### Coupling weights and summability over paths `a : Fin (L + 1) → ℕ` -/

/-- Summable geometric weight of an `(L + 1)`-vertex path `a : Fin (L + 1) → ℕ`. -/
noncomputable def coupWeight : ∀ (L : ℕ), (Fin (L + 1) → ℕ) → ℝ
  | 0, _ => 1
  | L + 1, a =>
      ((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
        ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1) *
        coupWeight L (fun r => a r.castSucc)

lemma coupWeight_nonneg : ∀ (L : ℕ) (a : Fin (L + 1) → ℕ), 0 ≤ coupWeight L a
  | 0, _ => zero_le_one
  | L + 1, a => mul_nonneg (by positivity) (coupWeight_nonneg L _)

/-- `coupWeight (L + 1)` is summable over `Fin (L + 2) → ℕ` with total sum `≤ 1`. -/
lemma summable_coupWeight : ∀ L : ℕ,
    Summable (coupWeight (L + 1)) ∧ ∑' a : Fin (L + 2) → ℕ, coupWeight (L + 1) a ≤ 1 := by
  intro L
  induction L with
  | zero =>
    let e : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
      { toFun := fun a => (a 0, a 1)
        invFun := fun qp => Fin.snoc (fun _ : Fin 1 => qp.1) qp.2
        left_inv := fun a => funext fun r => by fin_cases r <;> rfl
        right_inv := fun _ => rfl }
    let g : ℕ × ℕ → ℝ := fun qp => ((4 : ℝ)⁻¹) ^ (qp.1 + 1) * ((2 : ℝ)⁻¹) ^ (qp.2 + 1)
    have hprod := summable_prod_mul (f := fun n => ((4 : ℝ)⁻¹) ^ (n + 1))
      (g := fun n => ((2 : ℝ)⁻¹) ^ (n + 1))
      (fun _ => by positivity) (fun _ => by positivity)
      summable_inv_four_succ summable_inv_two_succ
    have hcongr : ∀ a : Fin 2 → ℕ, coupWeight 1 a = g (e a) := fun a => by
      change ((4 : ℝ)⁻¹) ^ (a 0 + 1) * ((2 : ℝ)⁻¹) ^ (a 1 + 1) * 1 =
        ((4 : ℝ)⁻¹) ^ (a 0 + 1) * ((2 : ℝ)⁻¹) ^ (a 1 + 1)
      ring
    have hs : Summable (coupWeight 1) :=
      ((e.summable_iff (f := g)).mpr hprod.1).congr fun a => (hcongr a).symm
    refine ⟨hs, ?_⟩
    calc ∑' a : Fin 2 → ℕ, coupWeight 1 a
        = ∑' a : Fin 2 → ℕ, g (e a) := tsum_congr hcongr
      _ = ∑' qp : ℕ × ℕ, g qp := Equiv.tsum_eq e g
      _ ≤ (∑' n, ((4 : ℝ)⁻¹) ^ (n + 1)) * (∑' n, ((2 : ℝ)⁻¹) ^ (n + 1)) := hprod.2
      _ ≤ 1 := by rw [tsum_inv_four_succ, tsum_inv_two_succ]; norm_num
  | succ L ih =>
    let e : (Fin (L + 3) → ℕ) ≃ (Fin (L + 2) → ℕ) × ℕ :=
      { toFun := fun a => (fun r => a r.castSucc, a (Fin.last (L + 2)))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun a => funext fun r => Fin.lastCases (by simp) (fun j => by simp) r
        right_inv := fun ⟨a', q⟩ => Prod.ext (funext fun j => by simp) (by simp) }
    let g : (Fin (L + 2) → ℕ) × ℕ → ℝ := fun p => coupWeight (L + 1) p.1 * ((2 : ℝ)⁻¹) ^ (p.2 + 1)
    have hdom : ∀ a : Fin (L + 3) → ℕ, coupWeight (L + 2) a ≤ g (e a) := by
      intro a
      change ((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last (L + 1))) + 1) *
        ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 2)) + 1) *
        coupWeight (L + 1) (fun r => a r.castSucc) ≤
        coupWeight (L + 1) (fun r => a r.castSucc) * ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 2)) + 1)
      have h4 : ((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last (L + 1))) + 1) ≤ 1 :=
        pow_le_one₀ (by positivity) (by norm_num)
      have h2 : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 2)) + 1) := by positivity
      have hcw := coupWeight_nonneg (L + 1) (fun r => a r.castSucc)
      have hmul : ((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last (L + 1))) + 1) *
          (((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 2)) + 1) * coupWeight (L + 1) (fun r => a r.castSucc)) ≤
          1 * (((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 2)) + 1) * coupWeight (L + 1) (fun r => a r.castSucc)) :=
        mul_le_mul_of_nonneg_right h4 (mul_nonneg h2 hcw)
      linarith
    have hprod : Summable g :=
      summable_prod_mul_gen (f := coupWeight (L + 1)) (g := fun q : ℕ => ((2 : ℝ)⁻¹) ^ (q + 1))
        (fun a => coupWeight_nonneg (L + 1) a) (fun _ => by positivity) ih.1 summable_inv_two_succ
    have hsum_dom : Summable (fun a : Fin (L + 3) → ℕ => g (e a)) :=
      (e.summable_iff (f := g)).mpr hprod
    have hs : Summable (coupWeight (L + 2)) :=
      Summable.of_nonneg_of_le (coupWeight_nonneg (L + 2)) hdom hsum_dom
    refine ⟨hs, ?_⟩
    calc ∑' a : Fin (L + 3) → ℕ, coupWeight (L + 2) a
        ≤ ∑' a : Fin (L + 3) → ℕ, g (e a) := hs.tsum_le_tsum hdom hsum_dom
      _ = ∑' p : (Fin (L + 2) → ℕ) × ℕ, g p := Equiv.tsum_eq e g
      _ = (∑' a' : Fin (L + 2) → ℕ, coupWeight (L + 1) a') * ∑' q : ℕ, ((2 : ℝ)⁻¹) ^ (q + 1) := by
          rw [hprod.tsum_prod]
          dsimp only [g]
          simp_rw [tsum_mul_left]
          rw [tsum_mul_right]
      _ ≤ 1 * 1 := by
          rw [tsum_inv_two_succ]
          exact mul_le_mul_of_nonneg_right ih.2 zero_le_one
      _ = 1 := one_mul 1

/-! ### Path validity and single-path operator norm bounds -/

/-- Predicate asserting that `a : Fin (L + 1) → ℕ` is a valid strictly `d.ord`-descending path
inside `V`. -/
def ValidWFPath (d : WFBaseData) (V : Set ℕ) (L : ℕ) (a : Fin (L + 1) → ℕ) : Prop :=
  (∀ r : Fin (L + 1), a r ∈ V) ∧ ∀ r : Fin L, d.ord.lt (a r.succ) (a r.castSucc)

lemma pathWordOp_eq_zero_of_not_valid (d : WFBaseData) (V : Set ℕ) :
    ∀ (L : ℕ) (e a : Fin (L + 1) → ℕ), ¬ ValidWFPath d V L a → pathWordOp d V L e a = 0
  | 0, e, a, hnv => by
      classical
      unfold pathWordOp
      have hna : a 0 ∉ V := fun ha => hnv ⟨fun r => by fin_cases r; exact ha, fun r => r.elim0⟩
      exact ite_eq_right hna
  | L + 1, e, a, hnv => by
      classical
      unfold pathWordOp
      by_cases hcond : a (Fin.last (L + 1)) ∈ V ∧ a (Fin.castSucc (Fin.last L)) ∈ V ∧
          d.ord.lt (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L)))
      · rw [ite_eq_left hcond]
        have hnv' : ¬ ValidWFPath d V L (fun r => a r.castSucc) := by
          intro hv'
          apply hnv
          refine ⟨fun r => Fin.lastCases hcond.1 (fun j => hv'.1 j) r, fun r => ?_⟩
          refine Fin.lastCases ?_ (fun j => hv'.2 j) r
          exact hcond.2.2
        rw [pathWordOp_eq_zero_of_not_valid d V L _ _ hnv', ContinuousLinearMap.comp_zero]
      · exact ite_eq_right hcond

lemma validWFPath_strictAnti_wo (d : WFBaseData) (hd : d.GoodBase) {V : Set ℕ} {L : ℕ}
    {a : Fin (L + 1) → ℕ} (hv : ValidWFPath d V L a) :
    ∀ {r₁ r₂ : Fin (L + 1)}, r₁ < r₂ → d.wo.lt (a r₂) (a r₁) := by
  intro r₁ r₂ hlt
  have hstep : ∀ k : ℕ, ∀ (j : Fin (L + 1)), (hj : j.val + k + 1 < L + 1) →
      d.wo.lt (a ⟨j.val + k + 1, hj⟩) (a j) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hlt' : d.ord.lt (a (Fin.succ ⟨j.val, by omega⟩)) (a (Fin.castSucc ⟨j.val, by omega⟩)) :=
        hv.2 ⟨j.val, by omega⟩
      exact good_wo_lt d hd hlt'
    | succ k ih =>
      intro j hj
      have h1 := ih j (by omega)
      have h2 : d.ord.lt (a (Fin.succ ⟨j.val + k + 1, by omega⟩))
          (a (Fin.castSucc ⟨j.val + k + 1, by omega⟩)) :=
        hv.2 ⟨j.val + k + 1, by omega⟩
      exact wo_lt_trans d (good_wo_lt d hd h2) h1
  have hdiff : ∃ k : ℕ, r₁.val + k + 1 = r₂.val := ⟨r₂.val - r₁.val - 1, by omega⟩
  rcases hdiff with ⟨k, hk⟩
  have hr₂ : r₂ = ⟨r₁.val + k + 1, by omega⟩ := Fin.ext hk.symm
  rw [hr₂]
  exact hstep k r₁ (by omega)

lemma validWFPath_injective (d : WFBaseData) (hd : d.GoodBase) {V : Set ℕ} {L : ℕ}
    {a : Fin (L + 1) → ℕ} (hv : ValidWFPath d V L a) : Function.Injective a := by
  intro r₁ r₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := validWFPath_strictAnti_wo d hd hv hlt
    rw [heq] at h
    exact wo_lt_irrefl d _ h
  · have h := validWFPath_strictAnti_wo d hd hv hgt
    rw [heq] at h
    exact wo_lt_irrefl d _ h

/-- Unconditional operator-norm bound: `‖pathWordOp d V L e a‖ ≤ coupWeight L a`. -/
lemma norm_pathWordOp_le_coupWeight (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (V : Set ℕ) :
    ∀ (L : ℕ) (e a : Fin (L + 1) → ℕ), ‖pathWordOp d V L e a‖ ≤ coupWeight L a
  | 0, e, a => by
      classical
      unfold pathWordOp coupWeight
      split_ifs
      · calc ‖lpIncl d.κ (a 0) ∘L (d.diag (a 0) ^ e 0) ∘L lpProj d.κ (a 0)‖
            ≤ ‖lpIncl d.κ (a 0)‖ * (‖d.diag (a 0) ^ e 0‖ * ‖lpProj d.κ (a 0)‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                  (ContinuousLinearMap.opNorm_nonneg _))
          _ ≤ 1 * (1 * 1) :=
              mul_le_mul (CountOp.norm_lpIncl_le d.κ _)
                (mul_le_mul (norm_diag_pow_le_one d hB _ _) (CountOp.norm_lpProj_le d.κ _)
                  (ContinuousLinearMap.opNorm_nonneg _) zero_le_one)
                (by positivity) zero_le_one
          _ = 1 := by ring
      · rw [norm_zero]; exact zero_le_one
  | L + 1, e, a => by
      classical
      unfold pathWordOp coupWeight
      split_ifs with hcond
      · have hih := norm_pathWordOp_le_coupWeight d hB hd V L (fun r => e r.castSucc) (fun r => a r.castSucc)
        have hhead : ‖lpIncl d.κ (a (Fin.last (L + 1))) ∘L
            (d.diag (a (Fin.last (L + 1))) ^ e (Fin.last (L + 1))) ∘L
            d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L))) ∘L
            lpProj d.κ (a (Fin.castSucc (Fin.last L)))‖ ≤
            ((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
              ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1) := by
          calc _ ≤ ‖lpIncl d.κ (a (Fin.last (L + 1)))‖ *
                (‖d.diag (a (Fin.last (L + 1))) ^ e (Fin.last (L + 1))‖ *
                  (‖d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L)))‖ *
                    ‖lpProj d.κ (a (Fin.castSucc (Fin.last L)))‖)) := by
                refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                      (ContinuousLinearMap.opNorm_nonneg _))) (ContinuousLinearMap.opNorm_nonneg _))
            _ ≤ 1 * (1 * ((((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
                  ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1)) * 1)) := by
                refine mul_le_mul (CountOp.norm_lpIncl_le d.κ _)
                  (mul_le_mul (norm_diag_pow_le_one d hB _ _)
                    (mul_le_mul (good_coup d hd hcond.2.2).1 (CountOp.norm_lpProj_le d.κ _)
                      (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
                    (by positivity) zero_le_one)
                  (by positivity) zero_le_one
            _ = _ := by ring
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hhead hih (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
      · rw [norm_zero]
        exact mul_nonneg (by positivity) (coupWeight_nonneg L _)

/-- Inserting a single extra factor `c` from one coupling `r₀ : Fin L` in `pathWordOp`. -/
lemma norm_pathWordOp_le_of_coup_factor (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1)
    (hd : d.GoodBase) (V : Set ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ (L : ℕ) (e a : Fin (L + 1) → ℕ) (r₀ : Fin L),
      (d.ord.lt (a r₀.succ) (a r₀.castSucc) →
        ‖d.coup (a r₀.succ) (a r₀.castSucc)‖ ≤
          ((4 : ℝ)⁻¹) ^ (a r₀.castSucc + 1) * ((2 : ℝ)⁻¹) ^ (a r₀.succ + 1) * c) →
      ‖pathWordOp d V L e a‖ ≤ coupWeight L a * c
  | 0, _, _, r₀, _ => r₀.elim0
  | L + 1, e, a, r₀, hfac => by
      classical
      unfold pathWordOp coupWeight
      split_ifs with hcond
      · revert hfac
        refine Fin.lastCases (motive := fun r =>
          (d.ord.lt (a r.succ) (a r.castSucc) →
            ‖d.coup (a r.succ) (a r.castSucc)‖ ≤
              ((4 : ℝ)⁻¹) ^ (a r.castSucc + 1) * ((2 : ℝ)⁻¹) ^ (a r.succ + 1) * c) → _)
          (fun hfac => ?_) (fun j hfac => ?_) r₀
        · have hfac' : ‖d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L)))‖ ≤
              ((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
                ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1) * c := hfac hcond.2.2
          have hih := norm_pathWordOp_le_coupWeight d hB hd V L (fun r => e r.castSucc)
            (fun r => a r.castSucc)
          have hhead : ‖lpIncl d.κ (a (Fin.last (L + 1))) ∘L
              (d.diag (a (Fin.last (L + 1))) ^ e (Fin.last (L + 1))) ∘L
              d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L))) ∘L
              lpProj d.κ (a (Fin.castSucc (Fin.last L)))‖ ≤
              ((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
                ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1) * c := by
            calc _ ≤ ‖lpIncl d.κ (a (Fin.last (L + 1)))‖ *
                  (‖d.diag (a (Fin.last (L + 1))) ^ e (Fin.last (L + 1))‖ *
                    (‖d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L)))‖ *
                      ‖lpProj d.κ (a (Fin.castSucc (Fin.last L)))‖)) := by
                  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                        (ContinuousLinearMap.opNorm_nonneg _))) (ContinuousLinearMap.opNorm_nonneg _))
              _ ≤ 1 * (1 * ((((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
                    ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1) * c) * 1)) := by
                  refine mul_le_mul (CountOp.norm_lpIncl_le d.κ _)
                    (mul_le_mul (norm_diag_pow_le_one d hB _ _)
                      (mul_le_mul hfac' (CountOp.norm_lpProj_le d.κ _)
                        (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
                      (by positivity) zero_le_one)
                    (by positivity) zero_le_one
              _ = _ := by ring
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul hhead hih (ContinuousLinearMap.opNorm_nonneg _) (by positivity)).trans_eq
              (by ring))
        · have hih := norm_pathWordOp_le_of_coup_factor d hB hd V hc L (fun r => e r.castSucc)
            (fun r => a r.castSucc) j (fun h => hfac h)
          have hhead : ‖lpIncl d.κ (a (Fin.last (L + 1))) ∘L
              (d.diag (a (Fin.last (L + 1))) ^ e (Fin.last (L + 1))) ∘L
              d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L))) ∘L
              lpProj d.κ (a (Fin.castSucc (Fin.last L)))‖ ≤
              ((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
                ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1) := by
            calc _ ≤ ‖lpIncl d.κ (a (Fin.last (L + 1)))‖ *
                  (‖d.diag (a (Fin.last (L + 1))) ^ e (Fin.last (L + 1))‖ *
                    (‖d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L)))‖ *
                      ‖lpProj d.κ (a (Fin.castSucc (Fin.last L)))‖)) := by
                  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                        (ContinuousLinearMap.opNorm_nonneg _))) (ContinuousLinearMap.opNorm_nonneg _))
              _ ≤ 1 * (1 * ((((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
                    ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1)) * 1)) := by
                  refine mul_le_mul (CountOp.norm_lpIncl_le d.κ _)
                    (mul_le_mul (norm_diag_pow_le_one d hB _ _)
                      (mul_le_mul (good_coup d hd hcond.2.2).1 (CountOp.norm_lpProj_le d.κ _)
                        (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
                      (by positivity) zero_le_one)
                    (by positivity) zero_le_one
              _ = _ := by ring
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul hhead hih (ContinuousLinearMap.opNorm_nonneg _) (by positivity)).trans_eq
              (by ring))
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (coupWeight_nonneg L _)) hc

/-- Inserting a single extra factor `c` from one diagonal power `r₀ : Fin (L + 1)` in `pathWordOp`. -/
lemma norm_pathWordOp_le_of_diag_factor (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1)
    (hd : d.GoodBase) (V : Set ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ (L : ℕ) (e a : Fin (L + 1) → ℕ) (r₀ : Fin (L + 1)),
      ‖d.diag (a r₀) ^ e r₀‖ ≤ c →
      ‖pathWordOp d V L e a‖ ≤ coupWeight L a * c
  | 0, e, a, r₀, hfac => by
      classical
      have hr0 : r₀ = 0 := Fin.eq_zero r₀
      subst hr0
      unfold pathWordOp coupWeight
      split_ifs
      · calc ‖lpIncl d.κ (a 0) ∘L (d.diag (a 0) ^ e 0) ∘L lpProj d.κ (a 0)‖
            ≤ ‖lpIncl d.κ (a 0)‖ * (‖d.diag (a 0) ^ e 0‖ * ‖lpProj d.κ (a 0)‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                  (ContinuousLinearMap.opNorm_nonneg _))
          _ ≤ 1 * (c * 1) :=
              mul_le_mul (CountOp.norm_lpIncl_le d.κ _)
                (mul_le_mul hfac (CountOp.norm_lpProj_le d.κ _)
                  (ContinuousLinearMap.opNorm_nonneg _) hc)
                (by positivity) zero_le_one
          _ = 1 * c := by ring
      · rw [norm_zero, one_mul]; exact hc
  | L + 1, e, a, r₀, hfac => by
      classical
      unfold pathWordOp coupWeight
      split_ifs with hcond
      · revert hfac
        refine Fin.lastCases (motive := fun r => ‖d.diag (a r) ^ e r‖ ≤ c → _)
          (fun hfac => ?_) (fun j hfac => ?_) r₀
        · have hih := norm_pathWordOp_le_coupWeight d hB hd V L (fun r => e r.castSucc)
            (fun r => a r.castSucc)
          have hhead : ‖lpIncl d.κ (a (Fin.last (L + 1))) ∘L
              (d.diag (a (Fin.last (L + 1))) ^ e (Fin.last (L + 1))) ∘L
              d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L))) ∘L
              lpProj d.κ (a (Fin.castSucc (Fin.last L)))‖ ≤
              ((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
                ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1) * c := by
            calc _ ≤ ‖lpIncl d.κ (a (Fin.last (L + 1)))‖ *
                  (‖d.diag (a (Fin.last (L + 1))) ^ e (Fin.last (L + 1))‖ *
                    (‖d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L)))‖ *
                      ‖lpProj d.κ (a (Fin.castSucc (Fin.last L)))‖)) := by
                  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                        (ContinuousLinearMap.opNorm_nonneg _))) (ContinuousLinearMap.opNorm_nonneg _))
              _ ≤ 1 * (c * ((((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
                    ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1)) * 1)) := by
                  refine mul_le_mul (CountOp.norm_lpIncl_le d.κ _)
                    (mul_le_mul hfac
                      (mul_le_mul (good_coup d hd hcond.2.2).1 (CountOp.norm_lpProj_le d.κ _)
                        (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
                      (by positivity) hc)
                    (by positivity) zero_le_one
              _ = _ := by ring
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul hhead hih (ContinuousLinearMap.opNorm_nonneg _) (by positivity)).trans_eq
              (by ring))
        · have hih := norm_pathWordOp_le_of_diag_factor d hB hd V hc L (fun r => e r.castSucc)
            (fun r => a r.castSucc) j hfac
          have hhead : ‖lpIncl d.κ (a (Fin.last (L + 1))) ∘L
              (d.diag (a (Fin.last (L + 1))) ^ e (Fin.last (L + 1))) ∘L
              d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L))) ∘L
              lpProj d.κ (a (Fin.castSucc (Fin.last L)))‖ ≤
              ((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
                ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1) := by
            calc _ ≤ ‖lpIncl d.κ (a (Fin.last (L + 1)))‖ *
                  (‖d.diag (a (Fin.last (L + 1))) ^ e (Fin.last (L + 1))‖ *
                    (‖d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L)))‖ *
                      ‖lpProj d.κ (a (Fin.castSucc (Fin.last L)))‖)) := by
                  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                        (ContinuousLinearMap.opNorm_nonneg _))) (ContinuousLinearMap.opNorm_nonneg _))
              _ ≤ 1 * (1 * ((((4 : ℝ)⁻¹) ^ (a (Fin.castSucc (Fin.last L)) + 1) *
                    ((2 : ℝ)⁻¹) ^ (a (Fin.last (L + 1)) + 1)) * 1)) := by
                  refine mul_le_mul (CountOp.norm_lpIncl_le d.κ _)
                    (mul_le_mul (norm_diag_pow_le_one d hB _ _)
                      (mul_le_mul (good_coup d hd hcond.2.2).1 (CountOp.norm_lpProj_le d.κ _)
                        (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
                      (by positivity) zero_le_one)
                    (by positivity) zero_le_one
              _ = _ := by ring
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul hhead hih (ContinuousLinearMap.opNorm_nonneg _) (by positivity)).trans_eq
              (by ring))
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (coupWeight_nonneg L _)) hc

/-! ### Exact `s_i = 12 (i + 1)²` single-path `ζ`-decay theorem -/

/-- Exact zero-π single-path decay bound for `s ≥ 12 (i + 1)²`: if `L ≥ 1`, `∑ e + L = s`,
all coupling sources `a r.castSucc` (`r : Fin L`) satisfy `d.wo.lt i (a r.castSucc)`, and every
index `r : Fin (L + 1)` with `1 ≤ e r` satisfies `d.wo.lt i (a r)`, then
`‖pathWordOp d V L e a‖ ≤ coupWeight L a * d.ζ i s`. -/
theorem norm_pathWordOp_le_coupWeight_mul_zeta (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1)
    (hd : d.GoodBase) (V : Set ℕ) {i L s : ℕ} (hi : d.κ i = true)
    (hL : 1 ≤ L) (hs : 12 * (i + 1) ^ 2 ≤ s)
    {e a : Fin (L + 1) → ℕ} (hsum : (∑ r : Fin (L + 1), e r) + L = s)
    (hsrc : ∀ r : Fin L, d.wo.lt i (a r.castSucc))
    (hgt : ∀ r : Fin (L + 1), 1 ≤ e r → d.wo.lt i (a r)) :
    ‖pathWordOp d V L e a‖ ≤ coupWeight L a * d.ζ i s := by
  have hanti : Antitone (d.ζ i) := (good_zeta d hd hi).1
  have hζpos : 0 < d.ζ i s := (good_zeta d hd hi).2 s
  by_cases hv : ValidWFPath d V L a
  · have hinj : Function.Injective a := validWFPath_injective d hd hv
    by_cases hbigL : s ≤ 2 * L
    · -- Case `2 * L ≥ s`: maximal potential among the `L` distinct sources is `≥ L ≥ s / 2 > i + 1`
      have hne : (Finset.univ : Finset (Fin L)).Nonempty := by
        obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
        exact ⟨0, Finset.mem_univ _⟩
      obtain ⟨r₀, _, hr₀max⟩ := Finset.exists_max_image Finset.univ (fun r : Fin L => a r.castSucc) hne
      have hgeL : L ≤ a r₀.castSucc + 1 := by
        have hsub : Finset.univ.image (fun r : Fin L => a r.castSucc) ⊆
            Finset.range (a r₀.castSucc + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hr₀max r (Finset.mem_univ r)))
        have hinj' : Function.Injective (fun r : Fin L => a r.castSucc) :=
          hinj.comp (Fin.castSucc_injective L)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin,
          Finset.card_range] at hcard
        exact hcard
      have hir₀ : i < a r₀.castSucc := by
        have hsq : i + 1 ≤ (i + 1) ^ 2 := Nat.le_self_pow (by decide) _
        omega
      have hsle : s ≤ 4 * (a r₀.castSucc + 1) := by omega
      refine norm_pathWordOp_le_of_coup_factor d hB hd V hζpos.le L e a r₀ fun hord => ?_
      exact ((good_coup d hd hord).2 i (hsrc r₀) hi hir₀).trans
        (mul_le_mul_of_nonneg_left (hanti hsle) (by positivity))
    · -- Case `2 * L < s`: use `∑ 1/d² ≤ 5969/3600` to find a constrained exponent with `4 (p+1)² e ≥ s`
      have hE : s < 2 * (∑ r : Fin (L + 1), e r) := by omega
      let unc : Finset (Fin (L + 1)) :=
        Finset.univ.filter (fun r => a r < i ∧ e r < i + 1)
      let con : Finset (Fin (L + 1)) :=
        Finset.univ.filter (fun r => 1 ≤ e r ∧ (if i < a r then 1 else i + 1) ≤ e r)
      have hcov_sum : ∑ r : Fin (L + 1), e r =
          (∑ r ∈ unc, e r) + ∑ r ∈ con, e r := by
        have hdisj : Disjoint unc con := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          have h1 := (Finset.mem_filter.mp hr1).2
          have h2 := (Finset.mem_filter.mp hr2).2
          have hnot : ¬ i < a r := by omega
          rw [ite_eq_right hnot] at h2
          omega
        rw [← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hnot => ?_).symm
        by_contra hne0
        have he1 : 1 ≤ e r := by omega
        apply hnot
        rw [Finset.mem_union]
        by_cases hlt : i < a r
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1, by rw [ite_eq_left hlt]; exact he1⟩)
        · by_cases hesmall : e r < i + 1
          · have hlt2 : a r < i := by
              have hne : a r ≠ i := fun h => wo_lt_irrefl d i (h ▸ hgt r he1)
              omega
            exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2, hesmall⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1, by rw [ite_eq_right hlt]; omega⟩)
      have hunc_le : ∑ r ∈ unc, e r ≤ i * i := by
        have hcard : unc.card ≤ i := by
          have hsub : unc.image a ⊆ Finset.range i := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2.1
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hc
          exact hc
        calc ∑ r ∈ unc, e r
            ≤ ∑ _r ∈ unc, i := Finset.sum_le_sum fun r hr => by
              have := (Finset.mem_filter.mp hr).2.2; omega
          _ = unc.card * i := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ i * i := Nat.mul_le_mul_right i hcard
      have hex : ∃ r ∈ con, s ≤ 4 * (a r + 1) ^ 2 * e r := by
        by_contra hall
        have hall' : ∀ r ∈ con, 4 * (a r + 1) ^ 2 * e r < s := fun r hr => by
          by_contra hge; exact hall ⟨r, hr, not_lt.mp hge⟩
        have hinj_con : Set.InjOn (fun r : Fin (L + 1) => a r + 1) (con : Set (Fin (L + 1))) :=
          fun r₁ _ r₂ _ h => hinj (Nat.succ.inj h)
        have hpos_img : ∀ d' ∈ con.image (fun r => a r + 1), 1 ≤ d' := by
          intro d' hd'
          rcases Finset.mem_image.mp hd' with ⟨r, _, rfl⟩
          omega
        have hsum_inv : ∑ r ∈ con, (1 : ℝ) / ((a r + 1 : ℕ) : ℝ) ^ 2 ≤ 5969 / 3600 := by
          rw [← Finset.sum_image (f := fun d' : ℕ => (1 : ℝ) / (d' : ℝ) ^ 2) hinj_con]
          exact sum_inv_sq_le_5969_div_3600 _ hpos_img
        have hcon_real : ((∑ r ∈ con, e r : ℕ) : ℝ) ≤ (5969 / 14400 : ℝ) * (s : ℝ) := by
          rw [Nat.cast_sum]
          calc ∑ r ∈ con, (e r : ℝ)
              ≤ ∑ r ∈ con, ((s : ℝ) / 4) * ((1 : ℝ) / ((a r + 1 : ℕ) : ℝ) ^ 2) := by
                refine Finset.sum_le_sum fun r hr => ?_
                have hlt_r : (4 : ℝ) * ((a r + 1 : ℕ) : ℝ) ^ 2 * (e r : ℝ) ≤ (s : ℝ) := by
                  exact_mod_cast (hall' r hr).le
                have hpos : (0 : ℝ) < ((a r + 1 : ℕ) : ℝ) ^ 2 := by positivity
                rw [mul_one_div, le_div_iff₀ hpos, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
                linarith
            _ = ((s : ℝ) / 4) * ∑ r ∈ con, (1 : ℝ) / ((a r + 1 : ℕ) : ℝ) ^ 2 := by
                rw [← Finset.mul_sum]
            _ ≤ ((s : ℝ) / 4) * (5969 / 3600) :=
                mul_le_mul_of_nonneg_left hsum_inv (by positivity)
            _ = (5969 / 14400 : ℝ) * (s : ℝ) := by ring
        have hE_real : (s : ℝ) < 2 * ((∑ r ∈ unc, e r : ℕ) : ℝ) + 2 * ((∑ r ∈ con, e r : ℕ) : ℝ) := by
          have h1 : (s : ℝ) < 2 * ((∑ r : Fin (L + 1), e r : ℕ) : ℝ) := by exact_mod_cast hE
          rw [hcov_sum, Nat.cast_add] at h1
          linarith
        have hunc_real : ((∑ r ∈ unc, e r : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ 2 := by
          have : ∑ r ∈ unc, e r ≤ (i + 1) ^ 2 := by nlinarith
          exact_mod_cast this
        have hs_real : (12 : ℝ) * ((i + 1 : ℕ) : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast hs
        nlinarith
      rcases hex with ⟨r₀, hr₀con, hD⟩
      have hr₀ := (Finset.mem_filter.mp hr₀con).2
      refine norm_pathWordOp_le_of_diag_factor d hB hd V hζpos.le L e a r₀ ?_
      by_cases hκ : d.κ (a r₀) = true
      · rw [WFBaseData.diag, norm_diagOp_pow_of_true _ hκ]
        exact ((good_diag_decay d hd hκ hr₀.1).2 i (hgt r₀ hr₀.1) hi hr₀.2).trans (hanti hD)
      · have hκf : d.κ (a r₀) = false := Bool.eq_false_iff.mpr hκ
        rw [WFBaseData.diag, diagOp_pow_of_false _ hκf _ hr₀.1, norm_zero]
        exact hζpos.le
  · rw [pathWordOp_eq_zero_of_not_valid d V L e a hv, norm_zero]
    exact mul_nonneg (coupWeight_nonneg L a) hζpos.le

end WFPathProof

end ISP
