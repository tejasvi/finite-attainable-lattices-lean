import ISP.WFOpAux

/-!
# Lemma 11.4: algebraic word expansion, telescoping bound, and path-word operators

Helpers for Lemma 11.4 (`ISP.wf_path`):
* non-vanishing of `d.u i` from `TVProps`, continuous linear form of `blockAsEll2`, and norm-controlled
  scalar extraction from couplings into infinite blocks;
* exact rational telescoping bound `∑_{d ∈ S} 1/d² ≤ 5969/3600` (giving `s_i = 12 (i + 1)²` without `π`);
* algebraic expansion `(D + C)^m = ∑_{L=0}^m ∑_{e} wordOp D C L e` over exponent tuples `expTuples L (m - L)`;
* `HasSum` product in a Banach algebra (`hasSum_mul_of_summable_norm`), `coupWeight L`, and the
  operator-norm `HasSum` expansion `wordOp D_V C_V L e = ∑'_{a : Fin (L+1) → ℕ} pathWordOp d V L e a`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFPathProof

open WFQnProof

/-! ### Block helpers and coupling scalar functional -/

/-- Continuous linear map version of `blockAsEll2`. -/
noncomputable def blockAsEll2CLM : (b : Bool) → (BlockSp b →L[ℂ] ell2)
  | true => ContinuousLinearMap.id ℂ ell2
  | false => 0

lemma blockAsEll2CLM_apply (b : Bool) (v : BlockSp b) :
    blockAsEll2CLM b v = blockAsEll2 b v := by
  cases b <;> rfl

lemma blockAsEll2_diagOp_pow (b : Bool) (hb : b = true) (A : ell2 →L[ℂ] ell2) (e : ℕ)
    (v : BlockSp b) :
    blockAsEll2 b ((diagOp b A ^ e) v) = (A ^ e) (blockAsEll2 b v) := by
  subst hb; rfl

lemma norm_diagOp_pow_of_true (b : Bool) (hb : b = true) (A : ell2 →L[ℂ] ell2) (e : ℕ) :
    ‖diagOp b A ^ e‖ = ‖A ^ e‖ := by
  subst hb; rfl

lemma diagOp_pow_of_false (b : Bool) (hb : b = false) (A : ell2 →L[ℂ] ell2) {e : ℕ} (he : 1 ≤ e) :
    diagOp b A ^ e = 0 := by
  subst hb
  exact zero_pow (by omega)

lemma norm_diag_pow_le_one (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (q e : ℕ) :
    ‖d.diag q ^ e‖ ≤ 1 := by
  cases e with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  | succ k =>
    calc ‖d.diag q ^ (k + 1)‖
        ≤ ‖d.diag q‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
      _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) (hB q) _
      _ = 1 := one_pow _

/-! ### Algebraic expansion of `(D + C) ^ m` over exponent tuples -/

/-- Exponent tuples `e : Fin (L + 1) → ℕ` summing to `E`. -/
def expTuples (L E : ℕ) : Finset (Fin (L + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (L + 1) => Finset.range (E + 1)).filter (fun e => ∑ r, e r = E)

lemma mem_expTuples {L E : ℕ} {e : Fin (L + 1) → ℕ} :
    e ∈ expTuples L E ↔ ∑ r : Fin (L + 1), e r = E := by
  unfold expTuples
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hsum r
  have hle : e r ≤ ∑ j : Fin (L + 1), e j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  omega

lemma card_expTuples_le (L E : ℕ) : (expTuples L E).card ≤ (E + 1) ^ (L + 1) := by
  calc (expTuples L E).card
      ≤ (Fintype.piFinset fun _ : Fin (L + 1) => Finset.range (E + 1)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = (E + 1) ^ (L + 1) := by
        rw [Fintype.card_piFinset]
        simp [Finset.card_range]

/-- Word operator `D^{e_L} C D^{e_{L-1}} ⋯ C D^{e_0}` in an arbitrary ring. -/
def wordOp {R : Type*} [Ring R] (D C : R) : ∀ (L : ℕ), (Fin (L + 1) → ℕ) → R
  | 0, e => D ^ (e 0)
  | L + 1, e => D ^ (e (Fin.last (L + 1))) * C * wordOp D C L (fun r => e r.castSucc)

lemma mul_wordOp_diag {R : Type*} [Ring R] (D C : R) :
    ∀ (L : ℕ) (e : Fin (L + 1) → ℕ),
      D * wordOp D C L e =
        wordOp D C L (Function.update e (Fin.last L) (e (Fin.last L) + 1))
  | 0, e => by
      simp only [wordOp, Fin.last_zero, Function.update_self, pow_succ']
  | L + 1, e => by
      simp only [wordOp, Function.update_self, pow_succ', mul_assoc]
      have hfun : (fun r : Fin (L + 1) => e r.castSucc) =
          (fun r : Fin (L + 1) =>
            Function.update e (Fin.last (L + 1)) (e (Fin.last (L + 1)) + 1) r.castSucc) :=
        funext fun r => (Function.update_of_ne (Fin.castSucc_lt_last r).ne _ e).symm
      rw [hfun]

lemma mul_wordOp_coup {R : Type*} [Ring R] (D C : R) (L : ℕ) (e : Fin (L + 1) → ℕ) :
    C * wordOp D C L e = wordOp D C (L + 1) (Fin.snoc e 0) := by
  simp only [wordOp, Fin.snoc_last, pow_zero, one_mul, Fin.snoc_castSucc]

/-- Exact expansion `(D + C) ^ m = ∑_{L=0}^m ∑_{e ∈ expTuples L (m - L)} wordOp D C L e`. -/
theorem add_pow_eq_sum_wordOp {R : Type*} [Ring R] (D C : R) :
    ∀ m : ℕ, (D + C) ^ m =
      ∑ L ∈ Finset.range (m + 1), ∑ e ∈ expTuples L (m - L), wordOp D C L e := by
  intro m
  induction m with
  | zero =>
    have h0 : expTuples 0 0 = {fun _ => 0} := by
      ext e
      simp only [mem_expTuples, Finset.mem_singleton]
      exact ⟨fun h => funext fun r => by fin_cases r; simpa using h, fun h => by rw [h]; simp⟩
    simp [h0, wordOp]
  | succ m ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hD : ∑ L ∈ Finset.range (m + 1), D * ∑ e ∈ expTuples L (m - L), wordOp D C L e =
        ∑ L ∈ Finset.range (m + 1),
          ∑ e ∈ (expTuples L (m + 1 - L)).filter (fun e => 1 ≤ e (Fin.last L)),
            wordOp D C L e := by
      refine Finset.sum_congr rfl fun L hL => ?_
      have hLm : L ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hL)
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun e _ => Function.update e (Fin.last L) (e (Fin.last L) + 1))
        ?_ ?_ ?_ ?_
      · intro e he
        rw [mem_expTuples] at he
        refine Finset.mem_filter.mpr ⟨mem_expTuples.mpr ?_, by simp⟩
        rw [Fin.sum_univ_castSucc, Function.update_self]
        have hcs : ∑ r : Fin L, Function.update e (Fin.last L) (e (Fin.last L) + 1) r.castSucc =
            ∑ r : Fin L, e r.castSucc :=
          Finset.sum_congr rfl fun r _ => Function.update_of_ne (Fin.castSucc_lt_last r).ne _ _
        rw [hcs]
        rw [Fin.sum_univ_castSucc] at he
        omega
      · intro e₁ _ e₂ _ heq
        funext r
        by_cases hr : r = Fin.last L
        · subst hr
          have := congrFun heq (Fin.last L)
          simp only [Function.update_self] at this
          omega
        · have := congrFun heq r
          simpa only [Function.update_of_ne hr] using this
      · intro e he
        have hesum := mem_expTuples.mp (Finset.mem_filter.mp he).1
        have hepos : 1 ≤ e (Fin.last L) := (Finset.mem_filter.mp he).2
        let e' := Function.update e (Fin.last L) (e (Fin.last L) - 1)
        refine ⟨e', mem_expTuples.mpr ?_, ?_⟩
        · rw [Fin.sum_univ_castSucc] at hesum ⊢
          have hcs : ∑ r : Fin L, e' r.castSucc = ∑ r : Fin L, e r.castSucc :=
            Finset.sum_congr rfl fun r _ => Function.update_of_ne (Fin.castSucc_lt_last r).ne _ _
          rw [hcs]; simp only [e', Function.update_self]; omega
        · funext r
          by_cases hr : r = Fin.last L
          · subst hr; simp only [e', Function.update_self]; omega
          · simp only [e', Function.update_of_ne hr]
      · intro e _; exact mul_wordOp_diag D C L e
    have hC : ∑ L ∈ Finset.range (m + 1), C * ∑ e ∈ expTuples L (m - L), wordOp D C L e =
        ∑ L ∈ Finset.range (m + 1),
          ∑ e ∈ (expTuples (L + 1) (m + 1 - (L + 1))).filter (fun e => e (Fin.last (L + 1)) = 0),
            wordOp D C (L + 1) e := by
      refine Finset.sum_congr rfl fun L hL => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun e _ => Fin.snoc e 0) ?_ ?_ ?_ ?_
      · intro e he
        rw [mem_expTuples] at he
        refine Finset.mem_filter.mpr ⟨mem_expTuples.mpr ?_, by simp⟩
        rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]
        simp only [Fin.snoc_castSucc, Nat.succ_sub_succ_eq_sub]
        exact he
      · intro e₁ _ e₂ _ heq
        funext r
        have := congrFun heq r.castSucc
        simpa only [Fin.snoc_castSucc] using this
      · intro e he
        have hesum := mem_expTuples.mp (Finset.mem_filter.mp he).1
        have he0 : e (Fin.last (L + 1)) = 0 := (Finset.mem_filter.mp he).2
        refine ⟨fun r => e r.castSucc, mem_expTuples.mpr ?_, ?_⟩
        · rw [Fin.sum_univ_castSucc, he0, add_zero, Nat.succ_sub_succ_eq_sub] at hesum
          exact hesum
        · funext r
          refine Fin.lastCases ?_ (fun j => by simp) r
          simp [he0]
      · intro e _; exact mul_wordOp_coup D C L e
    rw [hD, hC]
    -- Reindex RHS `Finset.range (m + 2)` by splitting `0` and `L + 1`
    rw [Finset.sum_range_succ (fun L => ∑ e ∈ expTuples L (m + 1 - L), wordOp D C L e) (m + 1)]
    have hsplit_all : ∀ L ∈ Finset.range (m + 1),
        ∑ e ∈ expTuples L (m + 1 - L), wordOp D C L e =
          (∑ e ∈ (expTuples L (m + 1 - L)).filter (fun e => 1 ≤ e (Fin.last L)), wordOp D C L e) +
          (∑ e ∈ (expTuples L (m + 1 - L)).filter (fun e => e (Fin.last L) = 0), wordOp D C L e) := by
      intro L _
      have hpart := (Finset.sum_filter_add_sum_filter_not (expTuples L (m + 1 - L))
        (fun e => 1 ≤ e (Fin.last L)) (fun e => wordOp D C L e)).symm
      rw [hpart]
      congr 1
      refine Finset.sum_congr (by
        ext e; simp only [Finset.mem_filter]
        exact and_congr_right fun _ => by omega) fun _ _ => rfl
    have h0zero : ∑ e ∈ (expTuples 0 (m + 1 - 0)).filter (fun e => e (Fin.last 0) = 0),
        wordOp D C 0 e = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hs := mem_expTuples.mp (Finset.mem_filter.mp he).1
      have hz := (Finset.mem_filter.mp he).2
      have hs' : e 0 = m + 1 := by simpa using hs
      have hz' : e 0 = 0 := by simpa using hz
      omega
    have htop1 : ∑ e ∈ expTuples (m + 1) (m + 1 - (m + 1)), wordOp D C (m + 1) e =
        ∑ e ∈ (expTuples (m + 1) (m + 1 - (m + 1))).filter (fun e => e (Fin.last (m + 1)) = 0),
          wordOp D C (m + 1) e := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [Finset.mem_filter, iff_self_and, mem_expTuples, Nat.sub_self]
      intro hs
      have hle : e (Fin.last (m + 1)) ≤ ∑ r, e r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    rw [Finset.sum_congr rfl hsplit_all, Finset.sum_add_distrib, htop1]
    have hshiftC :
        (∑ L ∈ Finset.range (m + 1),
          ∑ e ∈ (expTuples L (m + 1 - L)).filter (fun e => e (Fin.last L) = 0), wordOp D C L e) +
        (∑ e ∈ (expTuples (m + 1) (m + 1 - (m + 1))).filter (fun e => e (Fin.last (m + 1)) = 0),
          wordOp D C (m + 1) e) =
        ∑ L ∈ Finset.range (m + 1),
          ∑ e ∈ (expTuples (L + 1) (m + 1 - (L + 1))).filter (fun e => e (Fin.last (L + 1)) = 0),
            wordOp D C (L + 1) e := by
      rw [← Finset.sum_range_succ (fun L =>
        ∑ e ∈ (expTuples L (m + 1 - L)).filter (fun e => e (Fin.last L) = 0), wordOp D C L e) (m + 1),
        Finset.sum_range_succ', h0zero, add_zero]
    rw [add_assoc, hshiftC]

/-! ### Operator-norm product `HasSum` and `pathWordOp` expansion -/

/-- Left and right multiplication by a fixed bounded operator as continuous linear maps. -/
noncomputable def lmulCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
  LinearMap.mkContinuous
    { toFun := fun X => A * X
      map_add' := fun X Y => mul_add A X Y
      map_smul' := fun c X => mul_smul_comm c A X }
    ‖A‖ fun X => ContinuousLinearMap.opNorm_comp_le A X

noncomputable def rmulCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] E) : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
  LinearMap.mkContinuous
    { toFun := fun X => X * B
      map_add' := fun X Y => add_mul X Y B
      map_smul' := fun c X => smul_mul_assoc c X B }
    ‖B‖ fun X => (ContinuousLinearMap.opNorm_comp_le X B).trans_eq (mul_comm _ _)

/-- Summability of a nonnegative product `f a * g b` over arbitrary index types `α × β`. -/
lemma summable_prod_mul_gen {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  classical
  refine summable_of_sum_le (c := (∑' a, f a) * (∑' b, g b))
    (fun p => mul_nonneg (hf0 _) (hg0 _)) fun s => ?_
  have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ s, f p.1 * g p.2
      ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hf0 _) (hg0 _)
    _ = (∑ a ∈ s.image Prod.fst, f a) * (∑ b ∈ s.image Prod.snd, g b) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ ≤ (∑' a, f a) * (∑' b, g b) :=
        mul_le_mul (hf.sum_le_tsum _ fun a _ => hf0 a) (hg.sum_le_tsum _ fun b _ => hg0 b)
          (Finset.sum_nonneg fun b _ => hg0 b) (tsum_nonneg hf0)

/-- Product of two absolutely norm-summable operator series in `E →L[ℂ] E`. -/
lemma hasSum_mul_of_summable_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {α β : Type*} {f : α → (E →L[ℂ] E)} {g : β → (E →L[ℂ] E)}
    {S T : E →L[ℂ] E} (hf : HasSum f S) (hg : HasSum g T)
    (hfn : Summable fun a => ‖f a‖) (hgn : Summable fun b => ‖g b‖) :
    HasSum (fun p : α × β => f p.1 * g p.2) (S * T) ∧
    Summable (fun p : α × β => ‖f p.1 * g p.2‖) := by
  have hprod : Summable fun p : α × β => ‖f p.1‖ * ‖g p.2‖ :=
    summable_prod_mul_gen (f := fun a => ‖f a‖) (g := fun b => ‖g b‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hfn hgn
  have hnorm : Summable fun p : α × β => ‖f p.1 * g p.2‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => ContinuousLinearMap.opNorm_comp_le (f p.1) (g p.2)) hprod
  have hsum : Summable fun p : α × β => f p.1 * g p.2 := hnorm.of_norm
  refine ⟨?_, hnorm⟩
  rw [hsum.hasSum_iff, hsum.tsum_prod]
  have hinner : ∀ a : α, ∑' b : β, f a * g b = f a * T := fun a =>
    (hg.mapL (lmulCLM (f a))).tsum_eq
  simp_rw [hinner]
  exact (hf.mapL (rmulCLM T)).tsum_eq

/-- Diagonal and off-diagonal parts of `T_V = lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V`. -/
noncomputable def diagPart (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (V : Set ℕ) :
    CountSp d.κ →L[ℂ] CountSp d.κ :=
  lpProjOn d.κ V ∘L lpDiagCLM d.κ d.diag hB ∘L lpProjOn d.κ V

noncomputable def offPart (d : WFBaseData) (V : Set ℕ) : CountSp d.κ →L[ℂ] CountSp d.κ :=
  lpProjOn d.κ V ∘L (∑' qp : ℕ × ℕ, offTerm d qp) ∘L lpProjOn d.κ V

lemma compOp_eq_diagPart_add_offPart (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (V : Set ℕ) :
    compOp d hB V = diagPart d hB V + offPart d V := by
  rw [compOp, op_eq_diag_add_tsum, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rfl

open Classical in
lemma diagPart_pow_apply (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (V : Set ℕ)
    (x : CountSp d.κ) (q : ℕ) :
    ∀ e : ℕ, ((diagPart d hB V) ^ e) x q =
      if e = 0 then x q else if q ∈ V then (d.diag q ^ e) (x q) else 0 := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ']
    change diagPart d hB V (((diagPart d hB V) ^ e) x) q = _
    have hne : e + 1 ≠ 0 := Nat.succ_ne_zero e
    rw [ite_eq_right hne]
    by_cases hq : q ∈ V
    · rw [ite_eq_left hq]
      change lpProjOn d.κ V (lpDiagCLM d.κ d.diag hB (lpProjOn d.κ V (((diagPart d hB V) ^ e) x))) q = _
      rw [CountOp.lpProjOn_apply_mem d.κ hq, CountOp.lpDiagCLM_apply,
        CountOp.lpProjOn_apply_mem d.κ hq, ih]
      cases e with
      | zero => simp [pow_one]
      | succ k =>
        rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_left hq, pow_succ' (d.diag q) (k + 1)]
        rfl
    · rw [ite_eq_right hq]
      exact CountOp.lpProjOn_apply_notMem d.κ hq _

lemma diagPart_pow_lpIncl (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (V : Set ℕ)
    {q : ℕ} (hq : q ∈ V) (e : ℕ) (v : BlockSp (d.κ q)) :
    ((diagPart d hB V) ^ e) (lpIncl d.κ q v) = lpIncl d.κ q ((d.diag q ^ e) v) := by
  refine lp.ext (funext fun r => ?_)
  rw [diagPart_pow_apply]
  by_cases hr : r = q
  · subst hr
    cases e with
    | zero => simp [CountOp.lpIncl_apply_self]
    | succ k => simp [hq, CountOp.lpIncl_apply_self]
  · cases e with
    | zero => simp [CountOp.lpIncl_apply_ne d.κ hr]
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), CountOp.lpIncl_apply_ne d.κ hr,
        CountOp.lpIncl_apply_ne d.κ hr, map_zero]
      split_ifs <;> rfl

lemma lpProj_diagPart_pow (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (V : Set ℕ)
    {q : ℕ} (hq : q ∈ V) (e : ℕ) :
    lpProj d.κ q ∘L ((diagPart d hB V) ^ e) = (d.diag q ^ e) ∘L lpProj d.κ q := by
  ext x
  change ((diagPart d hB V) ^ e) x q = (d.diag q ^ e) (x q)
  rw [diagPart_pow_apply]
  cases e with
  | zero => simp
  | succ k => simp [hq]

/-- Operator associated to a single `(L + 1)`-vertex path `a : Fin (L + 1) → ℕ` and exponents `e`. -/
noncomputable def pathWordOp (d : WFBaseData) (V : Set ℕ) :
    ∀ (L : ℕ), (Fin (L + 1) → ℕ) → (Fin (L + 1) → ℕ) → (CountSp d.κ →L[ℂ] CountSp d.κ)
  | 0, e, a => by
      classical
      exact if a 0 ∈ V then lpIncl d.κ (a 0) ∘L (d.diag (a 0) ^ e 0) ∘L lpProj d.κ (a 0) else 0
  | L + 1, e, a => by
      classical
      exact if a (Fin.last (L + 1)) ∈ V ∧ a (Fin.castSucc (Fin.last L)) ∈ V ∧
          d.ord.lt (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L))) then
        (lpIncl d.κ (a (Fin.last (L + 1))) ∘L
          (d.diag (a (Fin.last (L + 1))) ^ e (Fin.last (L + 1))) ∘L
          d.coup (a (Fin.last (L + 1))) (a (Fin.castSucc (Fin.last L))) ∘L
          lpProj d.κ (a (Fin.castSucc (Fin.last L)))) ∘L
        pathWordOp d V L (fun r => e r.castSucc) (fun r => a r.castSucc)
      else 0

/-- Edge operator for one `(q, p)` coupling followed by `D_V^{e_top}`. -/
noncomputable def edgeOp (d : WFBaseData) (V : Set ℕ) (e_top : ℕ) (qp : ℕ × ℕ) :
    CountSp d.κ →L[ℂ] CountSp d.κ := by
  classical
  exact if qp.1 ∈ V ∧ qp.2 ∈ V ∧ d.ord.lt qp.1 qp.2 then
    lpIncl d.κ qp.1 ∘L (d.diag qp.1 ^ e_top) ∘L d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2
  else 0

lemma hasSum_edgeOp (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (V : Set ℕ) (e_top : ℕ) :
    HasSum (edgeOp d V e_top) (((diagPart d hB V) ^ e_top) * offPart d V) ∧
    Summable (fun qp => ‖edgeOp d V e_top qp‖) := by
  classical
  have h1 : HasSum (fun qp => (((diagPart d hB V) ^ e_top) * lpProjOn d.κ V) * offTerm d qp *
      lpProjOn d.κ V) (((diagPart d hB V) ^ e_top) * offPart d V) := by
    have h := ((summable_offTerm d hd).hasSum.mapL
      (lmulCLM (((diagPart d hB V) ^ e_top) * lpProjOn d.κ V))).mapL
      (rmulCLM (lpProjOn d.κ V))
    have htarget : (((diagPart d hB V) ^ e_top) * lpProjOn d.κ V) *
        (∑' qp : ℕ × ℕ, offTerm d qp) * lpProjOn d.κ V =
        ((diagPart d hB V) ^ e_top) * offPart d V := by
      unfold offPart
      change (((diagPart d hB V) ^ e_top) * lpProjOn d.κ V) *
        (∑' qp : ℕ × ℕ, offTerm d qp) * lpProjOn d.κ V =
        ((diagPart d hB V) ^ e_top) * (lpProjOn d.κ V * (∑' qp : ℕ × ℕ, offTerm d qp) * lpProjOn d.κ V)
      simp only [mul_assoc]
    rwa [← htarget]
  have heq : ∀ qp : ℕ × ℕ,
      (((diagPart d hB V) ^ e_top) * lpProjOn d.κ V) * offTerm d qp * lpProjOn d.κ V =
        edgeOp d V e_top qp := by
    intro qp
    unfold edgeOp offTerm
    ext x r
    by_cases hcond : qp.1 ∈ V ∧ qp.2 ∈ V ∧ d.ord.lt qp.1 qp.2
    · rw [ite_eq_left hcond, ite_eq_left hcond.2.2]
      change ((diagPart d hB V) ^ e_top) (lpProjOn d.κ V
        (lpIncl d.κ qp.1 (d.coup qp.1 qp.2 (lpProjOn d.κ V x qp.2)))) r =
        lpIncl d.κ qp.1 ((d.diag qp.1 ^ e_top) (d.coup qp.1 qp.2 (x qp.2))) r
      rw [CountOp.lpProjOn_apply_mem d.κ hcond.2.1]
      have hfix : lpProjOn d.κ V (lpIncl d.κ qp.1 (d.coup qp.1 qp.2 (x qp.2))) =
          lpIncl d.κ qp.1 (d.coup qp.1 qp.2 (x qp.2)) := by
        refine lp.ext (funext fun k => ?_)
        by_cases hk : k = qp.1
        · subst hk; exact CountOp.lpProjOn_apply_mem d.κ hcond.1 _
        · rw [CountOp.lpProjOn_apply, CountOp.lpIncl_apply_ne d.κ hk]; split_ifs <;> rfl
      rw [hfix, diagPart_pow_lpIncl d hB V hcond.1]
    · rw [ite_eq_right hcond]
      by_cases hlt : d.ord.lt qp.1 qp.2
      · rw [ite_eq_left hlt]
        change ((diagPart d hB V) ^ e_top) (lpProjOn d.κ V
          (lpIncl d.κ qp.1 (d.coup qp.1 qp.2 (lpProjOn d.κ V x qp.2)))) r = 0
        by_cases hq2 : qp.2 ∈ V
        · have hq1 : qp.1 ∉ V := fun h1' => hcond ⟨h1', hq2, hlt⟩
          have h0 : lpProjOn d.κ V (lpIncl d.κ qp.1 (d.coup qp.1 qp.2 (lpProjOn d.κ V x qp.2))) = 0 := by
            refine lp.ext (funext fun k => ?_)
            by_cases hk : k = qp.1
            · subst hk; exact CountOp.lpProjOn_apply_notMem d.κ hq1 _
            · rw [CountOp.lpProjOn_apply, CountOp.lpIncl_apply_ne d.κ hk]; split_ifs <;> rfl
          rw [h0, map_zero]; rfl
        · rw [CountOp.lpProjOn_apply_notMem d.κ hq2, map_zero, map_zero, map_zero, map_zero]; rfl
      · rw [ite_eq_right hlt]; simp
  refine ⟨h1.congr_fun fun qp => (heq qp).symm, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun qp => ?_)
    (summable_prod_mul (fun _ => by positivity) (fun _ => by positivity)
      summable_inv_two_succ summable_inv_four_succ).1
  unfold edgeOp
  split_ifs with hcond
  · calc ‖lpIncl d.κ qp.1 ∘L (d.diag qp.1 ^ e_top) ∘L d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2‖
        ≤ ‖lpIncl d.κ qp.1‖ * (‖d.diag qp.1 ^ e_top‖ * (‖d.coup qp.1 qp.2‖ * ‖lpProj d.κ qp.2‖)) := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                (ContinuousLinearMap.opNorm_nonneg _))) (ContinuousLinearMap.opNorm_nonneg _))
      _ ≤ 1 * (1 * ((((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1)) * 1)) := by
          refine mul_le_mul (CountOp.norm_lpIncl_le d.κ qp.1)
            (mul_le_mul (norm_diag_pow_le_one d hB qp.1 e_top)
              (mul_le_mul (good_coup d hd hcond.2.2).1 (CountOp.norm_lpProj_le d.κ qp.2)
                (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
              (by positivity) zero_le_one)
            (by positivity) zero_le_one
      _ = ((2 : ℝ)⁻¹) ^ (qp.1 + 1) * ((4 : ℝ)⁻¹) ^ (qp.2 + 1) := by ring
  · rw [norm_zero]; positivity

/-- Support of `pathWordOp d V L e a`: output lies in block `a (Fin.last L)`. -/
lemma pathWordOp_coord_ne (d : WFBaseData) (V : Set ℕ) :
    ∀ (L : ℕ) (e a : Fin (L + 1) → ℕ) (x : CountSp d.κ) {r : ℕ},
      r ≠ a (Fin.last L) → pathWordOp d V L e a x r = 0
  | 0, e, a, x, r, hr => by
      classical
      unfold pathWordOp
      split_ifs
      · exact CountOp.lpIncl_apply_ne d.κ hr _
      · rfl
  | L + 1, e, a, x, r, hr => by
      classical
      unfold pathWordOp
      split_ifs
      · exact CountOp.lpIncl_apply_ne d.κ hr _
      · rfl

/-- Exact operator-norm `HasSum` expansion of `wordOp (diagPart d hB V) (offPart d V) L e` for
`L ≥ 1` over all paths `a : Fin (L + 1) → ℕ`. -/
theorem hasSum_pathWordOp (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (V : Set ℕ) :
    ∀ (L : ℕ) (e : Fin (L + 2) → ℕ),
      HasSum (pathWordOp d V (L + 1) e) (wordOp (diagPart d hB V) (offPart d V) (L + 1) e) ∧
      Summable (fun a => ‖pathWordOp d V (L + 1) e a‖) := by
  intro L
  induction L with
  | zero =>
    intro e
    obtain ⟨hEdge, hEdgeN⟩ := hasSum_edgeOp d hB hd V (e (Fin.last 1))
    have h1 : HasSum (fun qp : ℕ × ℕ => edgeOp d V (e (Fin.last 1)) qp * (diagPart d hB V) ^ e 0)
        (wordOp (diagPart d hB V) (offPart d V) 1 e) := by
      have h := hEdge.mapL (rmulCLM ((diagPart d hB V) ^ e 0))
      exact h
    let equiv : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
      { toFun := fun a => (a (Fin.last 1), a (Fin.castSucc (Fin.last 0)))
        invFun := fun qp => Fin.snoc (fun _ : Fin 1 => qp.2) qp.1
        left_inv := fun a => funext fun r => by fin_cases r <;> rfl
        right_inv := fun qp => rfl }
    have heq : ∀ a : Fin 2 → ℕ,
        edgeOp d V (e (Fin.last 1)) (equiv a) * (diagPart d hB V) ^ e 0 =
          pathWordOp d V 1 e a := by
      intro a
      classical
      have heqa : equiv a = (a (Fin.last 1), a (Fin.castSucc (Fin.last 0))) := rfl
      rw [heqa]
      unfold edgeOp
      conv_rhs => unfold pathWordOp
      by_cases hcond : a (Fin.last 1) ∈ V ∧ a (Fin.castSucc (Fin.last 0)) ∈ V ∧
          d.ord.lt (a (Fin.last 1)) (a (Fin.castSucc (Fin.last 0)))
      · rw [ite_eq_left hcond, ite_eq_left hcond]
        have ha0 : (fun r : Fin 1 => a r.castSucc) 0 ∈ V := hcond.2.1
        unfold pathWordOp
        rw [ite_eq_left ha0]
        ext x r
        change lpIncl d.κ (a (Fin.last 1)) ((d.diag (a (Fin.last 1)) ^ e (Fin.last 1))
          (d.coup (a (Fin.last 1)) (a (Fin.castSucc (Fin.last 0)))
            (((diagPart d hB V) ^ e 0) x (a (Fin.castSucc (Fin.last 0)))))) r =
          lpIncl d.κ (a (Fin.last 1)) ((d.diag (a (Fin.last 1)) ^ e (Fin.last 1))
            (d.coup (a (Fin.last 1)) (a (Fin.castSucc (Fin.last 0)))
              (lpIncl d.κ (a (Fin.castSucc (Fin.last 0)))
                ((d.diag (a (Fin.castSucc (Fin.last 0))) ^ e (Fin.castSucc (Fin.last 0)))
                  (x (a (Fin.castSucc (Fin.last 0))))) (a (Fin.castSucc (Fin.last 0)))))) r
        rw [CountOp.lpIncl_apply_self,
          show ((diagPart d hB V) ^ e 0) x (a (Fin.castSucc (Fin.last 0))) =
            (d.diag (a (Fin.castSucc (Fin.last 0))) ^ e 0) (x (a (Fin.castSucc (Fin.last 0)))) from
            DFunLike.congr_fun (lpProj_diagPart_pow d hB V hcond.2.1 (e 0)) x]
        rfl
      · rw [ite_eq_right hcond, ite_eq_right hcond, zero_mul]
    have h2 : HasSum (fun a : Fin 2 → ℕ => pathWordOp d V 1 e a)
        (wordOp (diagPart d hB V) (offPart d V) 1 e) :=
      ((equiv.hasSum_iff).mpr h1).congr_fun fun a => (heq a).symm
    have hN : Summable fun a : Fin 2 → ℕ => ‖pathWordOp d V 1 e a‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
        ((equiv.summable_iff).mpr (hEdgeN.mul_right ‖(diagPart d hB V) ^ e 0‖))
      rw [← heq a]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    exact ⟨h2, hN⟩
  | succ L ih =>
    intro e
    let e' : Fin (L + 2) → ℕ := fun r => e r.castSucc
    obtain ⟨hPrev, hPrevN⟩ := ih e'
    obtain ⟨hEdge, hEdgeN⟩ := hasSum_edgeOp d hB hd V (e (Fin.last (L + 2)))
    obtain ⟨hProd, hProdN⟩ := hasSum_mul_of_summable_norm hEdge hPrev hEdgeN hPrevN
    let emb : (Fin (L + 3) → ℕ) → (ℕ × ℕ) × (Fin (L + 2) → ℕ) :=
      fun a => ((a (Fin.last (L + 2)), a (Fin.castSucc (Fin.last (L + 1)))), fun r => a r.castSucc)
    have hemb_inj : Function.Injective emb := by
      intro a₁ a₂ h
      have h1 := congrArg (fun z => z.1.1) h
      have h2 := congrArg Prod.snd h
      funext r
      refine Fin.lastCases h1 (fun j => congrFun h2 j) r
    have hsupp : ∀ z : (ℕ × ℕ) × (Fin (L + 2) → ℕ), z ∉ Set.range emb →
        edgeOp d V (e (Fin.last (L + 2))) z.1 * pathWordOp d V (L + 1) e' z.2 = 0 := by
      rintro ⟨⟨q, p⟩, a'⟩ hz
      have hne : p ≠ a' (Fin.last (L + 1)) := by
        intro heq
        apply hz
        refine ⟨Fin.snoc a' q, ?_⟩
        dsimp only [emb]
        refine Prod.ext (Prod.ext (by simp) ?_) ?_
        · rw [Fin.snoc_castSucc]; exact heq.symm
        · funext r; simp
      classical
      unfold edgeOp
      split_ifs
      · ext x r
        change lpIncl d.κ q ((d.diag q ^ e (Fin.last (L + 2)))
          (d.coup q p (pathWordOp d V (L + 1) e' a' x p))) r = 0
        rw [pathWordOp_coord_ne d V (L + 1) e' a' x hne, map_zero, map_zero, map_zero]
        rfl
      · rw [zero_mul]
    have hComp : ∀ a : Fin (L + 3) → ℕ,
        edgeOp d V (e (Fin.last (L + 2))) (emb a).1 * pathWordOp d V (L + 1) e' (emb a).2 =
          pathWordOp d V (L + 2) e a := by
      intro a
      classical
      unfold edgeOp
      conv_rhs => unfold pathWordOp
      dsimp only [emb, e']
      split_ifs
      · rfl
      · exact zero_mul _
    have hRes := (hemb_inj.hasSum_iff hsupp).mpr hProd
    have hResN : Summable fun a => ‖pathWordOp d V (L + 2) e a‖ := by
      have h1 : Summable fun a => ‖edgeOp d V (e (Fin.last (L + 2))) (emb a).1 *
          pathWordOp d V (L + 1) e' (emb a).2‖ :=
        hProdN.comp_injective hemb_inj
      exact h1.congr fun a => congrArg norm (hComp a)
    refine ⟨hRes.congr_fun fun a => (hComp a).symm, hResN⟩

end WFPathProof

end ISP
