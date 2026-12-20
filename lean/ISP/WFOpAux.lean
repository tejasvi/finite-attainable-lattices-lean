import ISP.Spec22
import ISP.CountOp

/-!
# Section 11 operator API for `WFBaseData`

Shared operator helpers for `WFBaseData` under `GoodBase`:
* accessors for `GoodBase` and order-compatibility helpers for `d.ord` and `d.wo`;
* product summability and geometric series for `2⁻¹` and `4⁻¹`;
* absolute operator-norm summability of the off-diagonal sum in `d.op hB`, coordinate formula
  `(d.op hB x) q = d.diag q (x q) + ∑'_p (if q < p then d.coup q p (x p) else 0)`, and compression
  `compOp d hB S` on subsets `S ⊆ ℕ` (including `d.ord`-lower-set invariance).
-/

namespace ISP

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology

namespace WFQnProof

/-! ### Accessors for `WFBaseData.GoodBase` and order helpers -/

lemma good_wf (d : WFBaseData) (hd : d.GoodBase) : WellFounded d.wo.lt := hd.1

lemma good_wo_lt (d : WFBaseData) (hd : d.GoodBase) {q p : ℕ} (h : d.ord.lt q p) : d.wo.lt q p :=
  hd.2.1 q p h

lemma ord_eq_or_lt (d : WFBaseData) {a b : ℕ} (h : d.ord.le a b) : a = b ∨ d.ord.lt a b := by
  by_cases hab : a = b
  · exact Or.inl hab
  · exact Or.inr ((d.ord.lt_iff_le_not_ge a b).mpr ⟨h, fun hba => hab (d.ord.le_antisymm a b h hba)⟩)

lemma ord_le_of_lt (d : WFBaseData) {a b : ℕ} (h : d.ord.lt a b) : d.ord.le a b :=
  ((d.ord.lt_iff_le_not_ge a b).mp h).1

lemma ord_lt_irrefl (d : WFBaseData) (a : ℕ) : ¬ d.ord.lt a a := fun h =>
  ((d.ord.lt_iff_le_not_ge a a).mp h).2 (d.ord.le_refl a)

lemma wo_eq_or_lt (d : WFBaseData) {a b : ℕ} (h : d.wo.le a b) : a = b ∨ d.wo.lt a b := by
  by_cases hab : a = b
  · exact Or.inl hab
  · exact Or.inr ((d.wo.lt_iff_le_not_ge a b).mpr ⟨h, fun hba => hab (d.wo.le_antisymm a b h hba)⟩)

lemma wo_le_of_lt (d : WFBaseData) {a b : ℕ} (h : d.wo.lt a b) : d.wo.le a b :=
  ((d.wo.lt_iff_le_not_ge a b).mp h).1

lemma wo_lt_irrefl (d : WFBaseData) (a : ℕ) : ¬ d.wo.lt a a := fun h =>
  ((d.wo.lt_iff_le_not_ge a a).mp h).2 (d.wo.le_refl a)

lemma wo_lt_of_le_of_lt (d : WFBaseData) {a b c : ℕ} (hab : d.wo.le a b) (hbc : d.wo.lt b c) :
    d.wo.lt a c := by
  have h1 := (d.wo.lt_iff_le_not_ge b c).mp hbc
  exact (d.wo.lt_iff_le_not_ge a c).mpr
    ⟨d.wo.le_trans a b c hab h1.1, fun hca => h1.2 (d.wo.le_trans c a b hca hab)⟩

lemma wo_lt_of_lt_of_le (d : WFBaseData) {a b c : ℕ} (hab : d.wo.lt a b) (hbc : d.wo.le b c) :
    d.wo.lt a c := by
  have h1 := (d.wo.lt_iff_le_not_ge a b).mp hab
  exact (d.wo.lt_iff_le_not_ge a c).mpr
    ⟨d.wo.le_trans a b c h1.1 hbc, fun hca => h1.2 (d.wo.le_trans b c a hbc hca)⟩

lemma wo_lt_trans (d : WFBaseData) {a b c : ℕ} (hab : d.wo.lt a b) (hbc : d.wo.lt b c) :
    d.wo.lt a c :=
  wo_lt_of_le_of_lt d (wo_le_of_lt d hab) hbc

lemma wo_lt_of_not_le (d : WFBaseData) {a b : ℕ} (h : ¬ d.wo.le b a) : d.wo.lt a b := by
  rcases d.wo.le_total a b with hab | hba
  · exact (d.wo.lt_iff_le_not_ge a b).mpr ⟨hab, h⟩
  · exact (h hba).elim

lemma good_wo_le (d : WFBaseData) (hd : d.GoodBase) {q p : ℕ} (h : d.ord.le q p) : d.wo.le q p := by
  rcases ord_eq_or_lt d h with rfl | hlt
  · exact d.wo.le_refl _
  · exact wo_le_of_lt d (hd.2.1 q p hlt)

lemma good_inf (d : WFBaseData) (hd : d.GoodBase) {p : ℕ} (hp : d.κ p = true) :
    IsTransitive (d.B p) ∧ ‖d.B p‖ ≤ 1 ∧ spectralRadius ℂ (d.B p) = 0 ∧
    TVProps (d.B p) (d.u p) (d.m p) (d.ψ p) ∧ 0 < d.β p ∧ d.β p ≤ 1 :=
  hd.2.2.1 p hp

lemma good_coup_range (d : WFBaseData) (hd : d.GoodBase) {q p : ℕ}
    (h : d.ord.lt q p) (hq : d.κ q = true) :
    ∃ f : BlockSp (d.κ p) →L[ℂ] ℂ, ∀ x, blockAsEll2 (d.κ q) (d.coup q p x) = f x • d.u q :=
  hd.2.2.2.1 q p h hq

lemma good_zeta (d : WFBaseData) (hd : d.GoodBase) {i : ℕ} (hi : d.κ i = true) :
    Antitone (d.ζ i) ∧ ∀ s, 0 < d.ζ i s :=
  hd.2.2.2.2.1 i hi

lemma good_diag_decay (d : WFBaseData) (hd : d.GoodBase) {p : ℕ} (hp : d.κ p = true)
    {e : ℕ} (he : 1 ≤ e) :
    ‖((d.β p : ℂ) • d.B p) ^ e‖ ≤ ((4 : ℝ)⁻¹) ^ ((p + 1) * e) ∧
    ∀ i, d.wo.lt i p → d.κ i = true → (if i < p then 1 else i + 1) ≤ e →
      ‖((d.β p : ℂ) • d.B p) ^ e‖ ≤ d.ζ i (4 * (p + 1) ^ 2 * e) :=
  hd.2.2.2.2.2.1 p hp e he

lemma good_coup (d : WFBaseData) (hd : d.GoodBase) {q p : ℕ} (h : d.ord.lt q p) :
    ‖d.coup q p‖ ≤ ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) ∧
    ∀ i, d.wo.lt i p → d.κ i = true → i < p →
      ‖d.coup q p‖ ≤ ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * d.ζ i (4 * (p + 1)) :=
  hd.2.2.2.2.2.2 q p h

/-! ### Geometric series and product summability -/

lemma summable_prod_mul {f g : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun qp : ℕ × ℕ => f qp.1 * g qp.2) ∧
    ∑' qp : ℕ × ℕ, f qp.1 * g qp.2 ≤ (∑' a, f a) * (∑' b, g b) := by
  classical
  have hle : ∀ s : Finset (ℕ × ℕ), ∑ qp ∈ s, f qp.1 * g qp.2 ≤ (∑' a, f a) * (∑' b, g b) := by
    intro s
    have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun qp hqp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hqp, Finset.mem_image_of_mem _ hqp⟩
    calc ∑ qp ∈ s, f qp.1 * g qp.2
        ≤ ∑ qp ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f qp.1 * g qp.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun qp _ _ => mul_nonneg (hf0 _) (hg0 _)
      _ = (∑ a ∈ s.image Prod.fst, f a) * (∑ b ∈ s.image Prod.snd, g b) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      _ ≤ (∑' a, f a) * (∑' b, g b) :=
          mul_le_mul (hf.sum_le_tsum _ fun a _ => hf0 a) (hg.sum_le_tsum _ fun b _ => hg0 b)
            (Finset.sum_nonneg fun b _ => hg0 b) (tsum_nonneg hf0)
  have hsum : Summable (fun qp : ℕ × ℕ => f qp.1 * g qp.2) :=
    summable_of_sum_le (fun qp => mul_nonneg (hf0 _) (hg0 _)) hle
  exact ⟨hsum, hsum.tsum_le_of_sum_le hle⟩

lemma summable_inv_two_succ : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ (n + 1)) := by
  have h : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  exact (h.mul_right ((2 : ℝ)⁻¹)).congr fun n => by rw [pow_succ]

lemma tsum_inv_two_succ : ∑' n : ℕ, ((2 : ℝ)⁻¹) ^ (n + 1) = 1 := by
  have h : (fun n : ℕ => ((2 : ℝ)⁻¹) ^ (n + 1)) = (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n * (2 : ℝ)⁻¹) :=
    funext fun n => pow_succ _ n
  rw [h, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

lemma summable_inv_four_succ : Summable (fun n : ℕ => ((4 : ℝ)⁻¹) ^ (n + 1)) := by
  have h : Summable (fun n : ℕ => ((4 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  exact (h.mul_right ((4 : ℝ)⁻¹)).congr fun n => by rw [pow_succ]

lemma tsum_inv_four_succ : ∑' n : ℕ, ((4 : ℝ)⁻¹) ^ (n + 1) = (3 : ℝ)⁻¹ := by
  have h : (fun n : ℕ => ((4 : ℝ)⁻¹) ^ (n + 1)) = (fun n : ℕ => ((4 : ℝ)⁻¹) ^ n * (4 : ℝ)⁻¹) :=
    funext fun n => pow_succ _ n
  rw [h, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

lemma tsum_inv_four_ge (n : ℕ) :
    ∑' p : ℕ, (if n ≤ p then ((4 : ℝ)⁻¹) ^ (p + 1) else 0) = (3 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ n := by
  have hs : Summable (fun p : ℕ => if n ≤ p then ((4 : ℝ)⁻¹) ^ (p + 1) else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; positivity]) summable_inv_four_succ
  have hsp := hs.sum_add_tsum_nat_add n
  have hfin : ∑ p ∈ Finset.range n, (if n ≤ p then ((4 : ℝ)⁻¹) ^ (p + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun p hp => by
      have hnot : ¬ n ≤ p := by have := Finset.mem_range.mp hp; omega
      simp [hnot]
  rw [hfin, zero_add] at hsp
  rw [← hsp]
  have hshift : (fun k : ℕ => if n ≤ k + n then ((4 : ℝ)⁻¹) ^ (k + n + 1) else 0) =
      (fun k : ℕ => ((4 : ℝ)⁻¹) ^ k * ((4 : ℝ)⁻¹) ^ (n + 1)) := by
    ext k
    have hle : n ≤ k + n := Nat.le_add_left n k
    simp only [hle, ↓reduceIte]
    rw [← pow_add, show k + (n + 1) = k + n + 1 by omega]
  rw [hshift, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num), pow_succ]
  ring

/-! ### Off-diagonal summability, coordinate formula, and subset compressions -/

/-- The `(q, p)`-entry of the off-diagonal sum in `WFBaseData.op`. -/
noncomputable def offTerm (d : WFBaseData) (qp : ℕ × ℕ) : CountSp d.κ →L[ℂ] CountSp d.κ := by
  classical
  exact if d.ord.lt qp.1 qp.2 then lpIncl d.κ qp.1 ∘L d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2 else 0

lemma op_eq_diag_add_tsum (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) :
    d.op hB = lpDiagCLM d.κ d.diag hB + ∑' qp : ℕ × ℕ, offTerm d qp := by
  classical rfl

lemma norm_offTerm_le (d : WFBaseData) (hd : d.GoodBase) (qp : ℕ × ℕ) :
    ‖offTerm d qp‖ ≤ ((2 : ℝ)⁻¹) ^ (qp.1 + 1) * ((4 : ℝ)⁻¹) ^ (qp.2 + 1) := by
  classical
  unfold offTerm
  split_ifs with hlt
  · calc ‖lpIncl d.κ qp.1 ∘L d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2‖
        ≤ ‖lpIncl d.κ qp.1‖ * ‖d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖lpIncl d.κ qp.1‖ * (‖d.coup qp.1 qp.2‖ * ‖lpProj d.κ qp.2‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ 1 * ((((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1)) * 1) :=
          mul_le_mul (CountOp.norm_lpIncl_le d.κ qp.1)
            (mul_le_mul (good_coup d hd hlt).1 (CountOp.norm_lpProj_le d.κ qp.2)
              (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
            (by positivity) zero_le_one
      _ = ((2 : ℝ)⁻¹) ^ (qp.1 + 1) * ((4 : ℝ)⁻¹) ^ (qp.2 + 1) := by ring
  · rw [norm_zero]; positivity

lemma summable_offTerm (d : WFBaseData) (hd : d.GoodBase) : Summable (offTerm d) :=
  Summable.of_norm_bounded
    (summable_prod_mul (fun _ => by positivity) (fun _ => by positivity)
      summable_inv_two_succ summable_inv_four_succ).1
    (norm_offTerm_le d hd)

open Classical in
lemma offTerm_apply_coord_self (d : WFBaseData) (q p : ℕ) (x : CountSp d.κ) :
    offTerm d (q, p) x q = if d.ord.lt q p then d.coup q p (x p) else 0 := by
  unfold offTerm
  by_cases hlt : d.ord.lt q p
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    exact CountOp.lpIncl_apply_self d.κ q _
  · rw [ite_eq_right hlt, ite_eq_right hlt]; rfl

lemma offTerm_apply_coord_ne (d : WFBaseData) {qp : ℕ × ℕ} {q : ℕ} (hne : qp.1 ≠ q)
    (x : CountSp d.κ) : offTerm d qp x q = 0 := by
  classical
  unfold offTerm
  split_ifs
  · exact CountOp.lpIncl_apply_ne d.κ (Ne.symm hne) _
  · rfl

open Classical in
lemma op_apply_hasSum (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (x : CountSp d.κ) (q : ℕ) :
    HasSum (fun p : ℕ => if d.ord.lt q p then d.coup q p (x p) else 0)
      (d.op hB x q - d.diag q (x q)) := by
  have heq : d.op hB x q - d.diag q (x q) = (∑' qp : ℕ × ℕ, offTerm d qp) x q := by
    rw [op_eq_diag_add_tsum, add_apply, lp.coeFn_add, Pi.add_apply]
    change d.diag q (x q) + (∑' qp : ℕ × ℕ, offTerm d qp) x q - d.diag q (x q) = _
    abel
  rw [heq]
  let ev : (CountSp d.κ →L[ℂ] CountSp d.κ) →L[ℂ] BlockSp (d.κ q) :=
    (lpProj d.κ q).comp (ContinuousLinearMap.apply ℂ (CountSp d.κ) x)
  have h1 : HasSum (fun qp : ℕ × ℕ => offTerm d qp x q) ((∑' qp : ℕ × ℕ, offTerm d qp) x q) :=
    (summable_offTerm d hd).hasSum.mapL ev
  have hinj : Function.Injective (Prod.mk q : ℕ → ℕ × ℕ) := fun _ _ h => (Prod.mk.inj h).2
  have hsupp : ∀ qp : ℕ × ℕ, qp ∉ Set.range (Prod.mk q : ℕ → ℕ × ℕ) → offTerm d qp x q = 0 := by
    intro qp hqp
    exact offTerm_apply_coord_ne d (fun heq' => hqp ⟨qp.2, Prod.ext heq'.symm rfl⟩) x
  have h2 := (hinj.hasSum_iff hsupp).mpr h1
  exact h2.congr_fun fun p => (offTerm_apply_coord_self d q p x).symm

open Classical in
lemma op_apply (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (x : CountSp d.κ) (q : ℕ) :
    d.op hB x q = d.diag q (x q) + ∑' p : ℕ, if d.ord.lt q p then d.coup q p (x p) else 0 := by
  rw [(op_apply_hasSum d hB hd x q).tsum_eq, add_sub_cancel]

/-- Compression `P_S T P_S` of `d.op hB` to a subset `S ⊆ ℕ`. -/
noncomputable def compOp (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (S : Set ℕ) :
    CountSp d.κ →L[ℂ] CountSp d.κ :=
  lpProjOn d.κ S ∘L d.op hB ∘L lpProjOn d.κ S

lemma compOp_univ (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) :
    compOp d hB Set.univ = d.op hB := by
  have huniv : lpProjOn d.κ Set.univ = ContinuousLinearMap.id ℂ (CountSp d.κ) := by
    ext x q
    exact CountOp.lpProjOn_apply_mem d.κ (Set.mem_univ q) x
  simp [compOp, huniv]

lemma compOp_empty (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) :
    compOp d hB ∅ = 0 := by
  have hemp : lpProjOn d.κ ∅ = 0 := by
    ext x q
    exact CountOp.lpProjOn_apply_notMem d.κ (Set.notMem_empty q) x
  simp [compOp, hemp]

lemma op_comp_lpProjOn_of_isLowerSet (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1)
    (hd : d.GoodBase) {S : Set ℕ} (hS : @IsLowerSet ℕ d.ord.toLE S) :
    compOp d hB S = d.op hB ∘L lpProjOn d.κ S := by
  classical
  ext x q
  change lpProjOn d.κ S (d.op hB (lpProjOn d.κ S x)) q = d.op hB (lpProjOn d.κ S x) q
  by_cases hq : q ∈ S
  · exact CountOp.lpProjOn_apply_mem d.κ hq _
  · rw [CountOp.lpProjOn_apply_notMem d.κ hq, op_apply d hB hd,
      CountOp.lpProjOn_apply_notMem d.κ hq, map_zero, zero_add]
    symm
    refine (tsum_congr fun p => ?_).trans tsum_zero
    split_ifs with hlt
    · have hp : p ∉ S := fun hpS => hq (hS (ord_le_of_lt d hlt) hpS)
      rw [CountOp.lpProjOn_apply_notMem d.κ hp, map_zero]
    · rfl

lemma compOp_pow_of_subset_lower (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1)
    (hd : d.GoodBase) {D S : Set ℕ} (hD : @IsLowerSet ℕ d.ord.toLE D)
    (hS : @IsLowerSet ℕ d.ord.toLE S) (hDS : D ⊆ S) :
    ∀ k : ℕ, (compOp d hB D) ^ (k + 1) = ((compOp d hB S) ^ (k + 1)) ∘L lpProjOn d.κ D := by
  have hPD_PS : lpProjOn d.κ S ∘L lpProjOn d.κ D = lpProjOn d.κ D := by
    ext x q
    change lpProjOn d.κ S (lpProjOn d.κ D x) q = lpProjOn d.κ D x q
    rw [CountOp.lpProjOn_lpProjOn_apply, Set.inter_eq_right.mpr hDS]
  have hbase : compOp d hB D = compOp d hB S ∘L lpProjOn d.κ D := by
    rw [op_comp_lpProjOn_of_isLowerSet d hB hd hD,
      op_comp_lpProjOn_of_isLowerSet d hB hd hS, ContinuousLinearMap.comp_assoc, hPD_PS]
  intro k
  induction k with
  | zero => simpa only [zero_add, pow_one] using hbase
  | succ k ih =>
    have hP_comm : lpProjOn d.κ D ∘L ((compOp d hB D) ^ (k + 1)) = (compOp d hB D) ^ (k + 1) := by
      rw [pow_succ']
      change lpProjOn d.κ D ∘L (lpProjOn d.κ D ∘L d.op hB ∘L lpProjOn d.κ D) ∘L _ = _
      rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
        CountOp.lpProjOn_idem]
      rfl
    rw [pow_succ' (compOp d hB D) (k + 1), pow_succ' (compOp d hB S) (k + 1)]
    change compOp d hB D ∘L ((compOp d hB D) ^ (k + 1)) =
      (compOp d hB S ∘L ((compOp d hB S) ^ (k + 1))) ∘L lpProjOn d.κ D
    calc compOp d hB D ∘L ((compOp d hB D) ^ (k + 1))
        = (compOp d hB S ∘L lpProjOn d.κ D) ∘L ((compOp d hB D) ^ (k + 1)) := by rw [hbase]
      _ = compOp d hB S ∘L (lpProjOn d.κ D ∘L ((compOp d hB D) ^ (k + 1))) :=
          ContinuousLinearMap.comp_assoc _ _ _
      _ = compOp d hB S ∘L ((compOp d hB D) ^ (k + 1)) := by rw [hP_comm]
      _ = compOp d hB S ∘L (((compOp d hB S) ^ (k + 1)) ∘L lpProjOn d.κ D) := by rw [ih]
      _ = (compOp d hB S ∘L ((compOp d hB S) ^ (k + 1))) ∘L lpProjOn d.κ D :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- `TVProps` implies the distinguished vector `u` is nonzero. -/
lemma u_ne_zero_of_tvProps {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    (h : TVProps B u m ψ) : u ≠ 0 := by
  intro hu
  obtain ⟨n, hmn, hn4⟩ :=
    ((h.1.eventually_ge_atTop 3).and (Filter.eventually_ge_atTop 4)).exists
  obtain ⟨k, hk⟩ := (h.2.2.2.2.2 n 1 1 (by omega) le_rfl (by omega) le_rfl (by omega)
    ((4 : ℝ)⁻¹) (by norm_num)).exists
  rw [hu, map_zero, inner_zero_right, ite_eq_left rfl, zero_sub, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)] at hk
  obtain ⟨_, _, _, _, hpos⟩ := h.2.1
  have hposk : 0 < ‖B ^ m k‖ := (hpos k).1
  have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ n :=
    (by norm_num : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ)).trans_le (pow_le_pow_right₀ (by norm_num) hn4)
  have hdiv : (4 : ℝ) / (2 : ℝ) ^ n ≤ 4⁻¹ := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hle : ‖B ^ m k‖ ≤ 2⁻¹ * ‖B ^ m k‖ :=
    hk.trans (mul_le_mul_of_nonneg_right (by linarith) hposk.le)
  linarith

/-- Chosen scalar functional for a coupling `d.coup q p` into an infinite block `q`. -/
noncomputable def coupFun (d : WFBaseData) (hd : d.GoodBase) {q p : ℕ}
    (h : d.ord.lt q p) (hq : d.κ q = true) : BlockSp (d.κ p) →L[ℂ] ℂ :=
  (good_coup_range d hd h hq).choose

lemma blockAsEll2_coup_eq_smul (d : WFBaseData) (hd : d.GoodBase) {q p : ℕ}
    (h : d.ord.lt q p) (hq : d.κ q = true) (z : BlockSp (d.κ p)) :
    blockAsEll2 (d.κ q) (d.coup q p z) = coupFun d hd h hq z • d.u q :=
  (good_coup_range d hd h hq).choose_spec z

lemma norm_coupFun_mul_u (d : WFBaseData) (hd : d.GoodBase) {q p : ℕ}
    (h : d.ord.lt q p) (hq : d.κ q = true) (z : BlockSp (d.κ p)) :
    ‖coupFun d hd h hq z‖ * ‖d.u q‖ = ‖d.coup q p z‖ := by
  have h1 := blockAsEll2_coup_eq_smul d hd h hq z
  have hnorm : ∀ (b : Bool) (hb : b = true) (w : BlockSp b), ‖blockAsEll2 b w‖ = ‖w‖ := by
    intro b hb w; subst hb; rfl
  rw [← hnorm (d.κ q) hq (d.coup q p z), h1, norm_smul]

end WFQnProof

end ISP
