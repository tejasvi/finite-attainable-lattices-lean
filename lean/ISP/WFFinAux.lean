import ISP.Spec22
import ISP.CountOp
import ISP.DistLimits
import ISP.DistStep2
import ISP.CountRealizesBound

/-!
# Theorem 11.1 (finite `Ξ`): `WFBaseData.op` coordinate API, down-set invariance, and `wo`-segments

Auxiliary infrastructure for `ISP.wf_fin_realizes_of`:
* accessors for `WFBaseData.GoodBase` and `WFBaseData.GoodFin`, `barRatioConst` monotonicity, and
  `blockAsC` / `blockAsEll2` identifications with `toComplex` / `toEll2`;
* absolute norm summability of the off-diagonal coupling sum over `ℕ × ℕ` in `WFBaseData.op`;
* coordinate formula
  `(d.op hB x) q = d.diag q (x q) + ∑'_p (if d.ord.lt q p then d.coup q p (x p) else 0)`,
  action on `lpIncl`, and invariance of `closedSumSub (countBlockSub d.κ) S` for every
  `d.ord`-lower set `S`;
* `wo`-initial segments (`IsWoInit`), `ltSet` / `leSet`, convexity of `I \ S`, and the inductive
  predicate `RealizesOn d hB I`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFFinProof

open CountOp DistG57 CountReal

/-! ### Accessors for `WFBaseData.GoodBase` and `WFBaseData.GoodFin` -/

section Accessors

theorem gb_wf (d : WFBaseData) (h : d.GoodBase) : WellFounded d.wo.lt := h.1

theorem gb_lt (d : WFBaseData) (h : d.GoodBase) : ∀ q p, d.ord.lt q p → d.wo.lt q p := h.2.1

theorem gb_le (d : WFBaseData) (h : d.GoodBase) {q p : ℕ} (hqp : d.ord.le q p) : d.wo.le q p := by
  rcases @eq_or_lt_of_le ℕ d.ord _ _ hqp with rfl | hlt
  · exact d.wo.le_refl q
  · exact @le_of_lt ℕ d.wo.toPreorder _ _ (gb_lt d h q p hlt)

theorem gb_inf (d : WFBaseData) (h : d.GoodBase) :
    ∀ p, d.κ p = true →
      IsTransitive (d.B p) ∧ ‖d.B p‖ ≤ 1 ∧ spectralRadius ℂ (d.B p) = 0 ∧
      TVProps (d.B p) (d.u p) (d.m p) (d.ψ p) ∧ 0 < d.β p ∧ d.β p ≤ 1 := h.2.2.1

theorem gb_coup_u (d : WFBaseData) (h : d.GoodBase) :
    ∀ q p, d.ord.lt q p → d.κ q = true →
      ∃ f : BlockSp (d.κ p) →L[ℂ] ℂ, ∀ x, blockAsEll2 (d.κ q) (d.coup q p x) = f x • d.u q :=
  h.2.2.2.1

theorem gb_zeta (d : WFBaseData) (h : d.GoodBase) :
    ∀ i, d.κ i = true → Antitone (d.ζ i) ∧ ∀ s, 0 < d.ζ i s := h.2.2.2.2.1

theorem gb_coup (d : WFBaseData) (h : d.GoodBase) :
    ∀ q p, d.ord.lt q p →
      ‖d.coup q p‖ ≤ ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) ∧
      ∀ i, d.wo.lt i p → d.κ i = true → i < p →
        ‖d.coup q p‖ ≤ ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * d.ζ i (4 * (p + 1)) :=
  h.2.2.2.2.2.2

theorem gf_base {d : WFBaseData} {N : ℕ} (h : d.GoodFin N) : d.GoodBase := h.1

theorem gf_xi_fin {d : WFBaseData} {N : ℕ} (h : d.GoodFin N) :
    Set.Finite {q : ℕ | d.κ q = false} := h.2.1

theorem gf_xi_card {d : WFBaseData} {N : ℕ} (h : d.GoodFin N) :
    {q : ℕ | d.κ q = false}.ncard ≤ N := h.2.2.1

theorem gf_chain {d : WFBaseData} {N : ℕ} (h : d.GoodFin N) :
    ∀ a b, d.κ a = false → d.κ b = false → d.ord.le a b ∨ d.ord.le b a := h.2.2.2.1

theorem gf_gen {d : WFBaseData} {N : ℕ} (h : d.GoodFin N) :
    ∀ p q, d.ord.lt q p → ∃ g, d.ord.le q g ∧ d.ord.lt g p ∧ d.coup g p ≠ 0 := h.2.2.2.2.1

theorem gf_dag {d : WFBaseData} {N : ℕ} (h : d.GoodFin N) :
    ∀ q p₁ p₂, d.ord.lt q p₁ → d.ord.lt q p₂ → d.κ p₁ = false → d.κ p₂ = false →
      d.coup q p₁ ≠ 0 → d.coup q p₂ ≠ 0 → p₁ = p₂ := h.2.2.2.2.2.1

theorem gf_coup_v {d : WFBaseData} {N : ℕ} (h : d.GoodFin N) :
    ∀ q p, d.ord.lt q p → d.κ q = false → d.κ p = true → d.coup q p ≠ 0 →
      ∃ v : ell2, v ∉ Set.range (ContinuousLinearMap.adjoint ((d.β p : ℂ) • d.B p)) ∧
        ∀ x : BlockSp (d.κ p),
          blockAsC (d.κ q) (d.coup q p x) = ⟪v, blockAsEll2 (d.κ p) x⟫_ℂ := h.2.2.2.2.2.2.1

theorem gf_zeta {d : WFBaseData} {N : ℕ} (h : d.GoodFin N) :
    ∀ i, d.κ i = true → ∀ s,
      d.ζ i s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((d.β i : ℂ) • d.B i) ^ s‖ ∧
      ∀ M : ℝ, (M = 0 ∨ ∃ n, 2 ≤ n ∧ d.m i n ≤ s + 2 ∧ M = ‖d.ψ i n 1‖) →
        d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (s + N + 2) * (1 + M) *
          2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1 := h.2.2.2.2.2.2.2

theorem blockAsC_eq_toComplex {b : Bool} (hb : b = false) (v : BlockSp b) :
    blockAsC b v = toComplex hb v := by
  subst hb; rfl

theorem ratioConst_le_barRatioConst (A : ell2 →L[ℂ] ell2) (m : ℕ → ℕ) {r M : ℕ} (hr : r ≤ M) :
    ratioConst A m r ≤ barRatioConst A m M :=
  Finset.le_sup' (f := fun k => ratioConst A m k) (Finset.mem_range.2 (Nat.lt_succ_of_le hr))

theorem ratioConst_nonneg_wf (d : WFBaseData) (hd : d.GoodBase) {i : ℕ} (hi : d.κ i = true)
    (r : ℕ) : 0 ≤ ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r := by
  have hinf := gb_inf d hd i hi
  have htv := hinf.2.2.2.1
  have hβ := hinf.2.2.2.2.1
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  exact le_trans (inv_nonneg.2 (pow_nonneg hβ.le r))
    (DistG3.inv_pow_le_ratioConst hβ hinf.2.1 htv.1 (fun n => (hBpos n).1) htv.2.2.1 r)

theorem barRatioConst_nonneg_wf (d : WFBaseData) (hd : d.GoodBase) {i : ℕ} (hi : d.κ i = true)
    (M : ℕ) : 0 ≤ barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) M :=
  (ratioConst_nonneg_wf d hd hi 0).trans (ratioConst_le_barRatioConst _ _ (Nat.zero_le M))

theorem wf_u_notMem_range (d : WFBaseData) (hd : d.GoodBase) {q : ℕ} (hq : d.κ q = true) :
    d.u q ∉ Set.range ((d.β q : ℂ) • d.B q) := by
  obtain ⟨hB, hB1, -, htv, hβ, hβ1⟩ := gb_inf d hd q hq
  obtain ⟨-, -, -, -, -, -, -, hu⟩ := ISP.tv_limits (d.B q) (d.u q) (d.m q) (d.ψ q) (d.β q)
    hB hB1 htv hβ hβ1 (Ultrafilter.of Filter.atTop) (Ultrafilter.of_le Filter.atTop)
  exact hu

end Accessors

/-! ### Off-diagonal summability, coordinate formula, and down-set invariance of `WFBaseData.op` -/

section OpAPI

/-- Single `(q, p)` term of the off-diagonal coupling sum in `WFBaseData.op`. -/
noncomputable def wfOffTerm (d : WFBaseData) (qp : ℕ × ℕ) : CountSp d.κ →L[ℂ] CountSp d.κ := by
  classical
  exact if d.ord.lt qp.1 qp.2 then
    lpIncl d.κ qp.1 ∘L d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2
  else 0

theorem wf_op_eq_diag_add_tsum (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) :
    d.op hB = lpDiagCLM d.κ d.diag hB + ∑' qp : ℕ × ℕ, wfOffTerm d qp := by
  classical
  rfl

theorem summable_prod_inv_pow :
    Summable fun qp : ℕ × ℕ => ((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1) := by
  have h2 : Summable fun q : ℕ => ((2 : ℝ)⁻¹) ^ (q + 1) :=
    (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)).comp_injective
      Nat.succ_injective
  have h4 : Summable fun p : ℕ => ((4 : ℝ)⁻¹) ^ (p + 1) :=
    summable_inv_four_pow.comp_injective Nat.succ_injective
  refine summable_of_sum_le (fun _ => by positivity) (c := (∑' q : ℕ, ((2 : ℝ)⁻¹) ^ (q + 1)) *
      (∑' p : ℕ, ((4 : ℝ)⁻¹) ^ (p + 1))) fun u => ?_
  classical
  let u₁ : Finset ℕ := u.image Prod.fst
  let u₂ : Finset ℕ := u.image Prod.snd
  have hsub : u ⊆ u₁ ×ˢ u₂ := fun qp hqp =>
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hqp, Finset.mem_image_of_mem _ hqp⟩
  calc ∑ qp ∈ u, ((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1)
      ≤ ∑ qp ∈ u₁ ×ˢ u₂, ((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ q ∈ u₁, ∑ p ∈ u₂, ((2 : ℝ)⁻¹) ^ (q + 1) * ((4 : ℝ)⁻¹) ^ (p + 1) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => mul_comm _ _
    _ = (∑ q ∈ u₁, ((2 : ℝ)⁻¹) ^ (q + 1)) * (∑ p ∈ u₂, ((4 : ℝ)⁻¹) ^ (p + 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (∑' q : ℕ, ((2 : ℝ)⁻¹) ^ (q + 1)) * (∑' p : ℕ, ((4 : ℝ)⁻¹) ^ (p + 1)) :=
        mul_le_mul (h2.sum_le_tsum u₁ fun _ _ => by positivity)
          (h4.sum_le_tsum u₂ fun _ _ => by positivity)
          (Finset.sum_nonneg fun _ _ => by positivity) (tsum_nonneg fun _ => by positivity)

theorem norm_wfOffTerm_le (d : WFBaseData) (hd : d.GoodBase) (qp : ℕ × ℕ) :
    ‖wfOffTerm d qp‖ ≤ ((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1) := by
  classical
  unfold wfOffTerm
  split_ifs with hlt
  · calc ‖lpIncl d.κ qp.1 ∘L d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2‖
        ≤ ‖lpIncl d.κ qp.1‖ * ‖d.coup qp.1 qp.2 ∘L lpProj d.κ qp.2‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖lpIncl d.κ qp.1‖ * (‖d.coup qp.1 qp.2‖ * ‖lpProj d.κ qp.2‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg (lpIncl d.κ qp.1))
      _ ≤ 1 * ((((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1)) * 1) :=
          mul_le_mul (norm_lpIncl_le d.κ qp.1)
            (mul_le_mul (gb_coup d hd qp.1 qp.2 hlt).1 (norm_lpProj_le d.κ qp.2)
              (norm_nonneg (lpProj d.κ qp.2)) (by positivity))
            (by positivity) zero_le_one
      _ = ((4 : ℝ)⁻¹) ^ (qp.2 + 1) * ((2 : ℝ)⁻¹) ^ (qp.1 + 1) := by ring
  · rw [norm_zero]
    positivity

theorem summable_wfOffTerm (d : WFBaseData) (hd : d.GoodBase) : Summable (wfOffTerm d) :=
  Summable.of_norm_bounded summable_prod_inv_pow (norm_wfOffTerm_le d hd)

theorem wf_hasSum_row (d : WFBaseData) (hd : d.GoodBase) (x : CountSp d.κ) (q : ℕ) :
    HasSum (fun p : ℕ => by classical exact if d.ord.lt q p then d.coup q p (x p) else 0)
      ((∑' qp : ℕ × ℕ, wfOffTerm d qp) x q) := by
  classical
  let ev : (CountSp d.κ →L[ℂ] CountSp d.κ) →L[ℂ] BlockSp (d.κ q) :=
    (lpProj d.κ q).comp (ContinuousLinearMap.apply ℂ (CountSp d.κ) x)
  have hsum : HasSum (fun qp : ℕ × ℕ => wfOffTerm d qp x q)
      ((∑' qp : ℕ × ℕ, wfOffTerm d qp) x q) :=
    ((summable_wfOffTerm d hd).hasSum).mapL ev
  have hinj : Function.Injective (fun p : ℕ => (q, p)) := fun _ _ h => (Prod.mk.inj h).2
  have hzero : ∀ qp : ℕ × ℕ, qp ∉ Set.range (fun p : ℕ => (q, p)) → wfOffTerm d qp x q = 0 := by
    rintro ⟨q', p'⟩ hnot
    have hne : q ≠ q' := fun h => hnot ⟨p', Prod.ext h rfl⟩
    unfold wfOffTerm
    split_ifs
    · exact lpIncl_apply_ne d.κ hne _
    · rfl
  have hrow := (hinj.hasSum_iff hzero).2 hsum
  refine hrow.congr_fun fun p => ?_
  symm
  change wfOffTerm d (q, p) x q = _
  unfold wfOffTerm
  split_ifs
  · exact lpIncl_apply_self d.κ q _
  · rfl

open Classical in
theorem wf_op_apply (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    (x : CountSp d.κ) (q : ℕ) :
    d.op hB x q = d.diag q (x q) + ∑' p : ℕ, if d.ord.lt q p then d.coup q p (x p) else 0 := by
  rw [wf_op_eq_diag_add_tsum, add_apply]
  change d.diag q (x q) + (∑' qp : ℕ × ℕ, wfOffTerm d qp) x q = _
  rw [(wf_hasSum_row d hd x q).tsum_eq]

open Classical in
theorem wf_op_lpIncl_of_ne (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    {p q : ℕ} (hqp : q ≠ p) (v : blk d.κ p) :
    d.op hB (lpIncl d.κ p v) q = if d.ord.lt q p then d.coup q p v else 0 := by
  rw [wf_op_apply d hB hd, lpIncl_apply_ne d.κ hqp, map_zero, zero_add, tsum_eq_single p]
  · rw [lpIncl_apply_self]
  · intro r hrp
    split_ifs
    · rw [lpIncl_apply_ne d.κ hrp, map_zero]
    · rfl

theorem wf_op_mem_closedSumSub_of_isLowerSet (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1)
    (hd : d.GoodBase) {S : Set ℕ} (hS : @IsLowerSet ℕ d.ord.toLE S) {x : CountSp d.κ}
    (hx : x ∈ closedSumSub (countBlockSub d.κ) S) :
    d.op hB x ∈ closedSumSub (countBlockSub d.κ) S := by
  classical
  rw [mem_closedSumSub_iff] at hx ⊢
  intro q hq
  rw [wf_op_apply d hB hd, hx q hq, map_zero, zero_add]
  refine (tsum_congr fun p => ?_).trans tsum_zero
  split_ifs with hlt
  · have hp : p ∉ S := fun hpS => hq (hS (@le_of_lt ℕ d.ord.toPreorder _ _ hlt) hpS)
    rw [hx p hp, map_zero]
  · rfl

theorem wf_closedSumSub_mem_Lat_op (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (hd : d.GoodBase)
    {S : Set ℕ} (hS : @IsLowerSet ℕ d.ord.toLE S) :
    closedSumSub (countBlockSub d.κ) S ∈ Lat (d.op hB) :=
  ⟨isClosed_closedSumSub d.κ S, fun _ hx => wf_op_mem_closedSumSub_of_isLowerSet d hB hd hS hx⟩

end OpAPI

/-! ### `wo`-initial segments, convexity, and the inductive predicate `RealizesOn` -/

section WoInit

/-- `I ⊆ ℕ` is an initial segment of the well-order `d.wo`. -/
def IsWoInit (d : WFBaseData) (I : Set ℕ) : Prop :=
  ∀ a b, b ∈ I → d.wo.lt a b → a ∈ I

/-- Strict `d.wo`-initial segment `{q | d.wo.lt q p}`. -/
def ltSet (d : WFBaseData) (p : ℕ) : Set ℕ := {q : ℕ | d.wo.lt q p}

/-- Closed `d.wo`-initial segment `{q | d.wo.le q p}`. -/
def leSet (d : WFBaseData) (p : ℕ) : Set ℕ := {q : ℕ | d.wo.le q p}

theorem isWoInit_ltSet (d : WFBaseData) (p : ℕ) : IsWoInit d (ltSet d p) :=
  fun _ _ hb hab => @lt_trans ℕ d.wo.toPreorder _ _ _ hab hb

theorem isWoInit_leSet (d : WFBaseData) (p : ℕ) : IsWoInit d (leSet d p) :=
  fun _ _ hb hab => @le_of_lt ℕ d.wo.toPreorder _ _ (@lt_of_lt_of_le ℕ d.wo.toPreorder _ _ _ hab hb)

theorem isWoInit_univ (d : WFBaseData) : IsWoInit d Set.univ := fun _ _ _ _ => Set.mem_univ _

theorem leSet_eq_insert_ltSet (d : WFBaseData) (p : ℕ) : leSet d p = insert p (ltSet d p) := by
  ext q
  simp only [leSet, ltSet, Set.mem_insert_iff, Set.mem_ofPred_eq]
  exact @le_iff_eq_or_lt ℕ d.wo.toPartialOrder q p

theorem isLowerSet_of_isWoInit (d : WFBaseData) (hd : d.GoodBase) {I : Set ℕ}
    (hI : IsWoInit d I) : @IsLowerSet ℕ d.ord.toLE I := by
  intro a b hba ha
  rcases @eq_or_lt_of_le ℕ d.ord _ _ hba with rfl | hlt
  · exact ha
  · exact hI b a ha (gb_lt d hd b a hlt)

theorem isConvex_of_isWoInit_diff (d : WFBaseData) (hd : d.GoodBase) {I S : Set ℕ}
    (hI : IsWoInit d I) (hS : @IsLowerSet ℕ d.ord.toLE S) :
    ∀ a b c, a ∈ I \ S → c ∈ I \ S → d.ord.le a b → d.ord.le b c → b ∈ I \ S := by
  intro a b c ha hc hab hbc
  refine ⟨isLowerSet_of_isWoInit d hd hI hbc hc.1, fun hbS => ha.2 (hS hab hbS)⟩

/-- Inductive realization predicate on a `wo`-initial segment `I`: every closed `T`-invariant
subspace contained in `H_I` has the form `H_S` for a `d.ord`-lower set `S ⊆ I`. -/
def RealizesOn (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) (I : Set ℕ) : Prop :=
  ∀ M ∈ Lat (d.op hB), M ≤ closedSumSub (countBlockSub d.κ) I →
    ∃ S : Set ℕ, @IsLowerSet ℕ d.ord.toLE S ∧ S ⊆ I ∧ M = closedSumSub (countBlockSub d.κ) S

/-- Compression invariance on `M' = M ⊓ (H_S)ᗮ` inside `H_I` when `M ≤ H_I` and `H_S ≤ M`. -/
theorem comp_inv_of_sub_closedSumSub {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hd : d.GoodBase)
    {I S : Set ℕ} (hI : IsWoInit d I)
    {M : Submodule ℂ (CountSp d.κ)} (hM : M ∈ Lat (d.op hB))
    (hMI : M ≤ closedSumSub (countBlockSub d.κ) I)
    (hHS : closedSumSub (countBlockSub d.κ) S ≤ M) :
    let M' : Submodule ℂ (CountSp d.κ) := M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ
    IsClosed (M' : Set (CountSp d.κ)) ∧
    (∀ x ∈ M', ∀ q ∉ I \ S, x q = 0) ∧
    ∀ x ∈ M', (lpProjOn d.κ (I \ S) ∘L d.op hB ∘L lpProjOn d.κ (I \ S)) x ∈ M' := by
  intro M'
  have hcl : IsClosed (M' : Set (CountSp d.κ)) := hM.1.inter (Submodule.isClosed_orthogonal _)
  have hsupp : ∀ x ∈ M', ∀ q ∉ I \ S, x q = 0 := fun x hx q hq => by
    by_cases hqI : q ∈ I
    · have hqS : q ∈ S := by by_contra h; exact hq ⟨hqI, h⟩
      have hxSc : x ∈ closedSumSub (countBlockSub d.κ) Sᶜ := by
        rw [← orthogonal_closedSumSub]; exact hx.2
      exact mem_closedSumSub_iff.1 hxSc q (not_not.2 hqS)
    · exact mem_closedSumSub_iff.1 (hMI hx.1) q hqI
  refine ⟨hcl, hsupp, fun x hx => ?_⟩
  have hproj : lpProjOn d.κ (I \ S) x = x :=
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ (I \ S) x).2 (mem_closedSumSub_iff.2 (hsupp x hx))
  have hopI : d.op hB x ∈ closedSumSub (countBlockSub d.κ) I :=
    wf_op_mem_closedSumSub_of_isLowerSet d hB hd (isLowerSet_of_isWoInit d hd hI) (hMI hx.1)
  have hproj_eq : lpProjOn d.κ (I \ S) (d.op hB x) = lpProjOn d.κ Sᶜ (d.op hB x) := by
    refine lp.ext (funext fun q => ?_)
    by_cases hqS : q ∈ S
    · rw [lpProjOn_apply_notMem d.κ (show q ∉ I \ S from fun h => h.2 hqS),
        lpProjOn_apply_notMem d.κ (not_not.2 hqS)]
    · by_cases hqI : q ∈ I
      · rw [lpProjOn_apply_mem d.κ (show q ∈ I \ S from ⟨hqI, hqS⟩),
          lpProjOn_apply_mem d.κ hqS]
      · rw [lpProjOn_apply_notMem d.κ (show q ∉ I \ S from fun h => hqI h.1),
          lpProjOn_apply_mem d.κ hqS, mem_closedSumSub_iff.1 hopI q hqI]
  change lpProjOn d.κ (I \ S) (d.op hB (lpProjOn d.κ (I \ S) x)) ∈ M'
  rw [hproj, hproj_eq]
  refine ⟨?_, ?_⟩
  · have heq : lpProjOn d.κ Sᶜ (d.op hB x) = d.op hB x - lpProjOn d.κ S (d.op hB x) :=
      eq_sub_of_add_eq' (lpProjOn_add_compl d.κ S (d.op hB x))
    rw [heq]
    exact M.sub_mem (hM.2 x hx.1) (hHS (lpProjOn_mem_closedSumSub d.κ S _))
  · rw [orthogonal_closedSumSub]
    exact lpProjOn_mem_closedSumSub d.κ Sᶜ _

end WoInit

end WFFinProof

end ISP
