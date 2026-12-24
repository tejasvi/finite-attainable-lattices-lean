import ISP.AllCCapA
import ISP.AllCAbs

/-!
# The dominant block (Lemma 10.5)

Let `Z` be a set of blocks, and let `N` be a closed subspace of `H_Z` that is invariant under the compression `T_Z`. Let
`i ∈ Z` be an infinite block such that `x_k = 0` for all `x ∈ N` and all infinite blocks `k ∈ Z` with `k < i`. If some
`x ∈ N` has `x_i ≠ 0`, then `N` contains the whole block `i` (`capture`).

By `exists_below` there is such an `x` in `H_R ⊕ H_i`, where `R` are the blocks of `Z` below `i`. On `H_R ⊕ H_i` the
compression is `[[T_R, c ⊗ v_i^*], [0, A_i]]` (`cut_col`). Now `range_le` of `ISP/AllCAbs.lean` applies; its hypotheses
are the tail bounds of `ISP/AllCPow.lean`.
-/

namespace ISP.AllC

open CountOp Filter Topology Finset DistG57 Dat
open scoped InnerProductSpace

variable {d : Dat} {t : TV}

theorem fB_toEll2 {b : Bool} (hb : b = true) (v : ell2) (x : BlockSp b) : fB b v x = ⟪v, toEll2 hb x⟫_ℂ := by
  subst hb
  rfl

theorem toEll2_symm_diag {b : Bool} (hb : b = true) (X : ell2 →L[ℂ] ell2) (z : ell2) :
    diagOp b X ((toEll2 hb).symm z) = (toEll2 hb).symm (X z) := by
  subst hb
  rfl

/-- The infinite block `i` as an isometry from `ℓ²`. -/
noncomputable def incl (d : Dat) {i : ℕ} (hi : d.κ i = true) : ell2 →ₗᵢ[ℂ] CountSp d.κ where
  toLinearMap := (lpIncl d.κ i : blk d.κ i →ₗ[ℂ] CountSp d.κ) ∘ₗ ((toEll2 hi).symm : ell2 →ₗ[ℂ] blk d.κ i)
  norm_map' z := (norm_lpIncl d.κ i _).trans ((toEll2 hi).symm.norm_map z)

theorem incl_apply {i : ℕ} (hi : d.κ i = true) (z : ell2) : incl d hi z = lpIncl d.κ i ((toEll2 hi).symm z) := rfl

/-- The part of `T` from the block `i` to `R` vanishes on the kernel of `v_i^*`. -/
theorem col_zero (hd : d.Good) {i : ℕ} {R : Set ℕ} (hiR : i ∉ R) {x : CountSp d.κ}
    (hx : fB (d.κ i) (d.v i) (x i) = 0) : ((pr d).P R * d.op hd * (pr d).P {i}) x = 0 := by
  classical
  have h1 : (pr d).P R * d.op hd * (pr d).P {i} = ∑' z, (pr d).P R * d.cop z * (pr d).P {i} := by
    rw [comp_op, proj_diag hd (Set.disjoint_singleton_right.2 hiR), zero_add]
  have h2 : Summable fun z => (pr d).P R * d.cop z * (pr d).P {i} := ((summable_cop hd).mul_left _).mul_right _
  have h3 : HasSum (fun z => ((pr d).P R * d.cop z * (pr d).P {i}) x) (((pr d).P R * d.op hd * (pr d).P {i}) x) := by
    rw [h1]
    exact h2.hasSum.mapL (ContinuousLinearMap.apply ℂ (CountSp d.κ) x)
  have h4 : (fun z => ((pr d).P R * d.cop z * (pr d).P {i}) x) = fun _ => 0 := funext fun z => by
    by_cases hz : z.1 ∈ R ∧ z.2 ∈ ({i} : Set ℕ)
    · rw [proj_cop_mem z _ _ hz.1 hz.2]
      obtain ⟨q, p⟩ := z
      have hp : p = i := Set.mem_singleton_iff.1 hz.2
      subst hp
      rw [cop]
      split_ifs
      · change lpIncl d.κ q (d.coup q p (x p)) = 0
        rw [coup, smul_apply, ContinuousLinearMap.smulRight_apply, hx, zero_smul, smul_zero, map_zero]
      · rfl
    · rw [proj_cop z _ _ (not_and_or.1 hz)]
      rfl
  rw [h4] at h3
  exact h3.unique hasSum_zero

/-- The part of `T` from the infinite block `i` to `R` is `c ⊗ v_i^*`. -/
theorem exists_col (hd : d.Good) {i : ℕ} (hi : d.κ i = true) {R : Set ℕ} (hiR : i ∉ R) (hv : d.v i ≠ 0) :
    ∃ c : CountSp d.κ, (∀ q ∉ R, c q = 0) ∧ ∀ z, (pr d).P R (d.op hd (incl d hi z)) = ⟪d.v i, z⟫_ℂ • c := by
  have hPi : ∀ z, (pr d).P {i} (incl d hi z) = incl d hi z := fun z => lp.ext (funext fun j => by
    by_cases hj : j = i
    · exact lpProjOn_apply_mem d.κ (Set.mem_singleton_iff.2 hj) _
    · refine (lpProjOn_apply_notMem d.κ (fun h => hj (Set.mem_singleton_iff.1 h)) _).trans ?_
      rw [incl_apply, lpIncl_apply_ne _ hj])
  have hvv : (⟪d.v i, d.v i⟫_ℂ : ℂ) ≠ 0 := inner_self_ne_zero.2 hv
  let z₁ : ell2 := (⟪d.v i, d.v i⟫_ℂ)⁻¹ • d.v i
  have hz₁ : ⟪d.v i, z₁⟫_ℂ = 1 := by
    change ⟪d.v i, (⟪d.v i, d.v i⟫_ℂ)⁻¹ • d.v i⟫_ℂ = 1
    rw [inner_smul_right, inv_mul_cancel₀ hvv]
  refine ⟨(pr d).P R (d.op hd (incl d hi z₁)), fun q hq => lpProjOn_apply_notMem d.κ hq _, fun z => ?_⟩
  have h1 := col_zero hd hiR (x := incl d hi (z - ⟪d.v i, z⟫_ℂ • z₁)) (by
    rw [incl_apply, lpIncl_apply_self, fB_toEll2 hi, LinearIsometryEquiv.apply_symm_apply, inner_sub_right,
      inner_smul_right, hz₁, mul_one, sub_self])
  change (pr d).P R (d.op hd ((pr d).P {i} (incl d hi _))) = 0 at h1
  rw [hPi, map_sub, map_smul, map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at h1
  exact h1

section Capture

variable (hd : d.Good) (ht : t.Good d) {i : ℕ} (hi : d.κ i = true) {R Y : Set ℕ} (hs : Split d i R Y)
include hs

/-- The compression on `H_R ⊕ H_i`. -/
theorem cut_col {c : CountSp d.κ} (hc : ∀ z, (pr d).P R (d.op hd (incl d hi z)) = ⟪d.v i, z⟫_ℂ • c)
    {r : CountSp d.κ} (hr : ∀ q ∉ R, r q = 0) (z : ell2) :
    (pr d).cut (d.op hd) (R ∪ {i} ∪ Y) (r + incl d hi z) =
      (pr d).cut (d.op hd) R r + ⟪d.v i, z⟫_ℂ • c + incl d hi (d.A i z) := by
  have hRr : (pr d).P R r = r := (lpProjOn_eq_self_iff_mem_closedSumSub d.κ R r).2 (mem_closedSumSub_iff.2 hr)
  set x := r + incl d hi z with hx
  have hxS : ∀ q ∉ R ∪ {i}, x q = 0 := fun q hq => by
    change r q + incl d hi z q = 0
    rw [hr q fun h => hq (Or.inl h), zero_add, incl_apply, lpIncl_apply_ne _ fun h => hq (Or.inr h)]
  have hSx : (pr d).P (R ∪ {i}) x = x :=
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ _ x).2 (mem_closedSumSub_iff.2 hxS)
  have hVx : (pr d).P (R ∪ {i} ∪ Y) x = x :=
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ _ x).2 (mem_closedSumSub_iff.2 fun q hq => hxS q fun h => hq (Or.inl h))
  have hiR : Disjoint R {i} := Set.disjoint_singleton_right.2 hs.notMem
  have h1 : (pr d).P Y (d.op hd x) = 0 := by
    have := DFunLike.congr_fun (hs.tri hd hs.notBelow subset_rfl) x
    change (pr d).P Y (d.op hd ((pr d).P (R ∪ {i}) x)) = 0 at this
    rwa [hSx] at this
  have h2 : (pr d).P {i} (d.op hd r) = 0 := by
    have := DFunLike.congr_fun (hs.tri_i hd) r
    change (pr d).P {i} (d.op hd ((pr d).P R r)) = 0 at this
    rwa [hRr] at this
  have h3 : (pr d).P {i} (d.op hd (incl d hi z)) = incl d hi (d.A i z) := by
    have h4 := cut_single hd i (incl d hi z)
    have h5 : (pr d).P {i} (incl d hi z) = incl d hi z :=
      (lpProjOn_eq_self_iff_mem_closedSumSub d.κ _ _).2 (mem_closedSumSub_iff.2 fun q hq => lpIncl_apply_ne _ hq _)
    change (pr d).P {i} (d.op hd ((pr d).P {i} (incl d hi z))) = _ at h4
    rw [h5, incl_apply, lpIncl_apply_self, Dat.diag, toEll2_symm_diag] at h4
    exact h4
  change (pr d).P (R ∪ {i} ∪ Y) (d.op hd ((pr d).P (R ∪ {i} ∪ Y) x)) = (pr d).P R (d.op hd ((pr d).P R r)) + _ + _
  rw [hVx, hRr, (pr d).add _ _ hs.disj, (pr d).add _ _ hiR, add_apply, add_apply, h1, add_zero, hx, map_add, map_add,
    map_add, h2, zero_add, h3, hc]

include ht hi in
/-- The case `V = R ∪ {i} ∪ Y`. -/
theorem capture_split {N : Submodule ℂ (CountSp d.κ)} (hNc : IsClosed (N : Set (CountSp d.κ)))
    (hN : ∀ x ∈ N, ∀ q ∉ R ∪ {i} ∪ Y, x q = 0) (hinv : ∀ x ∈ N, (pr d).cut (d.op hd) (R ∪ {i} ∪ Y) x ∈ N)
    {x : CountSp d.κ} (hx : x ∈ N) (hxi : x i ≠ 0) (h : blk d.κ i) : lpIncl d.κ i h ∈ N := by
  obtain ⟨y, hyN, hyS, hyi⟩ := exists_below hd ht hi hs hNc hN hinv hx hxi
  obtain ⟨c, hcR, hc⟩ := exists_col hd hi hs.notMem (ht.v_ne i hi)
  have hA := ht.A_eq i hi
  have htv := ht.tv i hi
  have hmt : Tendsto (t.m i) atTop atTop := htv.1
  let U : Submodule ℂ (CountSp d.κ) := closedSumSub (countBlockSub d.κ) R
  have hU : ∀ {x}, x ∈ U ↔ ∀ q ∉ R, x q = 0 := mem_closedSumSub_iff
  let M : Submodule ℂ (CountSp d.κ) := N ⊓ closedSumSub (countBlockSub d.κ) (R ∪ {i})
  have hdec : ∀ x : CountSp d.κ, (∀ q ∉ R ∪ {i}, x q = 0) →
      x = (pr d).P R x + incl d hi (toEll2 hi (x i)) := fun x hx => lp.ext (funext fun q => by
    change x q = lpProjOn d.κ R x q + incl d hi (toEll2 hi (x i)) q
    rw [incl_apply, LinearIsometryEquiv.symm_apply_apply]
    by_cases hqR : q ∈ R
    · have hqi : q ≠ i := fun h => hs.notMem (h ▸ hqR)
      rw [lpProjOn_apply_mem _ hqR, lpIncl_apply_ne _ hqi, add_zero]
    · rw [lpProjOn_apply_notMem _ hqR, zero_add]
      by_cases hqi : q = i
      · subst hqi
        rw [lpIncl_apply_self]
      · rw [lpIncl_apply_ne _ hqi, hx q fun h => h.elim hqR hqi])
  have hPR : ∀ x, (pr d).P R x ∈ U := fun x => lpProjOn_mem_closedSumSub d.κ R x
  have hpow : ∀ a, ∀ r ∈ U, ((pr d).cut (d.op hd) R ^ a) r = (pr d).cp (d.op hd) R a r := fun a r hr => by
    change _ = ((pr d).cut (d.op hd) R ^ a) ((pr d).P R r)
    rw [show (pr d).P R r = r from (lpProjOn_eq_self_iff_mem_closedSumSub d.κ R r).2 hr]
  -- the bounds
  have hbar : ∀ s, ratioConst (d.A i) (t.m i) (s + 1) ≤ barRatioConst (d.A i) (t.m i) (2 * s + 3) := fun s =>
    WFFinProof.ratioConst_le_barRatioConst _ _ (by omega)
  have h2 : Summable fun a => ratioConst (d.A i) (t.m i) (a + 1) * ‖(pr d).cp (d.op hd) R a‖ :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg (ht.ratio_nonneg hi _) (norm_nonneg _))
      (fun a => (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (hbar a) (norm_nonneg _)))
      (summable_cp hd ht hi hs.numR)
  have hf0 : ∀ n a, 0 ≤ (if t.m i n ≤ a + 2 then ratioConst (d.A i) (t.m i) (a + 1) * ‖t.φ i n 1‖ *
      ‖(pr d).cp (d.op hd) R a‖ else 0) := fun n a => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (ht.ratio_nonneg hi _) (norm_nonneg _)) (norm_nonneg _)
    · exact le_rfl
  have h3s : ∀ n, Summable fun a : ℕ => if t.m i n ≤ a + 2 then ratioConst (d.A i) (t.m i) (a + 1) * ‖t.φ i n 1‖ *
      ‖(pr d).cp (d.op hd) R a‖ else 0 := fun n =>
    Summable.of_nonneg_of_le (hf0 n) (fun a => by
      split_ifs
      · refine le_of_eq ?_
        ring
      · exact mul_nonneg (norm_nonneg _) (mul_nonneg (ht.ratio_nonneg hi _) (norm_nonneg _)))
      (h2.mul_left ‖t.φ i n 1‖)
  have h3 : Tendsto (fun n => ∑' a : ℕ, if t.m i n ≤ a + 2 then ratioConst (d.A i) (t.m i) (a + 1) * ‖t.φ i n 1‖ *
      ‖(pr d).cp (d.op hd) R a‖ else 0) atTop (𝓝 0) := by
    have h4 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (n a : ℕ) => if t.m i n ≤ a + 2 then ratioConst (d.A i) (t.m i) (a + 1) * ‖t.φ i n 1‖ *
        ‖(pr d).cp (d.op hd) R a‖ else 0) (g := fun _ : ℕ => (0 : ℝ)) (bound := fun a : ℕ => (2 ^ a : ℝ)⁻¹)
      CountReal.summable_inv_two_pow (fun a => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hmt.eventually_ge_atTop (a + 3)] with n hn
        rw [ite_eq_right (by omega)]) (by
        filter_upwards [hmt.eventually_ge_atTop (4 * (i + 1) + 2), eventually_ge_atTop 2] with n hn hn2 a
        rw [Real.norm_of_nonneg (hf0 n a)]
        split_ifs with hma
        · have h5 := cp_tail_C hd ht hi hs.numR (r := a) (by omega) (M := ‖t.φ i n 1‖)
            (Or.inr ⟨n, hn2, by omega, Or.inr rfl⟩)
          refine le_trans ?_ h5
          have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbar a) (norm_nonneg (t.φ i n 1)))
            (norm_nonneg ((pr d).cp (d.op hd) R a))
          rwa [mul_comm] at h6
        · positivity)
    rwa [tsum_zero] at h4
  have h1 : Tendsto (fun n => ‖(pr d).cp (d.op hd) R (t.m i n)‖ / ‖d.A i ^ t.m i n‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
      (CountReal.tendsto_inv_two_pow.comp hmt)
    filter_upwards [hmt.eventually_ge_atTop (4 * (i + 1))] with n hn
    rw [div_le_iff₀ (ht.pow_pos' hi n)]
    change _ ≤ (2 ^ t.m i n : ℝ)⁻¹ * _
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    refine (cp_tail_pow hd ht hi hs.numR hn).trans ?_
    rw [pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hd.A_le i hi))
  rw [hA] at h1 h2 h3 h3s
  have hyM : (pr d).P R y + incl d hi (toEll2 hi (y i)) ∈ M := by
    rw [← hdec y hyS]
    exact ⟨hyN, mem_closedSumSub_iff.2 hyS⟩
  have key := range_le (S := CountSp d.κ) (ht.trans i hi) (ht.B_le i hi) (ht.β_pos i hi) (ht.β_le i hi) htv
    (ht.dtv i hi) (U := U) (isClosed_closedSumSub d.κ R) (incl d hi) (M := M)
    (hNc.inter (isClosed_closedSumSub d.κ _))
    (TU := (pr d).cut (d.op hd) R) (fun r _ => hPR _) (hU.2 hcR) (fun r hr z hrz => by
      rw [← hA, ← cut_col hd hi hs hc (hU.1 hr) z]
      refine ⟨hinv _ hrz.1, mem_closedSumSub_iff.2 fun q hq => ?_⟩
      rw [cut_col hd hi hs hc (hU.1 hr) z]
      change (pr d).cut (d.op hd) R r q + ⟪d.v i, z⟫_ℂ • c q + incl d hi (d.A i z) q = 0
      have e1 : (pr d).cut (d.op hd) R r q = 0 := lpProjOn_apply_notMem d.κ (fun h => hq (Or.inl h)) _
      have e2 : incl d hi (d.A i z) q = 0 := lpIncl_apply_ne d.κ (fun h => hq (Or.inr h)) _
      rw [e1, e2, hcR q fun h => hq (Or.inl h), smul_zero, add_zero, add_zero])
    (b := fun a => ‖(pr d).cp (d.op hd) R a‖) (fun a => norm_nonneg _) (fun a r hr => by
      rw [hpow a r hr]
      exact ContinuousLinearMap.le_opNorm _ _) h1 h2 h3 h3s (hPR y) hyM
    (fun h0 => hyi ((toEll2 hi).injective (h0.trans (map_zero (toEll2 hi)).symm))) (toEll2 hi h)
  have h4 : incl d hi (toEll2 hi h) ∈ N := key.1
  rwa [incl_apply, LinearIsometryEquiv.symm_apply_apply] at h4

end Capture

/-- **The dominant block (Lemma 10.5).** -/
theorem capture (hd : d.Good) (ht : t.Good d) {Z : Set ℕ} {N : Submodule ℂ (CountSp d.κ)}
    (hNc : IsClosed (N : Set (CountSp d.κ))) (hN : ∀ x ∈ N, ∀ q ∉ Z, x q = 0)
    (hinv : ∀ x ∈ N, (pr d).cut (d.op hd) Z x ∈ N) {i : ℕ} (hiZ : i ∈ Z) (hi : d.κ i = true)
    (hmin : ∀ k ∈ Z, d.κ k = true → k < i → ∀ x ∈ N, x k = 0) {x : CountSp d.κ} (hx : x ∈ N) (hxi : x i ≠ 0)
    (h : blk d.κ i) : lpIncl d.κ i h ∈ N := by
  let V : Set ℕ := {k | k ∈ Z ∧ (d.κ k = true → i ≤ k)}
  let R : Set ℕ := {k | k ∈ V ∧ d.ord.lt k i}
  let Y : Set ℕ := {k | k ∈ V ∧ ¬ d.ord.le k i}
  have hiV : i ∈ V := ⟨hiZ, fun _ => le_rfl⟩
  have hV : R ∪ {i} ∪ Y = V := Set.ext fun k => by
    constructor
    · rintro ((hk | hk) | hk)
      · exact hk.1
      · exact Set.mem_singleton_iff.1 hk ▸ hiV
      · exact hk.1
    · intro hk
      by_cases h1 : d.ord.le k i
      · rcases @eq_or_lt_of_le ℕ d.ord k i h1 with h2 | h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl ⟨hk, h2⟩)
      · exact Or.inr ⟨hk, h1⟩
  have hs : Split d i R Y :=
    { below := fun q hq => hq.2
      notBelow := fun q hq => hq.2
      numR := fun k hk hκ => lt_of_le_of_ne (hk.1.2 hκ) fun h1 => by
        subst h1
        exact @lt_irrefl ℕ d.ord.toPreorder _ hk.2
      numY := fun k hk hκ => lt_of_le_of_ne (hk.1.2 hκ) fun h1 => by
        subst h1
        exact hk.2 (d.ord.le_refl _) }
  have hNV : ∀ x ∈ N, ∀ q ∉ V, x q = 0 := fun x hx q hq => by
    by_cases hqZ : q ∈ Z
    · by_cases hκ : d.κ q = true
      · exact hmin q hqZ hκ (not_le.1 fun h1 => hq ⟨hqZ, fun _ => h1⟩) x hx
      · exact absurd ⟨hqZ, fun h1 => absurd h1 hκ⟩ hq
    · exact hN x hx q hqZ
  have hself : ∀ (W : Set ℕ) (x : CountSp d.κ), (∀ q ∉ W, x q = 0) → (pr d).P W x = x := fun W x hx =>
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ W x).2 (mem_closedSumSub_iff.2 hx)
  have hVZ : V ⊆ Z := fun k hk => hk.1
  refine capture_split hd ht hi hs hNc (by rwa [hV]) (fun x hx => ?_) hx hxi h
  rw [hV]
  have h1 := hinv x hx
  have h2 : (pr d).cut (d.op hd) V x = (pr d).cut (d.op hd) Z x := by
    have h3 := hself V _ (hNV _ h1)
    rw [← h3]
    change (pr d).P V (d.op hd ((pr d).P V x)) = (pr d).P V ((pr d).P Z (d.op hd ((pr d).P Z x)))
    rw [hself V x (hNV x hx), hself Z x (hN x hx)]
    exact (DFunLike.congr_fun ((pr d).mul_sub hVZ) _).symm
  rw [h2]
  exact h1

end ISP.AllC
