import ISP.SpecAllC
import ISP.AllCRun
import ISP.Donoghue

/-!
# Chains with a run block

`RunBlock Ξ` (`ISP/SpecAllC.lean`) holds for `ω`, for finite chains, and for the dual of a chain that has it.

* `runBlock_omega`: the weighted backward shift with positive nonincreasing square-summable weights `w_j ≤ √(κ_j
  κ_{j+1})`, by Donoghue's theorem.
* `runBlock_of_embedding`: if `f : Ξ' → Ξ` is an order embedding whose range is a down-set, and `Ξ` has a run block,
  then so has `Ξ'`: the restriction of the operator to the subspace of the range.
* `runBlock_finite`: a finite chain is an initial segment of `ω`.
* `runBlock_dual`: the adjoint operator; its closed invariant subspaces are the orthogonal complements.
-/

set_option linter.unusedSectionVars false

namespace ISP.AllC

open Filter Topology WFThmFProof
open scoped InnerProductSpace

theorem chainVec_eq {Ξ : Type} (q : Ξ) : chainVec q = eAlpha q := rfl

theorem chainSub_eq {Ξ : Type} (D : Set Ξ) : chainSub D = ell2Sub D := rfl

/-! ### The dual chain -/

theorem ell2Sub_orthogonal {Ξ : Type} (D : Set Ξ) : (ell2Sub D)ᗮ = ell2Sub Dᶜ := by
  refine le_antisymm (fun x hx => mem_ell2Sub_iff.2 fun γ hγ => ?_)
    ((isOrtho_ell2Sub_of_disjoint disjoint_compl_right).symm)
  rw [← inner_single_left γ x]
  exact Submodule.inner_right_of_mem_orthogonal (single_mem_ell2Sub (not_not.1 hγ)) hx

/-- The adjoint of an operator whose closed invariant subspaces are the `ℓ²(D)`, `D` a down-set. -/
theorem lat_adjoint {Ξ : Type} [PartialOrder Ξ] {W : lp (fun _ : Ξ => ℂ) 2 →L[ℂ] lp (fun _ : Ξ => ℂ) 2}
    (hW : Lat W = {M | ∃ D : Set Ξ, IsLowerSet D ∧ M = ell2Sub D}) :
    Lat (ContinuousLinearMap.adjoint W) = {M | ∃ D : Set Ξ, IsUpperSet D ∧ M = ell2Sub D} := by
  refine Set.ext fun M => ⟨fun hM => ?_, ?_⟩
  · have hMo : Mᗮ ∈ Lat W := ⟨Submodule.isClosed_orthogonal M, fun x hx => by
      refine (Submodule.mem_orthogonal _ _).2 fun m hm => ?_
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact Submodule.inner_right_of_mem_orthogonal (hM.2 m hm) hx⟩
    rw [hW] at hMo
    obtain ⟨D, hD, hMD⟩ := hMo
    refine ⟨Dᶜ, hD.compl, ?_⟩
    have h4 : Mᗮᗮ = M := by
      rw [Submodule.orthogonal_orthogonal_eq_closure, hM.1.submodule_topologicalClosure_eq]
    rw [← h4, hMD]
    exact ell2Sub_orthogonal D
  · rintro ⟨D, hD, rfl⟩
    have h5 : ell2Sub Dᶜ ∈ Lat W := by
      rw [hW]
      exact ⟨_, hD.compl, rfl⟩
    have h6 : ell2Sub D = (ell2Sub Dᶜ)ᗮ := by rw [ell2Sub_orthogonal, compl_compl]
    refine ⟨isClosed_ell2Sub D, fun x hx => ?_⟩
    rw [h6] at hx ⊢
    refine (Submodule.mem_orthogonal _ _).2 fun z hz => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.inner_right_of_mem_orthogonal (h5.2 z hz) hx

theorem adjoint_entry {Ξ : Type} (W : lp (fun _ : Ξ => ℂ) 2 →L[ℂ] lp (fun _ : Ξ => ℂ) 2) (q r : Ξ) :
    ContinuousLinearMap.adjoint W (eAlpha q) r = (starRingEnd ℂ) (W (eAlpha r) q) := by
  rw [← inner_single_left r, ← inner_single_left q (W (eAlpha r)), ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

theorem runBlock_dual : stmt_runBlock_dual := by
  intro Ξ _ _ hΞ κ hκ
  obtain ⟨W, h1, h2, h3⟩ := hΞ κ hκ
  have hW : ∀ q r : Ξ, ¬ q < r → ContinuousLinearMap.adjoint W (eAlpha q) r = 0 := fun q r hqr => by
    rw [adjoint_entry]
    exact (congrArg _ (h1 r q hqr)).trans (map_zero _)
  have hW' : ∀ q r : Ξ, ‖ContinuousLinearMap.adjoint W (eAlpha q) r‖ ≤ Real.sqrt (κ r * κ q) := fun q r => by
    rw [adjoint_entry, RCLike.norm_conj, mul_comm]
    exact h2 r q
  exact ⟨ContinuousLinearMap.adjoint W, hW, hW', (lat_adjoint h3).trans (Set.ext fun M => exists_congr fun D =>
    and_congr ⟨fun h _ _ hab ha => h hab ha, fun h _ _ hab ha => h hab ha⟩ Iff.rfl)⟩

/-! ### Down-sets -/

section Embedding

variable {Ξ Ξ' : Type} {f : Ξ' → Ξ} (hf : Function.Injective f)
include hf

/-- The isometry `e_q ↦ e_{f q}`, as a linear isometry. -/
theorem exists_isometry : ∃ (J : lp (fun _ : Ξ' => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : Ξ => ℂ) 2),
    (∀ y q, J y (f q) = y q) ∧ ∀ y, ∀ r ∉ Set.range f, J y r = 0 := by
  classical
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hext : ∀ (y : Ξ' → ℂ) (r : Ξ), ‖Function.extend f y 0 r‖ ^ (2 : ENNReal).toReal =
      Function.extend f (fun q => ‖y q‖ ^ (2 : ENNReal).toReal) 0 r := fun y r => by
    by_cases hr : ∃ q, f q = r
    · obtain ⟨q, rfl⟩ := hr
      rw [hf.extend_apply, hf.extend_apply]
    · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr]
      simp
  have hmem : ∀ y : lp (fun _ : Ξ' => ℂ) 2, Memℓp (fun r => Function.extend f (y : Ξ' → ℂ) 0 r) 2 := fun y => by
    rw [memℓp_gen_iff hp]
    simp only [hext]
    refine (Function.Injective.summable_iff
      (f := Function.extend f (fun q => ‖y q‖ ^ (2 : ENNReal).toReal) 0) hf fun r hr => ?_).1 ?_
    · exact Function.extend_apply' _ _ _ hr
    · refine ((memℓp_gen_iff hp).1 (lp.memℓp y)).congr fun q => ?_
      exact (hf.extend_apply (fun q => ‖y q‖ ^ (2 : ENNReal).toReal) 0 q).symm
  let J₀ : lp (fun _ : Ξ' => ℂ) 2 →ₗ[ℂ] lp (fun _ : Ξ => ℂ) 2 :=
    { toFun := fun y => ⟨fun r => Function.extend f (y : Ξ' → ℂ) 0 r, hmem y⟩
      map_add' := fun x y => lp.ext (funext fun r => by
        change Function.extend f (fun q => x q + y q) 0 r = Function.extend f x 0 r + Function.extend f y 0 r
        by_cases hr : ∃ q, f q = r
        · obtain ⟨q, rfl⟩ := hr
          rw [hf.extend_apply, hf.extend_apply, hf.extend_apply]
        · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr]
          simp)
      map_smul' := fun c x => lp.ext (funext fun r => by
        change Function.extend f (fun q => c * x q) 0 r = c * Function.extend f x 0 r
        by_cases hr : ∃ q, f q = r
        · obtain ⟨q, rfl⟩ := hr
          rw [hf.extend_apply, hf.extend_apply]
        · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ hr]
          simp) }
  refine ⟨⟨J₀, fun y => ?_⟩, fun y q => hf.extend_apply _ _ q, fun y r hr => Function.extend_apply' _ _ _ hr⟩
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  change ∑' r, ‖Function.extend f (y : Ξ' → ℂ) 0 r‖ ^ (2 : ENNReal).toReal = _
  simp only [hext]
  rw [← hf.tsum_eq (f := Function.extend f (fun q => ‖y q‖ ^ (2 : ENNReal).toReal) 0) fun r hr => ?_]
  · exact tsum_congr fun q => hf.extend_apply _ _ q
  · by_contra h
    exact hr (Function.extend_apply' _ _ _ h)

end Embedding

theorem runBlock_of_embedding {Ξ Ξ' : Type} [PartialOrder Ξ] [PartialOrder Ξ'] (f : Ξ' ↪o Ξ)
    (hrange : IsLowerSet (Set.range f)) (h : RunBlock Ξ) : RunBlock Ξ' := by
  classical
  intro κ hκ
  have hf := f.injective
  let κ' : Ξ → ℝ := fun r => if hr : r ∈ Set.range f then κ hr.choose else 1
  have hκ' : ∀ q, κ' (f q) = κ q := fun q => by
    have h1 : f q ∈ Set.range f := ⟨q, rfl⟩
    dsimp only [κ']
    rw [dite_eq_left h1]
    exact congrArg κ (hf h1.choose_spec)
  obtain ⟨W, h1, h2, h3⟩ := h κ' fun r => by
    dsimp only [κ']
    split_ifs
    · exact hκ _
    · exact one_pos
  obtain ⟨J, hJ1, hJ2⟩ := exists_isometry hf
  have hJe : ∀ q, J (chainVec q) = chainVec (f q) := fun q => lp.ext (funext fun r => by
    by_cases hr : r ∈ Set.range f
    · obtain ⟨p, rfl⟩ := hr
      rw [hJ1]
      by_cases hpq : p = q
      · rw [hpq, chainVec_eq, chainVec_eq, eAlpha_apply_self, eAlpha_apply_self]
      · rw [chainVec_eq, chainVec_eq, eAlpha_apply_ne hpq, eAlpha_apply_ne fun e => hpq (hf e)]
    · rw [hJ2 _ r hr, chainVec_eq, eAlpha_apply_ne fun e => hr ⟨q, e.symm⟩])
  -- the range of `J`
  have hJr : ∀ z, (∀ r ∉ Set.range f, z r = 0) → J (ContinuousLinearMap.adjoint J.toContinuousLinearMap z) = z :=
    fun z hz => by
      refine lp.ext (funext fun r => ?_)
      by_cases hr : r ∈ Set.range f
      · obtain ⟨p, rfl⟩ := hr
        rw [hJ1, ← inner_single_left p, ContinuousLinearMap.adjoint_inner_right]
        change ⟪J (chainVec p), z⟫_ℂ = _
        rw [hJe, chainVec_eq, inner_single_left]
      · rw [hJ2 _ r hr, hz r hr]
  have hWJ : ∀ y, ∀ r ∉ Set.range f, W (J y) r = 0 := fun y r hr => by
    have h4 : chainSub (Set.range f) ∈ Lat W := by
      rw [h3]
      exact ⟨_, hrange, rfl⟩
    exact mem_ell2Sub_iff.1 (h4.2 (J y) (mem_ell2Sub_iff.2 fun r hr => hJ2 y r hr)) r hr
  set W' := ContinuousLinearMap.adjoint J.toContinuousLinearMap ∘L W ∘L J.toContinuousLinearMap with hW'
  have hJW : ∀ y, J (W' y) = W (J y) := fun y => hJr _ (hWJ y)
  have hWe : ∀ q r, W' (chainVec q) r = W (chainVec (f q)) (f r) := fun q r => by rw [← hJ1, hJW, hJe]
  refine ⟨W', fun q r hqr => ?_, fun q r => ?_, Set.ext fun M => ⟨fun hM => ?_, ?_⟩⟩
  · rw [hWe]
    exact h1 _ _ fun h => hqr (f.lt_iff_lt.1 h)
  · rw [hWe, ← hκ', ← hκ']
    exact h2 _ _
  · have h4 : M.map (J.toLinearMap) ∈ Lat W := by
      refine ⟨?_, ?_⟩
      · have : CompleteSpace M := hM.1.completeSpace_coe
        have h5 : IsComplete (M : Set (lp (fun _ : Ξ' => ℂ) 2)) := hM.1.isComplete
        rw [Submodule.map_coe]
        exact ((J.isometry.isUniformInducing.isComplete_iff).2 h5).isClosed
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨W' y, hM.2 y hy, hJW y⟩
    rw [h3] at h4
    obtain ⟨D, hD, hMD⟩ := h4
    refine ⟨f ⁻¹' D, fun a b hab ha => hD (f.monotone hab) ha, ?_⟩
    refine Submodule.ext fun y => ?_
    have h5 : y ∈ M ↔ J y ∈ chainSub D := by
      rw [← hMD]
      exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨y', hy', e⟩ => J.injective e ▸ hy'⟩
    rw [h5, chainSub_eq, chainSub_eq, mem_ell2Sub_iff, mem_ell2Sub_iff]
    refine ⟨fun h6 q hq => by rw [← hJ1 y q]; exact h6 (f q) hq, fun h6 r hr => ?_⟩
    by_cases hr' : r ∈ Set.range f
    · obtain ⟨q, rfl⟩ := hr'
      rw [hJ1]
      exact h6 q hr
    · exact hJ2 y r hr'
  · rintro ⟨D, hD, rfl⟩
    refine ⟨Submodule.isClosed_topologicalClosure _, fun y hy => ?_⟩
    have hD' : IsLowerSet (f '' D) := by
      rintro _ r hr ⟨q, hq, rfl⟩
      obtain ⟨p, rfl⟩ := hrange hr ⟨q, rfl⟩
      exact ⟨p, hD (f.le_iff_le.1 hr) hq, rfl⟩
    have h4 : chainSub (f '' D) ∈ Lat W := by
      rw [h3]
      exact ⟨_, hD', rfl⟩
    have h5 : ∀ y', y' ∈ chainSub D ↔ J y' ∈ chainSub (f '' D) := fun y' => by
      rw [chainSub_eq, chainSub_eq, mem_ell2Sub_iff, mem_ell2Sub_iff]
      refine ⟨fun h6 r hr => ?_, fun h6 q hq => ?_⟩
      · by_cases hr' : r ∈ Set.range f
        · obtain ⟨q, rfl⟩ := hr'
          rw [hJ1]
          exact h6 q fun h => hr ⟨q, h, rfl⟩
        · exact hJ2 y' r hr'
      · rw [← hJ1 y' q]
        exact h6 (f q) fun ⟨p, hp, e⟩ => hq (hf e ▸ hp)
    rw [h5, hJW]
    exact h4.2 _ ((h5 y).1 hy)

/-! ### `ω` and the finite chains -/

theorem runBlock_omega : stmt_runBlock_omega := by
  classical
  intro κ hκ
  let a : ℕ → ℝ := fun j => min 1 (Real.sqrt (κ j * κ (j + 1)))
  have ha0 : ∀ j, 0 < a j := fun j => lt_min one_pos (Real.sqrt_pos.2 (mul_pos (hκ _) (hκ _)))
  let b : ℕ → ℝ := fun j => (Finset.range (j + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.succ_pos j)⟩ a
  have hb0 : ∀ j, 0 < b j := fun j => (Finset.lt_inf'_iff _).2 fun k _ => ha0 k
  have hba : ∀ j, b j ≤ a j := fun j => Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_self j))
  have hb1 : ∀ j, b j ≤ 1 := fun j => (hba j).trans (min_le_left _ _)
  have hbm : Antitone b := fun i j hij => Finset.le_inf' _ _ fun k hk =>
    Finset.inf'_le _ (Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ hij)))
  let w : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j * b j
  have hw0 : ∀ j, 0 < w j := fun j => mul_pos (by positivity) (hb0 j)
  have hwm : Antitone w := fun i j hij => mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (hbm hij)
    (hb0 j).le (by positivity)
  have hw1 : ∀ j, w j ≤ (1 / 2 : ℝ) ^ j := fun j => mul_le_of_le_one_right (by positivity) (hb1 j)
  have hwκ : ∀ j, w j ≤ Real.sqrt (κ j * κ (j + 1)) := fun j =>
    (mul_le_of_le_one_left (hb0 j).le (pow_le_one₀ (by norm_num) (by norm_num))).trans
      ((hba j).trans (min_le_right _ _))
  have hbdd : BddAbove (Set.range fun n => ‖w n‖) := ⟨1, by
    rintro _ ⟨j, rfl⟩
    change ‖w j‖ ≤ 1
    rw [Real.norm_of_nonneg (hw0 j).le]
    exact (hw1 j).trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hsum : Summable fun n => w n ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    have h1 := hw1 n
    have h2 := (hw0 n).le
    have h3 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hS : ∀ (x : ell2) (n : ℕ), bShift w hbdd x n = (w n : ℂ) * x (n + 1) := fun _ _ => rfl
  have hentry : ∀ q r : ℕ, bShift w hbdd (chainVec q) r = if r + 1 = q then (w r : ℂ) else 0 := fun q r => by
    rw [hS, chainVec_eq]
    split_ifs with h
    · rw [h, eAlpha_apply_self, mul_one]
    · rw [eAlpha_apply_ne h, mul_zero]
  refine ⟨bShift w hbdd, fun q r hqr => ?_, fun q r => ?_, ?_⟩
  · rw [hentry, ite_eq_right (by omega)]
  · rw [hentry]
    split_ifs with h
    · subst h
      rw [Complex.norm_real, Real.norm_of_nonneg (hw0 r).le]
      exact hwκ r
    · rw [norm_zero]
      exact Real.sqrt_nonneg _
  · rw [donoghue w hbdd hw0 hwm hsum]
    have hinit : ∀ k : ℕ, initSpan k = chainSub (Set.Iio k) := fun k => Submodule.ext fun x => by
      rw [chainSub_eq, mem_ell2Sub_iff]
      exact ⟨fun h n hn => h n (not_lt.1 hn), fun h n hn => h n (not_lt.2 hn)⟩
    have htop : (⊤ : Submodule ℂ ell2) = chainSub (Set.univ : Set ℕ) := (top_unique fun x _ =>
      mem_ell2Sub_iff.2 fun γ hγ => absurd (Set.mem_univ γ) hγ).symm
    refine Set.ext fun M => ⟨?_, ?_⟩
    · rintro (h | ⟨k, rfl⟩)
      · exact ⟨Set.univ, isLowerSet_univ, (Set.mem_singleton_iff.1 h).trans htop⟩
      · exact ⟨Set.Iio k, isLowerSet_Iio k, hinit k⟩
    · rintro ⟨D, hD, rfl⟩
      by_cases h : D = Set.univ
      · exact Or.inl (by rw [h]; exact htop.symm)
      · right
        obtain ⟨n, hn⟩ := (Set.ne_univ_iff_exists_notMem D).1 h
        have hex : ∃ n, n ∉ D := ⟨n, hn⟩
        refine ⟨Nat.find hex, (hinit _).trans (congrArg chainSub (Set.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩))⟩
        · exact not_not.1 (Nat.find_min hex hj)
        · by_contra hcon
          exact Nat.find_spec hex (hD (not_lt.1 hcon) hj)

theorem runBlock_finite : stmt_runBlock_finite := by
  intro Ξ _ _
  have : Fintype Ξ := Fintype.ofFinite Ξ
  let e : Fin (Fintype.card Ξ) ≃o Ξ := Fintype.orderIsoFinOfCardEq Ξ rfl
  refine runBlock_of_embedding (e.symm.toOrderEmbedding.trans (Fin.valOrderEmb _)) ?_ runBlock_omega
  rintro _ r hr ⟨q, rfl⟩
  have h1 : r < Fintype.card Ξ := lt_of_le_of_lt hr (e.symm q).2
  exact ⟨e ⟨r, h1⟩, by simp⟩

end ISP.AllC
