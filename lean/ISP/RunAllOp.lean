import ISP.SpecRunAll
import ISP.RunBlockElem
import ISP.RunBlockVolterra
import ISP.RunBlockLat

/-!
# The run block for a countable chain that need not be well-ordered (Lemma 10.2 of version 4)

`ISP/RunBlockElem.lean`, `ISP/RunBlockVolterra.lean` and `ISP/RunBlockLat.lean` treat well-ordered chains. The proofs do
not use this hypothesis; it is only part of the statements. Here the three main theorems are given without it.

* `op_chain`: positive summable masses `m_q ≤ κ_q` and a compact quasinilpotent operator on `ℓ²(Ξ)` with the entries
  (W1). The proof is that of `runblock_op_decay`, without the bounds for the powers of the compressions.
* `volterra_chain`: the intervals `I_q` are disjoint and fill `(0, L)` up to a set of measure `0`, `𝒦` is closed, and
  `𝒱` and the formula for `𝒱^*` exist. The proof is that of `runblock_volterra`.
* `lat_chain`: if every operator `𝒱` on `𝒦` with the kernel of the paper is unicellular, then an operator with the
  entries (W1) has the closed invariant subspaces `ℓ²(D)`, `D` a down-set of `Ξ`. The proof is that of `runblock_lat`:
  the spaces `𝒦_s`, `s ∈ Σ'`, form a maximal nest (`RunBlockLatProof.lat_adjoint_eq_Ksub`), and `𝒦_s` corresponds to the
  down-set of the `q` with `I_q ⊆ (0, s)` (`RunBlockLatProof.runblock_lat_aux`).

A run block with entries of the form (W1) for which nothing about `𝒱` has to be known is given in `ISP/RunSinMain.lean`.
-/

namespace ISP.RunAll

open scoped InnerProductSpace MeasureTheory
open MeasureTheory

/-- The masses and the operator, for every countable chain. -/
theorem op_chain {Ξ : Type} [LinearOrder Ξ] [Countable Ξ] {κ : Ξ → ℝ} (hκ : ∀ q, 0 < κ q) :
    ∃ (m : Ξ → ℝ) (W : lp (fun _ : Ξ => ℂ) 2 →L[ℂ] lp (fun _ : Ξ => ℂ) 2),
      (∀ q, 0 < m q ∧ m q ≤ κ q) ∧ Summable m ∧ IsCompactOperator W ∧ spectralRadius ℂ W = 0 ∧
      (∀ r q, r < q → 0 < runThetaVal m q - runThetaVal m r ∧ runThetaVal m q - runThetaVal m r < (4 : ℝ)⁻¹) ∧
      ∀ q r, W (lp.single 2 q (1 : ℂ)) r =
        if r < q then ((Real.sqrt (m r * m q) * Real.sin (runThetaVal m q - runThetaVal m r) : ℝ) : ℂ) else 0 := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Ξ
  let κ' : ℕ → ℝ := fun j => if h : ∃ γ : Ξ, e γ = j then κ h.choose else 1
  let ρ' : ℕ → ℝ := fun n => ((2 : ℝ)⁻¹) ^ (n * n)
  have hκ' : ∀ j, 0 < κ' j := fun j => by
    dsimp only [κ']; split_ifs with h
    · exact hκ h.choose
    · exact zero_lt_one
  have hρ' : ∀ n, 1 ≤ n → 0 < ρ' n := fun n _ => by
    dsimp only [ρ']
    positivity
  let μ : ℕ → ℝ := RunBlockElemProof.massSeq κ' ρ'
  let m : Ξ → ℝ := μ ∘ e
  have hμ_pos : ∀ j, 0 < μ j := fun j => (RunBlockElemProof.massPair_pos hκ' hρ' j).1
  have hμ_half : ∀ j, μ (j + 1) ≤ μ j / 2 := RunBlockElemProof.massSeq_succ_le_half κ' ρ'
  have hm_pos : ∀ γ, 0 < m γ := fun γ => hμ_pos (e γ)
  have hm_le : ∀ γ, m γ ≤ κ γ := fun γ => by
    have h1 := RunBlockElemProof.massSeq_le_kappa κ' ρ' (e γ)
    have hex : ∃ a : Ξ, e a = e γ := ⟨γ, rfl⟩
    dsimp only [κ'] at h1
    rwa [dite_eq_left hex, he hex.choose_spec] at h1
  have hμ_sum := RunBlockElemProof.summable_massSeq hκ' hρ'
  have hm_sum : Summable m := hμ_sum.1.comp_injective he
  have hL_le : ∑' γ : Ξ, m γ ≤ 2 * μ 0 := by
    let g : ℕ → ℝ := fun j => if ∃ γ : Ξ, e γ = j then μ j else 0
    have hg_sum : Summable g :=
      Summable.of_nonneg_of_le
        (fun j => by dsimp only [g]; split_ifs <;> [exact (hμ_pos j).le; exact le_rfl])
        (fun j => by dsimp only [g]; split_ifs <;> [exact le_rfl; exact (hμ_pos j).le]) hμ_sum.1
    have hsupp : Function.support g ⊆ Set.range e := fun j hj => by
      by_contra hnot
      exact hj (by dsimp only [g]; exact ite_eq_right hnot)
    have hge : ∀ γ : Ξ, m γ = g (e γ) := fun γ => by
      dsimp only [g, m, Function.comp_apply]; exact (ite_eq_left ⟨γ, rfl⟩).symm
    calc ∑' γ : Ξ, m γ
        = ∑' γ : Ξ, g (e γ) := tsum_congr hge
      _ = ∑' j : ℕ, g j := he.tsum_eq hsupp
      _ ≤ ∑' j : ℕ, μ j := hg_sum.tsum_le_tsum (fun j => by
          dsimp only [g]; split_ifs <;> [exact le_rfl; exact (hμ_pos j).le]) hμ_sum.1
      _ ≤ 2 * μ 0 := hμ_sum.2
  have hES := fun k => RunBlockElemProof.summable_elemSym_alpha he hμ_pos hμ_half k
  let W := RunBlockElemProof.runW (fun γ => (hm_pos γ).le) hm_sum
  have hW_pow : ∀ n, 1 ≤ n → ‖W ^ n‖ ≤ ρ' n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h1 := RunBlockElemProof.norm_runW_pow_le (fun γ => (hm_pos γ).le) hm_sum
      (fun r => (hES r).1) k
    have h2 : RunBlockElemProof.elemSym m k Set.univ * ∑' γ : Ξ, m γ ≤
        ((2 : ℝ) ^ k * ∏ t ∈ Finset.range k, μ t) * (2 * μ 0) :=
      mul_le_mul (hES k).2 hL_le (tsum_nonneg fun γ => (hm_pos γ).le)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun t _ => (hμ_pos t).le))
    have hstep := h1.trans h2
    cases k with
    | zero =>
      simp only [pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, one_mul] at hstep
      exact hstep.trans (RunBlockElemProof.massSeq_bound_one κ' ρ')
    | succ k =>
      cases k with
      | zero =>
        rw [pow_one, Finset.prod_range_one] at hstep
        have heq : 2 * μ 0 * (2 * μ 0) = 4 * μ 0 ^ 2 := by ring
        rw [heq] at hstep
        exact hstep.trans (RunBlockElemProof.massSeq_bound_two hκ' hρ')
      | succ j =>
        have heq : (2 : ℝ) ^ (j + 2) * (∏ t ∈ Finset.range (j + 2), μ t) * (2 * μ 0) =
            (2 : ℝ) ^ (j + 3) * μ 0 * ∏ t ∈ Finset.range (j + 2), μ t := by
          rw [pow_succ]; ring
        rw [heq] at hstep
        exact hstep.trans (RunBlockElemProof.massSeq_bound_succ3 hκ' hρ' j)
  refine ⟨m, W, fun γ => ⟨hm_pos γ, hm_le γ⟩, hm_sum,
    RunBlockElemProof.isCompactOperator_runW (fun γ => (hm_pos γ).le) hm_sum he,
    RunBlockElemProof.spectralRadius_eq_zero_of_superexp W (fun k =>
      hW_pow (k + 1) (Nat.succ_pos k)),
    fun γ' γ hlt => RunBlockElemProof.runThetaVal_sub_bounds hm_pos hm_sum hlt,
    fun γ γ' => RunBlockElemProof.runW_single (fun a => (hm_pos a).le) hm_sum γ γ'⟩

open RunBlockVoltProof in
/-- The intervals, the space `𝒦`, the operator `𝒱` and its adjoint, for every countable chain. -/
theorem volterra_chain {Ξ : Type} [LinearOrder Ξ] [Countable Ξ] [Nonempty Ξ] {m : Ξ → ℝ} (hm_pos : ∀ q, 0 < m q)
    (hm_sum : Summable m) :
    let L : ℝ := ∑' q, m q
    Pairwise (fun q₁ q₂ => Disjoint (singInterval m q₁) (singInterval m q₂)) ∧
    (∀ q, singInterval m q ⊆ Set.Ioo (0 : ℝ) L) ∧
    volume (Set.Ioo (0 : ℝ) L \ ⋃ q, singInterval m q) = 0 ∧
    ∃ hcl : IsClosed (runKSpace m : Set (Lp ℂ 2 (runMeas L))),
      have : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
      ∃ V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m),
        IsVolterraOp m V ∧
        ∀ u : ↥(runKSpace m),
          ∀ᵐ r ∂(runMeas L),
            ((ContinuousLinearMap.adjoint V u : Lp ℂ 2 (runMeas L)) : ℝ → ℂ) r =
              -∫ t in Set.Ioo r (L + 1),
                ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) * ((u : Lp ℂ 2 (runMeas L)) : ℝ → ℂ) t := by
  refine ⟨singInterval_pairwise_disjoint hm_pos hm_sum,
    singInterval_subset_Ioo hm_pos hm_sum,
    volume_diff_iUnion_singInterval hm_pos hm_sum,
    isClosed_runKSpace hm_pos hm_sum, ?_⟩
  let hcl := isClosed_runKSpace hm_pos hm_sum
  have : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
  let V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m) :=
    ((voltAmbient hm_pos hm_sum).comp (runKSpace m).subtypeL).codRestrict (runKSpace m)
      fun u => voltAmbient_mem_runKSpace hm_pos hm_sum u.1
  let W : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m) :=
    ((voltAdjAmbient hm_pos hm_sum).comp (runKSpace m).subtypeL).codRestrict (runKSpace m)
      fun u => voltAdjAmbient_mem_runKSpace hm_pos hm_sum u.1
  refine ⟨V, ?_, ?_⟩
  · intro u
    exact (memLp_voltFun hm_pos hm_sum u.1).coeFn_toLp
  · have hadj : ContinuousLinearMap.adjoint V = W := by
      apply ContinuousLinearMap.ext
      intro u
      have horth : ∀ v : ↥(runKSpace m), ⟪v, ContinuousLinearMap.adjoint V u - W u⟫_ℂ = 0 := by
        intro v
        rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
        have h1 : ⟪V v, u⟫_ℂ = ⟪v, W u⟫_ℂ := inner_voltAmbient hm_pos hm_sum v.1 u.1
        rw [h1, sub_self]
      have h0 := horth (ContinuousLinearMap.adjoint V u - W u)
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    intro u
    rw [hadj]
    exact (memLp_voltAdjFun hm_pos hm_sum u.1).coeFn_toLp

open RunBlockLatProof in
/-- The lattice of an operator with the entries (W1), if `𝒱` is unicellular. -/
theorem lat_chain {Ξ : Type} [LinearOrder Ξ] [Countable Ξ] [Nonempty Ξ] {m : Ξ → ℝ} (hm : ∀ q, 0 < m q)
    (hsum : Summable m)
    (hAB : ∀ V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m), IsVolterraOp m V →
      ∀ M N, M ∈ Lat V → N ∈ Lat V → M ≤ N ∨ N ≤ M)
    (W : lp (fun _ : Ξ => ℂ) 2 →L[ℂ] lp (fun _ : Ξ => ℂ) 2)
    (hW1 : ∀ q r, W (lp.single 2 q (1 : ℂ)) r =
      if r < q then ((Real.sqrt (m r * m q) * Real.sin (runThetaVal m q - runThetaVal m r) : ℝ) : ℂ) else 0) :
    Lat W = {M | ∃ I : Set Ξ, (∀ a b, b ∈ I → a < b → a ∈ I) ∧
      M = (⨆ q ∈ I, Submodule.span ℂ {lp.single 2 q (1 : ℂ)}).topologicalClosure} := by
  obtain ⟨hdisj, -, hnull, hcl, V, hVoltV, hadj⟩ := volterra_chain hm hsum
  have hLatAdj :
      have : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
      Lat (ContinuousLinearMap.adjoint V) = {N | ∃ s ∈ runSigma m, N = Ksub m s} :=
    lat_adjoint_eq_Ksub hm hsum hdisj (hcl := hcl) V (hAB V hVoltV) hadj
  exact @runblock_lat_aux Ξ _ _ m hcl.completeSpace_coe
    (@IsClosed.completeSpace_coe _ _ hcl.completeSpace_coe _ (isClosed_Ksub m _))
    hm hsum hdisj hnull V hadj hLatAdj W hW1

end ISP.RunAll
