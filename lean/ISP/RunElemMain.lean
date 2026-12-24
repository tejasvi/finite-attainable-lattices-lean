import ISP.SpecRunElem
import ISP.RunElemB
import ISP.RunAllMain

/-!
# Theorem 10.1 of version 4 (Theorem C) for every countable poset, without a premise

The statements are in `ISP/SpecRunElem.lean`, `ISP/SpecAllC.lean`, `ISP/Spec22.lean` and `ISP/A5Use.lean`.

* `runBlock_strong`, `runBlock_every`: a run block for every countable chain, from `ISP/RunElemB.lean`.
* `allC_full`: Theorem 10.1 in full, from `allC_of_runBlock`.
* `chain_one_compact_all`: countably infinite chains with one-dimensional gaps, by a compact quasinilpotent operator.
* `thm_wfiff_all`, `thm_wfiff_realizes_all`: Theorem F and Theorem 11.7 of version 3 are special cases of Theorem 10.1.

The unicellularity of the operator `𝒱`, which the paper derives from results of Aleman and Bergman and the Krein-de
Branges formula, is not used here. The theorems of this record that have it as a premise are kept. The theorems without
it are `runBlock_every` and `allC_full` in this file, and `lem_runblock_all`, `lem_runblock_decay` and `runblock_all`
(`ISP/RunSinMain.lean`) for the run block in its printed form (Lemma 10.2 of version 4 and Lemma 11.8 of version 3).
-/

namespace ISP

open RunElem WFThmFProof

/-- **A run block for every countable chain**, compact and quasinilpotent, with positive entries. -/
theorem runBlock_strong : stmt_runBlock_strong := by
  classical
  intro Ξ _ _ κ hκ
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Ξ
  let κ' : ℕ → ℝ := fun n => if h : ∃ q, e q = n then Real.sqrt (κ h.choose) else 1
  have hκ0 : ∀ n, 0 < κ' n := fun n => by
    dsimp only [κ']
    split_ifs
    · exact Real.sqrt_pos.2 (hκ _)
    · exact one_pos
  have hκe : ∀ q, κ' (e q) = Real.sqrt (κ q) := fun q => by
    have h : ∃ q', e q' = e q := ⟨q, rfl⟩
    dsimp only [κ']
    rw [dite_eq_left h, he h.choose_spec]
  obtain ⟨v, hv⟩ := exists_weights he κ' hκ0
  have hv0 : ∀ n, 0 < v n := fun n => (hv n).1
  have hv2 := fun n => (hv n).2.2
  -- the weights as an element of `ℓ²(Ξ)`
  have hbd : ∀ q, ‖((v (e q) : ℝ) : ℂ)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ (e q + 1) := fun q => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hv0 _).le]
    have h1 : v (e q) ≤ 1 * (1 / 2 : ℝ) ^ (e q + 1) :=
      (hv2 _ 0 (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_right (tol_le_one he v 0) (by positivity))
    refine (pow_le_pow_left₀ (hv0 _).le h1 2).trans ?_
    rw [sq_half, one_pow, one_mul]
  have hsum : Summable fun q => ‖((v (e q) : ℝ) : ℂ)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hbd
      (summable_of_sum_le (fun _ => by positivity) (sum_quarter_le he))
  let w : E Ξ := ⟨fun q => ((v (e q) : ℝ) : ℂ), RunBlockElemProof.memℓp_of_summable_norm_sq hsum⟩
  have hw : ∀ q, w q = ((v (e q) : ℝ) : ℂ) := fun _ => rfl
  refine ⟨tri w w, isCompact_tri he hv0 hv2 hw, spectralRadius_eq_zero he hv0 hv2 hw, fun q r h => ?_, fun q r h => ?_,
    lat_eq he hv0 hv2 hw⟩
  · change tri w w (eAlpha q) r = 0
    rw [tri_apply, inner_zero, mul_zero]
    intro p
    by_cases hp : r < p
    · exact Or.inr (eAlpha_apply_ne fun h1 => h (h1 ▸ hp))
    · exact Or.inl (proj_notMem hp)
  · refine ⟨v (e r) * v (e q), mul_pos (hv0 _) (hv0 _), ?_, ?_⟩
    · rw [Real.sqrt_mul (hκ r).le, ← hκe, ← hκe]
      exact mul_le_mul (hv _).2.1 (hv _).2.1 (hv0 _).le (hκ0 _).le
    · change tri w w (eAlpha q) r = _
      rw [tri_apply, inner_single (t := q) fun p hp => Or.inr (eAlpha_apply_ne hp), proj_mem (Set.mem_Ioi.2 h),
        eAlpha_apply_self, hw, hw, RCLike.inner_apply, Complex.conj_ofReal, one_mul, Complex.ofReal_mul]

/-- **Every countable chain has a run block.** -/
theorem runBlock_every : stmt_runBlock_every := by
  intro Ξ _ _ κ hκ
  obtain ⟨W, -, -, h1, h2, h3⟩ := runBlock_strong Ξ κ hκ
  refine ⟨W, h1, fun q r => ?_, h3⟩
  by_cases h : r < q
  · obtain ⟨a, ha0, ha, hWa⟩ := h2 q r h
    rw [hWa, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    exact ha
  · rw [h1 q r h, norm_zero]
    exact Real.sqrt_nonneg _

/-- **Theorem 10.1** (Theorem C) in full. -/
theorem allC_full : stmt_allC_full := allC_of_runBlock runBlock_every

/-- **Countably infinite chains with one-dimensional gaps**, by a compact quasinilpotent operator. -/
theorem chain_one_compact_all : stmt_chain_one_compact_all := by
  intro P _ _ _
  obtain ⟨φ⟩ : Nonempty (P ≃ ℕ) := nonempty_equiv_of_countable
  let l : LinearOrder ℕ := LinearOrder.lift' φ.symm φ.symm.injective
  obtain ⟨W, h1, h2, -, -, h3⟩ := @runBlock_strong ℕ l _ (fun _ => 1) fun _ => one_pos
  obtain ⟨h4, h5⟩ := @realizes_chainVec ℕ l W h3
  let ι : @OrderIso P ℕ _ l.toLE :=
    { toEquiv := φ
      map_rel_iff' := fun {a b} => by
        change φ.symm (φ a) ≤ φ.symm (φ b) ↔ a ≤ b
        rw [φ.symm_apply_apply, φ.symm_apply_apply] }
  exact ⟨W, _, h1, h2, @realizesCountable_of_orderIso ell2 P ℕ _ _ _ l.toPartialOrder ι W _ h4, fun p => h5 (φ p)⟩

/-- **Theorem F** of version 3, as a special case of Theorem 10.1. -/
theorem thm_wfiff_all : stmt_thm_wfiff := fun P _ _ δ _ hδ => (allC_full P δ hδ).1

/-- **Theorem 11.7** of version 3, as a special case of Theorem 10.1. -/
theorem thm_wfiff_realizes_all : stmt_thm_wfiff_realizes := fun P _ _ δ _ hδ =>
  ⟨fun h => (allC_full P δ hδ).1.1 (attainedBy_of_realizedBy h), (allC_full P δ hδ).2⟩

end ISP
