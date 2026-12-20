import ISP.RunBlockHS

/-!
# Lemma 11.8 (elementary part): power decay, quasinilpotence, and `(W3)`

Matrix-entry induction for powers of `runW` via `elemSym`, power-norm bound `‖W^n‖ ≤ ρ' n`,
quasinilpotence from super-exponential power decay, interval-compression multiplicativity, and the
main theorem `ISP.runblock_op_decay : stmt_runblock_op_decay`.
-/

namespace ISP

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology

namespace RunBlockElemProof

/-- Matrix-entry bound for powers `runW ^ (k + 1)` via `elemSym m k (Set.Ioo γ' γ)`. -/
lemma runW_pow_single_bound {α : Type} [LinearOrder α] {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ)
    (hm : Summable m)
    (hES : ∀ k, Summable fun p : IncTuple α k Set.univ => ∏ r : Fin k, m (p.1 r)) :
    ∀ (k : ℕ) (γ γ' : α),
      (¬ γ' < γ → ((runW hm0 hm) ^ (k + 1)) (lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) γ' = 0) ∧
      ‖((runW hm0 hm) ^ (k + 1)) (lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)) γ'‖ ≤
        Real.sqrt (m γ' * m γ) * elemSym m k (Set.Ioo γ' γ) := by
  intro k
  induction k with
  | zero =>
    intro γ γ'
    rw [zero_add, pow_one, runW_single, elemSym_zero, mul_one]
    refine ⟨fun hnot => ite_eq_right hnot, ?_⟩
    simpa only [one_mul] using norm_runKernel_le m γ' γ
  | succ k ih =>
    intro γ γ'
    rw [pow_succ' (runW hm0 hm) (k + 1)]
    change (¬ γ' < γ →
        runW hm0 hm (((runW hm0 hm) ^ (k + 1)) (lp.single (E := fun _ : α => ℂ) 2 γ 1)) γ' = 0) ∧
      ‖runW hm0 hm (((runW hm0 hm) ^ (k + 1)) (lp.single (E := fun _ : α => ℂ) 2 γ 1)) γ'‖ ≤ _
    rw [runW_apply]
    have hpeel := tsum_mul_elemSym_Ioo hm0 (hES (k + 1)) γ' γ
    have hterm_zero : ∀ γ'' : α, ¬ (γ' < γ'' ∧ γ'' < γ) →
        runKernel m γ' γ'' *
          ((runW hm0 hm) ^ (k + 1)) (lp.single (E := fun _ : α => ℂ) 2 γ 1) γ'' = 0 := by
      intro γ'' hnot
      by_cases h1 : γ' < γ''
      · have h2 : ¬ γ'' < γ := fun h => hnot ⟨h1, h⟩
        rw [(ih γ γ'').1 h2, mul_zero]
      · unfold runKernel; rw [ite_eq_right h1, zero_mul]
    have hterm_le : ∀ γ'' : α,
        ‖runKernel m γ' γ'' *
            ((runW hm0 hm) ^ (k + 1)) (lp.single (E := fun _ : α => ℂ) 2 γ 1) γ''‖ ≤
          Real.sqrt (m γ' * m γ) *
            (if γ' < γ'' ∧ γ'' < γ then m γ'' * elemSym m k (Set.Ioo γ'' γ) else 0) := by
      intro γ''
      by_cases hcond : γ' < γ'' ∧ γ'' < γ
      · rw [ite_eq_left hcond, norm_mul]
        have h1 : ‖runKernel m γ' γ''‖ ≤ Real.sqrt (m γ' * m γ'') := by
          simpa only [one_mul] using norm_runKernel_le m γ' γ''
        have h2 := (ih γ γ'').2
        calc ‖runKernel m γ' γ''‖ *
              ‖((runW hm0 hm) ^ (k + 1)) (lp.single (E := fun _ : α => ℂ) 2 γ 1) γ''‖
            ≤ Real.sqrt (m γ' * m γ'') *
                (Real.sqrt (m γ'' * m γ) * elemSym m k (Set.Ioo γ'' γ)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = Real.sqrt (m γ' * m γ) * (m γ'' * elemSym m k (Set.Ioo γ'' γ)) := by
              rw [Real.sqrt_mul (hm0 γ'), Real.sqrt_mul (hm0 γ''), Real.sqrt_mul (hm0 γ')]
              have hsq : Real.sqrt (m γ'') * Real.sqrt (m γ'') = m γ'' :=
                Real.mul_self_sqrt (hm0 γ'')
              linear_combination
                (Real.sqrt (m γ') * Real.sqrt (m γ) * elemSym m k (Set.Ioo γ'' γ)) * hsq
      · rw [hterm_zero γ'' hcond, norm_zero, ite_eq_right hcond, mul_zero]
    constructor
    · intro hnot
      refine (tsum_congr fun γ'' => hterm_zero γ'' fun h => hnot (lt_trans h.1 h.2)).trans tsum_zero
    · have hsum_norm : Summable fun γ'' =>
          ‖runKernel m γ' γ'' *
            ((runW hm0 hm) ^ (k + 1)) (lp.single (E := fun _ : α => ℂ) 2 γ 1) γ''‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
          (hpeel.1.mul_left (Real.sqrt (m γ' * m γ)))
      calc ‖∑' γ'', runKernel m γ' γ'' *
              ((runW hm0 hm) ^ (k + 1)) (lp.single (E := fun _ : α => ℂ) 2 γ 1) γ''‖
          ≤ ∑' γ'', ‖runKernel m γ' γ'' *
              ((runW hm0 hm) ^ (k + 1)) (lp.single (E := fun _ : α => ℂ) 2 γ 1) γ''‖ :=
            norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' γ'', Real.sqrt (m γ' * m γ) *
              (if γ' < γ'' ∧ γ'' < γ then m γ'' * elemSym m k (Set.Ioo γ'' γ) else 0) :=
            hsum_norm.tsum_le_tsum hterm_le (hpeel.1.mul_left _)
        _ = Real.sqrt (m γ' * m γ) *
              ∑' γ'', (if γ' < γ'' ∧ γ'' < γ then m γ'' * elemSym m k (Set.Ioo γ'' γ) else 0) :=
            tsum_mul_left
        _ = Real.sqrt (m γ' * m γ) * elemSym m (k + 1) (Set.Ioo γ' γ) := by rw [hpeel.2]

/-- Power-norm bound: `‖runW ^ (k + 1)‖ ≤ elemSym m k Set.univ * ∑' a, m a`. -/
lemma norm_runW_pow_le {α : Type} [LinearOrder α] {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ)
    (hm : Summable m)
    (hES : ∀ k, Summable fun p : IncTuple α k Set.univ => ∏ r : Fin k, m (p.1 r)) (k : ℕ) :
    ‖(runW hm0 hm) ^ (k + 1)‖ ≤ elemSym m k Set.univ * ∑' a, m a := by
  refine opNorm_le_of_matrix_bound hm0 hm (elemSym_nonneg hm0 k Set.univ) ((runW hm0 hm) ^ (k + 1))
    fun γ' γ => ?_
  calc ‖((runW hm0 hm) ^ (k + 1)) (lp.single (E := fun _ : α => ℂ) 2 γ 1) γ'‖
      ≤ Real.sqrt (m γ' * m γ) * elemSym m k (Set.Ioo γ' γ) :=
        (runW_pow_single_bound hm0 hm hES k γ γ').2
    _ ≤ Real.sqrt (m γ' * m γ) * elemSym m k Set.univ :=
        mul_le_mul_of_nonneg_left (elemSym_mono_set hm0 (hES k) (Set.Ioo γ' γ)).2
          (Real.sqrt_nonneg _)
    _ = elemSym m k Set.univ * Real.sqrt (m γ' * m γ) := mul_comm _ _

/-! ### Interval-compression multiplicativity and quasinilpotence -/

lemma ell2ProjOn_apply {α : Type} (Y : Set α) (x : Ell2A α) (γ : α) :
    ell2ProjOn Y x γ = by classical exact if γ ∈ Y then x γ else 0 := rfl

lemma norm_ell2ProjOn_le {α : Type} (Y : Set α) : ‖ell2ProjOn Y‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖ell2ProjOn Y x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    refine (lp_summable_norm_sq _).tsum_le_tsum (fun γ => ?_) (lp_summable_norm_sq x)
    rw [ell2ProjOn_apply]
    split_ifs <;> simp
  nlinarith [norm_nonneg (ell2ProjOn Y x), norm_nonneg x]

/-- For an order-convex subset `Y ⊆ α`, the compression `P_Y W P_Y` is multiplicative on powers:
`(P_Y W P_Y) ^ n = P_Y W ^ n P_Y` for all `n ≥ 1`. -/
lemma comp_runW_pow_eq {α : Type} [LinearOrder α] {m : α → ℝ} (hm0 : ∀ γ, 0 ≤ m γ)
    (hm : Summable m) {Y : Set α}
    (hY : ∀ a b c, a ∈ Y → c ∈ Y → a ≤ b → b ≤ c → b ∈ Y) :
    ∀ k : ℕ, (ell2ProjOn Y ∘L runW hm0 hm ∘L ell2ProjOn Y) ^ (k + 1) =
      ell2ProjOn Y ∘L ((runW hm0 hm) ^ (k + 1)) ∘L ell2ProjOn Y := by
  classical
  have hW_zero_above : ∀ (y : Ell2A α) (γ : α), (∀ a, γ < a → y a = 0) →
      runW hm0 hm y γ = 0 := fun y γ hy => by
    rw [runW_apply]
    refine (tsum_congr fun a => ?_).trans tsum_zero
    by_cases hlt : γ < a
    · rw [hy a hlt, mul_zero]
    · unfold runKernel; rw [ite_eq_right hlt, zero_mul]
  have hW_pow_vanish : ∀ (k : ℕ) (x : Ell2A α) (b : α),
      (∀ c ∈ Y, b < c → False) → ((runW hm0 hm) ^ (k + 1)) (ell2ProjOn Y x) b = 0 := by
    intro k
    induction k with
    | zero =>
      intro x b hb
      rw [zero_add, pow_one]
      refine hW_zero_above (ell2ProjOn Y x) b fun a hba => ?_
      rw [ell2ProjOn_apply]
      have haY : a ∉ Y := fun ha => hb a ha hba
      exact ite_eq_right haY
    | succ k ih =>
      intro x b hb
      rw [pow_succ' (runW hm0 hm) (k + 1)]
      refine hW_zero_above _ b fun a hba => ih x a fun c hc hac => hb c hc (lt_trans hba hac)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' _ (k + 1), ih, pow_succ' (runW hm0 hm) (k + 1)]
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun γ' => ?_)
    change ell2ProjOn Y (runW hm0 hm (ell2ProjOn Y (ell2ProjOn Y
      (((runW hm0 hm) ^ (k + 1)) (ell2ProjOn Y x))))) γ' =
      ell2ProjOn Y (runW hm0 hm (((runW hm0 hm) ^ (k + 1)) (ell2ProjOn Y x))) γ'
    rw [ell2ProjOn_apply, ell2ProjOn_apply]
    by_cases hγ' : γ' ∈ Y
    · rw [ite_eq_left hγ', ite_eq_left hγ', runW_apply, runW_apply]
      refine tsum_congr fun b => ?_
      by_cases hlt : γ' < b
      · rw [ell2ProjOn_apply]
        by_cases hbY : b ∈ Y
        · rw [ite_eq_left hbY, ell2ProjOn_apply, ite_eq_left hbY]
        · rw [ite_eq_right hbY, mul_zero]
          symm
          have hno : ∀ c ∈ Y, b < c → False := fun c hc hbc =>
            hbY (hY γ' b c hγ' hc hlt.le hbc.le)
          rw [hW_pow_vanish k x b hno, mul_zero]
      · unfold runKernel; rw [ite_eq_right hlt, zero_mul, zero_mul]
    · rw [ite_eq_right hγ', ite_eq_right hγ']

/-- Quasinilpotence from super-exponential power decay `‖W ^ (k + 1)‖ ≤ (2⁻¹) ^ ((k + 1) * (k + 1))`. -/
lemma spectralRadius_eq_zero_of_superexp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (W : E →L[ℂ] E)
    (hdec : ∀ k : ℕ, ‖W ^ (k + 1)‖ ≤ ((2 : ℝ)⁻¹) ^ ((k + 1) * (k + 1))) :
    spectralRadius ℂ W = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
  have htend : Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds hε')).exists
  have hWk : ‖W ^ (k + 1)‖₊ ≤ ε ^ (k + 1) := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow]
    calc ‖W ^ (k + 1)‖
        ≤ ((2 : ℝ)⁻¹) ^ ((k + 1) * (k + 1)) := hdec k
      _ = (((2 : ℝ)⁻¹) ^ (k + 1)) ^ (k + 1) := pow_mul _ _ _
      _ ≤ (ε : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hk.le _
  have e : (1 / ((k : ℝ) + 1)) = ((k + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
  have hA : (‖W ^ (k + 1)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1)) ≤ (ε : ℝ≥0∞) := by
    calc (‖W ^ (k + 1)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1))
        ≤ ((ε : ℝ≥0∞) ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) := by
          gcongr
          exact_mod_cast hWk
      _ = (ε : ℝ≥0∞) := by rw [e, ENNReal.pow_rpow_inv_natCast (Nat.succ_ne_zero k)]
  have h1' : (‖(1 : E →L[ℂ] E)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1)) ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ (by positivity)
    rw [ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact ContinuousLinearMap.norm_id_le
  calc spectralRadius ℂ W
      ≤ (‖W ^ (k + 1)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1)) *
          (‖(1 : E →L[ℂ] E)‖₊ : ℝ≥0∞) ^ (1 / ((k : ℝ) + 1)) :=
        spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ W k
    _ ≤ (ε : ℝ≥0∞) * 1 := mul_le_mul' hA h1'
    _ = ε := mul_one _

end RunBlockElemProof

/-- **Lemma 11.8 (elementary part)**: positive summable masses `0 < m_γ ≤ κ_γ` and a compact
quasinilpotent operator `W` on `ℓ²(α)` satisfying `(W1)` and `(W3)`. -/
theorem runblock_op_decay : stmt_runblock_op_decay := by
  classical
  intro α _ _ _ _hwf κ ρ hκ hρ
  obtain ⟨e, he⟩ := Countable.exists_injective_nat α
  let κ' : ℕ → ℝ := fun j => if h : ∃ γ : α, e γ = j then κ h.choose else 1
  let ρ' : ℕ → ℝ := fun n => min (ρ n) (((2 : ℝ)⁻¹) ^ (n * n))
  have hκ' : ∀ j, 0 < κ' j := fun j => by
    dsimp only [κ']; split_ifs with h
    · exact hκ h.choose
    · exact zero_lt_one
  have hρ' : ∀ n, 1 ≤ n → 0 < ρ' n := fun n hn =>
    lt_min (hρ n hn) (by positivity)
  let μ : ℕ → ℝ := RunBlockElemProof.massSeq κ' ρ'
  let m : α → ℝ := μ ∘ e
  have hμ_pos : ∀ j, 0 < μ j := fun j => (RunBlockElemProof.massPair_pos hκ' hρ' j).1
  have hμ_half : ∀ j, μ (j + 1) ≤ μ j / 2 := RunBlockElemProof.massSeq_succ_le_half κ' ρ'
  have hm_pos : ∀ γ, 0 < m γ := fun γ => hμ_pos (e γ)
  have hm_le : ∀ γ, m γ ≤ κ γ := fun γ => by
    have h1 := RunBlockElemProof.massSeq_le_kappa κ' ρ' (e γ)
    have hex : ∃ a : α, e a = e γ := ⟨γ, rfl⟩
    dsimp only [κ'] at h1
    rwa [dite_eq_left hex, he hex.choose_spec] at h1
  have hμ_sum := RunBlockElemProof.summable_massSeq hκ' hρ'
  have hm_sum : Summable m := hμ_sum.1.comp_injective he
  have hL_le : ∑' γ : α, m γ ≤ 2 * μ 0 := by
    let g : ℕ → ℝ := fun j => if ∃ γ : α, e γ = j then μ j else 0
    have hg_sum : Summable g :=
      Summable.of_nonneg_of_le
        (fun j => by dsimp only [g]; split_ifs <;> [exact (hμ_pos j).le; exact le_rfl])
        (fun j => by dsimp only [g]; split_ifs <;> [exact le_rfl; exact (hμ_pos j).le]) hμ_sum.1
    have hsupp : Function.support g ⊆ Set.range e := fun j hj => by
      by_contra hnot
      exact hj (by dsimp only [g]; exact ite_eq_right hnot)
    have hge : ∀ γ : α, m γ = g (e γ) := fun γ => by
      dsimp only [g, m, Function.comp_apply]; exact (ite_eq_left ⟨γ, rfl⟩).symm
    calc ∑' γ : α, m γ
        = ∑' γ : α, g (e γ) := tsum_congr hge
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
    have h2 : RunBlockElemProof.elemSym m k Set.univ * ∑' γ : α, m γ ≤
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
      (hW_pow (k + 1) (Nat.succ_pos k)).trans (min_le_right _ _)),
    fun γ' γ hlt => RunBlockElemProof.runThetaVal_sub_bounds hm_pos hm_sum hlt,
    fun γ γ' => RunBlockElemProof.runW_single (fun a => (hm_pos a).le) hm_sum γ γ',
    fun Y hY n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨?_, (hW_pow (k + 1) (Nat.succ_pos k)).trans (min_le_left _ _)⟩
  rw [RunBlockElemProof.comp_runW_pow_eq (fun γ => (hm_pos γ).le) hm_sum hY k]
  calc ‖ell2ProjOn Y ∘L (W ^ (k + 1)) ∘L ell2ProjOn Y‖
      ≤ ‖ell2ProjOn Y‖ * (‖W ^ (k + 1)‖ * ‖ell2ProjOn Y‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_nonneg _))
    _ ≤ 1 * (‖W ^ (k + 1)‖ * 1) :=
        mul_le_mul (RunBlockElemProof.norm_ell2ProjOn_le Y)
          (mul_le_mul_of_nonneg_left (RunBlockElemProof.norm_ell2ProjOn_le Y)
            (ContinuousLinearMap.opNorm_nonneg _))
          (by positivity) zero_le_one
    _ = ‖W ^ (k + 1)‖ := by ring

end ISP
