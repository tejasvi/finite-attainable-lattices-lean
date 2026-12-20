import ISP.Spec22
import ISP.DistDecay
import ISP.DistTestVec
import ISP.HatStar
import ISP.DistW2
import ISP.DualKer
import ISP.DualW2
import ISP.Abasic
import ISP.Construction

/-!
# Dual test-vector supply for the construction

Assembles `ISP.tv_dual_supply : stmt_A5_dual_exists → stmt_tv_dual_supply`, combining the forward
test-vector estimates (`ISP.testvectors`, `ISP.w2_construction_of`), the dual test-vector estimates
(`ISP.dual_testvectors`, `ISP.w2star_construction_of`, `ISP.w2star_limits_of`), and the power decay
bound (`ISP.decay_construction`) along the common exponent sequence `m = mSeq c.D`.
-/

namespace ISP

open scoped InnerProductSpace

namespace WFDualSupplyProof

theorem mSeq_zero_eq_one (D : ℕ → ℕ) : mSeq D 0 = mSeq D 1 := rfl

/-- Construct `TVProps c.A (c.J 1 u) (mSeq c.D) ψ` along `m = mSeq c.D`. -/
theorem tvProps_mSeq (c : A5Data) (u : Blk c.D 1) (hc : IsA5Construction c) (hP7 : c.HasP7)
    (hu : u ∉ Set.range (c.T 1)) (hSu : c.SatisfiesSu u) :
    ∃ ψ : ℕ → ℕ → ell2, TVProps c.A (c.J 1 u) (mSeq c.D) ψ := by
  have hW2 : stmt_W2_construction := w2_construction_of testvectors hat_star
  have htv := (testvectors c u hc hP7 hu).2
  let ψ1 : ∀ k, 1 ≤ k → Blk c.D (k + 1) := fun k hk => Classical.choose (htv k hk)
  have hψ1_spec : ∀ k (hk : 1 ≤ k), c.testSet u k 1 = {ψ1 k hk} ∧
      ∀ t, 1 ≤ t → t + 1 ≤ mSeq c.D (k + 1) →
        c.testSet u k t = {(ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) (ψ1 k hk)} ∧
        ‖(ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (t - 1)) (ψ1 k hk)‖ ≤ ‖ψ1 k hk‖ :=
    fun k hk => Classical.choose_spec (htv k hk)
  let ψ : ℕ → ℕ → ell2 := fun n t =>
    match n with
    | 0 => 0
    | 1 => 0
    | k + 2 =>
      if 1 ≤ t ∧ t + 1 ≤ mSeq c.D (k + 2) then
        c.J (k + 2) ((ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1))
          (ψ1 (k + 1) (Nat.succ_pos k)))
      else 0
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (lem_persistent_of level_estimate c hc).1
  · obtain ⟨ξ, ζ, hξ, hζ, hpers⟩ := (lem_persistent_of level_estimate c hc).2
    refine ⟨c.J 1 ξ, c.J 1 ζ, ?_, ?_, fun n => ?_⟩
    · rw [(c.J 1).norm_map]; exact hξ
    · rw [(c.J 1).norm_map]; exact hζ
    · rcases n with _ | n
      · rw [mSeq_zero_eq_one]; exact hpers 1 le_rfl
      · exact hpers (n + 1) (Nat.succ_pos n)
  · intro s
    obtain ⟨B, hB⟩ := lem_ratios_of level_estimate c hc s
    refine ⟨B, ?_⟩
    rintro r ⟨n, hsm, rfl⟩
    rcases n with _ | n
    · rw [mSeq_zero_eq_one] at hsm ⊢; exact hB ⟨1, le_rfl, hsm, rfl⟩
    · exact hB ⟨n + 1, Nat.succ_pos n, hsm, rfl⟩
  · intro n t ht
    rcases n with _ | _ | k
    · simp only [ψ, norm_zero, le_rfl]
    · simp only [ψ, norm_zero, le_rfl]
    · have hm2 : 2 ≤ mSeq c.D (k + 2) := (Persist.mSeq_bounds hc.1 (k + 1)).1
      have h1 : ψ (k + 2) 1 = c.J (k + 2) (ψ1 (k + 1) (Nat.succ_pos k)) := by
        simp only [ψ, ite_eq_left (show 1 ≤ 1 ∧ 1 + 1 ≤ mSeq c.D (k + 2) by omega), Nat.sub_self,
          pow_zero, one_apply_eq_self]
      rw [h1]
      by_cases htm : t + 1 ≤ mSeq c.D (k + 2)
      · have ht' : ψ (k + 2) t = c.J (k + 2)
            ((ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1))
              (ψ1 (k + 1) (Nat.succ_pos k))) := by
          simp only [ψ, ite_eq_left (And.intro ht htm)]
        rw [ht', (c.J (k + 2)).norm_map, (c.J (k + 2)).norm_map]
        exact ((hψ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm).2
      · have ht' : ψ (k + 2) t = 0 := by
          simp only [ψ, ite_eq_right
            (show ¬ (1 ≤ t ∧ t + 1 ≤ mSeq c.D (k + 2)) from fun h => htm h.2)]
        rw [ht', norm_zero]; exact norm_nonneg _
  · intro n t k' hn ht htm hnk'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let ψt : Blk c.D (k + 2) :=
      (ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1)) (ψ1 (k + 1) (Nat.succ_pos k))
    have hmem : ψt ∈ c.testSet u (k + 1) t := by
      rw [((hψ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm).1]; exact Set.mem_singleton _
    have hψ : ψ (k + 2) t = c.J (k + 2) ψt := by simp only [ψ, ite_eq_left (And.intro ht htm)]; rfl
    rw [hψ]
    exact (hW2 c u hc hP7 hu hSu (k + 1) t ψt (Nat.succ_pos k) ht hmem).1 htm k' hnk'
  · intro n s t hn hs hsm ht htm e he
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have htm1 : t + 1 ≤ mSeq c.D (k + 2) := by omega
    let ψt : Blk c.D (k + 2) :=
      (ContinuousLinearMap.adjoint (c.T (k + 2)) ^ (t - 1)) (ψ1 (k + 1) (Nat.succ_pos k))
    have hmem : ψt ∈ c.testSet u (k + 1) t := by
      rw [((hψ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm1).1]; exact Set.mem_singleton _
    have hψ : ψ (k + 2) t = c.J (k + 2) ψt := by simp only [ψ, ite_eq_left (And.intro ht htm1)]; rfl
    rw [hψ]
    exact (hW2 c u hc hP7 hu hSu (k + 1) t ψt (Nat.succ_pos k) ht hmem).2 htm s hs hsm e he

/-- Construct `DualTVProps c.A (c.J 1 v) (mSeq c.D) φ` along `m = mSeq c.D`. -/
theorem dualTVProps_mSeq (c : A5Data) (v : Blk c.D 1) (hc : IsA5Construction c)
    (hP7J : c.HasP7Jordan)
    (hv : v ∉ LinearMap.range (ContinuousLinearMap.adjoint (c.T 1) : Blk c.D 1 →ₗ[ℂ] Blk c.D 1))
    (hSuStar : c.SatisfiesSuStar v) :
    ∃ φ : ℕ → ℕ → ell2, DualTVProps c.A (c.J 1 v) (mSeq c.D) φ := by
  have hW2s : stmt_W2star_construction := w2star_construction_of dual_testvectors
  have hW2lim : stmt_W2star_limits := w2star_limits_of dual_testvectors hW2s
  have hv_not : c.J 1 v ∉ Set.range (ContinuousLinearMap.adjoint c.A) := by
    obtain ⟨-, -, -, -, -, hnot⟩ :=
      hW2lim c v 1 hc hP7J hv hSuStar zero_lt_one le_rfl
        (Ultrafilter.of Filter.atTop) (Ultrafilter.of_le Filter.atTop)
    simpa only [Complex.ofReal_one, one_smul] using hnot
  have hdtv := dual_testvectors c v hc hP7J hv
  let φ1 : ∀ k, 1 ≤ k → Blk c.D (k + 1) := fun k hk => Classical.choose (hdtv k hk)
  have hφ1_spec : ∀ k (hk : 1 ≤ k), c.dualTestSet v k 1 = {φ1 k hk} ∧
      ∀ t, 1 ≤ t → t + 1 ≤ mSeq c.D (k + 1) →
        c.dualTestSet v k t = {(c.T (k + 1) ^ (t - 1)) (φ1 k hk)} ∧
        ‖(c.T (k + 1) ^ (t - 1)) (φ1 k hk)‖ ≤ ‖φ1 k hk‖ :=
    fun k hk => Classical.choose_spec (hdtv k hk)
  let φ : ℕ → ℕ → ell2 := fun n t =>
    match n with
    | 0 => 0
    | 1 => 0
    | k + 2 =>
      if 1 ≤ t ∧ t + 1 ≤ mSeq c.D (k + 2) then
        c.J (k + 2) ((c.T (k + 2) ^ (t - 1)) (φ1 (k + 1) (Nat.succ_pos k)))
      else 0
  refine ⟨φ, hv_not, ?_, ?_, ?_⟩
  · intro n t ht
    rcases n with _ | _ | k
    · simp only [φ, norm_zero, le_rfl]
    · simp only [φ, norm_zero, le_rfl]
    · have hm2 : 2 ≤ mSeq c.D (k + 2) := (Persist.mSeq_bounds hc.1 (k + 1)).1
      have h1 : φ (k + 2) 1 = c.J (k + 2) (φ1 (k + 1) (Nat.succ_pos k)) := by
        simp only [φ, ite_eq_left (show 1 ≤ 1 ∧ 1 + 1 ≤ mSeq c.D (k + 2) by omega), Nat.sub_self,
          pow_zero, one_apply_eq_self]
      rw [h1]
      by_cases htm : t + 1 ≤ mSeq c.D (k + 2)
      · have ht' : φ (k + 2) t = c.J (k + 2)
            ((c.T (k + 2) ^ (t - 1)) (φ1 (k + 1) (Nat.succ_pos k))) := by
          simp only [φ, ite_eq_left (And.intro ht htm)]
        rw [ht', (c.J (k + 2)).norm_map, (c.J (k + 2)).norm_map]
        exact ((hφ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm).2
      · have ht' : φ (k + 2) t = 0 := by
          simp only [φ, ite_eq_right
            (show ¬ (1 ≤ t ∧ t + 1 ≤ mSeq c.D (k + 2)) from fun h => htm h.2)]
        rw [ht', norm_zero]; exact norm_nonneg _
  · intro n t k' hn ht htm hnk'
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let φt : Blk c.D (k + 2) := (c.T (k + 2) ^ (t - 1)) (φ1 (k + 1) (Nat.succ_pos k))
    have hmem : φt ∈ c.dualTestSet v (k + 1) t := by
      rw [((hφ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm).1]; exact Set.mem_singleton _
    have hφ : φ (k + 2) t = c.J (k + 2) φt := by simp only [φ, ite_eq_left (And.intro ht htm)]; rfl
    rw [hφ]
    exact (hW2s c v hc hP7J hv hSuStar (k + 1) t φt (Nat.succ_pos k) ht hmem).1 htm k' hnk'
  · intro n s t hn hs hsm ht htm e he
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have htm1 : t + 1 ≤ mSeq c.D (k + 2) := by omega
    let φt : Blk c.D (k + 2) := (c.T (k + 2) ^ (t - 1)) (φ1 (k + 1) (Nat.succ_pos k))
    have hmem : φt ∈ c.dualTestSet v (k + 1) t := by
      rw [((hφ1_spec (k + 1) (Nat.succ_pos k)).2 t ht htm1).1]; exact Set.mem_singleton _
    have hφ : φ (k + 2) t = c.J (k + 2) φt := by simp only [φ, ite_eq_left (And.intro ht htm1)]; rfl
    rw [hφ]
    exact (hW2s c v hc hP7J hv hSuStar (k + 1) t φt (Nat.succ_pos k) ht hmem).2 htm s hs hsm e he

end WFDualSupplyProof

/-- Supply of operators `B` with both forward and dual test vectors along a common exponent
sequence `m` and prescribed power decay `‖(β B)^a‖ ≤ ρ a`. -/
theorem tv_dual_supply (hA5 : stmt_A5_dual_exists) : stmt_tv_dual_supply := by
  intro ρ hρ
  obtain ⟨c, u, v, β, hc, hQ, htr, hP7, hP7J, hu, hSu, hv, hSuStar, hβ0, hβ1, hdec⟩ := hA5 ρ hρ
  have hab := abasic_construction_of abasic_gen.{0} abasic_qn_gen.{0} c hc htr
  obtain ⟨ψ, hTV⟩ := WFDualSupplyProof.tvProps_mSeq c u hc hP7 hu hSu
  obtain ⟨φ, hDTV⟩ := WFDualSupplyProof.dualTVProps_mSeq c v hc hP7J hv hSuStar
  refine ⟨c.A, c.J 1 u, c.J 1 v, β,
    ⟨htr, hc.2.2.2.2.2.2.2.2.1, hab.2.2.2.2.2.2.2 hQ, hab.2.2.2.2.1, mSeq c.D, ψ, φ, hTV, hDTV⟩,
    hβ0, hβ1, decay_construction c β ρ hc hβ0 hβ1 hdec⟩

end ISP
