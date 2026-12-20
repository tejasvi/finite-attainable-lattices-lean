import ISP.CountRealizesOne

/-!
# Theorem 10.1, Step (i): Case 2 (`d.κ N = true`) and exclusion of finitely supported vectors

Completes Step (i) of the proof of sufficiency in Theorem 10.1 (`main.tex` l.1811–1817):
* `finiteDimensional_closedSumSub_lt_false` and `exists_bound_on_oneDim_count`: compactness of the
  unit sphere on the finite-dimensional sum `H_{U₁}` of 1-dimensional blocks below `N`;
* `case_inf_step2`: for `N ∉ S` with `d.κ N = true` and a closed `T'_V`-invariant subspace
  `L ≤ H_V` (`V = Sᶜ ∩ {q | q ≤ N}`) whose components in all infinite blocks `< N` vanish and on
  which `x ↦ x N` is injective, either `L = ⊥`, or `L = countBlockSub d.κ N` and every lower
  cover of `N` lies in `S`;
* `no_finite_support`: by induction on `N`, combining `case_one_step`, `kill_infinite_block` and
  `case_inf_step2`, `M' = M ⊓ (H_S)ᗮ` contains no nonzero finitely supported vector.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace CountReal

open CountOp DistG57

/-! ### Finite-dimensional 1-dim block compactness and Case 2 Step 2 (`d.κ N = true`) -/

section CaseInf

theorem finiteDimensional_closedSumSub_lt_false (κ : ℕ → Bool) (N : ℕ) (U₁ : Set ℕ)
    (hU₁ : ∀ q ∈ U₁, q < N ∧ κ q = false) :
    FiniteDimensional ℂ ↥(closedSumSub (countBlockSub κ) U₁) := by
  let Φ : ↥(closedSumSub (countBlockSub κ) U₁) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun x q => if hq : κ q.val = false then toComplex hq (x.1 q.val) else 0
      map_add' := fun x y => funext fun q => by
        change (if hq : κ q.val = false then toComplex hq ((x.1 + y.1) q.val) else 0) =
          (if hq : κ q.val = false then toComplex hq (x.1 q.val) else 0) +
          (if hq : κ q.val = false then toComplex hq (y.1 q.val) else 0)
        split_ifs with hq
        · change toComplex hq (x.1 q.val + y.1 q.val) = _
          rw [map_add]
        · rw [add_zero]
      map_smul' := fun c x => funext fun q => by
        change (if hq : κ q.val = false then toComplex hq ((c • x.1) q.val) else 0) =
          c • (if hq : κ q.val = false then toComplex hq (x.1 q.val) else 0)
        split_ifs with hq
        · change toComplex hq (c • x.1 q.val) = _
          rw [map_smul]
        · rw [smul_zero] }
  have hΦinj : Function.Injective Φ := by
    intro x y hxy
    refine Subtype.ext (lp.ext (funext fun q => ?_))
    by_cases hq : q ∈ U₁
    · obtain ⟨hqN, hqκ⟩ := hU₁ q hq
      have h1 := congrFun hxy ⟨q, hqN⟩
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [dite_eq_left hqκ, dite_eq_left hqκ] at h1
      exact (toComplex hqκ).injective h1
    · rw [mem_closedSumSub_iff.1 x.2 q hq, mem_closedSumSub_iff.1 y.2 q hq]
  exact FiniteDimensional.of_injective Φ hΦinj

theorem exists_bound_on_oneDim_count {κ : ℕ → Bool} {N : ℕ} (hN : κ N = true)
    {U₁ : Set ℕ} (hU₁ : ∀ q ∈ U₁, q < N ∧ κ q = false) {L : Submodule ℂ (CountSp κ)}
    (hL_cl : IsClosed (L : Set (CountSp κ)))
    (hsplit : ∀ x ∈ L, x = lpProjOn κ U₁ x + lpIncl κ N (x N))
    (hinj : ∀ x ∈ L, x N = 0 → x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ L, ‖lpProjOn κ U₁ x‖ ≤ C * ‖toEll2 hN (x N)‖ := by
  by_contra hnb
  have hex : ∀ n : ℕ, ∃ x ∈ L, ((n : ℝ) + 1) * ‖toEll2 hN (x N)‖ < ‖lpProjOn κ U₁ x‖ := by
    intro n
    by_contra h
    push Not at h
    exact hnb ⟨(n : ℝ) + 1, by positivity, h⟩
  choose x hxL hxlt using hex
  have hpos : ∀ n, 0 < ‖lpProjOn κ U₁ (x n)‖ := fun n =>
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hxlt n)
  let z : ℕ → CountSp κ := fun n => ((‖lpProjOn κ U₁ (x n)‖ : ℂ)⁻¹) • x n
  have hzL : ∀ n, z n ∈ L := fun n => L.smul_mem _ (hxL n)
  have hz_proj : ∀ n, ‖lpProjOn κ U₁ (z n)‖ = 1 := fun n => by
    change ‖lpProjOn κ U₁ (((‖lpProjOn κ U₁ (x n)‖ : ℂ)⁻¹) • x n)‖ = 1
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hpos n).le,
      inv_mul_cancel₀ (hpos n).ne']
  have hz_N : ∀ n, ‖lpIncl κ N (z n N)‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    rw [norm_lpIncl, ← (toEll2 hN).norm_map]
    change ‖toEll2 hN (((‖lpProjOn κ U₁ (x n)‖ : ℂ)⁻¹) • x n N)‖ ≤ 1 / ((n : ℝ) + 1)
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hpos n).le,
      le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_assoc,
      inv_mul_le_iff₀ (hpos n), mul_one, mul_comm]
    exact (hxlt n).le
  have hz_N_lim : Tendsto (fun n => lpIncl κ N (z n N)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) hz_N tendsto_one_div_add_atTop_nhds_zero_nat)
  set H₁ : Submodule ℂ (CountSp κ) := closedSumSub (countBlockSub κ) U₁
  have : FiniteDimensional ℂ ↥H₁ := finiteDimensional_closedSumSub_lt_false κ N U₁ hU₁
  have : ProperSpace ↥H₁ := FiniteDimensional.proper ℂ ↥H₁
  let y : ℕ → ↥H₁ := fun n => ⟨lpProjOn κ U₁ (z n), lpProjOn_mem_closedSumSub κ U₁ (z n)⟩
  have hy_sph : ∀ n, y n ∈ Metric.sphere (0 : ↥H₁) 1 := fun n => by
    rw [Metric.mem_sphere, dist_zero_right, ← Submodule.norm_coe]
    exact hz_proj n
  obtain ⟨y₀, hy₀_sph, φ, hφ_mono, hφ_lim⟩ := (isCompact_sphere (0 : ↥H₁) 1).tendsto_subseq hy_sph
  have hy_lim : Tendsto (fun n => lpProjOn κ U₁ (z (φ n))) atTop (𝓝 (y₀ : CountSp κ)) :=
    (continuous_subtype_val.tendsto y₀).comp hφ_lim
  have hN_lim : Tendsto (fun n => lpIncl κ N (z (φ n) N)) atTop (𝓝 0) :=
    hz_N_lim.comp hφ_mono.tendsto_atTop
  have hz_lim : Tendsto (fun n => z (φ n)) atTop (𝓝 (y₀ : CountSp κ)) := by
    have hsum : Tendsto (fun n => lpProjOn κ U₁ (z (φ n)) + lpIncl κ N (z (φ n) N))
        atTop (𝓝 ((y₀ : CountSp κ) + 0)) := hy_lim.add hN_lim
    rw [add_zero] at hsum
    exact hsum.congr fun n => (hsplit (z (φ n)) (hzL (φ n))).symm
  have hy₀L : (y₀ : CountSp κ) ∈ L :=
    hL_cl.mem_of_tendsto hz_lim (Eventually.of_forall fun n => hzL (φ n))
  have hNU₁ : N ∉ U₁ := fun h => lt_irrefl _ (hU₁ N h).1
  have hy₀N : (y₀ : CountSp κ) N = 0 := mem_closedSumSub_iff.1 y₀.2 N hNU₁
  have hy₀0 : (y₀ : CountSp κ) = 0 := hinj _ hy₀L hy₀N
  rw [Metric.mem_sphere, dist_zero_right, ← Submodule.norm_coe, hy₀0, norm_zero] at hy₀_sph
  exact zero_ne_one hy₀_sph

/-- Step 2 on `V = Sᶜ ∩ {q | q ≤ N}` when `d.κ N = true` and all infinite blocks `< N` vanish on
`L`: either `L = ⊥`, or `L = countBlockSub d.κ N` and every lower cover of `N` lies in `S`. -/
theorem case_inf_step2 {d : CountData} {hB : ∀ j, ‖d.diag j‖ ≤ 1} (hd : d.Good)
    {S : Set ℕ} {N : ℕ} (hNS : N ∉ S) (hN : d.κ N = true) {L : Submodule ℂ (CountSp d.κ)}
    (hL_cl : IsClosed (L : Set (CountSp d.κ)))
    (hL_supp : ∀ x ∈ L, ∀ q ∉ Sᶜ ∩ {q | q ≤ N}, x q = 0)
    (hL_inv : ∀ x ∈ L,
      (lpProjOn d.κ (Sᶜ ∩ {q | q ≤ N}) ∘L d.op hB ∘L lpProjOn d.κ (Sᶜ ∩ {q | q ≤ N})) x ∈ L)
    (hL_inj : ∀ x ∈ L, x N = 0 → x = 0)
    (hinf0 : ∀ i, i ∉ S → i < N → d.κ i = true → ∀ x ∈ L, x i = 0) :
    L = ⊥ ∨ (L = countBlockSub d.κ N ∧ ∀ q, @CovBy ℕ d.ord.toLT q N → q ∈ S) := by
  classical
  by_cases hbot : L = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨hBN, -, -, -, -, hβN, -⟩ := good_inf d hd N hN
  set A_N : ell2 →L[ℂ] ell2 := (d.β N : ℂ) • d.B N
  set V : Set ℕ := Sᶜ ∩ {q | q ≤ N}
  set U₁ : Set ℕ := {q | q ∉ S ∧ q < N ∧ d.κ q = false}
  have hNV : N ∈ V := ⟨hNS, Nat.le_refl N⟩
  have hNU₁ : N ∉ U₁ := fun h => lt_irrefl _ h.2.1
  have hL_proj : ∀ x ∈ L, lpProjOn d.κ V x = x := fun x hx =>
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ V x).2 (mem_closedSumSub_iff.2 (hL_supp x hx))
  let π_N : CountSp d.κ →L[ℂ] ell2 :=
    (toEll2 hN).toContinuousLinearEquiv.toContinuousLinearMap ∘L lpProj d.κ N
  have hπ_N : ∀ x : CountSp d.κ, π_N x = toEll2 hN (x N) := fun _ => rfl
  have hsplit : ∀ x ∈ L, x = lpProjOn d.κ U₁ x + lpIncl d.κ N (x N) := by
    intro x hx
    refine lp.ext (funext fun q => ?_)
    change x q = lpProjOn d.κ U₁ x q + lpIncl d.κ N (x N) q
    by_cases hqN : q = N
    · subst hqN
      rw [lpProjOn_apply_notMem d.κ hNU₁, lpIncl_apply_self, zero_add]
    · rw [lpIncl_apply_ne d.κ hqN, add_zero]
      by_cases hqU₁ : q ∈ U₁
      · exact (lpProjOn_apply_mem d.κ hqU₁ x).symm
      · rw [lpProjOn_apply_notMem d.κ hqU₁]
        by_cases hqV : q ∈ V
        · have hqlt : q < N := lt_of_le_of_ne hqV.2 hqN
          by_cases hqκ : d.κ q = true
          · exact hinf0 q hqV.1 hqlt hqκ x hx
          · exact absurd ⟨hqV.1, hqlt, Bool.eq_false_iff.2 hqκ⟩ hqU₁
        · exact hL_supp x hx q hqV
  have hC_N : ∀ x ∈ L, π_N (lpProjOn d.κ V (d.op hB x)) = A_N (π_N x) := by
    intro x hx
    rw [hπ_N, hπ_N, lpProjOn_apply_mem d.κ hNV, op_apply d hB hd]
    have hsum : (∑' j : ℕ, if N < j ∧ @CovBy ℕ d.ord.toLT N j then d.coup N j (x j) else 0) = 0 := by
      refine (tsum_congr fun j => ?_).trans tsum_zero
      split_ifs with h
      · have hjV : j ∉ V := fun hj => not_le_of_gt h.1 hj.2
        rw [hL_supp x hx j hjV, map_zero]
      · rfl
    rw [hsum, add_zero, CountData.diag, toEll2_diagOp hN]
  obtain ⟨C, hC0, hCbound⟩ :=
    exists_bound_on_oneDim_count hN (fun _ h => h.2) hL_cl hsplit hL_inj
  have hnorm_le : ∀ x ∈ L, ‖x‖ ≤ (C + 1) * ‖π_N x‖ := fun x hx => by
    calc ‖x‖ = ‖lpProjOn d.κ U₁ x + lpIncl d.κ N (x N)‖ := by rw [← hsplit x hx]
      _ ≤ ‖lpProjOn d.κ U₁ x‖ + ‖lpIncl d.κ N (x N)‖ := norm_add_le _ _
      _ ≤ C * ‖π_N x‖ + ‖π_N x‖ := by
          rw [norm_lpIncl, ← (toEll2 hN).norm_map]
          exact add_le_add (hCbound x hx) le_rfl
      _ = (C + 1) * ‖π_N x‖ := by ring
  let D : Submodule ℂ ell2 := L.map (π_N : CountSp d.κ →ₗ[ℂ] ell2)
  have hD_ne : D ≠ ⊥ := by
    obtain ⟨x₀, hx₀, hx₀0⟩ := (Submodule.ne_bot_iff L).1 hbot
    have hx₀N : x₀ N ≠ 0 := fun h => hx₀0 (hL_inj x₀ hx₀ h)
    have hπ0 : π_N x₀ ≠ 0 := fun h => hx₀N ((toEll2 hN).injective (by rwa [map_zero]))
    exact (Submodule.ne_bot_iff D).2 ⟨π_N x₀, ⟨x₀, hx₀, rfl⟩, hπ0⟩
  have hD_inv : ∀ h ∈ D, A_N h ∈ D := by
    rintro h ⟨x, hx, rfl⟩
    have hinv : lpProjOn d.κ V (d.op hB x) ∈ L := by
      have h' := hL_inv x hx
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V x)) ∈ L at h'
      rwa [hL_proj x hx] at h'
    exact ⟨lpProjOn d.κ V (d.op hB x), hinv, hC_N x hx⟩
  have hD_top : D.topologicalClosure = ⊤ := by
    have hD_lat : D.topologicalClosure ∈ Lat A_N := by
      refine ⟨D.isClosed_topologicalClosure, ?_⟩
      have h1 : D ≤ D.topologicalClosure.comap (A_N : ell2 →ₗ[ℂ] ell2) := fun h hh =>
        D.le_topologicalClosure (hD_inv h hh)
      have h2 : IsClosed
          ((D.topologicalClosure.comap (A_N : ell2 →ₗ[ℂ] ell2) : Submodule ℂ ell2) : Set ell2) :=
        D.isClosed_topologicalClosure.preimage A_N.continuous
      exact fun h hh => D.topologicalClosure_minimal h1 h2 hh
    have hAN_tr : IsTransitive A_N := isTransitive_smul hBN (Complex.ofReal_ne_zero.2 hβN.ne')
    have hmem : D.topologicalClosure ∈ ({⊥, ⊤} : Set (Submodule ℂ ell2)) := hAN_tr ▸ hD_lat
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem :
        D.topologicalClosure = ⊥ ∨ D.topologicalClosure = ⊤) with h | h
    · exact absurd (le_antisymm (D.le_topologicalClosure.trans h.le) bot_le) hD_ne
    · exact h
  have hsurj : ∀ h : ell2, ∃ x ∈ L, π_N x = h := by
    intro h
    have hcl : h ∈ closure (D : Set ell2) := by
      rw [← Submodule.topologicalClosure_coe, hD_top]; trivial
    obtain ⟨hseq, hhseq_mem, hhseq_lim⟩ := mem_closure_iff_seq_limit.1 hcl
    have hex_x : ∀ n, ∃ x ∈ L, π_N x = hseq n := fun n => hhseq_mem n
    choose xseq hxseq_mem hxseq_N using hex_x
    have hC1 : (0 : ℝ) < C + 1 := by linarith
    have hxcauchy : CauchySeq xseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hhseq_lim.cauchySeq (ε / (C + 1)) (div_pos hε hC1)
      refine ⟨M, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hdiff : xseq m - xseq n ∈ L := L.sub_mem (hxseq_mem m) (hxseq_mem n)
      calc ‖xseq m - xseq n‖ ≤ (C + 1) * ‖π_N (xseq m - xseq n)‖ := hnorm_le _ hdiff
        _ = (C + 1) * dist (hseq m) (hseq n) := by rw [map_sub, hxseq_N m, hxseq_N n, dist_eq_norm]
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hM m hm n hn) hC1
        _ = ε := mul_div_cancel₀ ε hC1.ne'
    obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hxcauchy
    have hxL : x ∈ L := hL_cl.mem_of_tendsto hx_lim (Eventually.of_forall hxseq_mem)
    have hxπ : π_N x = h := tendsto_nhds_unique ((π_N.continuous.tendsto x).comp hx_lim)
      (hhseq_lim.congr fun n => (hxseq_N n).symm)
    exact ⟨x, hxL, hxπ⟩
  choose lift hlift_mem hlift_N using hsurj
  have hlift_uniq : ∀ x ∈ L, ∀ h : ell2, π_N x = h → x = lift h := fun x hx h hπ => by
    refine sub_eq_zero.1 (hL_inj _ (L.sub_mem hx (hlift_mem h)) ?_)
    apply (toEll2 hN).injective
    change toEll2 hN (x N - lift h N) = toEll2 hN 0
    rw [map_sub, map_zero, ← hπ_N, ← hπ_N, hπ, hlift_N, sub_self]
  have hlift_add : ∀ h₁ h₂, lift (h₁ + h₂) = lift h₁ + lift h₂ := fun h₁ h₂ =>
    (hlift_uniq _ (L.add_mem (hlift_mem h₁) (hlift_mem h₂)) _
      (by rw [map_add, hlift_N, hlift_N])).symm
  have hlift_smul : ∀ (a : ℂ) (h : ell2), lift (a • h) = a • lift h := fun a h =>
    (hlift_uniq _ (L.smul_mem a (hlift_mem h)) _ (by rw [map_smul, hlift_N])).symm
  have hlift_C : ∀ h, lpProjOn d.κ V (d.op hB (lift h)) = lift (A_N h) := fun h => by
    have hinv : lpProjOn d.κ V (d.op hB (lift h)) ∈ L := by
      have h' := hL_inv _ (hlift_mem h)
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V (lift h))) ∈ L at h'
      rwa [hL_proj _ (hlift_mem h)] at h'
    exact hlift_uniq _ hinv _ (by rw [hC_N _ (hlift_mem h), hlift_N])
  let fLin : ∀ k ∈ U₁, ell2 →L[ℂ] ℂ := fun k hk =>
    LinearMap.mkContinuous
      { toFun := fun h => toComplex hk.2.2 (lift h k)
        map_add' := fun h₁ h₂ => by
          change toComplex hk.2.2 (lift (h₁ + h₂) k) = _
          rw [hlift_add]
          exact map_add (toComplex hk.2.2) _ _
        map_smul' := fun a h => by
          change toComplex hk.2.2 (lift (a • h) k) = _
          rw [hlift_smul]
          exact map_smul (toComplex hk.2.2) a _ }
      C fun h => by
        change ‖toComplex hk.2.2 (lift h k)‖ ≤ C * ‖h‖
        rw [(toComplex hk.2.2).norm_map, ← lpProjOn_apply_mem d.κ hk (lift h)]
        calc ‖lpProjOn d.κ U₁ (lift h) k‖ ≤ ‖lpProjOn d.κ U₁ (lift h)‖ := norm_coord_le d.κ _ k
          _ ≤ C * ‖toEll2 hN (lift h N)‖ := hCbound _ (hlift_mem h)
          _ = C * ‖h‖ := by rw [← hπ_N, hlift_N]
  let g : ℕ → ell2 := fun k =>
    if hk : k ∈ U₁ then (InnerProductSpace.toDual ℂ ell2).symm (fLin k hk) else 0
  have hg_spec : ∀ (k : ℕ) (hk : k ∈ U₁) (h : ell2),
      toComplex hk.2.2 (lift h k) = ⟪g k, h⟫_ℂ := fun k hk h => by
    simp only [g, dite_eq_left hk, InnerProductSpace.toDual_symm_apply]
    rfl
  -- Adjoint recurrence on `U₁`.
  have hrec : ∀ k ∈ U₁, ContinuousLinearMap.adjoint A_N (g k) =
      ∑ j ∈ Finset.range (N + 1),
        if @CovBy ℕ d.ord.toLT k j then
          (if j ∈ U₁ then (d.w k j : ℂ) • g j
            else if j = N then (d.w k N : ℂ) • d.v k N else 0)
        else 0 := by
    intro k hk
    have hkV : k ∈ V := ⟨hk.1, Nat.le_of_lt hk.2.1⟩
    refine ext_inner_right ℂ fun h => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← hg_spec k hk (A_N h), ← hlift_C h,
      lpProjOn_apply_mem d.κ hkV, op_apply_covBy d hB hd, map_add, CountData.diag,
      toComplex_diagOp hk.2.2, zero_add]
    have hts : (∑' j : ℕ, if @CovBy ℕ d.ord.toLT k j then d.coup k j (lift h j) else 0) =
        ∑ j ∈ Finset.range (N + 1),
          if @CovBy ℕ d.ord.toLT k j then d.coup k j (lift h j) else 0 := by
      refine tsum_eq_sum fun j hj => ?_
      have hjV : j ∉ V := fun hV => hj (Finset.mem_range.2 (Nat.lt_succ_of_le hV.2))
      split_ifs
      · rw [hL_supp _ (hlift_mem h) j hjV, map_zero]
      · rfl
    rw [hts, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hcov hjU₁ hjN
    · rw [CountData.coup, smul_apply, map_smul, toComplex_coupOp_false_false hk.2.2 hjU₁.2.2,
        hg_spec j hjU₁ h, inner_smul_left, Complex.conj_ofReal, smul_eq_mul]
    · subst hjN
      rw [CountData.coup, smul_apply, map_smul, toComplex_coupOp_false_true hk.2.2 hN, ← hπ_N,
        hlift_N, inner_smul_left, Complex.conj_ofReal, smul_eq_mul]
    · have h0 : lift h j = 0 := by
        rw [hsplit _ (hlift_mem h)]
        change lpProjOn d.κ U₁ (lift h) j + lpIncl d.κ N (lift h N) j = 0
        rw [lpProjOn_apply_notMem d.κ hjU₁, lpIncl_apply_ne d.κ hjN, add_zero]
      rw [h0, map_zero, map_zero, inner_zero_left]
    · rw [map_zero, inner_zero_left]
  -- Downward induction on `k < N` over `U₁`: `g k = 0` and `¬ (k ⋖ N)`.
  have hg_zero_not_cov : ∀ k ∈ U₁, g k = 0 ∧ ¬ @CovBy ℕ d.ord.toLT k N := by
    have hind : ∀ r : ℕ, ∀ k ∈ U₁, N - r ≤ k → g k = 0 ∧ ¬ @CovBy ℕ d.ord.toLT k N := by
      intro r
      induction r with
      | zero =>
        intro k hk hkN
        have := hk.2.1; omega
      | succ r ih =>
        intro k hk hkr
        by_cases hk' : N - r ≤ k
        · exact ih k hk hk'
        · have hsum_N : ContinuousLinearMap.adjoint A_N (g k) =
              if @CovBy ℕ d.ord.toLT k N then (d.w k N : ℂ) • d.v k N else 0 := by
            rw [hrec k hk, Finset.sum_eq_single N]
            · rw [ite_eq_right hNU₁, ite_eq_left rfl]
            · intro j _ hjN
              split_ifs with hcov hjU₁
              · have hlt : k < j := good_lt d hd k j hcov.1
                rw [(ih j hjU₁ (by omega)).1, smul_zero]
              · rfl
              · rfl
            · intro hmem
              exact absurd (Finset.mem_range.2 (Nat.lt_succ_self N)) hmem
          have hncov : ¬ @CovBy ℕ d.ord.toLT k N := by
            intro hcov
            rw [ite_eq_left hcov] at hsum_N
            have hwne : (d.w k N : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.2 (good_w_pos d hd k N hcov).ne'
            have hmem : d.v k N ∈ Set.range (ContinuousLinearMap.adjoint A_N) :=
              ⟨(d.w k N : ℂ)⁻¹ • g k, by rw [map_smul, hsum_N, inv_smul_smul₀ hwne]⟩
            exact good_v_not_range d hd k N hcov hk.2.2 hN hmem
          rw [ite_eq_right hncov] at hsum_N
          exact ⟨adjoint_injective_smul_of_transitive hBN hβN (by rwa [map_zero]), hncov⟩
    intro k hk
    exact hind N k hk (by omega)
  have hL_eq : L = countBlockSub d.κ N := by
    have hle : L ≤ countBlockSub d.κ N := by
      intro x hx
      rw [mem_countBlockSub_iff]
      intro q hqN
      have hx_eq : x = lift (π_N x) := hlift_uniq x hx _ rfl
      rw [hsplit x hx]
      change lpProjOn d.κ U₁ x q + lpIncl d.κ N (x N) q = 0
      rw [lpIncl_apply_ne d.κ hqN, add_zero]
      by_cases hqU₁ : q ∈ U₁
      · rw [lpProjOn_apply_mem d.κ hqU₁]
        apply (toComplex hqU₁.2.2).injective
        rw [hx_eq, hg_spec q hqU₁, (hg_zero_not_cov q hqU₁).1, inner_zero_left, map_zero]
      · exact lpProjOn_apply_notMem d.κ hqU₁ x
    refine le_antisymm hle ?_
    rintro _ ⟨v, rfl⟩
    let x := lift (toEll2 hN v)
    have hx_eq : x = lpIncl d.κ N v := by
      refine lp.ext (funext fun q => ?_)
      by_cases hqN : q = N
      · subst hqN
        rw [lpIncl_apply_self]
        exact (toEll2 hN).injective (hlift_N (toEll2 hN v))
      · rw [lpIncl_apply_ne d.κ hqN]
        exact mem_countBlockSub_iff.1 (hle (hlift_mem (toEll2 hN v))) q hqN
    change lpIncl d.κ N v ∈ L
    rw [← hx_eq]
    exact hlift_mem (toEll2 hN v)
  refine ⟨hL_eq, fun q hcov => ?_⟩
  by_contra hqS
  have hqlt : q < N := good_lt d hd q N hcov.1
  cases hqκ : d.κ q with
  | false => exact (hg_zero_not_cov q ⟨hqS, hqlt, hqκ⟩).2 hcov
  | true =>
    have hvne : d.v q N ≠ 0 := good_v_ne_zero d hd q N hcov hqκ hN
    have hune : d.u q ≠ 0 := u_ne_zero_of_tvProps (good_inf d hd q hqκ).2.2.2.2.1
    have hwne : (d.w q N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (good_w_pos d hd q N hcov).ne'
    let x : CountSp d.κ := lpIncl d.κ N ((toEll2 hN).symm (d.v q N))
    have hxL : x ∈ L := hL_eq ▸ lpIncl_mem_countBlockSub d.κ N _
    have hyL : lpProjOn d.κ V (d.op hB x) ∈ countBlockSub d.κ N := by
      have h' := hL_inv x hxL
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V x)) ∈ L at h'
      rw [hL_proj x hxL, hL_eq] at h'
      exact h'
    have hqN : q ≠ N := ne_of_lt hqlt
    have hqV : q ∈ V := ⟨hqS, Nat.le_of_lt hqlt⟩
    have hyq : lpProjOn d.κ V (d.op hB x) q = 0 := mem_countBlockSub_iff.1 hyL q hqN
    rw [lpProjOn_apply_mem d.κ hqV, op_lpIncl_of_ne d hB hd hqN, ite_eq_left hcov] at hyq
    have h1 := congrArg (toEll2 hqκ) hyq
    rw [CountData.coup, smul_apply, map_smul, toEll2_coupOp_true_true hqκ hN,
      LinearIsometryEquiv.apply_symm_apply, map_zero] at h1
    rcases smul_eq_zero.1 h1 with hw0 | h2
    · exact hwne hw0
    · rcases smul_eq_zero.1 h2 with hinner | hu0
      · exact hvne (inner_self_eq_zero.1 hinner)
      · exact hune hu0

end CaseInf

/-! ### Step (i): exclusion of finitely supported vectors in `M'` -/

section StepOne

/-- Step (i) of Theorem 10.1 (`main.tex` l.1811–1817): for `M ∈ Lat (d.op hB)`,
`S = {p | H_{↓p} ≤ M}` and `M' = M ⊓ (H_S)ᗮ`, no nonzero vector of `M'` is finitely supported. -/
theorem no_finite_support (hPath : stmt_count_path) {d : CountData} {hB : ∀ j, ‖d.diag j‖ ≤ 1}
    (hd : d.Good) {M : Submodule ℂ (CountSp d.κ)} (hM : M ∈ Lat (d.op hB))
    {S : Set ℕ} (hS_def : S = {p : ℕ | closedSumSub (countBlockSub d.κ) {q | d.ord.le q p} ≤ M})
    (hS_low : @IsLowerSet ℕ d.ord.toLE S)
    (hHS_le : closedSumSub (countBlockSub d.κ) S ≤ M)
    {M' : Submodule ℂ (CountSp d.κ)}
    (hM'_def : M' = M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ)
    (hM'_inv : ∀ x ∈ M',
      (lpProjOn d.κ Sᶜ ∘L d.op hB ∘L lpProjOn d.κ Sᶜ) x ∈ M') :
    ∀ N : ℕ, ∀ x ∈ M', (∀ q, N ≤ q → x q = 0) → x = 0 := by
  have hM'_cl : IsClosed (M' : Set (CountSp d.κ)) := by
    rw [hM'_def]
    exact hM.1.inter (Submodule.isClosed_orthogonal _)
  have hM'_supp : ∀ x ∈ M', ∀ q ∈ S, x q = 0 := fun x hx q hq => by
    have hxU : x ∈ closedSumSub (countBlockSub d.κ) Sᶜ := by
      rw [← orthogonal_closedSumSub]
      exact (hM'_def ▸ hx).2
    exact mem_closedSumSub_iff.1 hxU q (not_not.2 hq)
  intro N
  induction N with
  | zero =>
    intro x _ hx0
    exact lp.ext (funext fun q => hx0 q (Nat.zero_le q))
  | succ N ih =>
    set V : Set ℕ := Sᶜ ∩ {q | q ≤ N}
    set L : Submodule ℂ (CountSp d.κ) := M' ⊓ closedSumSub (countBlockSub d.κ) {q | q ≤ N}
    have hL_cl : IsClosed (L : Set (CountSp d.κ)) := hM'_cl.inter (isClosed_closedSumSub d.κ _)
    have hL_supp : ∀ x ∈ L, ∀ q ∉ V, x q = 0 := fun x hx q hq => by
      by_cases hqS : q ∈ S
      · exact hM'_supp x hx.1 q hqS
      · have hqN : ¬ (q ≤ N) := fun h => hq ⟨hqS, h⟩
        exact mem_closedSumSub_iff.1 hx.2 q hqN
    have hL_inv : ∀ x ∈ L, (lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) x ∈ L := by
      intro x hx
      have hprojV : lpProjOn d.κ V x = x :=
        (lpProjOn_eq_self_iff_mem_closedSumSub d.κ V x).2 (mem_closedSumSub_iff.2 (hL_supp x hx))
      have hprojU : lpProjOn d.κ Sᶜ x = x :=
        (lpProjOn_eq_self_iff_mem_closedSumSub d.κ Sᶜ x).2
          (mem_closedSumSub_iff.2 fun q hq => hM'_supp x hx.1 q (not_not.1 hq))
      have hlow : @IsLowerSet ℕ d.ord.toLE {q | q ≤ N} := by
        have h := isLowerSet_lt d hd (N + 1)
        have heq : {q : ℕ | q < N + 1} = {q : ℕ | q ≤ N} := Set.ext fun _ => Nat.lt_succ_iff
        rwa [heq] at h
      have hop_le : d.op hB x ∈ closedSumSub (countBlockSub d.κ) {q | q ≤ N} :=
        op_mem_closedSumSub_of_isLowerSet d hB hd hlow hx.2
      have hVeq : lpProjOn d.κ V (d.op hB x) = lpProjOn d.κ Sᶜ (d.op hB x) := by
        refine lp.ext (funext fun q => ?_)
        by_cases hqS : q ∈ S
        · rw [lpProjOn_apply_notMem d.κ (show q ∉ V from fun h => h.1 hqS),
            lpProjOn_apply_notMem d.κ (not_not.2 hqS)]
        · by_cases hqN : q ≤ N
          · rw [lpProjOn_apply_mem d.κ (show q ∈ V from ⟨hqS, hqN⟩),
              lpProjOn_apply_mem d.κ hqS]
          · rw [lpProjOn_apply_notMem d.κ (show q ∉ V from fun h => hqN h.2),
              lpProjOn_apply_mem d.κ hqS, mem_closedSumSub_iff.1 hop_le q hqN]
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V x)) ∈ L
      rw [hprojV, hVeq]
      refine ⟨?_, ?_⟩
      · have h' := hM'_inv x hx.1
        change lpProjOn d.κ Sᶜ (d.op hB (lpProjOn d.κ Sᶜ x)) ∈ M' at h'
        rwa [hprojU] at h'
      · rw [← hVeq]
        exact (mem_closedSumSub_iff.2 fun q hq =>
          lpProjOn_apply_notMem d.κ (show q ∉ V from fun h => hq h.2) _)
    have hL_inj : ∀ x ∈ L, x N = 0 → x = 0 := fun x hx hxN => by
      refine ih x hx.1 fun q hq => ?_
      rcases eq_or_lt_of_le hq with rfl | hlt
      · exact hxN
      · exact mem_closedSumSub_iff.1 hx.2 q (not_le.2 hlt)
    have hL_bot : L = ⊥ := by
      by_cases hNS : N ∈ S
      · refine (Submodule.eq_bot_iff L).2 fun x hx => hL_inj x hx (hM'_supp x hx.1 N hNS)
      · have hcases : L = ⊥ ∨
            (L = countBlockSub d.κ N ∧ ∀ q, @CovBy ℕ d.ord.toLT q N → q ∈ S) := by
          cases hNκ : d.κ N with
          | false => exact case_one_step hd hS_low hNS hNκ hL_supp hL_inv hL_inj
          | true =>
            have hinf_vanish : ∀ i, i < N → i ∉ S → d.κ i = true → ∀ x ∈ L, x i = 0 := by
              intro i
              induction i using Nat.strong_induction_on with
              | h i ih_i =>
                intro hiN hiS hiκ
                refine kill_infinite_block hPath hd (isConvex_inter_le d hd hS_low N) hL_cl
                  hL_supp hL_inv ⟨hiS, hiN.le⟩ hiκ ?_ ?_
                · intro y hyL hy_high
                  exact hL_inj y hyL (hy_high N hiN)
                · intro i' hi'V hi'i hi'κ
                  exact ih_i i' hi'i (hi'i.trans hiN) hi'V.1 hi'κ
            exact case_inf_step2 hd hNS hNκ hL_cl hL_supp hL_inv hL_inj
              (fun i hiS hiN => hinf_vanish i hiN hiS)
        rcases hcases with hbot | ⟨hLeq, hcovS⟩
        · exact hbot
        · exfalso
          apply hNS
          rw [hS_def]
          change closedSumSub (countBlockSub d.κ) {q | d.ord.le q N} ≤ M
          refine Submodule.topologicalClosure_minimal _ ?_ hM.1
          refine iSup_le fun q => iSup_le fun hqN => ?_
          rcases @eq_or_lt_of_le ℕ d.ord _ _ hqN with rfl | hlt
          · intro z hz
            have hzL : z ∈ L := hLeq.symm ▸ hz
            exact (hM'_def ▸ hzL.1).1
          · obtain ⟨q₁, hqq₁, hq₁N⟩ := exists_covBy_of_ord_lt d hd hlt
            have hqS : q ∈ S := hS_low hqq₁ (hcovS q₁ hq₁N)
            exact (le_iSup₂ (f := fun r (_ : r ∈ S) => countBlockSub d.κ r) q hqS).trans
              ((Submodule.le_topologicalClosure _).trans hHS_le)
    intro x hx hx0
    have hxL : x ∈ L :=
      ⟨hx, mem_closedSumSub_iff.2 fun q hq => hx0 q (Nat.succ_le_of_lt (not_le.1 hq))⟩
    rw [hL_bot, Submodule.mem_bot] at hxL
    exact hxL

end StepOne

end CountReal

end ISP
