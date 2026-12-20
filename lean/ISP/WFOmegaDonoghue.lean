import ISP.WFOmegaSuccInf

/-!
# Theorem 11.1 (`ω + k` case): Donoghue reduction on `R ∩ U`

Provides two small helpers for the limit step (`WFOmegaLimit.lean`):
* `apply_ne_zero_of_oneDim`: a nonzero linear map out of a 1-dimensional block `BlockSp false`
  is injective (maps any nonzero vector to a nonzero vector).
* `donoghue_kill_R`: applies Donoghue's theorem (`stmt_donoghue`) on a final segment
  `R ∩ U = {r (j₀ + n) | n : ℕ}` to show that any closed `T_U`-invariant subspace `K_R ≤ H_{R ∩ U}`
  containing no nonzero vector supported on `{r j₀}` is `⊥`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFOmegaProof

open CountOp DistG57 CountReal WFFinProof

/-- A nonzero continuous linear map out of a 1-dimensional block `BlockSp b` (`b = false`) maps
every nonzero vector to a nonzero vector. -/
theorem apply_ne_zero_of_oneDim {b : Bool} (hb : b = false) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {L : BlockSp b →L[ℂ] E} (hL : L ≠ 0) {v : BlockSp b} (hv : v ≠ 0) :
    L v ≠ 0 := by
  intro hLv
  apply hL
  refine ContinuousLinearMap.ext fun y => ?_
  have hc : toComplex hb v ≠ 0 := fun h => hv ((toComplex hb).injective (by rwa [map_zero]))
  have hy : y = (toComplex hb y * (toComplex hb v)⁻¹) • v := by
    apply (toComplex hb).injective
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rw [hy, map_smul, hLv, smul_zero]; rfl

/-- Donoghue's theorem kills `K_R ≤ M' ⊓ H_{R ∩ U}` when `R ∩ U` is an infinite final segment
`{r (j₀ + n) | n : ℕ}` and `K_R` contains no nonzero vector supported on `{r j₀}`. -/
theorem donoghue_kill_R (hDon : stmt_donoghue) {ctx : WFOmegaCtx} {d : WFBaseData}
    {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hd : ctx.GoodOmega d) {U : Set ℕ} {j₀ : ℕ}
    (hRU : ∀ j : ℕ, ctx.r j ∈ U ↔ j₀ ≤ j)
    {K_R : Submodule ℂ (CountSp d.κ)} (hK_cl : IsClosed (K_R : Set (CountSp d.κ)))
    (hK_supp : ∀ x ∈ K_R, ∀ q ∉ ctx.R ∩ U, x q = 0)
    (hK_inv : ∀ x ∈ K_R, (lpProjOn d.κ U ∘L d.op hB ∘L lpProjOn d.κ U) x ∈ K_R)
    (hNoSingle : ∀ x ∈ K_R, (∀ q, q ≠ ctx.r j₀ → x q = 0) → x = 0) :
    K_R = ⊥ := by
  classical
  by_contra hK_ne
  let f : ℕ → ℕ := fun n => ctx.r (j₀ + n)
  have hf_inj : Function.Injective f := fun a b h => by
    have : j₀ + a = j₀ + b := ctx.r_injective h
    omega
  have hf_mem : ∀ n, f n ∈ ctx.R ∩ U := fun n =>
    ⟨⟨j₀ + n, rfl⟩, (hRU (j₀ + n)).2 (Nat.le_add_right j₀ n)⟩
  have hf_range : Set.range f = ctx.R ∩ U := by
    ext q
    constructor
    · rintro ⟨n, rfl⟩; exact hf_mem n
    · rintro ⟨⟨j, rfl⟩, hjU⟩
      have hj : j₀ ≤ j := (hRU j).1 hjU
      exact ⟨j - j₀, by dsimp only [f]; rw [Nat.add_sub_of_le hj]⟩
  have hf_false : ∀ n, d.κ (f n) = false := fun n => hd.κ_eq ▸ ctx.κ_r (j₀ + n)
  let w' : ℕ → ℝ := fun n => hd.w (j₀ + n)
  have hw'_pos : ∀ n, 0 < w' n := fun n => hd.w_pos (j₀ + n)
  have hw'_anti : Antitone w' := fun a b hab => hd.w_anti (Nat.add_le_add_left hab j₀)
  have hw'_bdd : BddAbove (Set.range fun n => ‖w' n‖) := ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (hw'_pos n).le]
    exact hd.w_le_one (j₀ + n)⟩
  have hw'_sq : Summable fun n => w' n ^ 2 := by
    simpa only [w', add_comm] using (summable_nat_add_iff j₀).2 hd.w_sq
  have hell2_sq : ∀ z : ell2, ‖z‖ ^ 2 = ∑' n : ℕ, ‖z n‖ ^ 2 := fun z => by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) z
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2] at h
    simpa only [Real.rpow_two] using h
  have hmem_pi : ∀ x : CountSp d.κ, Memℓp (fun n => toComplex (hf_false n) (x (f n))) 2 := by
    intro x
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [memℓp_gen_iff hp]
    simp only [h2]
    have hx := (memℓp_gen_iff hp).mp (lp.memℓp x)
    simp only [h2] at hx
    exact (hx.comp_injective hf_inj).congr fun n => by
      simp only [Function.comp_def, (toComplex (hf_false n)).norm_map]
  let π : CountSp d.κ →L[ℂ] ell2 :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun n => toComplex (hf_false n) (x (f n)), hmem_pi x⟩
        map_add' := fun x y => by
          ext n; exact map_add (toComplex (hf_false n)) (x (f n)) (y (f n))
        map_smul' := fun c x => by
          ext n; exact map_smul (toComplex (hf_false n)) c (x (f n)) }
      1 fun x => by
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hell2_sq, norm_sq_eq_tsum]
        have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        have h2 : (2 : ENNReal).toReal = 2 := by norm_num
        have hsum_x : Summable fun j => ‖x j‖ ^ 2 := by
          have := (memℓp_gen_iff hp).mp (lp.memℓp x); simp only [h2] at this
          exact this.congr fun j => Real.rpow_two ‖x j‖
        have hsum_π : Summable fun n => ‖toComplex (hf_false n) (x (f n))‖ ^ 2 :=
          (hsum_x.comp_injective hf_inj).congr fun n => by
            simp only [Function.comp_def, (toComplex (hf_false n)).norm_map]
        refine le_of_tendsto hsum_π.hasSum.tendsto_sum_nat (Eventually.of_forall fun m => ?_)
        calc ∑ n ∈ Finset.range m, ‖toComplex (hf_false n) (x (f n))‖ ^ 2
            = ∑ n ∈ Finset.range m, ‖x (f n)‖ ^ 2 :=
              Finset.sum_congr rfl fun n _ => by rw [(toComplex (hf_false n)).norm_map]
          _ = ∑ j ∈ (Finset.range m).image f, ‖x j‖ ^ 2 :=
              (Finset.sum_image (f := fun j => ‖x j‖ ^ 2)
                fun _ _ _ _ h => hf_inj h).symm
          _ ≤ ∑' j, ‖x j‖ ^ 2 := hsum_x.sum_le_tsum _ fun _ _ => sq_nonneg _
  have hπ_apply : ∀ (x : CountSp d.κ) (n : ℕ), π x n = toComplex (hf_false n) (x (f n)) :=
    fun _ _ => rfl
  have hπ_iso : ∀ x ∈ K_R, ‖π x‖ = ‖x‖ := fun x hx => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hell2_sq, norm_sq_eq_tsum]
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun n => f n.1)
      (fun a b h => Subtype.ext (hf_inj h))
      (fun j hj => ?_)
      (fun n => by rw [hπ_apply, (toComplex (hf_false n.1)).norm_map])
    have hxj : x j ≠ 0 := fun h0 => hj (show ‖x j‖ ^ 2 = 0 by rw [h0, norm_zero, zero_pow two_ne_zero])
    have hjRU : j ∈ ctx.R ∩ U := by
      by_contra hnot; exact hxj (hK_supp x hx j hnot)
    obtain ⟨n, hn⟩ := hf_range.symm ▸ hjRU
    refine ⟨⟨n, ?_⟩, hn⟩
    show ‖π x n‖ ^ 2 ≠ 0
    rw [hπ_apply, (toComplex (hf_false n)).norm_map, hn]
    exact hj
  have hproj_K : ∀ x ∈ K_R, lpProjOn d.κ U x = x := fun x hx =>
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ U x).2
      (mem_closedSumSub_iff.2 fun q hq => hK_supp x hx q fun h => hq h.2)
  have hπ_shift : ∀ x ∈ K_R,
      π ((lpProjOn d.κ U ∘L d.op hB ∘L lpProjOn d.κ U) x) = bShift w' hw'_bdd (π x) := by
    intro x hx
    ext n
    change toComplex (hf_false n) (lpProjOn d.κ U (d.op hB (lpProjOn d.κ U x)) (f n)) =
      (w' n : ℂ) * toComplex (hf_false (n + 1)) (x (f (n + 1)))
    rw [lpProjOn_apply_mem d.κ (hf_mem n).2, hproj_K x hx, wf_op_apply d hB hd.base]
    have hdiag : d.diag (f n) (x (f n)) = 0 := by
      apply (toComplex (hf_false n)).injective
      rw [WFBaseData.diag, toComplex_diagOp (hf_false n), map_zero]
    rw [hdiag, zero_add]
    have hts : (∑' q : ℕ, if d.ord.lt (f n) q then d.coup (f n) q (x q) else 0) =
        d.coup (f n) (f (n + 1)) (x (f (n + 1))) := by
      rw [tsum_eq_single (f (n + 1))]
      · rw [ite_eq_left (hd.ord_eq ▸ ctx.hr (j₀ + n) (j₀ + n + 1) (Nat.lt_succ_self _))]
      · intro q hq
        split_ifs with hlt
        · by_cases hxq : x q = 0
          · rw [hxq, map_zero]
          · have hqRU : q ∈ ctx.R ∩ U := by
              by_contra hnot; exact hxq (hK_supp x hx q hnot)
            have hqκ : ctx.κ q = false := by obtain ⟨j, rfl⟩ := hqRU.1; exact ctx.κ_r j
            by_cases hG : f n ∈ ctx.G q
            · rcases (ctx.mem_G_of_mem_R_oneDim hqκ).1 hG with h1 | ⟨_, hk, h2⟩
              · exact absurd h1 hq
              · exact absurd (h2 ▸ hqRU.1) (Set.disjoint_right.1 ctx.disjoint_R_F ⟨⟨0, hk⟩, rfl⟩)
            · rw [hd.coup_zero_of_notMem _ q hG, zero_apply]
        · rfl
    rw [hts, ← blockAsC_eq_toComplex (hf_false n)]
    change blockAsC (d.κ (ctx.r (j₀ + n)))
        (d.coup (ctx.r (j₀ + n)) (ctx.r (j₀ + n + 1)) (x (ctx.r (j₀ + n + 1)))) =
      (hd.w (j₀ + n) : ℂ) * toComplex (hf_false (n + 1)) (x (ctx.r (j₀ + n + 1)))
    rw [hd.coup_R_step (j₀ + n), blockAsC_eq_toComplex (hd.κ_eq ▸ ctx.κ_r (j₀ + n + 1))]
  let N : Submodule ℂ ell2 := K_R.map π.toLinearMap
  have hN_cl : IsClosed (N : Set ell2) := by
    refine IsSeqClosed.isClosed fun yseq y hyseq hy_lim => ?_
    have hex : ∀ m, ∃ x ∈ K_R, π x = yseq m := fun m => hyseq m
    choose xseq hxseq hxseq_π using hex
    have hxcauchy : CauchySeq xseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hy_lim.cauchySeq ε hε
      refine ⟨M, fun m hm n hn => ?_⟩
      rw [dist_eq_norm, ← hπ_iso _ (K_R.sub_mem (hxseq m) (hxseq n)), map_sub, hxseq_π, hxseq_π,
        ← dist_eq_norm]
      exact hM m hm n hn
    obtain ⟨x, hx_lim⟩ := cauchySeq_tendsto_of_complete hxcauchy
    have hxK : x ∈ K_R := hK_cl.mem_of_tendsto hx_lim (Eventually.of_forall hxseq)
    have hπx : π x = y := tendsto_nhds_unique ((π.continuous.tendsto x).comp hx_lim)
      (by simpa only [Function.comp_def, hxseq_π] using hy_lim)
    exact ⟨x, hxK, hπx⟩
  have hN_lat : N ∈ Lat (bShift w' hw'_bdd) := by
    refine ⟨hN_cl, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(lpProjOn d.κ U ∘L d.op hB ∘L lpProjOn d.κ U) x, hK_inv x hx, hπ_shift x hx⟩
  have hN_ne : N ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff K_R).1 hK_ne
    refine (Submodule.ne_bot_iff N).2 ⟨π x, ⟨x, hx, rfl⟩, fun h => hx0 ?_⟩
    rw [← norm_eq_zero, ← hπ_iso x hx, h, norm_zero]
  have hN_mem : N ∈ ({⊤} ∪ Set.range initSpan : Set (Submodule ℂ ell2)) :=
    hDon w' hw'_bdd hw'_pos hw'_anti hw'_sq ▸ hN_lat
  let e₀ : ell2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  have he0_mem : e₀ ∈ N := by
    rcases hN_mem with htop | ⟨m, hm⟩
    · rw [Set.mem_singleton_iff.1 htop]; trivial
    · rcases m with _ | m
      · exfalso
        apply hN_ne
        rw [← hm, eq_bot_iff]
        intro z hz
        rw [Submodule.mem_bot]
        ext n
        exact hz n (Nat.zero_le n)
      · rw [← hm]
        intro n hn
        exact lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (0 : ℕ) (1 : ℂ) (by omega)
  obtain ⟨x, hxK, hπx⟩ := he0_mem
  have hπx' : π x = e₀ := hπx
  have hx0 : x = 0 := hNoSingle x hxK fun q hq => by
    by_cases hqRU : q ∈ ctx.R ∩ U
    · obtain ⟨n, rfl⟩ := hf_range.symm ▸ hqRU
      have hn0 : n ≠ 0 := fun h => hq (by rw [h]; dsimp only [f]; rw [Nat.add_zero])
      apply (toComplex (hf_false n)).injective
      rw [map_zero, ← hπ_apply x n, hπx']
      exact lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (0 : ℕ) (1 : ℂ) hn0
    · exact hK_supp x hxK q hqRU
  have h10 : (1 : ℂ) = 0 := by
    calc (1 : ℂ) = e₀ 0 := (lp.single_apply_self (E := fun _ : ℕ => ℂ) 2 (0 : ℕ) (1 : ℂ)).symm
      _ = π x 0 := congrArg (fun z : ell2 => z 0) hπx'.symm
      _ = 0 := by rw [hx0, map_zero]; rfl
  exact one_ne_zero h10

end WFOmegaProof

end ISP
