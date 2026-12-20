import ISP.WFOmegaTK

/-!
# Theorem 11.1 (`ω + k` case): successor step for infinite `p` (`d.κ p = true`, Step 2)

Proves `omega_succ_inf_step2` (`main.tex` l.2097–2135): after Step 1 removes all infinite-block
components in `U = ltSet d p \ S` from `L`, either `L = ⊥`, or `L = countBlockSub d.κ p` and
`↓° p ⊆ S`.

1. Downward induction on `F ∩ U \ ↓° p` proves `((T_V ^ ctx.k) x) q = 0` for every `x ∈ L` and
   `q ∈ F ∩ U \ ↓° p`, so `L'' = (L.map (T_V ^ ctx.k)).topologicalClosure ≤ H_{insert p Y}`
   (`Y = (ctx.R ∩ U) ∪ (ctx.F ∩ U ∩ ↓° p)`), while projecting densely onto `H_p`.
2. Transferring `L''` via the unitary equivalence `H_{insert p Y} ≃ₗᵢ K ⊕ ℓ²` (`K = ↥H_Y`)
   produces `G ∈ Lat (blockOp T_K (rankOneCLM c' (hd.v p)) A_p)` with `G ⊓ firstSummand = ⊥`
   and dense projection onto `ℓ²`. `stmt_wf_Aprime` forces `c' = 0`.
3. With `c' = 0`, normalized iterates along `Ultrafilter.of atTop` place `(0, W 0 z) ∈ G` for
   all `z` in the dense projection; transitivity of `A_p` implies `W 0` has dense range, so
   `countBlockSub d.κ p ≤ L'' ≤ L`, hence `L = countBlockSub d.κ p` and `↓° p ⊆ S`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFOmegaProof

open CountOp DistG57 CountReal WFFinProof

/-- Dense range of `((β : ℂ) • B) ^ k` when `B` is transitive on `ℓ²` and `β > 0`. -/
theorem denseRange_smul_pow {B : ell2 →L[ℂ] ell2} (hB : IsTransitive B) {β : ℝ} (hβ : 0 < β) :
    ∀ m : ℕ, DenseRange (((β : ℂ) • B) ^ m) := by
  have hBdense : DenseRange B := (lem_gaps_a.{0} ell2 B hB two_le_rank_ell2).2.1
  have hAdense : DenseRange ((β : ℂ) • B) := by
    intro y
    have hβne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
    have hmem : (β : ℂ)⁻¹ • y ∈ closure (Set.range B) := hBdense _
    rw [Metric.mem_closure_iff] at hmem ⊢
    intro ε hε
    obtain ⟨w, ⟨z, rfl⟩, hw⟩ := hmem (ε / β) (div_pos hε hβ)
    refine ⟨((β : ℂ) • B) z, ⟨z, rfl⟩, ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have heq : y - ((β : ℂ) • B) z = (β : ℂ) • ((β : ℂ)⁻¹ • y - B z) := by
      rw [smul_sub, smul_inv_smul₀ hβne]; rfl
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
    calc β * ‖(β : ℂ)⁻¹ • y - B z‖ < β * (ε / β) := mul_lt_mul_of_pos_left hw hβ
      _ = ε := mul_div_cancel₀ ε hβ.ne'
  intro m
  induction m with
  | zero =>
    rw [pow_zero]
    intro y
    exact subset_closure ⟨y, one_apply_eq_self y⟩
  | succ m ih =>
    rw [pow_succ']
    have hcomp : (((β : ℂ) • B) * ((β : ℂ) • B) ^ m : ell2 → ell2) =
        ((β : ℂ) • B) ∘ (((β : ℂ) • B) ^ m) := funext fun _ => mul_apply_eq_comp _ _ _
    rw [hcomp]
    exact hAdense.comp ih ((β : ℂ) • B).continuous

/-- Unitary identification `↥(H_{insert p Y}) ≃ₗᵢ[ℂ] WithLp 2 (↥H_Y × ell2)` when `p ∉ Y` and
`κ p = true`. -/
noncomputable def insertBlockEquiv {κ : ℕ → Bool} {Y : Set ℕ} {p : ℕ} (hpY : p ∉ Y)
    (hp : κ p = true) :
    ↥(closedSumSub (countBlockSub κ) (insert p Y)) ≃ₗᵢ[ℂ]
      WithLp 2 (↥(closedSumSub (countBlockSub κ) Y) × ell2) :=
  { toFun := fun x => WithLp.toLp 2
      (⟨lpProjOn κ Y x.1, lpProjOn_mem_closedSumSub κ Y x.1⟩, toEll2 hp (x.1 p))
    invFun := fun y =>
      ⟨(y.fst : CountSp κ) + lpIncl κ p ((toEll2 hp).symm y.snd), by
        rw [mem_closedSumSub_iff]
        intro q hq
        have hqp : q ≠ p := fun h => hq (h ▸ Set.mem_insert p Y)
        have hqY : q ∉ Y := fun h => hq (Set.mem_insert_of_mem p h)
        change (y.fst : CountSp κ) q + lpIncl κ p ((toEll2 hp).symm y.snd) q = 0
        rw [mem_closedSumSub_iff.1 y.fst.2 q hqY, lpIncl_apply_ne κ hqp, add_zero]⟩
    map_add' := fun x₁ x₂ => by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · exact Subtype.ext (map_add (lpProjOn κ Y) x₁.1 x₂.1)
      · exact map_add (toEll2 hp) (x₁.1 p) (x₂.1 p)
    map_smul' := fun c x => by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · exact Subtype.ext (map_smul (lpProjOn κ Y) c x.1)
      · exact map_smul (toEll2 hp) c (x.1 p)
    left_inv := fun x => Subtype.ext (lp.ext (funext fun q => by
      change lpProjOn κ Y x.1 q + lpIncl κ p ((toEll2 hp).symm (toEll2 hp (x.1 p))) q = x.1 q
      rw [LinearIsometryEquiv.symm_apply_apply]
      by_cases hqp : q = p
      · subst hqp; rw [lpProjOn_apply_notMem κ hpY, lpIncl_apply_self, zero_add]
      · rw [lpIncl_apply_ne κ hqp, add_zero]
        by_cases hqY : q ∈ Y
        · exact lpProjOn_apply_mem κ hqY x.1
        · rw [lpProjOn_apply_notMem κ hqY]
          exact (mem_closedSumSub_iff.1 x.2 q (fun h => h.elim hqp hqY)).symm))
    right_inv := fun y => by
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · refine Subtype.ext (lp.ext (funext fun q => ?_))
        change lpProjOn κ Y ((y.fst : CountSp κ) + lpIncl κ p ((toEll2 hp).symm y.snd)) q =
          (y.fst : CountSp κ) q
        by_cases hqY : q ∈ Y
        · have hqp : q ≠ p := fun h => hpY (h ▸ hqY)
          rw [lpProjOn_apply_mem κ hqY]
          change (y.fst : CountSp κ) q + lpIncl κ p ((toEll2 hp).symm y.snd) q = _
          rw [lpIncl_apply_ne κ hqp, add_zero]
        · rw [lpProjOn_apply_notMem κ hqY, mem_closedSumSub_iff.1 y.fst.2 q hqY]
      · change toEll2 hp ((y.fst : CountSp κ) p + lpIncl κ p ((toEll2 hp).symm y.snd) p) = y.snd
        rw [mem_closedSumSub_iff.1 y.fst.2 p hpY, zero_add, lpIncl_apply_self,
          LinearIsometryEquiv.apply_symm_apply]
    norm_map' := fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      change ‖lpProjOn κ Y x.1‖ ^ 2 + ‖toEll2 hp (x.1 p)‖ ^ 2 = ‖x.1‖ ^ 2
      have hdecomp : x.1 = lpProjOn κ Y x.1 + lpIncl κ p (x.1 p) := lp.ext (funext fun q => by
        change x.1 q = lpProjOn κ Y x.1 q + lpIncl κ p (x.1 p) q
        by_cases hqp : q = p
        · subst hqp; rw [lpProjOn_apply_notMem κ hpY, lpIncl_apply_self, zero_add]
        · rw [lpIncl_apply_ne κ hqp, add_zero]
          by_cases hqY : q ∈ Y
          · exact (lpProjOn_apply_mem κ hqY x.1).symm
          · rw [lpProjOn_apply_notMem κ hqY]
            exact mem_closedSumSub_iff.1 x.2 q (fun h => h.elim hqp hqY))
      have horth : ⟪lpProjOn κ Y x.1, lpIncl κ p (x.1 p)⟫_ℂ = 0 := by
        rw [inner_lpIncl_right, lpProjOn_apply_notMem κ hpY, inner_zero_left]
      rw [(toEll2 hp).norm_map, ← norm_lpIncl κ p (x.1 p)]
      conv_rhs => rw [hdecomp]
      rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth] }

/-- If `G ∈ Lat (T_K ⊕ A)` projects densely onto `ℓ²` and `‖T_K^{m_n}‖ / ‖A^{m_n}‖ → 0` for a
test-vector transitive block `A = β B`, then `0 ⊕ ℓ² ≤ G`. -/
private theorem zero_ell2_mem_of_blockOp_zero {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T_K : K →L[ℂ] K}
    {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2} {β : ℝ}
    (hB : IsTransitive B) (hB1 : ‖B‖ ≤ 1) (htv : TVProps B u m ψ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hlim0 : Tendsto (fun n => ‖T_K ^ m n‖ / ‖((β : ℂ) • B) ^ m n‖) atTop (𝓝 0))
    {G : Submodule ℂ (WithLp 2 (K × ell2))}
    (hG_lat : G ∈ Lat (blockOp T_K (0 : ell2 →L[ℂ] K) ((β : ℂ) • B)))
    (hG_dense : (G.map (WithLp.sndₗ 2 ℂ K ell2)).topologicalClosure = ⊤) :
    ∀ h : ell2, WithLp.toLp 2 ((0 : K), h) ∈ G := by
  set A : ell2 →L[ℂ] ell2 := (β : ℂ) • B
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨W, hWot, hWshift, -, hWker, -, -, -⟩ :=
    ISP.tv_limits B u m ψ β hB hB1 htv hβ0 hβ1 𝒰 h𝒰
  have hW_mem : ∀ y ∈ G, WithLp.toLp 2 ((0 : K), W 0 y.snd) ∈ G := by
    intro y hy
    obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
    have hApos : ∀ n, 0 < ‖A ^ m n‖ := fun n => norm_smul_pow_pos hβ0 (hBpos n).1
    have hpow_blk : ∀ r (u : WithLp 2 (K × ell2)),
        (blockOp T_K (0 : ell2 →L[ℂ] K) A ^ r) u =
          WithLp.toLp 2 ((T_K ^ r) u.fst, (A ^ r) u.snd) := by
      intro r
      induction r with
      | zero => intro u; exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
      | succ r ih =>
        intro u
        rw [pow_succ', mul_apply_eq_comp, ih u]
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · change T_K ((T_K ^ r) u.fst) + 0 = (T_K ^ (r + 1)) u.fst
          rw [add_zero, pow_succ', mul_apply_eq_comp]
        · change A ((A ^ r) u.snd) = (A ^ (r + 1)) u.snd
          rw [pow_succ', mul_apply_eq_comp]
    let seq : ℕ → WithLp 2 (K × ell2) := fun n =>
      ((‖A ^ m n‖⁻¹ : ℝ) : ℂ) • ((blockOp T_K (0 : ell2 →L[ℂ] K) A ^ m n) y)
    have hseq_mem : ∀ n, seq n ∈ G := fun n =>
      G.smul_mem _ (pow_apply_mem _ hG_lat.2 (m n) y hy)
    refine mem_of_weak_tendsto (𝒰 := 𝒰) hG_lat.1 hseq_mem fun w => ?_
    have hfst : Tendsto (fun n => ⟪w.fst, (seq n).fst⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 0) := by
      have hmul : Tendsto (fun n => ‖w.fst‖ * ((‖T_K ^ m n‖ / ‖A ^ m n‖) * ‖y.fst‖))
          (𝒰 : Filter ℕ) (𝓝 0) := by
        have h1 : Tendsto (fun n => (‖T_K ^ m n‖ / ‖A ^ m n‖) * ‖y.fst‖) atTop (𝓝 0) := by
          simpa only [zero_mul] using hlim0.mul_const ‖y.fst‖
        simpa only [mul_zero] using (h1.const_mul ‖w.fst‖).mono_left h𝒰
      refine squeeze_zero_norm (fun n => ?_) hmul
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      change ‖((‖A ^ m n‖⁻¹ : ℝ) : ℂ) • ((blockOp T_K (0 : ell2 →L[ℂ] K) A ^ m n) y).fst‖ ≤ _
      rw [hpow_blk, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hApos n).le),
        inv_mul_eq_div]
      calc ‖(T_K ^ m n) y.fst‖ / ‖A ^ m n‖
          ≤ (‖T_K ^ m n‖ * ‖y.fst‖) / ‖A ^ m n‖ :=
            div_le_div_of_nonneg_right ((T_K ^ m n).le_opNorm _) (hApos n).le
        _ = (‖T_K ^ m n‖ / ‖A ^ m n‖) * ‖y.fst‖ := mul_div_right_comm _ _ _
    have hsnd : Tendsto (fun n => ⟪w.snd, (seq n).snd⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w.snd, W 0 y.snd⟫_ℂ) := by
      have hconv := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hWot 0) y.snd w.snd
      refine hconv.congr fun n => ?_
      change ⟪w.snd, (‖A ^ m n‖⁻¹ • A ^ (m n - 0)) y.snd⟫_ℂ =
        ⟪w.snd, ((‖A ^ m n‖⁻¹ : ℝ) : ℂ) • ((blockOp T_K 0 A ^ m n) y).snd⟫_ℂ
      rw [hpow_blk, Nat.sub_zero, smul_apply, CountReal.real_inner_smul_right, inner_smul_right]
      rfl
    have hsum := hfst.add hsnd
    rw [zero_add] at hsum
    have hinner : ⟪w, WithLp.toLp 2 ((0 : K), W 0 y.snd)⟫_ℂ = ⟪w.snd, W 0 y.snd⟫_ℂ := by
      change ⟪w.fst, (0 : K)⟫_ℂ + ⟪w.snd, W 0 y.snd⟫_ℂ = ⟪w.snd, W 0 y.snd⟫_ℂ
      rw [inner_zero_right, zero_add]
    rw [hinner]
    exact hsum.congr fun _ => rfl
  have hW_dense : DenseRange (W 0) := by
    have hcomm : A * W 0 = W 0 * A := by
      calc A * W 0 = A * (W 1 * A) := by rw [(hWshift 0).2]
        _ = (A * W 1) * A := (mul_assoc _ _ _).symm
        _ = W 0 * A := by rw [(hWshift 0).1]
    let R_W := (LinearMap.range (W 0 : ell2 →ₗ[ℂ] ell2)).topologicalClosure
    have hRW_lat : R_W ∈ Lat A := by
      refine ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
      have h1 : LinearMap.range (W 0 : ell2 →ₗ[ℂ] ell2) ≤ R_W.comap (A : ell2 →ₗ[ℂ] ell2) := by
        rintro _ ⟨z, rfl⟩
        refine Submodule.le_topologicalClosure _ ⟨A z, ?_⟩
        change (W 0 * A) z = (A * W 0) z
        rw [hcomm]
      exact fun h hh => Submodule.topologicalClosure_minimal _ h1
        ((Submodule.isClosed_topologicalClosure _).preimage A.continuous) hh
    have hRW_ne : R_W ≠ ⊥ := by
      let e₀ : ell2 := lp.single 2 (0 : ℕ) (1 : ℂ)
      have he0 : e₀ ≠ 0 := fun h0 => by
        have := congrArg (fun z : ell2 => z 0) h0
        rw [lp.single_apply_self] at this; exact one_ne_zero this
      have hWe0 : W 0 e₀ ≠ 0 := fun h0 =>
        he0 (by have : e₀ ∈ LinearMap.ker (W 0 : ell2 →ₗ[ℂ] ell2) := h0; rwa [hWker, Submodule.mem_bot] at this)
      exact (Submodule.ne_bot_iff R_W).2 ⟨W 0 e₀, Submodule.le_topologicalClosure _ ⟨e₀, rfl⟩, hWe0⟩
    have hA_tr : IsTransitive A := isTransitive_smul hB (Complex.ofReal_ne_zero.2 hβ0.ne')
    have hmem : R_W ∈ ({⊥, ⊤} : Set (Submodule ℂ ell2)) := hA_tr ▸ hRW_lat
    have htop : R_W = ⊤ := by
      rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem :
          R_W = ⊥ ∨ R_W = ⊤) with h | h
      · exact absurd h hRW_ne
      · exact h
    exact Submodule.dense_iff_topologicalClosure_eq_top.2 htop
  intro h
  have hG_snd_dense : Dense ((G.map (WithLp.sndₗ 2 ℂ K ell2) : Submodule ℂ ell2) : Set ell2) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 hG_dense
  have hmem_cl : h ∈ closure (W 0 '' ((G.map (WithLp.sndₗ 2 ℂ K ell2) : Submodule ℂ ell2) : Set ell2)) :=
    (hW_dense.dense_image (W 0).continuous hG_snd_dense) h
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.1 hmem_cl
  have hlim_G : Tendsto (fun n => WithLp.toLp 2 ((0 : K), seq n)) atTop
      (𝓝 (WithLp.toLp 2 ((0 : K), h))) :=
    (((WithLp.prodContinuousLinearEquiv 2 ℂ K ell2).symm.continuous.comp
      (continuous_const.prodMk continuous_id)).tendsto h).comp hseq_lim
  refine hG_lat.1.mem_of_tendsto hlim_G (Eventually.of_forall fun n => ?_)
  obtain ⟨_, ⟨y, hy, rfl⟩, heq⟩ := hseq_mem n
  rw [← heq]
  exact hW_mem y hy

theorem omega_succ_inf_step2 (hAp : stmt_wf_Aprime.{0}) {ctx : WFOmegaCtx} {d : WFBaseData}
    {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hd : ctx.GoodOmega d) {p : ℕ} (hp : d.κ p = true)
    {S : Set ℕ} (hS_low : @IsLowerSet ℕ d.ord.toLE S) (hS_sub : S ⊆ ltSet d p)
    {L : Submodule ℂ (CountSp d.κ)} (hL_cl : IsClosed (L : Set (CountSp d.κ)))
    (hL_supp : ∀ x ∈ L, ∀ q ∉ leSet d p \ S, x q = 0)
    (hL_inv : ∀ x ∈ L,
      (lpProjOn d.κ (leSet d p \ S) ∘L d.op hB ∘L lpProjOn d.κ (leSet d p \ S)) x ∈ L)
    (hL_inj : ∀ x ∈ L, x p = 0 → x = 0)
    (hinf0 : ∀ i ∈ ltSet d p \ S, d.κ i = true → ∀ x ∈ L, x i = 0) :
    L = ⊥ ∨ (L = countBlockSub d.κ p ∧ ∀ q, d.ord.lt q p → q ∈ S) := by
  classical
  by_cases hbot : L = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨hBp, hBp1, -, htvp, hβp0, hβp1⟩ := gb_inf d hd.base p hp
  have hDualp : DualTVProps (d.B p) (hd.v p) (d.m p) (hd.φ p) := hd.dualTV p hp
  set A_p : ell2 →L[ℂ] ell2 := (d.β p : ℂ) • d.B p
  set V : Set ℕ := leSet d p \ S
  set U : Set ℕ := ltSet d p \ S
  set T_V : CountSp d.κ →L[ℂ] CountSp d.κ := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
  have hpS : p ∉ S := fun h => @lt_irrefl ℕ d.wo.toPreorder p (hS_sub h)
  have hpV : p ∈ V := ⟨d.wo.le_refl p, hpS⟩
  have hL_proj : ∀ x ∈ L, lpProjOn d.κ V x = x := fun x hx =>
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ V x).2 (mem_closedSumSub_iff.2 (hL_supp x hx))
  let π_p : CountSp d.κ →L[ℂ] ell2 :=
    (toEll2 hp).toContinuousLinearEquiv.toContinuousLinearMap ∘L lpProj d.κ p
  have hπ_p : ∀ x : CountSp d.κ, π_p x = toEll2 hp (x p) := fun _ => rfl
  have hTV_p : ∀ x ∈ L, π_p (T_V x) = A_p (π_p x) := by
    intro x hx
    rw [hπ_p, hπ_p]
    change toEll2 hp (lpProjOn d.κ V (d.op hB (lpProjOn d.κ V x)) p) = _
    rw [lpProjOn_apply_mem d.κ hpV, hL_proj x hx, wf_op_apply d hB hd.base]
    have hsum : (∑' r : ℕ, if d.ord.lt p r then d.coup p r (x r) else 0) = 0 := by
      refine (tsum_congr fun r => ?_).trans tsum_zero
      split_ifs with hlt
      · have hrV : r ∉ V := fun hr =>
          @not_le_of_gt ℕ d.wo.toPreorder _ _ (gb_lt d hd.base p r hlt) hr.1
        rw [hL_supp x hx r hrV, map_zero]
      · rfl
    rw [hsum, add_zero, WFBaseData.diag, toEll2_diagOp hp]
  have hTV_pow_p : ∀ m x, x ∈ L → π_p ((T_V ^ m) x) = (A_p ^ m) (π_p x) := by
    intro m
    induction m with
    | zero => intro x _; rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
    | succ m ih =>
      intro x hx
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        hTV_p _ (pow_apply_mem T_V hL_inv m x hx), ih x hx]
  -- Downward elimination of `F ∩ U \ ↓° p` under `T_V ^ ctx.k`.
  set Y_R : Set ℕ := ctx.R ∩ U
  set Y_F : Set ℕ := ctx.F ∩ U ∩ {q | d.ord.lt q p}
  set Y : Set ℕ := Y_R ∪ Y_F
  have hpY : p ∉ Y := fun h => by
    rcases h with h1 | h2
    · exact @lt_irrefl ℕ d.wo.toPreorder p h1.2.1
    · exact @lt_irrefl ℕ d.wo.toPreorder p h2.1.2.1
  have hkill_F_not_below : ∀ m : ℕ, ∀ x ∈ L, ∀ a : Fin ctx.k, ctx.k - m ≤ a.1 →
      ctx.f a ∈ U → ¬ d.ord.lt (ctx.f a) p → ((T_V ^ m) x) (ctx.f a) = 0 := by
    intro m
    induction m with
    | zero => intro _ _ a ha _ _; exact absurd ha (by omega)
    | succ m ih =>
      intro x hx a ha hfaU hnotp
      have hmem : (T_V ^ m) x ∈ L := pow_apply_mem T_V hL_inv m x hx
      have hfaV : ctx.f a ∈ V := ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hfaU.1, hfaU.2⟩
      rw [pow_succ', mul_apply_eq_comp]
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V ((T_V ^ m) x))) (ctx.f a) = 0
      rw [lpProjOn_apply_mem d.κ hfaV, hL_proj _ hmem, wf_op_apply d hB hd.base]
      have hκa : d.κ (ctx.f a) = false := hd.κ_eq ▸ ctx.κ_f a
      have hdiag : d.diag (ctx.f a) (((T_V ^ m) x) (ctx.f a)) = 0 := by
        apply (toComplex hκa).injective; rw [WFBaseData.diag, toComplex_diagOp hκa, map_zero]
      rw [hdiag, zero_add]
      refine (tsum_congr fun q => ?_).trans tsum_zero
      split_ifs with hlt
      · by_cases hqp : q = p
        · exact absurd (hqp ▸ hlt) hnotp
        · by_cases hqV : q ∈ V
          · have hqU : q ∈ U := ⟨@lt_of_le_of_ne ℕ d.wo.toPartialOrder _ _ hqV.1 hqp, hqV.2⟩
            by_cases hqκ : d.κ q = true
            · rw [hinf0 q hqU hqκ _ hmem, map_zero]
            · rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ Bool.eq_false_iff.2 hqκ) with ⟨j, rfl⟩ | ⟨b, rfl⟩
              · exact absurd (@lt_trans ℕ ctx.ord.toPreorder _ _ _ (ctx.hrf j a) (hd.ord_eq ▸ hlt))
                  (@lt_irrefl ℕ ctx.ord.toPreorder _)
              · have hab : a < b := by
                  by_contra h
                  exact @not_lt_of_ge ℕ ctx.ord.toPreorder _ _ (ctx.hf_le (not_lt.1 h))
                    (hd.ord_eq ▸ hlt)
                have hb_notp : ¬ d.ord.lt (ctx.f b) p := fun hbp =>
                  hnotp (@lt_trans ℕ d.ord.toPreorder _ _ _ hlt hbp)
                have hba : ctx.k - m ≤ b.1 := by
                  have hab1 : a.1 < b.1 := hab
                  clear hnotp hlt hb_notp
                  omega
                rw [ih x hx b hba hqU hb_notp, map_zero]
          · rw [hL_supp _ hmem q hqV, map_zero]
      · rfl
  -- Define `L'' = closure (T_V^k L) ≤ L ⊓ H_{insert p Y}` with dense projection to `ℓ²`.
  let L'' : Submodule ℂ (CountSp d.κ) := (L.map (T_V ^ ctx.k).toLinearMap).topologicalClosure
  have hL''_le_L : L'' ≤ L := Submodule.topologicalClosure_minimal _
    (by rintro _ ⟨x, hx, rfl⟩; exact pow_apply_mem T_V hL_inv ctx.k x hx) hL_cl
  have hL''_cl : IsClosed (L'' : Set (CountSp d.κ)) := Submodule.isClosed_topologicalClosure _
  have hL''_supp : L'' ≤ closedSumSub (countBlockSub d.κ) (insert p Y) := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_closedSumSub d.κ _)
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedSumSub_iff]
    intro q hq
    have hqp : q ≠ p := fun h => hq (h ▸ Set.mem_insert p Y)
    have hqY : q ∉ Y := fun h => hq (Set.mem_insert_of_mem p h)
    have hmem : (T_V ^ ctx.k) x ∈ L := pow_apply_mem T_V hL_inv ctx.k x hx
    by_cases hqV : q ∈ V
    · have hqU : q ∈ U := ⟨@lt_of_le_of_ne ℕ d.wo.toPartialOrder _ _ hqV.1 hqp, hqV.2⟩
      by_cases hqκ : d.κ q = true
      · exact hinf0 q hqU hqκ _ hmem
      · rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ (Bool.eq_false_iff.2 hqκ)) with hqR | ⟨a, rfl⟩
        · exact absurd (Or.inl ⟨hqR, hqU⟩) hqY
        · have hnotp : ¬ d.ord.lt (ctx.f a) p := fun hlt => hqY (Or.inr ⟨⟨⟨a, rfl⟩, hqU⟩, hlt⟩)
          exact hkill_F_not_below ctx.k x hx a (by omega) hqU hnotp
    · exact hL_supp _ hmem q hqV
  have hL''_inv : ∀ x ∈ L'', T_V x ∈ L'' := by
    have h1 : L.map (T_V ^ ctx.k).toLinearMap ≤ L''.comap T_V.toLinearMap := by
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.le_topologicalClosure _ ⟨T_V x, hL_inv x hx, ?_⟩
      show (T_V ^ ctx.k) (T_V x) = T_V ((T_V ^ ctx.k) x)
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']
    exact fun x hx => Submodule.topologicalClosure_minimal _ h1 (hL''_cl.preimage T_V.continuous) hx
  -- Dense projection of `L''` onto `ℓ²`.
  have hD_top : (L.map (π_p : CountSp d.κ →ₗ[ℂ] ell2)).topologicalClosure = ⊤ := by
    let D := L.map (π_p : CountSp d.κ →ₗ[ℂ] ell2)
    have hD_ne : D ≠ ⊥ := by
      obtain ⟨x₀, hx₀, hx₀0⟩ := (Submodule.ne_bot_iff L).1 hbot
      have hx₀p : x₀ p ≠ 0 := fun h => hx₀0 (hL_inj x₀ hx₀ h)
      exact (Submodule.ne_bot_iff D).2 ⟨π_p x₀, ⟨x₀, hx₀, rfl⟩, fun h =>
        hx₀p ((toEll2 hp).injective (by rwa [map_zero]))⟩
    have hD_lat : D.topologicalClosure ∈ Lat A_p := by
      refine ⟨D.isClosed_topologicalClosure, ?_⟩
      have h1 : D ≤ D.topologicalClosure.comap (A_p : ell2 →ₗ[ℂ] ell2) := by
        rintro _ ⟨x, hx, rfl⟩
        exact D.le_topologicalClosure ⟨T_V x, hL_inv x hx, hTV_p x hx⟩
      exact fun h hh => D.topologicalClosure_minimal h1
        (D.isClosed_topologicalClosure.preimage A_p.continuous) hh
    have hAp_tr : IsTransitive A_p := isTransitive_smul hBp (Complex.ofReal_ne_zero.2 hβp0.ne')
    have hmem : D.topologicalClosure ∈ ({⊥, ⊤} : Set (Submodule ℂ ell2)) := hAp_tr ▸ hD_lat
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem :
        D.topologicalClosure = ⊥ ∨ D.topologicalClosure = ⊤) with h | h
    · exact absurd (le_antisymm (D.le_topologicalClosure.trans h.le) bot_le) hD_ne
    · exact h
  have hL''_dense_p : (L''.map (π_p : CountSp d.κ →ₗ[ℂ] ell2)).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hAk_dense : DenseRange (A_p ^ ctx.k) := denseRange_smul_pow hBp hβp0 ctx.k
    have hD_dense : Dense ((L.map (π_p : CountSp d.κ →ₗ[ℂ] ell2) : Submodule ℂ ell2) : Set ell2) :=
      Submodule.dense_iff_topologicalClosure_eq_top.2 hD_top
    have hmem_cl : y ∈ closure ((A_p ^ ctx.k) ''
        ((L.map (π_p : CountSp d.κ →ₗ[ℂ] ell2) : Submodule ℂ ell2) : Set ell2)) :=
      (hAk_dense.dense_image (A_p ^ ctx.k).continuous hD_dense) y
    have hsub : (A_p ^ ctx.k) '' ((L.map (π_p : CountSp d.κ →ₗ[ℂ] ell2) : Submodule ℂ ell2) : Set ell2) ⊆
        ((L''.map (π_p : CountSp d.κ →ₗ[ℂ] ell2) : Submodule ℂ ell2) : Set ell2) := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(T_V ^ ctx.k) x, Submodule.le_topologicalClosure _ ⟨x, hx, rfl⟩,
        hTV_pow_p ctx.k x hx⟩
    exact closure_mono hsub hmem_cl
  -- Transfer `L''` via `Φ : ↥H_{insert p Y} ≃ₗᵢ WithLp 2 (K × ell2)`.
  set K := ↥(closedSumSub (countBlockSub d.κ) Y)
  let T_Y : CountSp d.κ →L[ℂ] CountSp d.κ := lpProjOn d.κ Y ∘L d.op hB ∘L lpProjOn d.κ Y
  let T_K : K →L[ℂ] K := restrictToSub Y T_Y fun x => lpProjOn_mem_closedSumSub d.κ Y _
  let Φ := insertBlockEquiv hpY hp
  have hv_ne : hd.v p ≠ 0 := fun h0 => hDualp.1 ⟨0, by rw [map_zero, h0]⟩
  have hv_sq_pos : 0 < ‖hd.v p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv_ne)
  let z₀ : ell2 := ((‖hd.v p‖ ^ 2 : ℝ) : ℂ)⁻¹ • hd.v p
  have hz₀_inner : ⟪hd.v p, z₀⟫_ℂ = 1 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hv_ne).ne'))
  let c' : K :=
    ⟨lpProjOn d.κ Y (d.op hB (lpIncl d.κ p ((toEll2 hp).symm z₀))),
      lpProjOn_mem_closedSumSub d.κ Y _⟩
  have hcoup_eq : ∀ z : ell2,
      (⟨lpProjOn d.κ Y (d.op hB (lpIncl d.κ p ((toEll2 hp).symm z))),
        lpProjOn_mem_closedSumSub d.κ Y _⟩ : K) = rankOneCLM c' (hd.v p) z := by
    intro z
    refine Subtype.ext (lp.ext (funext fun q => ?_))
    change lpProjOn d.κ Y (d.op hB (lpIncl d.κ p ((toEll2 hp).symm z))) q =
      (⟪hd.v p, z⟫_ℂ • c'.1) q
    by_cases hqY : q ∈ Y
    · have hqp : q ≠ p := fun h => hpY (h ▸ hqY)
      have hqf : d.κ q = false := by
        rcases hqY with ⟨⟨j, rfl⟩, -⟩ | ⟨⟨⟨a, rfl⟩, -⟩, -⟩
        · exact hd.κ_eq ▸ ctx.κ_r j
        · exact hd.κ_eq ▸ ctx.κ_f a
      rw [lpProjOn_apply_mem d.κ hqY, wf_op_lpIncl_of_ne d hB hd.base hqp]
      change _ = ⟪hd.v p, z⟫_ℂ • lpProjOn d.κ Y (d.op hB (lpIncl d.κ p ((toEll2 hp).symm z₀))) q
      rw [lpProjOn_apply_mem d.κ hqY, wf_op_lpIncl_of_ne d hB hd.base hqp]
      by_cases hqG : q ∈ ctx.G p
      · have hlt : d.ord.lt q p := hd.ord_eq ▸ ctx.ord_lt_of_mem_G hqG
        rw [ite_eq_left hlt, ite_eq_left hlt]
        obtain ⟨c_qp, -, hc_qp⟩ := hd.coup_false_true q p hqG hqf hp
        apply (toComplex hqf).injective
        rw [map_smul, ← blockAsC_eq_toComplex hqf, ← blockAsC_eq_toComplex hqf, hc_qp, hc_qp,
          blockAsEll2_eq_toEll2 hp, blockAsEll2_eq_toEll2 hp, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply, hz₀_inner, mul_one, smul_eq_mul, mul_comm]
      · split_ifs
        · rw [hd.coup_zero_of_notMem q p hqG, zero_apply, zero_apply, smul_zero]
        · rw [smul_zero]
    · rw [lpProjOn_apply_notMem d.κ hqY]
      change 0 = ⟪hd.v p, z⟫_ℂ • lpProjOn d.κ Y _ q
      rw [lpProjOn_apply_notMem d.κ hqY, smul_zero]
  -- Define `G : Submodule ℂ (WithLp 2 (K × ell2))` as the image of `L''` under `Φ`.
  let G : Submodule ℂ (WithLp 2 (K × ell2)) :=
    { carrier := {y | (Φ.symm y : CountSp d.κ) ∈ L''}
      add_mem' := fun {y₁ y₂} h₁ h₂ => by
        show ((Φ.symm (y₁ + y₂) : ↥(closedSumSub (countBlockSub d.κ) (insert p Y))) : CountSp d.κ) ∈ L''
        rw [map_add]; exact L''.add_mem h₁ h₂
      zero_mem' := by
        show ((Φ.symm 0 : ↥(closedSumSub (countBlockSub d.κ) (insert p Y))) : CountSp d.κ) ∈ L''
        rw [map_zero]; exact L''.zero_mem
      smul_mem' := fun c {y} hy => by
        show ((Φ.symm (c • y) : ↥(closedSumSub (countBlockSub d.κ) (insert p Y))) : CountSp d.κ) ∈ L''
        rw [map_smul]; exact L''.smul_mem c hy }
  have hG_cl : IsClosed (G : Set (WithLp 2 (K × ell2))) :=
    hL''_cl.preimage (continuous_subtype_val.comp Φ.symm.continuous)
  have hG_lat : G ∈ Lat (blockOp T_K (rankOneCLM c' (hd.v p)) A_p) := by
    refine ⟨hG_cl, fun y hy => ?_⟩
    set x : CountSp d.κ := (Φ.symm y : CountSp d.κ)
    have hxL'' : x ∈ L'' := hy
    have hxL : x ∈ L := hL''_le_L hxL''
    have hTxL'' : T_V x ∈ L'' := hL''_inv x hxL''
    have hTx_eq : (Φ.symm (blockOp T_K (rankOneCLM c' (hd.v p)) A_p y) : CountSp d.κ) = T_V x := by
      have hTx_supp : T_V x ∈ closedSumSub (countBlockSub d.κ) (insert p Y) := hL''_supp hTxL''
      have hproj_Y : lpProjOn d.κ Y x = y.fst.1 := by
        have h := congrArg (fun u : WithLp 2 (K × ell2) => u.fst.1) (Φ.apply_symm_apply y)
        exact h
      have hxp : toEll2 hp (x p) = y.snd :=
        congrArg (fun u : WithLp 2 (K × ell2) => u.snd) (Φ.apply_symm_apply y)
      have hx_eq : x = y.fst.1 + lpIncl d.κ p ((toEll2 hp).symm y.snd) := rfl
      have hTV_Y : lpProjOn d.κ Y (T_V x) = (T_K y.fst + rankOneCLM c' (hd.v p) y.snd).1 := by
        have hYsubV : Y ⊆ V := fun q hq => by
          rcases hq with ⟨_, hqU⟩ | ⟨⟨_, hqU⟩, _⟩ <;>
            exact ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hqU.1, hqU.2⟩
        have hY_eq : lpProjOn d.κ Y (T_V x) = lpProjOn d.κ Y (d.op hB x) := by
          change lpProjOn d.κ Y (lpProjOn d.κ V (d.op hB (lpProjOn d.κ V x))) = _
          rw [hL_proj x hxL, lpProjOn_lpProjOn_apply, Set.inter_eq_left.2 hYsubV]
        rw [hY_eq]
        conv_lhs => rw [hx_eq, map_add, map_add]
        have h1 : lpProjOn d.κ Y (d.op hB y.fst.1) = (T_K y.fst).1 := by
          change lpProjOn d.κ Y (d.op hB y.fst.1) = lpProjOn d.κ Y (d.op hB (lpProjOn d.κ Y y.fst.1))
          rw [(lpProjOn_eq_self_iff_mem_closedSumSub d.κ Y y.fst.1).2 y.fst.2]
        have h2 : lpProjOn d.κ Y (d.op hB (lpIncl d.κ p ((toEll2 hp).symm y.snd))) =
            (rankOneCLM c' (hd.v p) y.snd).1 := congrArg Subtype.val (hcoup_eq y.snd)
        rw [h1, h2]; rfl
      have hTV_p' : toEll2 hp (T_V x p) = A_p y.snd := by
        rw [← hπ_p, hTV_p x hxL, hπ_p, hxp]
      have hΦTx : Φ ⟨T_V x, hTx_supp⟩ = blockOp T_K (rankOneCLM c' (hd.v p)) A_p y := by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · exact Subtype.ext hTV_Y
        · exact hTV_p'
      rw [← hΦTx, Φ.symm_apply_apply]
    show (Φ.symm (blockOp T_K (rankOneCLM c' (hd.v p)) A_p y) : CountSp d.κ) ∈ L''
    rw [hTx_eq]
    exact hTxL''
  have hG_inf : G ⊓ firstSummand = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    have hy2 : y.snd = 0 := LinearMap.mem_ker.1 hy.2
    have hxL : (Φ.symm y : CountSp d.κ) ∈ L := hL''_le_L hy.1
    have hxp : (Φ.symm y : CountSp d.κ) p = 0 := by
      apply (toEll2 hp).injective
      rw [map_zero]
      have h := congrArg (fun u : WithLp 2 (K × ell2) => u.snd) (Φ.apply_symm_apply y)
      exact h.trans hy2
    have hx0 : Φ.symm y = 0 := Subtype.ext (hL_inj _ hxL hxp)
    exact Φ.symm.injective (hx0.trans (map_zero Φ.symm).symm)
  have hG_dense : (G.map (WithLp.sndₗ 2 ℂ K ell2)).topologicalClosure = ⊤ := by
    have hsub : L''.map (π_p : CountSp d.κ →ₗ[ℂ] ell2) ≤ G.map (WithLp.sndₗ 2 ℂ K ell2) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨Φ ⟨x, hL''_supp hx⟩, ?_, rfl⟩
      show (Φ.symm (Φ ⟨x, hL''_supp hx⟩) : CountSp d.κ) ∈ L''
      rwa [Φ.symm_apply_apply]
    exact eq_top_iff.2 (hL''_dense_p ▸ Submodule.topologicalClosure_mono hsub)
  -- `stmt_wf_Aprime` forces `c' = 0`.
  obtain ⟨C_Y, hCY0, hTK_bd⟩ := exists_TK_pow_bound hd Set.inter_subset_left
    (Set.inter_subset_left.trans Set.inter_subset_left)
  obtain ⟨hAp1, hAp2, hAp3⟩ := TK_aprime_hyps hd T_K hCY0 hTK_bd hp
  have hc'_zero : c' = 0 := by
    by_contra hne
    exact @hAp K _ _ ((isClosed_closedSumSub d.κ Y).completeSpace_coe)
      T_K c' (d.B p) (d.u p) (hd.v p) (d.β p) (d.m p) (d.ψ p) (hd.φ p) hne
      hBp hBp1 hβp0 hβp1 htvp hDualp hAp1 hAp2 hAp3 G hG_lat hG_inf hG_dense
  -- With `c' = 0`, normalized iterates give `(0, h) ∈ G`, hence `countBlockSub d.κ p ≤ L`.
  have hG_lat0 : G ∈ Lat (blockOp T_K (0 : ell2 →L[ℂ] K) A_p) := by
    have hr0 : rankOneCLM c' (hd.v p) = 0 := by
      rw [hc'_zero]; exact ContinuousLinearMap.ext fun z => by
        change ⟪hd.v p, z⟫_ℂ • (0 : K) = 0; exact smul_zero _
    rwa [hr0] at hG_lat
  have hzero_ell2 : ∀ h : ell2, WithLp.toLp 2 ((0 : K), h) ∈ G :=
    @zero_ell2_mem_of_blockOp_zero K _ _ ((isClosed_closedSumSub d.κ Y).completeSpace_coe)
      T_K (d.B p) (d.u p) (d.m p) (d.ψ p) (d.β p) hBp hBp1 htvp hβp0 hβp1 hAp1 G hG_lat0 hG_dense
  -- Conclude `L = countBlockSub d.κ p` and `↓° p ⊆ S`.
  have hblock_le : countBlockSub d.κ p ≤ L := by
    rintro _ ⟨v, rfl⟩
    have hGmem := hzero_ell2 (toEll2 hp v)
    have hL''mem : (Φ.symm (WithLp.toLp 2 ((0 : K), toEll2 hp v)) : CountSp d.κ) ∈ L'' := hGmem
    have heq : (Φ.symm (WithLp.toLp 2 ((0 : K), toEll2 hp v)) : CountSp d.κ) = lpIncl d.κ p v := by
      change (0 : CountSp d.κ) + lpIncl d.κ p ((toEll2 hp).symm (toEll2 hp v)) = lpIncl d.κ p v
      rw [zero_add, LinearIsometryEquiv.symm_apply_apply]
    exact hL''_le_L (heq ▸ hL''mem)
  have hL_eq : L = countBlockSub d.κ p := by
    refine le_antisymm ?_ hblock_le
    intro x hx
    have hdiff : x - lpIncl d.κ p (x p) ∈ L := L.sub_mem hx (hblock_le (lpIncl_mem_countBlockSub d.κ p _))
    have hdp : (x - lpIncl d.κ p (x p)) p = 0 := by
      change x p - lpIncl d.κ p (x p) p = 0; rw [lpIncl_apply_self, sub_self]
    have heq : x = lpIncl d.κ p (x p) := sub_eq_zero.1 (hL_inj _ hdiff hdp)
    rw [heq]; exact lpIncl_mem_countBlockSub d.κ p _
  have hcoup_zero : ∀ q ∈ U, d.ord.lt q p → d.coup q p = 0 := by
    intro q hqU hqp
    refine ContinuousLinearMap.ext fun v₀ => ?_
    let x : CountSp d.κ := lpIncl d.κ p v₀
    have hxL : x ∈ L := hL_eq ▸ lpIncl_mem_countBlockSub d.κ p v₀
    have hyL : lpProjOn d.κ V (d.op hB x) ∈ countBlockSub d.κ p := by
      have h' := hL_inv x hxL
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V x)) ∈ L at h'
      rw [hL_proj x hxL, hL_eq] at h'
      exact h'
    have hqne : q ≠ p := @ne_of_lt ℕ d.wo.toPreorder _ _ hqU.1
    have hqV : q ∈ V := ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hqU.1, hqU.2⟩
    have hyq : lpProjOn d.κ V (d.op hB x) q = 0 := mem_countBlockSub_iff.1 hyL q hqne
    rw [lpProjOn_apply_mem d.κ hqV, wf_op_lpIncl_of_ne d hB hd.base hqne, ite_eq_left hqp] at hyq
    exact hyq
  refine ⟨hL_eq, fun q hqp => ?_⟩
  obtain ⟨g', hg'G, hqg'⟩ := ctx.G_generates (hd.ord_eq ▸ hqp)
  have hg'p : d.ord.lt g' p := hd.ord_eq ▸ ctx.ord_lt_of_mem_G hg'G
  have hg'S : g' ∈ S := by
    by_contra hg'not
    exact hd.coup_ne_zero_of_mem g' p hg'G (hcoup_zero g' ⟨gb_lt d hd.base g' p hg'p, hg'not⟩ hg'p)
  exact hS_low (hd.ord_eq ▸ hqg') hg'S

end WFOmegaProof

end ISP
