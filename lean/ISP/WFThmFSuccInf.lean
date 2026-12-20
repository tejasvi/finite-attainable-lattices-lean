import ISP.WFThmFStep1
import ISP.Graph

/-!
# Successor step of the transfinite induction: infinite-dimensional block

Given `d : WFBaseData` with `WFThmFGood d hB`, `p : ℕ` with `d.κ p = true`, and
`M ⊓ H_{< p} = H_S`, `kill_wfF_infinite_block` eliminates all infinite blocks in `ltSet d p \ S`.
Pulling `M' = M ⊓ H_Sᗮ` back along `(y, h) ↦ lpToXi y + lpIncl p h` yields a closed invariant
graph `G ≤ ℓ²(Ξ) ⊕ ℓ²` for `[[W_Y, c' ⊗ v_p^*], [0, A_p]]`. The graph-exclusion lemma forces
`c' = 0`, and weak-operator limit compression gives `0 ⊕ ℓ² ≤ G`, hence `countBlockSub d.κ p ≤ M`
and `M = H_{insert p S}`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFThmFProof

open CountOp DistG57 CountReal WFFinProof

/-! ### Shared helpers for the successor step -/

section SuccHelpers

theorem rankOneCLM_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (c' : K) (v h : ell2) : rankOneCLM c' v h = ⟪v, h⟫_ℂ • c' := rfl

theorem op_coord_max {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hg : WFThmFGood d hB)
    {p : ℕ} {x : CountSp d.κ} (hx : ∀ q, d.wo.lt p q → x q = 0) :
    d.op hB x p = d.diag p (x p) := by
  classical
  rw [wf_op_apply d hB hg.goodBase]
  have h0 : (∑' r : ℕ, if d.ord.lt p r then d.coup p r (x r) else 0) = 0 := by
    refine (tsum_congr fun r => ?_).trans tsum_zero
    split_ifs with hlt
    · rw [hx r (gb_lt d hg.goodBase p r hlt), map_zero]
    · rfl
  rw [h0, add_zero]

theorem diag_eq_smul_B {d : WFBaseData} {p : ℕ} (hp : d.κ p = true) (v : BlockSp (d.κ p)) :
    toEll2 hp (d.diag p v) = ((d.β p : ℂ) • d.B p) (toEll2 hp v) := by
  change toEll2 hp (diagOp (d.κ p) ((d.β p : ℂ) • d.B p) v) = _
  generalize d.κ p = b at hp v ⊢
  subst hp
  rfl

theorem diag_false_eq_zero {d : WFBaseData} {p : ℕ} (hp : d.κ p = false) (v : BlockSp (d.κ p)) :
    d.diag p v = 0 := by
  change diagOp (d.κ p) ((d.β p : ℂ) • d.B p) v = 0
  generalize d.κ p = b at hp v ⊢
  subst hp
  rfl

theorem isLowerSet_insert_of_lt_mem {d : WFBaseData} {p : ℕ} {S : Set ℕ}
    (hS : @IsLowerSet ℕ d.ord.toLE S) (hbelow : ∀ q, d.ord.lt q p → q ∈ S) :
    @IsLowerSet ℕ d.ord.toLE (insert p S) := by
  intro a b hba ha
  rcases Set.mem_insert_iff.1 ha with rfl | haS
  · rcases @eq_or_lt_of_le ℕ d.ord _ _ hba with rfl | hlt
    · exact Set.mem_insert b S
    · exact Set.mem_insert_of_mem a (hbelow b hlt)
  · exact Set.mem_insert_of_mem p (hS hba haS)

theorem eq_closedSumSub_insert_of_block_le {d : WFBaseData}
    {p : ℕ} {S : Set ℕ} {M : Submodule ℂ (CountSp d.κ)} (hM_cl : IsClosed (M : Set (CountSp d.κ)))
    (hMI : M ≤ closedSumSub (countBlockSub d.κ) (leSet d p))
    (hinter : M ⊓ closedSumSub (countBlockSub d.κ) (ltSet d p) = closedSumSub (countBlockSub d.κ) S)
    (hpM : countBlockSub d.κ p ≤ M) :
    M = closedSumSub (countBlockSub d.κ) (insert p S) := by
  have hSM : closedSumSub (countBlockSub d.κ) S ≤ M := by rw [← hinter]; exact inf_le_left
  apply le_antisymm
  · intro x hx
    rw [mem_closedSumSub_iff]
    have hx_sub : x - lpIncl d.κ p (x p) ∈ closedSumSub (countBlockSub d.κ) S := by
      rw [← hinter]
      refine Submodule.mem_inf.2 ⟨M.sub_mem hx (hpM (lpIncl_mem_countBlockSub d.κ p (x p))),
        mem_closedSumSub_iff.2 fun q hq => ?_⟩
      change x q - lpIncl d.κ p (x p) q = 0
      by_cases hqp : q = p
      · subst hqp; rw [lpIncl_apply_self, sub_self]
      · have hqle : q ∉ leSet d p := fun hle => by
          rw [leSet_eq_insert_ltSet] at hle; exact hq (hle.resolve_left hqp)
        rw [lpIncl_apply_ne d.κ hqp, mem_closedSumSub_iff.1 (hMI hx) q hqle, sub_zero]
    intro q hq
    have hqp : q ≠ p := fun h => hq (Set.mem_insert_iff.2 (Or.inl h))
    have hqS : q ∉ S := fun h => hq (Set.mem_insert_of_mem p h)
    have h0 := mem_closedSumSub_iff.1 hx_sub q hqS
    change x q - lpIncl d.κ p (x p) q = 0 at h0
    rwa [lpIncl_apply_ne d.κ hqp, sub_zero] at h0
  · refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun q hq => ?_) hM_cl
    rcases Set.mem_insert_iff.1 hq with rfl | hqS
    · exact hpM
    · exact ((le_iSup₂ (f := fun r (_ : r ∈ S) => countBlockSub d.κ r) q hqS).trans
        (Submodule.le_topologicalClosure _)).trans hSM

theorem injective_of_transitive_pos_pow {B : ell2 →L[ℂ] ell2} (htr : IsTransitive B)
    (hne : B ≠ 0) : Function.Injective B := by
  have hker : LinearMap.ker (B : ell2 →ₗ[ℂ] ell2) ∈ Lat B :=
    ⟨B.isClosed_ker, fun x hx => by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
      rw [hx, map_zero]⟩
  rw [htr] at hker
  rcases hker with hbot | htop
  · exact LinearMap.ker_eq_bot.1 hbot
  · exfalso
    apply hne
    refine ContinuousLinearMap.ext fun x => ?_
    have hx : x ∈ LinearMap.ker (B : ell2 →ₗ[ℂ] ell2) := htop ▸ Submodule.mem_top
    exact hx

/-- Abstract graph-exclusion and weak-limit compression step for `[[T_Y, c' ⊗ v^*], [0, A]]`. -/
theorem succ_inf_graph_step (hAp : stmt_wf_Aprime.{0})
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T_Y : K →L[ℂ] K) (c' : K) (B : ell2 →L[ℂ] ell2) (u v : ell2) (β : ℝ)
    (m : ℕ → ℕ) (ψ φ : ℕ → ℕ → ell2)
    (htr : IsTransitive B) (hB1 : ‖B‖ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (htv : TVProps B u m ψ) (hdtv : DualTVProps B v m φ)
    (hdec1 : Tendsto (fun n => ‖T_Y ^ m n‖ / ‖((β : ℂ) • B) ^ m n‖) atTop (𝓝 0))
    (hdec2 : Summable fun a : ℕ => ratioConst ((β : ℂ) • B) m (a + 1) * ‖T_Y ^ a‖)
    (hdec3 : Tendsto (fun n => ∑' a : ℕ, if m n ≤ a + 2 then
      ratioConst ((β : ℂ) • B) m (a + 1) * ‖φ n 1‖ * ‖T_Y ^ a‖ else 0) atTop (𝓝 0))
    (G : Submodule ℂ (WithLp 2 (K × ell2)))
    (hG : G ∈ Lat (blockOp T_Y (rankOneCLM c' v) ((β : ℂ) • B)))
    (hG_inf : G ⊓ firstSummand = ⊥)
    (hG_dense : (G.map (WithLp.sndₗ 2 ℂ K ell2)).topologicalClosure = ⊤) :
    c' = 0 ∧ ∀ h : ell2, (GraphCrit.incl₂ h : WithLp 2 (K × ell2)) ∈ G := by
  let A : ell2 →L[ℂ] ell2 := (β : ℂ) • B
  have hA_pos : ∀ n, 0 < ‖A ^ m n‖ := fun n =>
    norm_smul_pow_pos hβ0 ((htv.2.1.choose_spec.choose_spec.2.2 n).1)
  have hc'_zero : c' = 0 := by
    by_contra hc'ne
    exact hAp T_Y c' B u v β m ψ φ hc'ne htr hB1 hβ0 hβ1 htv hdtv hdec1 hdec2 hdec3
      G hG hG_inf hG_dense
  have hG_inv0 : ∀ pair ∈ G, blockOp T_Y 0 A pair ∈ G := fun pair hpair => by
    have h := hG.2 pair hpair
    have heq : rankOneCLM c' v = 0 := by
      refine ContinuousLinearMap.ext fun z => ?_
      rw [rankOneCLM_apply, hc'_zero, smul_zero, zero_apply]
    rwa [heq] at h
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨Wp, hWpot, -, -, hWp_ker, -, -, -⟩ :=
    ISP.tv_limits B u m ψ β htr hB1 htv hβ0 hβ1 𝒰 h𝒰
  have h0_Wp : ∀ pair ∈ G, WithLp.toLp 2 ((0 : K), Wp 0 pair.snd) ∈ G := fun pair hpair => by
    let g : ℕ → WithLp 2 (K × ell2) := fun n =>
      ((‖A ^ m n‖⁻¹ : ℝ) : ℂ) • ((blockOp T_Y 0 A ^ m n) pair)
    have hgG : ∀ n, g n ∈ G := fun n => G.smul_mem _ (pow_apply_mem _ hG_inv0 (m n) pair hpair)
    have hpow0 : ∀ r : ℕ, (blockOp T_Y 0 A ^ r) pair =
        WithLp.toLp 2 ((T_Y ^ r) pair.fst, (A ^ r) pair.snd) := fun r => by
      induction r with
      | zero => rw [pow_zero, pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self,
          one_apply_eq_self]; exact GraphCrit.ext_fst_snd rfl rfl
      | succ r ih =>
          rw [pow_succ', mul_apply_eq_comp, ih]
          refine GraphCrit.ext_fst_snd ?_ ?_
          · change T_Y ((T_Y ^ r) pair.fst) + (0 : ell2 →L[ℂ] K) ((A ^ r) pair.snd) =
              (T_Y ^ (r + 1)) pair.fst
            rw [zero_apply, add_zero, pow_succ', mul_apply_eq_comp]
          · change A ((A ^ r) pair.snd) = (A ^ (r + 1)) pair.snd
            rw [pow_succ', mul_apply_eq_comp]
    have hgfst : Tendsto (fun n => (g n).fst) (𝒰 : Filter ℕ) (𝓝 (0 : K)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1' : Tendsto (fun n => ‖T_Y ^ m n‖ / ‖A ^ m n‖ * ‖pair.fst‖) (𝒰 : Filter ℕ) (𝓝 0) := by
        simpa only [zero_mul] using (hdec1.mul_const ‖pair.fst‖).mono_left h𝒰
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1'
      change ‖((‖A ^ m n‖⁻¹ : ℝ) : ℂ) • ((blockOp T_Y 0 A ^ m n) pair).fst‖ ≤ _
      rw [hpow0, WithLp.toLp_fst, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (hA_pos n).le), inv_mul_eq_div]
      calc ‖(T_Y ^ m n) pair.fst‖ / ‖A ^ m n‖
          ≤ (‖T_Y ^ m n‖ * ‖pair.fst‖) / ‖A ^ m n‖ :=
            div_le_div_of_nonneg_right ((T_Y ^ m n).le_opNorm _) (hA_pos n).le
        _ = ‖T_Y ^ m n‖ / ‖A ^ m n‖ * ‖pair.fst‖ := by ring
    have hgsnd : ∀ w₂ : ell2,
        Tendsto (fun n => ⟪w₂, (g n).snd⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w₂, Wp 0 pair.snd⟫_ℂ) := fun w₂ => by
      have hconv : Tendsto (fun n => ⟪w₂, (‖A ^ m n‖⁻¹ • A ^ (m n - 0)) pair.snd⟫_ℂ)
          (𝒰 : Filter ℕ) (𝓝 ⟪w₂, Wp 0 pair.snd⟫_ℂ) :=
        ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hWpot 0) pair.snd w₂
      refine hconv.congr fun n => ?_
      change ⟪w₂, ‖A ^ m n‖⁻¹ • (A ^ (m n - 0)) pair.snd⟫_ℂ =
        ⟪w₂, ((‖A ^ m n‖⁻¹ : ℝ) : ℂ) • ((blockOp T_Y 0 A ^ m n) pair).snd⟫_ℂ
      rw [Nat.sub_zero, hpow0, DistG3.real_smul_eq_complex_smul]; rfl
    refine mem_of_weak_tendsto (𝒰 := 𝒰) hG.1 hgG fun w => ?_
    have h1 := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := w.fst)) hgfst
    show Tendsto (fun n => ⟪w.fst, (g n).fst⟫_ℂ + ⟪w.snd, (g n).snd⟫_ℂ) (𝒰 : Filter ℕ)
      (𝓝 (⟪w.fst, (0 : K)⟫_ℂ + ⟪w.snd, Wp 0 pair.snd⟫_ℂ))
    exact h1.add (hgsnd w.snd)
  let L_snd : Submodule ℂ ell2 := G.comap (GraphCrit.incl₂ : ell2 →L[ℂ] WithLp 2 (K × ell2)).toLinearMap
  have hL_lat : L_snd ∈ Lat B := by
    refine ⟨hG.1.preimage GraphCrit.incl₂.continuous, fun h hh => ?_⟩
    have h1 : blockOp T_Y 0 A (GraphCrit.incl₂ h) ∈ G := hG_inv0 _ hh
    have heq : blockOp T_Y 0 A (GraphCrit.incl₂ h) = (β : ℂ) • GraphCrit.incl₂ (B h) := by
      refine GraphCrit.ext_fst_snd ?_ ?_
      · change T_Y 0 + (0 : ell2 →L[ℂ] K) h = (β : ℂ) • (0 : K)
        rw [map_zero, zero_apply, add_zero, smul_zero]
      · change A h = (β : ℂ) • B h; rfl
    rw [heq] at h1
    have h2 := G.smul_mem ((β : ℂ)⁻¹) h1
    rwa [inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hβ0.ne')] at h2
  have hWp_le : ∀ h : ell2, Wp 0 h ∈ L_snd := by
    have hle : G.map (WithLp.sndₗ 2 ℂ K ell2) ≤ L_snd.comap (Wp 0).toLinearMap := by
      rintro h ⟨pair, hpair, rfl⟩
      exact h0_Wp pair hpair
    have hcl := Submodule.topologicalClosure_minimal _ hle (hL_lat.1.preimage (Wp 0).continuous)
    rw [hG_dense] at hcl
    intro h; exact hcl Submodule.mem_top
  have hL_top : L_snd = ⊤ := by
    rw [htr] at hL_lat
    rcases hL_lat with hbot | htop
    · exfalso
      let e0 : ell2 := lp.single 2 (0 : ℕ) (1 : ℂ)
      have he0 : e0 ≠ 0 := fun h => by
        have := congrArg (fun z : ell2 => z 0) h
        rw [lp.single_apply_self] at this; exact one_ne_zero this
      have h0 : Wp 0 e0 = 0 := by have := hWp_le e0; rwa [hbot, Submodule.mem_bot] at this
      have hmem : e0 ∈ LinearMap.ker (Wp 0 : ell2 →ₗ[ℂ] ell2) := h0
      rw [hWp_ker, Submodule.mem_bot] at hmem
      exact he0 hmem
    · exact htop
  refine ⟨hc'_zero, fun h => ?_⟩
  change h ∈ L_snd
  rw [hL_top]
  exact Submodule.mem_top

end SuccHelpers

/-! ### Case A: infinite successor block (`d.κ p = true`) -/

section SuccInf

theorem succ_inf_block (hPath : stmt_wf_path) (hAp : stmt_wf_Aprime.{0}) (hRc : stmt_wf_Rcomp)
    {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hg : WFThmFGood d hB)
    {p : ℕ} (hp : d.κ p = true) {S : Set ℕ} (hS : @IsLowerSet ℕ d.ord.toLE S)
    (hS_sub : S ⊆ ltSet d p) {M : Submodule ℂ (CountSp d.κ)} (hM : M ∈ Lat (d.op hB))
    (hMI : M ≤ closedSumSub (countBlockSub d.κ) (leSet d p))
    (hinter : M ⊓ closedSumSub (countBlockSub d.κ) (ltSet d p) = closedSumSub (countBlockSub d.κ) S)
    (hex : ∃ x ∈ M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ, x p ≠ 0) :
    @IsLowerSet ℕ d.ord.toLE (insert p S) ∧ M = closedSumSub (countBlockSub d.κ) (insert p S) := by
  classical
  set M' : Submodule ℂ (CountSp d.κ) := M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ
  set V : Set ℕ := leSet d p \ S
  set U : Set ℕ := ltSet d p \ S
  have hSM : closedSumSub (countBlockSub d.κ) S ≤ M := by rw [← hinter]; exact inf_le_left
  have hpS : p ∉ S := fun h => @lt_irrefl ℕ d.wo.toPreorder p (hS_sub h)
  have hpV : p ∈ V := ⟨d.wo.le_refl p, hpS⟩
  have hV_conv := isConvex_of_isWoInit_diff d hg.goodBase (isWoInit_leSet d p) hS
  obtain ⟨hM'_cl, hM'_supp, hM'_inv⟩ :=
    comp_inv_of_sub_closedSumSub hg.goodBase (isWoInit_leSet d p) hM hMI hSM
  have hzero_p : ∀ y ∈ M', y p = 0 → y = 0 := fun y hy hyp => by
    have hlt : y ∈ closedSumSub (countBlockSub d.κ) (ltSet d p) := by
      rw [mem_closedSumSub_iff]
      intro q hq
      by_cases hqp : q = p
      · exact hqp ▸ hyp
      · have hqle : q ∉ leSet d p := fun hle => by
          rw [leSet_eq_insert_ltSet] at hle; exact hq (hle.resolve_left hqp)
        exact hM'_supp y hy q fun h => hqle h.1
    have hyS : y ∈ closedSumSub (countBlockSub d.κ) S := by rw [← hinter]; exact ⟨hy.1, hlt⟩
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hyS hy.2)
  -- Step 1: kill all infinite blocks `i ∈ U`.
  have hkill_inf : ∀ i ∈ U, d.κ i = true → ∀ x ∈ M', x i = 0 := by
    intro i
    induction i using hg.goodBase.1.induction with
    | h i ih =>
      intro hiU hi
      have hiV : i ∈ V := ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hiU.1, hiU.2⟩
      have hzero_i : ∀ y ∈ M', (∀ q, d.wo.lt i q → y q = 0) → y = 0 := fun y hy hq =>
        hzero_p y hy (hq p hiU.1)
      have hIH : ∀ i' ∈ V, d.wo.lt i' i → d.κ i' = true → ∀ x ∈ M', x i' = 0 :=
        fun i' hi'V hi'i hi' => ih i' hi'i ⟨@lt_trans ℕ d.wo.toPreorder _ _ _ hi'i hiU.1, hi'V.2⟩ hi'
      exact kill_wfF_infinite_block hPath hRc hg hV_conv hM'_cl hM'_supp hM'_inv hiV hi hzero_i hIH
  -- Step 2: form the closed invariant graph `G ≤ ℓ²(Ξ) ⊕ ℓ²` via `ψ_inv`.
  let Y : Set {q : ℕ // d.κ q = false} := {γ | γ.1 ∈ U}
  let T_Y : lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 →L[ℂ]
      lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 :=
    ell2ProjOn Y ∘L hg.W ∘L ell2ProjOn Y
  let A_p : ell2 →L[ℂ] ell2 := (d.β p : ℂ) • d.B p
  have hinf_p := gb_inf d hg.goodBase p hp
  have htr_p := hinf_p.1
  have hB1_p := hinf_p.2.1
  have htv_p := hinf_p.2.2.2.1
  have hβ0_p : 0 < d.β p := hinf_p.2.2.2.2.1
  have hβ1_p : d.β p ≤ 1 := hinf_p.2.2.2.2.2
  have hdtv_p := hg.hDualTV p hp
  obtain ⟨c_vec, hc_inf, hc_nlt, hc_op, hc_alt⟩ := hg.hInf_xi_rankOne p hp
  let c' : lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 := ell2ProjOn Y (xiToLp d.κ c_vec)
  let ψ_inv : WithLp 2 (lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 × ell2) →L[ℂ] CountSp d.κ :=
    (lpToXi d.κ ∘L ContinuousLinearMap.fst ℂ _ ell2 +
      (lpIncl d.κ p ∘L (toEll2 hp).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        ContinuousLinearMap.snd ℂ _ ell2) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℂ _ ell2).toContinuousLinearMap
  have hψ_apply : ∀ pair : WithLp 2 (lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 × ell2),
      ψ_inv pair = lpToXi d.κ pair.fst + lpIncl d.κ p ((toEll2 hp).symm pair.snd) := fun _ => rfl
  let G : Submodule ℂ (WithLp 2 (lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 × ell2)) :=
    M'.comap ψ_inv.toLinearMap
  have hG_cl : IsClosed (G : Set (WithLp 2 (lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 × ell2))) :=
    hM'_cl.preimage ψ_inv.continuous
  have hG_inf : G ⊓ firstSummand = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun pair hpair => ?_
    have hsnd : pair.snd = 0 := GraphCrit.mem_firstSummand.1 hpair.2
    have hmem : lpToXi d.κ pair.fst ∈ M' := by
      have h1 : ψ_inv pair ∈ M' := hpair.1
      rw [hψ_apply, hsnd, map_zero, map_zero, add_zero] at h1
      exact h1
    have hp0 : lpToXi d.κ pair.fst p = 0 := lpToXi_apply_notMem d.κ pair.fst (by rw [hp]; decide)
    have hfst0 : pair.fst = 0 := by
      rw [← xiToLp_lpToXi d.κ pair.fst, hzero_p _ hmem hp0, map_zero]
    exact GraphCrit.ext_fst_snd hfst0 hsnd
  have hM'_decomp : ∀ x ∈ M', x = lpToXi d.κ (xiToLp d.κ x) + lpIncl d.κ p (x p) := fun x hx => by
    refine lp.ext (funext fun q => ?_)
    change x q = lpToXi d.κ (xiToLp d.κ x) q + lpIncl d.κ p (x p) q
    rw [lpToXi_xiToLp]
    by_cases hqp : q = p
    · subst hqp
      rw [lpIncl_apply_self, lpProjOn_apply_notMem d.κ (show q ∉ {r | d.κ r = false} by
        change d.κ q ≠ false; rw [hp]; decide), zero_add]
    · rw [lpIncl_apply_ne d.κ hqp, add_zero]
      by_cases hκq : d.κ q = false
      · rw [lpProjOn_apply_mem d.κ hκq]
      · rw [lpProjOn_apply_notMem d.κ hκq]
        by_cases hqV : q ∈ V
        · have hqU : q ∈ U := ⟨by
            have hle := hqV.1; rw [leSet_eq_insert_ltSet] at hle; exact hle.resolve_left hqp, hqV.2⟩
          exact hkill_inf q hqU (Bool.eq_true_of_not_eq_false hκq) x hx
        · exact hM'_supp x hx q hqV
  have hM'_xi_Y : ∀ x ∈ M', xiToLp d.κ x ∈ ell2Sub Y := fun x hx =>
    mem_ell2Sub_iff.2 fun γ hγ => by
      rw [xiToLp_apply, blockAsC_eq_toComplex γ.2]
      have hγV : γ.1 ∉ V := fun hV => by
        have hqp : γ.1 ≠ p := fun h => by have := γ.2; rw [h, hp] at this; exact Bool.noConfusion this
        have hle := hV.1; rw [leSet_eq_insert_ltSet] at hle
        exact hγ ⟨hle.resolve_left hqp, hV.2⟩
      rw [hM'_supp x hx γ.1 hγV, map_zero]
  have hG_inv : ∀ pair ∈ G, blockOp T_Y (rankOneCLM c' (hg.vInf p)) A_p pair ∈ G := by
    intro pair hpair
    set x : CountSp d.κ := ψ_inv pair
    have hxM' : x ∈ M' := hpair
    have hxp : x p = (toEll2 hp).symm pair.snd := by
      change lpToXi d.κ pair.fst p + lpIncl d.κ p ((toEll2 hp).symm pair.snd) p = _
      rw [lpToXi_apply_notMem d.κ _ (by rw [hp]; decide), lpIncl_apply_self, zero_add]
    have hx_xi : xiToLp d.κ x = pair.fst := by
      refine lp.ext (funext fun γ => ?_)
      rw [xiToLp_apply, blockAsC_eq_toComplex γ.2]
      change toComplex γ.2 (lpToXi d.κ pair.fst γ.1 + lpIncl d.κ p ((toEll2 hp).symm pair.snd) γ.1) = _
      have hγp : γ.1 ≠ p := fun h => by have := γ.2; rw [h, hp] at this; exact Bool.noConfusion this
      rw [lpIncl_apply_ne d.κ hγp, add_zero, lpToXi_apply_mem d.κ _ γ.2,
        LinearIsometryEquiv.apply_symm_apply]
    have hpfst_Y : pair.fst ∈ ell2Sub Y := hx_xi ▸ hM'_xi_Y x hxM'
    have hTxM' : (lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) x ∈ M' := hM'_inv x hxM'
    have hproj_x : lpProjOn d.κ V x = x :=
      (lpProjOn_eq_self_iff_mem_closedSumSub d.κ V x).2 (mem_closedSumSub_iff.2 (hM'_supp x hxM'))
    have hTx_eq : (lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) x = lpProjOn d.κ V (d.op hB x) := by
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V x)) = _; rw [hproj_x]
    have hTx_p : lpProjOn d.κ V (d.op hB x) p = (toEll2 hp).symm (A_p pair.snd) := by
      rw [lpProjOn_apply_mem d.κ hpV, op_coord_max hg (fun q hq =>
        hM'_supp x hxM' q fun hqV => @lt_irrefl ℕ d.wo.toPreorder p
          (@lt_of_lt_of_le ℕ d.wo.toPreorder _ _ _ hq hqV.1))]
      apply (toEll2 hp).injective
      rw [diag_eq_smul_B hp, hxp, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply]
    have hTx_xi : xiToLp d.κ (lpProjOn d.κ V (d.op hB x)) =
        T_Y pair.fst + rankOneCLM c' (hg.vInf p) pair.snd := by
      have hx_add : d.op hB x = d.op hB (lpToXi d.κ pair.fst) +
          d.op hB (lpIncl d.κ p ((toEll2 hp).symm pair.snd)) := map_add (d.op hB) _ _
      have h1 : xiToLp d.κ (lpProjOn d.κ V (d.op hB (lpToXi d.κ pair.fst))) = T_Y pair.fst := by
        refine lp.ext (funext fun γ => ?_)
        rw [xiToLp_apply, blockAsC_eq_toComplex γ.2]
        change toComplex γ.2 (lpProjOn d.κ V (d.op hB (lpToXi d.κ pair.fst)) γ.1) =
          ell2ProjOn Y (hg.W (ell2ProjOn Y pair.fst)) γ
        rw [ell2ProjOn_eq_self_of_mem hpfst_Y, ← hg.hW_conj pair.fst]
        have hγp : γ.1 ≠ p := fun h => by have := γ.2; rw [h, hp] at this; exact Bool.noConfusion this
        by_cases hγY : γ ∈ Y
        · have hγV : γ.1 ∈ V := ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hγY.1, hγY.2⟩
          rw [lpProjOn_apply_mem d.κ hγV, ell2ProjOn_apply_mem hγY, xiToLp_apply,
            blockAsC_eq_toComplex γ.2]
        · have hγV : γ.1 ∉ V := fun hV => by
            have hle := hV.1; rw [leSet_eq_insert_ltSet] at hle; exact hγY ⟨hle.resolve_left hγp, hV.2⟩
          rw [lpProjOn_apply_notMem d.κ hγV, map_zero, ell2ProjOn_apply_notMem hγY]
      have h2 : xiToLp d.κ (lpProjOn d.κ V (d.op hB (lpIncl d.κ p ((toEll2 hp).symm pair.snd)))) =
          rankOneCLM c' (hg.vInf p) pair.snd := by
        refine lp.ext (funext fun γ => ?_)
        rw [xiToLp_apply, blockAsC_eq_toComplex γ.2, rankOneCLM_apply]
        have hγp : γ.1 ≠ p := fun h => by have := γ.2; rw [h, hp] at this; exact Bool.noConfusion this
        by_cases hγY : γ ∈ Y
        · have hγV : γ.1 ∈ V := ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hγY.1, hγY.2⟩
          rw [lpProjOn_apply_mem d.κ hγV]
          have h3 := congrArg (fun z : CountSp d.κ => z γ.1) (hc_op pair.snd)
          rw [lpProjOn_apply_mem d.κ γ.2] at h3
          rw [h3]
          change toComplex γ.2 (⟪hg.vInf p, pair.snd⟫_ℂ • c_vec γ.1) =
            ⟪hg.vInf p, pair.snd⟫_ℂ * ell2ProjOn Y (xiToLp d.κ c_vec) γ
          rw [map_smul, smul_eq_mul, ell2ProjOn_apply_mem hγY, xiToLp_apply,
            blockAsC_eq_toComplex γ.2]
        · have hγV : γ.1 ∉ V := fun hV => by
            have hle := hV.1; rw [leSet_eq_insert_ltSet] at hle; exact hγY ⟨hle.resolve_left hγp, hV.2⟩
          rw [lpProjOn_apply_notMem d.κ hγV, map_zero]
          change 0 = ⟪hg.vInf p, pair.snd⟫_ℂ * ell2ProjOn Y (xiToLp d.κ c_vec) γ
          rw [ell2ProjOn_apply_notMem hγY, mul_zero]
      rw [hx_add, map_add, map_add, h1, h2]
    change ψ_inv (blockOp T_Y (rankOneCLM c' (hg.vInf p)) A_p pair) ∈ M'
    rw [hψ_apply, GraphCrit.blockOp_fst, GraphCrit.blockOp_snd, ← hTx_xi, ← hTx_p,
      ← hM'_decomp _ (hTx_eq ▸ hTxM')]
    exact hTx_eq ▸ hTxM'
  -- Density of `G.map snd` in `ell2`.
  have hG_dense : (G.map (WithLp.sndₗ 2 ℂ _ ell2)).topologicalClosure = ⊤ := by
    have hlat : (G.map (WithLp.sndₗ 2 ℂ _ ell2)).topologicalClosure ∈ Lat (d.B p) := by
      refine GraphCrit.topologicalClosure_mem_Lat fun h hh => ?_
      obtain ⟨pair, hpair, rfl⟩ := Submodule.mem_map.1 hh
      have h1 : A_p pair.snd ∈ G.map (WithLp.sndₗ 2 ℂ _ ell2) :=
        ⟨blockOp T_Y (rankOneCLM c' (hg.vInf p)) A_p pair, hG_inv pair hpair, rfl⟩
      have h2 := (G.map (WithLp.sndₗ 2 ℂ _ ell2)).smul_mem (((d.β p : ℂ)⁻¹)) h1
      change ((d.β p : ℂ)⁻¹) • ((d.β p : ℂ) • d.B p pair.snd) ∈ _ at h2
      rwa [inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hβ0_p.ne')] at h2
    rw [htr_p] at hlat
    rcases hlat with hbot | htop
    · exfalso
      obtain ⟨x₀, hx₀M', hx₀p⟩ := hex
      have hpair : WithLp.toLp 2 (xiToLp d.κ x₀, toEll2 hp (x₀ p)) ∈ G := by
        change ψ_inv (WithLp.toLp 2 (xiToLp d.κ x₀, toEll2 hp (x₀ p))) ∈ M'
        rw [hψ_apply, WithLp.toLp_fst, WithLp.toLp_snd, LinearIsometryEquiv.symm_apply_apply,
          ← hM'_decomp x₀ hx₀M']
        exact hx₀M'
      have hmem : toEll2 hp (x₀ p) ∈ (G.map (WithLp.sndₗ 2 ℂ _ ell2)).topologicalClosure :=
        Submodule.le_topologicalClosure _ ⟨_, hpair, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hx₀p ((toEll2 hp).map_eq_zero_iff.1 hmem)
    · exact htop
  -- Decay bounds for `T_Y` (via interval norm bound on `Y`).
  have hY_int : ∀ a b c, a ∈ Y → c ∈ Y → d.ord.le a.1 b.1 → d.ord.le b.1 c.1 → b ∈ Y :=
    fun a b c ha hc hab hbc =>
      isConvex_of_isWoInit_diff d hg.goodBase (isWoInit_ltSet d p) hS a.1 b.1 c.1 ha hc hab hbc
  have hTY_pow_le : ∀ b, 1 ≤ b → ‖T_Y ^ b‖ ≤ ‖hg.W ^ b‖ := fun b hb => hg.hW_int_norm Y hY_int b hb
  have hA_pos : ∀ n, 0 < ‖A_p ^ d.m p n‖ := fun n =>
    norm_smul_pow_pos hβ0_p ((htv_p.2.1.choose_spec.choose_spec.2.2 n).1)
  have hdec1 : Tendsto (fun n => ‖T_Y ^ d.m p n‖ / ‖A_p ^ d.m p n‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (norm_nonneg _) (norm_nonneg _))
      ?_ (tendsto_inv_two_pow.comp htv_p.1)
    filter_upwards [htv_p.1.eventually_ge_atTop (p + 1)] with n hmn
    have h1 := (hTY_pow_le (d.m p n) (by omega)).trans (hg.hW_decay_R p hp (d.m p n) hmn).1
    rw [div_le_iff₀ (hA_pos n)]
    exact h1.trans (le_of_eq (by rw [inv_pow]; rfl))
  have hdec2 : Summable fun a : ℕ => ratioConst A_p (d.m p) (a + 1) * ‖T_Y ^ a‖ := by
    rw [← summable_nat_add_iff (p + 1)]
    refine Summable.of_nonneg_of_le (fun a => mul_nonneg
      (ratioConst_nonneg_wf d hg.goodBase hp _) (norm_nonneg _)) (fun a => ?_)
      ((summable_nat_add_iff (p + 1)).2 summable_inv_two_pow)
    have h1 := hTY_pow_le (a + (p + 1)) (by omega)
    have h2 := (hg.hW_decay_R p hp (a + (p + 1)) (by omega)).2
    have hCr := ratioConst_le_barRatioConst A_p (d.m p)
      (show a + (p + 1) + 1 ≤ 2 * (a + (p + 1)) + 2 by omega)
    calc ratioConst A_p (d.m p) (a + (p + 1) + 1) * ‖T_Y ^ (a + (p + 1))‖
        ≤ barRatioConst A_p (d.m p) (2 * (a + (p + 1)) + 2) * ‖hg.W ^ (a + (p + 1))‖ :=
          mul_le_mul hCr h1 (norm_nonneg _) (barRatioConst_nonneg_wf d hg.goodBase hp _)
      _ = ‖hg.W ^ (a + (p + 1))‖ * barRatioConst A_p (d.m p) (2 * (a + (p + 1)) + 2) := mul_comm _ _
      _ ≤ ((2 : ℝ)⁻¹) ^ (a + (p + 1)) := h2
      _ = (2 ^ (a + (p + 1)) : ℝ)⁻¹ := inv_pow 2 _
  have hdec3 : Tendsto (fun n => ∑' a : ℕ, if d.m p n ≤ a + 2 then
      ratioConst A_p (d.m p) (a + 1) * ‖hg.φ p n 1‖ * ‖T_Y ^ a‖ else 0) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => tsum_nonneg fun a => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (ratioConst_nonneg_wf d hg.goodBase hp _) (norm_nonneg _))
          (norm_nonneg _)
      · exact le_rfl) ?_ (hg.hW_decay_Aprime p hp)
    filter_upwards [htv_p.1.eventually_ge_atTop 3] with n hmn
    have hsumW : Summable fun a : ℕ => if d.m p n ≤ a + 2 then
        ratioConst A_p (d.m p) (a + 1) * ‖hg.φ p n 1‖ * ‖hg.W ^ a‖ else 0 := by
      have hsum2W : Summable fun a : ℕ => ratioConst A_p (d.m p) (a + 1) * ‖hg.W ^ a‖ := by
        rw [← summable_nat_add_iff (p + 1)]
        refine Summable.of_nonneg_of_le (fun a => mul_nonneg
          (ratioConst_nonneg_wf d hg.goodBase hp _) (norm_nonneg _)) (fun a => ?_)
          ((summable_nat_add_iff (p + 1)).2 summable_inv_two_pow)
        have hCr := ratioConst_le_barRatioConst A_p (d.m p)
          (show a + (p + 1) + 1 ≤ 2 * (a + (p + 1)) + 2 by omega)
        calc ratioConst A_p (d.m p) (a + (p + 1) + 1) * ‖hg.W ^ (a + (p + 1))‖
            ≤ ‖hg.W ^ (a + (p + 1))‖ * barRatioConst A_p (d.m p) (2 * (a + (p + 1)) + 2) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hCr (norm_nonneg _)
          _ ≤ ((2 : ℝ)⁻¹) ^ (a + (p + 1)) := (hg.hW_decay_R p hp (a + (p + 1)) (by omega)).2
          _ = (2 ^ (a + (p + 1)) : ℝ)⁻¹ := inv_pow 2 _
      refine Summable.of_nonneg_of_le (fun a => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (ratioConst_nonneg_wf d hg.goodBase hp _) (norm_nonneg _))
            (norm_nonneg _)
        · exact le_rfl) (fun a => by
        split_ifs
        · exact le_of_eq (by ring)
        · exact mul_nonneg (mul_nonneg (ratioConst_nonneg_wf d hg.goodBase hp _) (norm_nonneg _))
            (norm_nonneg _)) (hsum2W.mul_right ‖hg.φ p n 1‖)
    have hpt : ∀ a : ℕ, (if d.m p n ≤ a + 2 then
        ratioConst A_p (d.m p) (a + 1) * ‖hg.φ p n 1‖ * ‖T_Y ^ a‖ else 0) ≤
        if d.m p n ≤ a + 2 then
          ratioConst A_p (d.m p) (a + 1) * ‖hg.φ p n 1‖ * ‖hg.W ^ a‖ else 0 := fun a => by
      split_ifs with hma
      · exact mul_le_mul_of_nonneg_left (hTY_pow_le a (by omega))
          (mul_nonneg (ratioConst_nonneg_wf d hg.goodBase hp _) (norm_nonneg _))
      · exact le_rfl
    refine Summable.tsum_le_tsum hpt (Summable.of_nonneg_of_le (fun a => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (ratioConst_nonneg_wf d hg.goodBase hp _) (norm_nonneg _))
          (norm_nonneg _)
      · exact le_rfl) hpt hsumW) hsumW
  -- Apply abstract graph exclusion + weak-limit compression.
  obtain ⟨hc'_zero, hincl₂⟩ :=
    succ_inf_graph_step hAp T_Y c' (d.B p) (d.u p) (hg.vInf p) (d.β p) (d.m p) (d.ψ p) (hg.φ p)
      htr_p hB1_p hβ0_p hβ1_p htv_p hdtv_p hdec1 hdec2 hdec3 G ⟨hG_cl, hG_inv⟩ hG_inf hG_dense
  have hpM : countBlockSub d.κ p ≤ M := by
    rintro x ⟨v, rfl⟩
    have h2 : ψ_inv (GraphCrit.incl₂ (toEll2 hp v)) ∈ M' := hincl₂ (toEll2 hp v)
    rw [hψ_apply] at h2
    change lpToXi d.κ 0 + lpIncl d.κ p ((toEll2 hp).symm (toEll2 hp v)) ∈ M' at h2
    rw [map_zero, zero_add, LinearIsometryEquiv.symm_apply_apply] at h2
    exact h2.1
  -- Deduce `∀ q, d.ord.lt q p → q ∈ S`.
  have hbelow_inf : ∀ r, d.ord.lt r p → d.κ r = true → r ∈ S := by
    intro r hrp hκr
    by_contra hrS
    apply hg.hInf_inf_ne r p hrp hκr hp
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : d.op hB (lpIncl d.κ p v) - lpIncl d.κ p (d.diag p v) ∈
        closedSumSub (countBlockSub d.κ) S := by
      rw [← hinter]
      refine Submodule.mem_inf.2 ⟨M.sub_mem (hM.2 _ (hpM (lpIncl_mem_countBlockSub d.κ p v)))
        (hpM (lpIncl_mem_countBlockSub d.κ p _)), mem_closedSumSub_iff.2 fun q hq => ?_⟩
      change d.op hB (lpIncl d.κ p v) q - lpIncl d.κ p (d.diag p v) q = 0
      by_cases hqp : q = p
      · subst hqp
        rw [lpIncl_apply_self, op_coord_max hg (fun s hs =>
          lpIncl_apply_ne d.κ (fun h => by subst h; exact @lt_irrefl ℕ d.wo.toPreorder _ hs) v),
          lpIncl_apply_self, sub_self]
      · rw [lpIncl_apply_ne d.κ hqp, sub_zero, wf_op_lpIncl_of_ne d hB hg.goodBase hqp]
        rw [ite_eq_right fun hlt => hq (gb_lt d hg.goodBase q p hlt)]
    have h0 := mem_closedSumSub_iff.1 h1 r hrS
    have hrp_ne : r ≠ p := fun h => @lt_irrefl ℕ d.ord.toPreorder p (h ▸ hrp)
    change d.op hB (lpIncl d.κ p v) r - lpIncl d.κ p (d.diag p v) r = 0 at h0
    rw [lpIncl_apply_ne d.κ hrp_ne, sub_zero, wf_op_lpIncl_of_ne d hB hg.goodBase hrp_ne,
      ite_eq_left hrp] at h0
    exact h0
  have hbelow : ∀ q, d.ord.lt q p → q ∈ S := by
    intro q hqp
    cases hκq : d.κ q
    · rcases hc_alt with hall | hall
      · obtain ⟨r, hrp, hκr, hqr⟩ := hall q hκq hqp
        exact hS hqr (hbelow_inf r hrp hκr)
      · by_contra hqS
        have hqY : (⟨q, hκq⟩ : {r // d.κ r = false}) ∈ Y := ⟨gb_lt d hg.goodBase q p hqp, hqS⟩
        have h0 : c' ⟨q, hκq⟩ = 0 := by rw [hc'_zero]; rfl
        change ell2ProjOn Y (xiToLp d.κ c_vec) ⟨q, hκq⟩ = 0 at h0
        rw [ell2ProjOn_apply_mem hqY, xiToLp_apply, blockAsC_eq_toComplex hκq] at h0
        exact hall q hκq hqp ((toComplex hκq).map_eq_zero_iff.1 h0)
    · exact hbelow_inf q hqp hκq
  exact ⟨isLowerSet_insert_of_lt_mem hS hbelow,
    eq_closedSumSub_insert_of_block_le hM.1 hMI hinter hpM⟩

end SuccInf

end WFThmFProof

end ISP
