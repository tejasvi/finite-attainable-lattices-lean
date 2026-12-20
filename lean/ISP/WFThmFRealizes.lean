import ISP.WFThmFSucc
import ISP.WFThmFLift
import ISP.AddTopAux

/-!
# Limit step, transfinite induction, and Theorem 11.7 (Theorem F)

Completes the transfinite induction on `d.wo`-initial segments (`realizesOn_of_forall_leSet` and
`wfF_realizes`), derives quasinilpotent realization for arbitrary countable well-founded posets
(`thm_wfiff_wf_suff_of`), and proves `ISP.thm_wfiff_of` (Theorem 11.7 / Theorem F) relative to
`stmt_runblock` and the modular interface premises.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFThmFProof

open CountOp DistG57 CountReal WFFinProof

/-! ### Limit step and global realization for `WFBaseData` -/

/-- Limit / union step: if `RealizesOn d hB (leSet d p)` holds for every `p ∈ I` in a
`d.wo`-initial segment `I`, then `RealizesOn d hB I`. -/
theorem realizesOn_of_forall_leSet (hPath : stmt_wf_path) (hRc : stmt_wf_Rcomp)
    {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hg : WFThmFGood d hB)
    {I : Set ℕ} (hI : IsWoInit d I) (hprev : ∀ p ∈ I, RealizesOn d hB (leSet d p)) :
    RealizesOn d hB I := by
  classical
  intro M hM hMI
  have hEx : ∀ p, p ∈ I → ∃ S : Set ℕ, @IsLowerSet ℕ d.ord.toLE S ∧ S ⊆ leSet d p ∧
      M ⊓ closedSumSub (countBlockSub d.κ) (leSet d p) = closedSumSub (countBlockSub d.κ) S := by
    intro p hp
    have hlat : M ⊓ closedSumSub (countBlockSub d.κ) (leSet d p) ∈ Lat (d.op hB) :=
      ⟨hM.1.inter (isClosed_closedSumSub d.κ _), fun x hx =>
        ⟨hM.2 x hx.1, wf_op_mem_closedSumSub_of_isLowerSet d hB hg.goodBase
          (isLowerSet_of_isWoInit d hg.goodBase (isWoInit_leSet d p)) hx.2⟩⟩
    exact hprev p hp _ hlat inf_le_right
  let S : ℕ → Set ℕ := fun p => if hp : p ∈ I then (hEx p hp).choose else ∅
  have hS_low : ∀ p (hp : p ∈ I), @IsLowerSet ℕ d.ord.toLE (S p) := fun p hp => by
    simp only [S, dite_eq_left hp]; exact (hEx p hp).choose_spec.1
  have hS_sub : ∀ p (hp : p ∈ I), S p ⊆ leSet d p := fun p hp => by
    simp only [S, dite_eq_left hp]; exact (hEx p hp).choose_spec.2.1
  have hS_eq : ∀ p (hp : p ∈ I),
      M ⊓ closedSumSub (countBlockSub d.κ) (leSet d p) = closedSumSub (countBlockSub d.κ) (S p) :=
    fun p hp => by simp only [S, dite_eq_left hp]; exact (hEx p hp).choose_spec.2.2
  set S_tot : Set ℕ := ⋃ p ∈ I, S p
  have hStot_low : @IsLowerSet ℕ d.ord.toLE S_tot := fun a b hba ha => by
    rcases Set.mem_iUnion₂.1 ha with ⟨p, hp, hap⟩
    exact Set.mem_iUnion₂.2 ⟨p, hp, hS_low p hp hba hap⟩
  have hStot_sub : S_tot ⊆ I := fun q hq => by
    rcases Set.mem_iUnion₂.1 hq with ⟨p, hp, hqp⟩
    rcases @eq_or_lt_of_le ℕ d.wo.toPartialOrder _ _ (hS_sub p hp hqp) with rfl | hlt
    · exact hp
    · exact hI q p hp hlt
  have hStot_le : closedSumSub (countBlockSub d.κ) S_tot ≤ M := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun q hq => ?_) hM.1
    rcases Set.mem_iUnion₂.1 hq with ⟨p, hp, hqp⟩
    have hle : closedSumSub (countBlockSub d.κ) (S p) ≤ M := by
      rw [← hS_eq p hp]; exact inf_le_left
    exact ((le_iSup₂ (f := fun r (_ : r ∈ S p) => countBlockSub d.κ r) q hqp).trans
      (Submodule.le_topologicalClosure _)).trans hle
  set M' : Submodule ℂ (CountSp d.κ) := M ⊓ (closedSumSub (countBlockSub d.κ) S_tot)ᗮ
  set V : Set ℕ := I \ S_tot
  obtain ⟨hM'_cl, hM'_supp, hM'_inv⟩ := comp_inv_of_sub_closedSumSub hg.goodBase hI hM hMI hStot_le
  have hV_conv := isConvex_of_isWoInit_diff d hg.goodBase hI hStot_low
  have hzero_at : ∀ p ∈ I, ∀ y ∈ M', (∀ q, d.wo.lt p q → y q = 0) → y = 0 := by
    intro p hp y hyM' hy
    have hyle : y ∈ closedSumSub (countBlockSub d.κ) (leSet d p) :=
      mem_closedSumSub_iff.2 fun q hq => hy q (@lt_of_not_ge ℕ d.wo _ _ hq)
    have hySp : y ∈ closedSumSub (countBlockSub d.κ) (S p) := by
      rw [← hS_eq p hp]; exact ⟨hyM'.1, hyle⟩
    have hyStot : y ∈ closedSumSub (countBlockSub d.κ) S_tot :=
      mem_closedSumSub_iff.2 fun q hq =>
        mem_closedSumSub_iff.1 hySp q fun h => hq (Set.mem_iUnion₂.2 ⟨p, hp, h⟩)
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hyStot hyM'.2)
  -- Kill all infinite blocks in `V` by well-founded induction on `d.wo`.
  have hkill_inf : ∀ i ∈ V, d.κ i = true → ∀ x ∈ M', x i = 0 := by
    intro i
    induction i using hg.goodBase.1.induction with
    | h i ih =>
      intro hiV hi
      exact kill_wfF_infinite_block hPath hRc hg hV_conv hM'_cl hM'_supp hM'_inv hiV hi
        (hzero_at i hiV.1) (fun i' hi'V hi'i hi' => ih i' hi'i hi'V hi')
  -- Eliminate all remaining `1`-dimensional coordinates in `V` via `runblock_interval_min`.
  have hM'_bot : M' = ⊥ := by
    by_contra hM'_ne
    have hM'_eq_lp : ∀ x ∈ M', x = lpToXi d.κ (xiToLp d.κ x) := fun x hx => by
      refine lp.ext (funext fun q => ?_)
      rw [lpToXi_xiToLp]
      by_cases hκq : d.κ q = false
      · exact (lpProjOn_apply_mem d.κ hκq x).symm
      · rw [lpProjOn_apply_notMem d.κ hκq]
        by_cases hqV : q ∈ V
        · exact hkill_inf q hqV (Bool.eq_true_of_not_eq_false hκq) x hx
        · exact hM'_supp x hx q hqV
    let instXi : LinearOrder {q : ℕ // d.κ q = false} := xiLinearOrder d.ord d.κ hg.hchain
    have hα_wf : WellFounded instXi.lt :=
      xiLinearOrder_wf d.ord d.κ hg.hchain
        (Subrelation.wf (fun h => gb_lt d hg.goodBase _ _ h) hg.goodBase.1)
    set Y : Set {q : ℕ // d.κ q = false} := {γ | γ.1 ∈ V}
    have hY_int : ∀ a b c : {q : ℕ // d.κ q = false},
        a ∈ Y → c ∈ Y → instXi.le a b → instXi.le b c → b ∈ Y :=
      fun a b c ha hc hab hbc => hV_conv a.1 b.1 c.1 ha hc hab hbc
    let N : Submodule ℂ (lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2) :=
      M'.comap (lpToXi d.κ).toLinearMap
    have hN_cl : IsClosed (N : Set (lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2)) :=
      hM'_cl.preimage (lpToXi d.κ).continuous
    have hN_sub : N ≤ ell2Sub Y := fun y hy => mem_ell2Sub_iff.2 fun γ hγ => by
      have h0 : lpToXi d.κ y γ.1 = 0 := hM'_supp _ hy γ.1 hγ
      rw [lpToXi_apply_mem d.κ y γ.2] at h0
      exact (toComplex γ.2).symm.map_eq_zero_iff.1 h0
    have hN_ne : N ≠ ⊥ := by
      intro hNbot
      apply hM'_ne
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      have hmem : xiToLp d.κ x ∈ N := by
        change lpToXi d.κ (xiToLp d.κ x) ∈ M'
        rwa [← hM'_eq_lp x hx]
      rw [hNbot, Submodule.mem_bot] at hmem
      rw [hM'_eq_lp x hx, hmem, map_zero]
    have hYne : Y.Nonempty := by
      by_contra hYemp
      rw [Set.not_nonempty_iff_eq_empty] at hYemp
      apply hN_ne
      refine (Submodule.eq_bot_iff _).2 fun y hy => lp.ext (funext fun γ => ?_)
      exact mem_ell2Sub_iff.1 (hN_sub hy) γ (by rw [hYemp]; exact Set.notMem_empty γ)
    have hN_inv : ∀ y ∈ N, (ell2ProjOn Y ∘L hg.W ∘L ell2ProjOn Y) y ∈ N := fun y hy => by
      have hxM' : lpToXi d.κ y ∈ M' := hy
      have hproj : lpProjOn d.κ V (lpToXi d.κ y) = lpToXi d.κ y :=
        (lpProjOn_eq_self_iff_mem_closedSumSub d.κ V _).2 (mem_closedSumSub_iff.2 (hM'_supp _ hxM'))
      have hTxM' : lpProjOn d.κ V (d.op hB (lpToXi d.κ y)) ∈ M' := by
        have := hM'_inv _ hxM'
        change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V (lpToXi d.κ y))) ∈ M' at this
        rwa [hproj] at this
      have heq : (ell2ProjOn Y ∘L hg.W ∘L ell2ProjOn Y) y =
          xiToLp d.κ (lpProjOn d.κ V (d.op hB (lpToXi d.κ y))) := by
        change ell2ProjOn Y (hg.W (ell2ProjOn Y y)) = _
        rw [ell2ProjOn_eq_self_of_mem (hN_sub hy), ← hg.hW_conj y]
        refine lp.ext (funext fun γ => ?_)
        by_cases hγ : γ ∈ Y
        · rw [ell2ProjOn_apply_mem hγ, xiToLp_apply, xiToLp_apply,
            blockAsC_eq_toComplex γ.2, blockAsC_eq_toComplex γ.2, lpProjOn_apply_mem d.κ hγ]
        · rw [ell2ProjOn_apply_notMem hγ, xiToLp_apply, blockAsC_eq_toComplex γ.2,
            lpProjOn_apply_notMem d.κ hγ, map_zero]
      change lpToXi d.κ ((ell2ProjOn Y ∘L hg.W ∘L ell2ProjOn Y) y) ∈ M'
      rw [heq, ← hM'_eq_lp _ hTxM']
      exact hTxM'
    have hmin_mem := @runblock_interval_min _ instXi hα_wf hg.W hg.hW2 Y hY_int hYne N
      hN_cl hN_sub hN_ne hN_inv
    set γ₀ := hα_wf.min Y hYne
    have hγ₀Y : γ₀ ∈ Y := hα_wf.min_mem Y hYne
    have hz0 : lpToXi d.κ (eAlpha γ₀) = 0 := hzero_at γ₀.1 hγ₀Y.1 _ hmin_mem fun q hq => by
      by_cases hκq : d.κ q = false
      · rw [lpToXi_apply_mem d.κ _ hκq]
        have hne : (⟨q, hκq⟩ : {r // d.κ r = false}) ≠ γ₀ := fun h =>
          @lt_irrefl ℕ d.wo.toPreorder q (by
            have hval : q = γ₀.1 := congrArg Subtype.val h; rw [← hval] at hq; exact hq)
        rw [eAlpha_apply_ne hne, map_zero]
      · exact lpToXi_apply_notMem d.κ _ hκq
    have h1 := congrArg (fun x : CountSp d.κ => x γ₀.1) hz0
    rw [lpToXi_apply_mem d.κ _ γ₀.2, eAlpha_apply_self] at h1
    exact one_ne_zero ((toComplex γ₀.2).symm.map_eq_zero_iff.1 h1)
  have : CompleteSpace ↥(closedSumSub (countBlockSub d.κ) S_tot) :=
    (isClosed_closedSumSub d.κ S_tot).completeSpace_coe
  have hdec : closedSumSub (countBlockSub d.κ) S_tot ⊔ M' = M := by
    rw [show M' = (closedSumSub (countBlockSub d.κ) S_tot)ᗮ ⊓ M from inf_comm _ _]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hStot_le
  rw [hM'_bot, sup_bot_eq] at hdec
  exact ⟨S_tot, hStot_low, hStot_sub, hdec.symm⟩

/-- Transfinite induction on `d.wo` yields `RealizesCountable (d.op hB) (countBlockSub d.κ)`. -/
theorem wfF_realizes (hPath : stmt_wf_path) (hAp : stmt_wf_Aprime.{0}) (hRc : stmt_wf_Rcomp)
    {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hg : WFThmFGood d hB) :
    @RealizesCountable _ ℕ _ _ d.ord (d.op hB) (countBlockSub d.κ) := by
  have hall : ∀ p : ℕ, RealizesOn d hB (leSet d p) := by
    intro p
    induction p using hg.goodBase.1.induction with
    | h p ih =>
      exact realizesOn_leSet_of_ltSet hPath hAp hRc hg
        (realizesOn_of_forall_leSet hPath hRc hg (isWoInit_ltSet d p) ih)
  have huniv : RealizesOn d hB Set.univ :=
    realizesOn_of_forall_leSet hPath hRc hg (isWoInit_univ d) fun p _ => hall p
  refine ⟨countBlockSub_ne_bot d.κ, isClosed_countBlockSub d.κ,
    pairwise_orthogonal_countBlockSub d.κ, iSup_countBlockSub_closure d.κ, ?_⟩
  ext M
  constructor
  · intro hM
    have hle : M ≤ closedSumSub (countBlockSub d.κ) Set.univ :=
      fun x _ => mem_closedSumSub_iff.2 fun q hq => (hq (Set.mem_univ q)).elim
    obtain ⟨S, hS, -, hMeq⟩ := huniv M hM hle
    exact ⟨S, hS, hMeq⟩
  · rintro ⟨S, hS, rfl⟩
    exact wf_closedSumSub_mem_Lat_op d hB hg.goodBase hS

/-! ### Order-isomorphism transport, adjoint quasinilpotence, and well-founded sufficiency -/

theorem realizesCountable_of_orderIso {H P Q : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [PartialOrder P] [PartialOrder Q] (e : P ≃o Q)
    {T : H →L[ℂ] H} {K : Q → Submodule ℂ H} (hR : RealizesCountable T K) :
    RealizesCountable T (fun p => K (e p)) := by
  obtain ⟨hne, hcl, horth, htop, hlat⟩ := hR
  have hcl_img : ∀ S : Set P, closedSumSub (fun p => K (e p)) S = closedSumSub K (e '' S) :=
    fun S => by
      dsimp only [closedSumSub]
      congr 1
      apply le_antisymm
      · refine iSup₂_le fun p hp => ?_
        exact le_iSup₂ (f := fun q (_ : q ∈ e '' S) => K q) (e p) ⟨p, hp, rfl⟩
      · refine iSup₂_le fun q hq => ?_
        rcases hq with ⟨p, hp, rfl⟩
        exact le_iSup₂ (f := fun r (_ : r ∈ S) => K (e r)) p hp
  refine ⟨fun p => hne (e p), fun p => hcl (e p), fun p₁ p₂ hp => horth (e.injective.ne hp), ?_, ?_⟩
  · have hsup : (⨆ p, K (e p)) = ⨆ q, K q :=
      le_antisymm (iSup_le fun p => le_iSup K (e p))
        (iSup_le fun q => e.apply_symm_apply q ▸ le_iSup (fun p => K (e p)) (e.symm q))
    rw [hsup, htop]
  · rw [hlat]
    ext M
    constructor
    · rintro ⟨T₀, hT₀, rfl⟩
      refine ⟨e ⁻¹' T₀, fun a b hba ha => hT₀ (e.monotone hba) ha, ?_⟩
      rw [hcl_img, Set.image_preimage_eq _ e.surjective]
    · rintro ⟨S, hS, rfl⟩
      refine ⟨e '' S, fun a b hba ha => ?_, hcl_img S⟩
      rcases ha with ⟨p, hp, rfl⟩
      refine ⟨e.symm b, hS ?_ hp, e.apply_symm_apply b⟩
      exact (e.le_iff_le).1 (by rwa [e.apply_symm_apply])

theorem spectralRadius_adjoint_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : spectralRadius ℂ T = 0) :
    spectralRadius ℂ (ContinuousLinearMap.adjoint T) = 0 := by
  refine AddTopAux.spectralRadius_eq_zero_of_forall _ fun ε hε => ?_
  obtain ⟨m, hm1, hm2⟩ :=
    ((AddTopAux.norm_pow_le_of_spectralRadius T hT hε).and (eventually_ge_atTop 1)).exists
  refine ⟨m - 1, ?_⟩
  have hm : m - 1 + 1 = m := Nat.sub_add_cancel hm2
  rw [hm, AddTopAux.norm_adjoint_pow]
  exact hm1

/-- Sufficiency for every countable well-founded poset `P` (producing `RealizesCountable` on `ell2`). -/
theorem thm_wfiff_wf_suff_of (hRun : stmt_runblock) (hDualSup : stmt_tv_dual_supply)
    (hFin : stmt_thm_wellfounded_fin) (hQn : stmt_wf_qn) (hPath : stmt_wf_path)
    (hAp : stmt_wf_Aprime.{0}) (hRc : stmt_wf_Rcomp) (hTrans : stmt_count_transport)
    (P : Type) [PartialOrder P] [Countable P] (δ : P → ℕ∞)
    (hwf : WellFounded ((· < ·) : P → P → Prop))
    (hδ : ∀ p, δ p = 1 ∨ δ p = ⊤)
    (hchain : ∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p)
    (hinf : Infinite P ∨ ∃ p, δ p = ⊤) :
    ∃ (T : ell2 →L[ℂ] ell2) (K : P → Submodule ℂ ell2),
      spectralRadius ℂ T = 0 ∧ RealizesCountable T K ∧ ∀ p, HasDim (K p) (δ p) := by
  by_cases hxi_fin : Set.Finite {p : P | δ p = 1}
  · exact hFin P δ hwf hδ hxi_fin hchain hinf
  · have hxi_inf : Set.Infinite {p : P | δ p = 1} := hxi_fin
    have hInfP : Infinite P := Set.infinite_univ_iff.1 (hxi_inf.mono (Set.subset_univ _))
    let instEnc : Encodable P := Classical.choice (nonempty_encodable P)
    let instDen : Denumerable P := @Denumerable.ofEncodableOfInfinite P instEnc hInfP
    let e : ℕ ≃ P := (@Denumerable.eqv P instDen).symm
    let ord : PartialOrder ℕ := PartialOrder.lift e e.injective
    have hwf_ord : WellFounded ord.lt := InvImage.wf e hwf
    let κ : ℕ → Bool := fun n => by classical exact decide (δ (e n) = ⊤)
    have hκ_false : ∀ n, κ n = false ↔ δ (e n) = 1 := fun n => by
      classical
      simp only [κ, decide_eq_false_iff_not]
      constructor
      · intro h; exact (hδ (e n)).resolve_right h
      · intro h; rw [h]; exact ENat.one_ne_top
    have hκ_dim : ∀ n, (if κ n then (⊤ : ℕ∞) else 1) = δ (e n) := fun n => by
      cases h : κ n
      · simp [(hκ_false n).1 h]
      · classical
        have htop : δ (e n) = ⊤ := by simpa [κ] using h
        simp [htop]
    have hXi_nat : Set.Infinite {n : ℕ | κ n = false} := by
      have heq : {n : ℕ | κ n = false} = e.symm '' {p : P | δ p = 1} := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_image, hκ_false]
        constructor
        · intro h; exact ⟨e n, h, e.symm_apply_apply n⟩
        · rintro ⟨p, hp, rfl⟩; rwa [e.apply_symm_apply]
      rw [heq]
      exact hxi_inf.image e.symm.injective.injOn
    have hchain_nat : ∀ a b, κ a = false → κ b = false → ord.le a b ∨ ord.le b a :=
      fun a b ha hb => hchain (e a) (e b) ((hκ_false a).1 ha) ((hκ_false b).1 hb)
    obtain ⟨d, hB, hord_eq, hκ_eq, ⟨hg⟩⟩ :=
      exists_wfThmFData hRun hDualSup ord κ hwf_ord hXi_nat hchain_nat
    have hqn : spectralRadius ℂ (d.op hB) = 0 := hQn d hB hg.goodBase
    have hreal := wfF_realizes hPath hAp hRc hg
    obtain ⟨T', K_nat, hT'_qn, hT'_real, hT'_dim⟩ := hTrans d.ord d.κ (d.op hB) hqn hreal
    let eIso : @OrderIso P ℕ _ d.ord.toLE :=
      { toEquiv := e.symm
        map_rel_iff' := fun {a b} => by
          rw [hord_eq]
          change e (e.symm a) ≤ e (e.symm b) ↔ a ≤ b
          rw [e.apply_symm_apply, e.apply_symm_apply] }
    refine ⟨T', fun p => K_nat (e.symm p), hT'_qn,
      @realizesCountable_of_orderIso ell2 P ℕ _ _ _ d.ord eIso T' K_nat hT'_real, fun p => ?_⟩
    have h1 := hT'_dim (e.symm p)
    rw [hκ_eq, hκ_dim (e.symm p), e.apply_symm_apply] at h1
    exact h1

end WFThmFProof

/-! ### Theorem 11.7 (Theorem F) -/

/-- Characterization of attainable down-set lattices of countable well-founded and
co-well-founded posets for quasinilpotent operators on `ℓ²`, relative to the run-block operator
construction and modular interface hypotheses. -/
theorem thm_wfiff_of
    (hRun : stmt_runblock)
    (hDualSup : stmt_tv_dual_supply)
    (hFin : stmt_thm_wellfounded_fin)
    (hNec : stmt_thm_wf_nec)
    (hAdj : stmt_realizesCountable_adjoint)
    (hDown : stmt_realizesCountable_downsetIso)
    (hQn : stmt_wf_qn)
    (hPath : stmt_wf_path)
    (hAp : stmt_wf_Aprime)
    (hRc : stmt_wf_Rcomp)
    (hTrans : stmt_count_transport) :
    stmt_thm_wfiff := by
  intro P _ _ δ hwf_or hδ
  refine ⟨hNec P δ hwf_or hδ, fun ⟨hchain, hinf⟩ => ?_⟩
  have hAp0 : stmt_wf_Aprime.{0} := WFThmFProof.stmt_wf_Aprime_zero_of_univ hAp
  have hAdj0 : stmt_realizesCountable_adjoint.{0} :=
    WFThmFProof.stmt_realizesCountable_adjoint_zero_of_univ hAdj
  rcases hwf_or with hwf | hcwf
  · obtain ⟨T, K, hTqn, hTreal, hTdim⟩ :=
      WFThmFProof.thm_wfiff_wf_suff_of hRun hDualSup hFin hQn hPath hAp0 hRc hTrans
        P δ hwf hδ hchain hinf
    obtain ⟨hIso, hDiff⟩ := hDown ell2 P T K hTreal
    exact ⟨T, closedSumSub K, hTqn, hIso, fun p S hS hpS hins => by
      rw [hDiff p S hS hpS hins]; exact hTdim p⟩
  · let δ_od : Pᵒᵈ → ℕ∞ := fun p => δ (OrderDual.ofDual p)
    have hwf_od : WellFounded ((· < ·) : Pᵒᵈ → Pᵒᵈ → Prop) := hcwf
    have hδ_od : ∀ p : Pᵒᵈ, δ_od p = 1 ∨ δ_od p = ⊤ := fun p => hδ (OrderDual.ofDual p)
    have hchain_od : ∀ p q : Pᵒᵈ, δ_od p = 1 → δ_od q = 1 → p ≤ q ∨ q ≤ p :=
      fun p q hp hq => (hchain (OrderDual.ofDual p) (OrderDual.ofDual q) hp hq).symm
    have hinf_od : Infinite Pᵒᵈ ∨ ∃ p : Pᵒᵈ, δ_od p = ⊤ := by
      rcases hinf with hInfP | ⟨p, hp⟩
      · exact Or.inl ((Equiv.infinite_iff OrderDual.ofDual).2 hInfP)
      · exact Or.inr ⟨OrderDual.toDual p, hp⟩
    have : Countable Pᵒᵈ := Function.Injective.countable OrderDual.ofDual.injective
    obtain ⟨T, K, hTqn, hTreal, hTdim⟩ :=
      WFThmFProof.thm_wfiff_wf_suff_of hRun hDualSup hFin hQn hPath hAp0 hRc hTrans
        Pᵒᵈ δ_od hwf_od hδ_od hchain_od hinf_od
    have hTadj_real := hAdj0 Pᵒᵈ T K hTreal
    let e2 : P ≃o (Pᵒᵈ)ᵒᵈ :=
      { toEquiv := OrderDual.toDual.trans OrderDual.toDual
        map_rel_iff' := Iff.rfl }
    have hTadj_P : RealizesCountable (ContinuousLinearMap.adjoint T)
        (fun p : P => K (OrderDual.toDual p)) :=
      WFThmFProof.realizesCountable_of_orderIso e2 hTadj_real
    have hTadj_qn : spectralRadius ℂ (ContinuousLinearMap.adjoint T) = 0 :=
      WFThmFProof.spectralRadius_adjoint_eq_zero hTqn
    obtain ⟨hIso, hDiff⟩ := hDown ell2 P (ContinuousLinearMap.adjoint T) _ hTadj_P
    exact ⟨ContinuousLinearMap.adjoint T, closedSumSub (fun p : P => K (OrderDual.toDual p)),
      hTadj_qn, hIso, fun p S hS hpS hins => by
        rw [hDiff p S hS hpS hins]
        exact hTdim (OrderDual.toDual p)⟩

end ISP
