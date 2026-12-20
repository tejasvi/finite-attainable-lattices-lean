import ISP.WFOmegaLimit
import ISP.WFFinRealizes

/-!
# Theorem 11.1 (`ω + k` case & full statement) and Corollary 11.2 (`ω + 2`)

Assembles the transfinite induction for the `ω + k` construction and deduces:
* `WFOmegaProof.omega_successor_step`: successor step on `leSet d p` from `ltSet d p` combining
  `kill_omega_infinite_block`, `omega_succ_one`, and `omega_succ_inf_step2`;
* `WFOmegaProof.omega_realizes`: `@RealizesCountable _ ℕ _ _ d.ord (d.op hB) (countBlockSub d.κ)`;
* `ISP.thm_wellfounded_of`: **Theorem 11.1** (`stmt_thm_wellfounded`) in full (including the all-`∞`
  realizations for nonempty countable well-founded and co-well-founded posets);
* `ISP.cor_omega2_of`: **Corollary 11.2** (`stmt_cor_omega2`) for the chain `ω + 2 = 𝒪(ω + 1)`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFOmegaProof

open CountOp DistG57 CountReal WFFinProof

/-- Successor step of transfinite induction for Theorem 11.1 (`ω + k` case). -/
theorem omega_successor_step (hPath : stmt_wf_path) (hAp : stmt_wf_Aprime.{0})
    (hRc : stmt_wf_Rcomp) {ctx : WFOmegaCtx} {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1}
    (hd : ctx.GoodOmega d) (p : ℕ) (hIH : RealizesOn d hB (ltSet d p)) :
    RealizesOn d hB (leSet d p) := by
  intro M hM hMle
  have hlt_lat : closedSumSub (countBlockSub d.κ) (ltSet d p) ∈ Lat (d.op hB) :=
    wf_closedSumSub_mem_Lat_op d hB hd.base (isLowerSet_of_isWoInit d hd.base (isWoInit_ltSet d p))
  have hMlt_lat : M ⊓ closedSumSub (countBlockSub d.κ) (ltSet d p) ∈ Lat (d.op hB) :=
    ⟨hM.1.inter hlt_lat.1, fun x hx => ⟨hM.2 x hx.1, hlt_lat.2 x hx.2⟩⟩
  obtain ⟨S, hS_low, hS_sub, hMlt_eq⟩ := hIH _ hMlt_lat inf_le_right
  have hHS_le : closedSumSub (countBlockSub d.κ) S ≤ M := by
    rw [← hMlt_eq]; exact inf_le_left
  set L : Submodule ℂ (CountSp d.κ) := M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ
  obtain ⟨hL_cl, hL_supp, hL_inv⟩ :=
    comp_inv_of_sub_closedSumSub hd.base (isWoInit_leSet d p) hM hMle hHS_le
  have hL_inj : ∀ x ∈ L, x p = 0 → x = 0 := by
    intro x hx hxp
    have hxlt : x ∈ closedSumSub (countBlockSub d.κ) (ltSet d p) := by
      rw [mem_closedSumSub_iff]
      intro q hq
      by_cases hqp : q = p
      · rwa [hqp]
      · exact hL_supp x hx q fun hqV => hq (@lt_of_le_of_ne ℕ d.wo.toPartialOrder _ _ hqV.1 hqp)
    have hxS : x ∈ closedSumSub (countBlockSub d.κ) S := hMlt_eq ▸ ⟨hx.1, hxlt⟩
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hxS hx.2)
  have hinf0 : ∀ i ∈ ltSet d p \ S, d.κ i = true → ∀ x ∈ L, x i = 0 := by
    intro i
    refine (gb_wf d hd.base).induction
      (C := fun i => i ∈ ltSet d p \ S → d.κ i = true → ∀ x ∈ L, x i = 0) i fun i ih hiU hiκ => ?_
    refine kill_omega_infinite_block hPath hRc hd
      (isConvex_of_isWoInit_diff d hd.base (isWoInit_leSet d p) hS_low)
      hL_cl hL_supp hL_inv ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hiU.1, hiU.2⟩ hiκ
      (fun y hy hy_hi => hL_inj y hy (hy_hi p hiU.1)) ?_
    intro i' hi'V hi'i hi'κ
    exact ih i' hi'i ⟨@lt_trans ℕ d.wo.toPreorder _ _ _ hi'i hiU.1, hi'V.2⟩ hi'κ
  have hstep2 : L = ⊥ ∨ (L = countBlockSub d.κ p ∧ ∀ q, d.ord.lt q p → q ∈ S) := by
    by_cases hpκ : d.κ p = true
    · exact omega_succ_inf_step2 hAp hd hpκ hS_low hS_sub hL_cl hL_supp hL_inv hL_inj hinf0
    · exact omega_succ_one hd (Bool.eq_false_iff.2 hpκ) hS_low hS_sub hL_supp hL_inv hL_inj
  rcases hstep2 with hLbot | ⟨hLp, hbelow⟩
  · refine ⟨S, hS_low, fun q hq => @le_of_lt ℕ d.wo.toPreorder _ _ (hS_sub hq), ?_⟩
    exact eq_closedSumSub_of_inf_perp_eq_bot hHS_le hLbot
  · have hlow' : @IsLowerSet ℕ d.ord.toLE (insert p S) := by
      intro a b hba ha
      rcases ha with ha_eq | haS
      · subst ha_eq
        rcases @eq_or_lt_of_le ℕ d.ord _ _ hba with rfl | hlt
        · exact Set.mem_insert b S
        · exact Set.mem_insert_of_mem a (hbelow b hlt)
      · exact Set.mem_insert_of_mem p (hS_low hba haS)
    have hsub' : insert p S ⊆ leSet d p := by
      rintro q (hq | hqS)
      · rw [hq]; exact d.wo.le_refl p
      · exact @le_of_lt ℕ d.wo.toPreorder _ _ (hS_sub hqS)
    refine ⟨insert p S, hlow', hsub', le_antisymm ?_ ?_⟩
    · intro x hx
      have hxS : lpProjOn d.κ S x ∈ closedSumSub (countBlockSub d.κ) (insert p S) :=
        Submodule.topologicalClosure_mono
          (iSup₂_le fun q hq => le_iSup₂ (f := fun j (_ : j ∈ insert p S) => countBlockSub d.κ j)
            q (Set.mem_insert_of_mem p hq))
          (lpProjOn_mem_closedSumSub d.κ S x)
      have hxSc_L : lpProjOn d.κ Sᶜ x ∈ L := by
        refine ⟨?_, ?_⟩
        · rw [eq_sub_of_add_eq' (lpProjOn_add_compl d.κ S x)]
          exact M.sub_mem hx (hHS_le (lpProjOn_mem_closedSumSub d.κ S x))
        · rw [orthogonal_closedSumSub]; exact lpProjOn_mem_closedSumSub d.κ Sᶜ x
      have hxSc_p : lpProjOn d.κ Sᶜ x ∈ countBlockSub d.κ p := hLp ▸ hxSc_L
      have hxSc_ins : lpProjOn d.κ Sᶜ x ∈ closedSumSub (countBlockSub d.κ) (insert p S) :=
        Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem p
          (Submodule.mem_iSup_of_mem (Set.mem_insert p S) hxSc_p))
      rw [← lpProjOn_add_compl d.κ S x]
      exact Submodule.add_mem _ hxS hxSc_ins
    · refine Submodule.topologicalClosure_minimal _ ?_ hM.1
      refine iSup_le fun q => iSup_le fun hq => ?_
      rcases hq with rfl | hqS
      · rw [← hLp]; exact inf_le_left
      · exact (le_iSup₂ (f := fun j (_ : j ∈ S) => countBlockSub d.κ j) q hqS).trans
          ((Submodule.le_topologicalClosure _).trans hHS_le)

/-- Full realization of `d.ord` on `CountSp d.κ` for the `ω + k` operator `d.op hB`. -/
theorem omega_realizes (hPath : stmt_wf_path) (hAp : stmt_wf_Aprime.{0}) (hRc : stmt_wf_Rcomp)
    (hDon : stmt_donoghue) {ctx : WFOmegaCtx} {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1}
    (hd : ctx.GoodOmega d) :
    @RealizesCountable _ ℕ _ _ d.ord (d.op hB) (countBlockSub d.κ) := by
  have hall_le : ∀ p : ℕ, RealizesOn d hB (leSet d p) := fun p =>
    (gb_wf d hd.base).induction p fun q ih =>
      omega_successor_step hPath hAp hRc hd q
        (omega_limit_step hPath hRc hDon hd (isWoInit_ltSet d q) ih)
  have huniv : RealizesOn d hB Set.univ :=
    omega_limit_step hPath hRc hDon hd (isWoInit_univ d) fun q _ => hall_le q
  refine ⟨countBlockSub_ne_bot d.κ, isClosed_countBlockSub d.κ,
    pairwise_orthogonal_countBlockSub d.κ, iSup_countBlockSub_closure d.κ, ?_⟩
  ext M
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hM
    have hMle : M ≤ closedSumSub (countBlockSub d.κ) Set.univ := fun _ _ =>
      mem_closedSumSub_iff.2 fun q hq => absurd (Set.mem_univ q) hq
    obtain ⟨S, hS, -, rfl⟩ := huniv M hM hMle
    exact ⟨S, hS, rfl⟩
  · rintro ⟨S, hS, rfl⟩
    exact wf_closedSumSub_mem_Lat_op d hB hd.base hS

end WFOmegaProof

open WFOmegaProof WFFinProof CountOp

/-- **Theorem 11.1** (`thm:wellfounded`, `main.tex` l.1849–1855) in full, including both the
`ω + k` case (order type of `δ⁻¹(1)` strictly below `ω · 2`) and the all-`∞` realizations for
nonempty countable well-founded and co-well-founded posets. -/
theorem thm_wellfounded_of
    (hFin : stmt_thm_wellfounded_fin)
    (hAdj : stmt_realizesCountable_adjoint.{0})
    (hQn : stmt_wf_qn)
    (hPath : stmt_wf_path)
    (hAp : stmt_wf_Aprime.{0})
    (hRc : stmt_wf_Rcomp)
    (hDon : stmt_donoghue)
    (hTrans : stmt_count_transport)
    (hDualSup : stmt_tv_dual_supply) :
    stmt_thm_wellfounded := by
  constructor
  · -- Part 1: well-founded countable `P` with `ChainTypeLt P {p | δ p = 1} (ω · 2)`.
    intro P _ _ δ hwf hδ hct hinf
    classical
    rcases chainTypeLt_omega_mul_two hwf hct with hfin | ⟨k, rP, fP, hrP, hfP, hrfP, hS_eq⟩
    · exact hFin P δ hwf hδ hfin (fun p q hp hq => hct.1 p hp q hq) hinf
    · have hPinf : Infinite P := Infinite.of_injective rP hrP.injective
      obtain ⟨hden⟩ := @nonempty_denumerable P _ hPinf
      let e : ℕ ≃ P := (@Denumerable.eqv P hden).symm
      let ord : PartialOrder ℕ :=
        { le := fun i j => e i ≤ e j
          lt := fun i j => e i < e j
          le_refl := fun i => le_refl (e i)
          le_trans := fun _ _ _ => le_trans
          lt_iff_le_not_ge := fun _ _ => lt_iff_le_not_ge
          le_antisymm := fun _ _ h1 h2 => e.injective (le_antisymm h1 h2) }
      let κ : ℕ → Bool := fun n => decide (δ (e n) = ⊤)
      have hκ_eq : ∀ n, (if κ n then (⊤ : ℕ∞) else 1) = δ (e n) := fun n => by
        rcases hδ (e n) with h | h <;> simp [κ, h]
      have hκ_false : {q : ℕ | κ q = false} = e ⁻¹' {p : P | δ p = 1} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, κ, decide_eq_false_iff_not]
        rcases hδ (e q) with h | h <;> simp [h]
      let ctx : WFOmegaCtx :=
        { ord := ord
          hwf := InvImage.wf e hwf
          κ := κ
          k := k
          r := fun j => e.symm (rP j)
          f := fun a => e.symm (fP a)
          hr := fun i j hij => by
            show e (e.symm (rP i)) < e (e.symm (rP j))
            rw [e.apply_symm_apply, e.apply_symm_apply]; exact hrP hij
          hf := fun a b hab => by
            show e (e.symm (fP a)) < e (e.symm (fP b))
            rw [e.apply_symm_apply, e.apply_symm_apply]; exact hfP hab
          hrf := fun j a => by
            show e (e.symm (rP j)) < e (e.symm (fP a))
            rw [e.apply_symm_apply, e.apply_symm_apply]; exact hrfP j a
          hκ := by
            rw [hκ_false, hS_eq]
            ext q
            simp only [Set.mem_preimage, Set.mem_union, Set.mem_range]
            constructor
            · rintro (⟨j, hj⟩ | ⟨a, ha⟩)
              · exact Or.inl ⟨j, e.injective (by rw [e.apply_symm_apply, hj])⟩
              · exact Or.inr ⟨a, e.injective (by rw [e.apply_symm_apply, ha])⟩
            · rintro (⟨j, rfl⟩ | ⟨a, rfl⟩)
              · exact Or.inl ⟨j, (e.apply_symm_apply _).symm⟩
              · exact Or.inr ⟨a, (e.apply_symm_apply _).symm⟩ }
      obtain ⟨d, hB, ⟨hd⟩⟩ := exists_goodOmega ctx hDualSup
      have hreal : @RealizesCountable _ ℕ _ _ d.ord (d.op hB) (countBlockSub d.κ) :=
        omega_realizes hPath hAp hRc hDon hd
      obtain ⟨T', K, hT'qn, hT'real, hT'dim⟩ :=
        hTrans d.ord d.κ (d.op hB) (hQn d hB hd.base) hreal
      have hdord : d.ord = ord := hd.ord_eq
      have hT'real' : @RealizesCountable _ ℕ _ _ ord T' K := hdord ▸ hT'real
      let eIso : @OrderIso ℕ P ord.toLE _ := { toEquiv := e, map_rel_iff' := Iff.rfl }
      refine ⟨T', fun p => K (e.symm p), hT'qn,
        @realizesCountable_orderIso ell2 P ℕ _ _ _ ord T' K eIso hT'real', fun p => ?_⟩
      have hdim := hT'dim (e.symm p)
      rw [hd.κ_eq, hκ_eq (e.symm p), e.apply_symm_apply] at hdim
      exact hdim
  · -- Part 2: all-`∞` realizations for nonempty countable well-founded or co-well-founded `P`.
    intro P _ _ hne hdir
    rcases hdir with hwf | hcowf
    · exact hFin P (fun _ => ⊤) hwf (fun _ => Or.inr rfl)
        (by simp) (fun _ _ h => by simp at h) (Or.inr ⟨Classical.arbitrary P, rfl⟩)
    · have hwf_dual : WellFounded ((· < ·) : Pᵒᵈ → Pᵒᵈ → Prop) := hcowf
      have hne_dual : Nonempty Pᵒᵈ := ⟨OrderDual.toDual (Classical.arbitrary P)⟩
      obtain ⟨T, K, hTqn, hTreal, hTdim⟩ :=
        @hFin Pᵒᵈ _ (inferInstanceAs (Countable P)) (fun _ => ⊤) hwf_dual (fun _ => Or.inr rfl)
          (by simp) (fun _ _ h => by simp at h) (Or.inr ⟨Classical.arbitrary Pᵒᵈ, rfl⟩)
      have hTadj_real := hAdj Pᵒᵈ T K hTreal
      let eDual : (Pᵒᵈ)ᵒᵈ ≃o P :=
        { toFun := fun q => OrderDual.ofDual (OrderDual.ofDual q)
          invFun := fun p => OrderDual.toDual (OrderDual.toDual p)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      refine ⟨ContinuousLinearMap.adjoint T,
        fun p => K (OrderDual.ofDual (eDual.symm p)),
        spectralRadius_adjoint_eq_zero hTqn,
        realizesCountable_orderIso eDual hTadj_real,
        fun p => hTdim _⟩

/-- **Corollary 11.2** (`cor:omega2`, `main.tex` l.1872–1875): every assignment of dimensions `1`
or `∞` to the gaps of `ω + 2 = 𝒪(ω + 1)` (encoded by `WithTop ℕ`) is attained by a quasinilpotent
operator on `ℓ²`. -/
theorem cor_omega2_of (hWF : stmt_thm_wellfounded) : stmt_cor_omega2 := by
  intro δ hδ
  have hwf : WellFounded ((· < ·) : WithTop ℕ → WithTop ℕ → Prop) := by
    have hnat : ∀ n : ℕ, Acc ((· < ·) : WithTop ℕ → WithTop ℕ → Prop) (n : WithTop ℕ) := fun n =>
      Nat.strongRecOn n fun m ih => Acc.intro _ fun y hy => by
        cases y with
        | top => exact absurd hy not_top_lt
        | coe k => exact ih k (WithTop.coe_lt_coe.1 hy)
    refine ⟨fun x => ?_⟩
    cases x with
    | coe n => exact hnat n
    | top =>
      refine Acc.intro ⊤ fun y hy => ?_
      cases y with
      | top => exact absurd hy (lt_irrefl ⊤)
      | coe n => exact hnat n
  have hinf : Infinite (WithTop ℕ) :=
    Infinite.of_injective (fun n : ℕ => (n : WithTop ℕ)) WithTop.coe_injective
  exact hWF.1 (WithTop ℕ) δ hwf hδ (chainTypeLt_withTop_nat _) (Or.inl hinf)

end ISP
