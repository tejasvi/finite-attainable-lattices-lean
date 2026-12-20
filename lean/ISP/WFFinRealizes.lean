import ISP.WFFinStep2

/-!
# Theorem 11.1 (finite `Ξ`): transfinite induction and `ISP.wf_fin_realizes_of`, `ISP.thm_wellfounded_fin_of`

Assembles the proof of Theorem 11.1 for finite `δ⁻¹(1)` (`main.tex` l.1958–2009):
* `successor_step`: `RealizesOn d hB (ltSet d p) → RealizesOn d hB (leSet d p)` (combining
  `wf_case_one`, `d.wo`-induction with `kill_wf_infinite_block`, and `wf_case_inf_step2`);
* `limit_step`: for any `wo`-initial segment `I`, `(∀ q ∈ I, RealizesOn d hB (leSet d q)) →
  RealizesOn d hB I` (via `S = {r ∈ I | countBlockSub d.κ r ≤ M}`, `d.wo`-induction with
  `kill_wf_infinite_block`, and the `d.wo`-maximum of the finite set `Ξ ∩ (I \ S)`);
* `ISP.wf_fin_realizes_of`: well-founded induction along `d.wo` yields `RealizesOn d hB Set.univ`,
  hence `RealizesCountable (d.op hB) (countBlockSub d.κ)`;
* `ISP.thm_wellfounded_fin_of`: delegates finite `P` to Theorem 8.4 (`hFin`) and countably
  infinite `P` to `hData`, `hQn`, `hReal`, `hTrans` along an enumeration `ℕ ≃ P`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFFinProof

open CountOp DistG57 CountReal

/-! ### Successor and limit steps of the transfinite induction -/

section Transfinite

theorem eq_closedSumSub_of_inf_perp_eq_bot {κ : ℕ → Bool} {S : Set ℕ}
    {M : Submodule ℂ (CountSp κ)} (hHS : closedSumSub (countBlockSub κ) S ≤ M)
    (hbot : M ⊓ (closedSumSub (countBlockSub κ) S)ᗮ = ⊥) :
    M = closedSumSub (countBlockSub κ) S := by
  refine le_antisymm ?_ hHS
  intro x hx
  have hxS : lpProjOn κ S x ∈ M := hHS (lpProjOn_mem_closedSumSub κ S x)
  have hxSc : lpProjOn κ Sᶜ x ∈ M ⊓ (closedSumSub (countBlockSub κ) S)ᗮ := by
    refine ⟨?_, ?_⟩
    · have heq : lpProjOn κ Sᶜ x = x - lpProjOn κ S x :=
        eq_sub_of_add_eq' (lpProjOn_add_compl κ S x)
      rw [heq]; exact M.sub_mem hx hxS
    · rw [orthogonal_closedSumSub]; exact lpProjOn_mem_closedSumSub κ Sᶜ x
  rw [hbot, Submodule.mem_bot] at hxSc
  have hxeq : x = lpProjOn κ S x := by
    have := lpProjOn_add_compl κ S x
    rw [hxSc, add_zero] at this
    exact this.symm
  rw [hxeq]
  exact lpProjOn_mem_closedSumSub κ S x

theorem successor_step (hPath : stmt_wf_path) {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} {N : ℕ}
    (hd : d.GoodFin N) (p : ℕ) (hIH : RealizesOn d hB (ltSet d p)) :
    RealizesOn d hB (leSet d p) := by
  intro M hM hMle
  have hlt_lat : closedSumSub (countBlockSub d.κ) (ltSet d p) ∈ Lat (d.op hB) :=
    wf_closedSumSub_mem_Lat_op d hB hd.1 (isLowerSet_of_isWoInit d hd.1 (isWoInit_ltSet d p))
  have hMlt_lat : M ⊓ closedSumSub (countBlockSub d.κ) (ltSet d p) ∈ Lat (d.op hB) :=
    ⟨hM.1.inter hlt_lat.1, fun x hx => ⟨hM.2 x hx.1, hlt_lat.2 x hx.2⟩⟩
  obtain ⟨S, hS_low, hS_sub, hMlt_eq⟩ := hIH _ hMlt_lat inf_le_right
  have hHS_le : closedSumSub (countBlockSub d.κ) S ≤ M :=
    hMlt_eq ▸ (inf_le_left : M ⊓ closedSumSub (countBlockSub d.κ) (ltSet d p) ≤ M)
  have hS_le : S ⊆ leSet d p := fun q hq => @le_of_lt ℕ d.wo.toPreorder _ _ (hS_sub hq)
  set V : Set ℕ := leSet d p \ S
  set U : Set ℕ := ltSet d p \ S
  set M' : Submodule ℂ (CountSp d.κ) := M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ
  obtain ⟨hM'_cl, hM'_supp, hM'_inv⟩ :=
    comp_inv_of_sub_closedSumSub hd.1 (isWoInit_leSet d p) hM hMle hHS_le
  have hM'_inj : ∀ x ∈ M', x p = 0 → x = 0 := fun x hx hxp => by
    have hxlt : x ∈ closedSumSub (countBlockSub d.κ) (ltSet d p) := by
      rw [mem_closedSumSub_iff]
      intro q hq
      by_cases hqp : q = p
      · rwa [hqp]
      · have hqle : q ∉ leSet d p := fun h =>
          hq (@lt_of_le_of_ne ℕ d.wo.toPartialOrder _ _ h hqp)
        exact mem_closedSumSub_iff.1 (hMle hx.1) q hqle
    have hxS : x ∈ closedSumSub (countBlockSub d.κ) S := by
      rw [← hMlt_eq]; exact ⟨hx.1, hxlt⟩
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hxS hx.2)
  have hcases : M' = ⊥ ∨ (M' = countBlockSub d.κ p ∧ ∀ q, d.ord.lt q p → q ∈ S) := by
    cases hpκ : d.κ p with
    | false => exact wf_case_one hd hpκ hS_low hS_sub hM'_supp hM'_inv hM'_inj
    | true =>
      have hinf0 : ∀ i ∈ U, d.κ i = true → ∀ x ∈ M', x i = 0 := by
        intro i
        refine (gb_wf d hd.1).induction
          (C := fun i => i ∈ U → d.κ i = true → ∀ x ∈ M', x i = 0) i fun i ih hiU hiκ => ?_
        have hiV : i ∈ V := ⟨@le_of_lt ℕ d.wo.toPreorder _ _ hiU.1, hiU.2⟩
        refine kill_wf_infinite_block hPath hd
          (isConvex_of_isWoInit_diff d hd.1 (isWoInit_leSet d p) hS_low)
          hM'_cl hM'_supp hM'_inv hiV hiκ ?_ ?_
        · intro y hyM hy_high
          exact hM'_inj y hyM (hy_high p hiU.1)
        · intro i' hi'V hi'i hi'κ
          exact ih i' hi'i ⟨@lt_trans ℕ d.wo.toPreorder _ _ _ hi'i hiU.1, hi'V.2⟩ hi'κ
      exact wf_case_inf_step2 hd hpκ hS_low hS_sub hM'_cl hM'_supp hM'_inv hM'_inj hinf0
  rcases hcases with hbot | ⟨hM'_eq, hbelow⟩
  · exact ⟨S, hS_low, hS_le, eq_closedSumSub_of_inf_perp_eq_bot hHS_le hbot⟩
  · have hlow' : @IsLowerSet ℕ d.ord.toLE (insert p S) := by
      intro a b hba ha
      rcases Set.mem_insert_iff.1 ha with rfl | haS
      · rcases @eq_or_lt_of_le ℕ d.ord _ _ hba with rfl | hlt
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hbelow b hlt)
      · exact Set.mem_insert_of_mem _ (hS_low hba haS)
    have hsub' : insert p S ⊆ leSet d p := Set.insert_subset (d.wo.le_refl p) hS_le
    have hH'_le : closedSumSub (countBlockSub d.κ) (insert p S) ≤ M := by
      refine Submodule.topologicalClosure_minimal _ ?_ hM.1
      refine iSup_le fun q => iSup_le fun hq => ?_
      rcases Set.mem_insert_iff.1 hq with rfl | hqS
      · exact (hM'_eq.symm ▸ (inf_le_left : M' ≤ M))
      · exact (le_iSup₂ (f := fun r (_ : r ∈ S) => countBlockSub d.κ r) q hqS).trans
          ((Submodule.le_topologicalClosure _).trans hHS_le)
    refine ⟨insert p S, hlow', hsub', le_antisymm ?_ hH'_le⟩
    intro x hx
    have hxS : lpProjOn d.κ S x ∈ closedSumSub (countBlockSub d.κ) (insert p S) := by
      rw [mem_closedSumSub_iff]
      intro q hq
      exact lpProjOn_apply_notMem d.κ (fun h => hq (Set.mem_insert_of_mem _ h)) x
    have hxSc_mem : lpProjOn d.κ Sᶜ x ∈ M' := by
      refine ⟨?_, ?_⟩
      · have heq : lpProjOn d.κ Sᶜ x = x - lpProjOn d.κ S x :=
          eq_sub_of_add_eq' (lpProjOn_add_compl d.κ S x)
        rw [heq]; exact M.sub_mem hx (hHS_le (lpProjOn_mem_closedSumSub d.κ S x))
      · rw [orthogonal_closedSumSub]; exact lpProjOn_mem_closedSumSub d.κ Sᶜ x
    rw [hM'_eq] at hxSc_mem
    have hxSc : lpProjOn d.κ Sᶜ x ∈ closedSumSub (countBlockSub d.κ) (insert p S) :=
      Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem p
        (Submodule.mem_iSup_of_mem (Set.mem_insert p S) hxSc_mem))
    rw [← lpProjOn_add_compl d.κ S x]
    exact Submodule.add_mem _ hxS hxSc

theorem limit_step (hPath : stmt_wf_path) {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} {N : ℕ}
    (hd : d.GoodFin N) {I : Set ℕ} (hI : IsWoInit d I)
    (hIH : ∀ q ∈ I, RealizesOn d hB (leSet d q)) :
    RealizesOn d hB I := by
  classical
  intro M hM hMI
  set S : Set ℕ := {r : ℕ | r ∈ I ∧ countBlockSub d.κ r ≤ M}
  have hS_sub : S ⊆ I := fun _ h => h.1
  have hHS_le : closedSumSub (countBlockSub d.κ) S ≤ M := by
    refine Submodule.topologicalClosure_minimal _ ?_ hM.1
    exact iSup_le fun r => iSup_le fun hr => hr.2
  have hSq : ∀ q ∈ I, ∃ Sq : Set ℕ, @IsLowerSet ℕ d.ord.toLE Sq ∧ Sq ⊆ leSet d q ∧
      Sq ⊆ S ∧ M ⊓ closedSumSub (countBlockSub d.κ) (leSet d q) =
        closedSumSub (countBlockSub d.κ) Sq := by
    intro q hqI
    have hle_lat : closedSumSub (countBlockSub d.κ) (leSet d q) ∈ Lat (d.op hB) :=
      wf_closedSumSub_mem_Lat_op d hB hd.1 (isLowerSet_of_isWoInit d hd.1 (isWoInit_leSet d q))
    have hMq_lat : M ⊓ closedSumSub (countBlockSub d.κ) (leSet d q) ∈ Lat (d.op hB) :=
      ⟨hM.1.inter hle_lat.1, fun x hx => ⟨hM.2 x hx.1, hle_lat.2 x hx.2⟩⟩
    obtain ⟨Sq, hSq_low, hSq_sub, hMq_eq⟩ := hIH q hqI _ hMq_lat inf_le_right
    have hSq_S : Sq ⊆ S := fun r hr => by
      have hrI : r ∈ I := by
        rcases @eq_or_lt_of_le ℕ d.wo.toPartialOrder _ _ (hSq_sub hr) with rfl | hlt
        · exact hqI
        · exact hI r q hqI hlt
      have hSq_le : closedSumSub (countBlockSub d.κ) Sq ≤ M := by
        rw [← hMq_eq]; exact inf_le_left
      have hrM : countBlockSub d.κ r ≤ M :=
        (le_iSup₂ (f := fun j (_ : j ∈ Sq) => countBlockSub d.κ j) r hr).trans
          ((Submodule.le_topologicalClosure _).trans hSq_le)
      exact ⟨hrI, hrM⟩
    exact ⟨Sq, hSq_low, hSq_sub, hSq_S, hMq_eq⟩
  have hS_low : @IsLowerSet ℕ d.ord.toLE S := by
    intro a b hba ha
    obtain ⟨Sa, hSa_low, -, hSa_S, hMa_eq⟩ := hSq a ha.1
    have ha_in_Sa : a ∈ Sa := by
      obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 (countBlockSub_ne_bot d.κ a)
      have hza : z a ≠ 0 := fun h => hz0 (lp.ext (funext fun j => by
        by_cases hja : j = a
        · rwa [hja]
        · exact mem_countBlockSub_iff.1 hz j hja))
      have hz_le : z ∈ closedSumSub (countBlockSub d.κ) (leSet d a) :=
        Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem a
          (Submodule.mem_iSup_of_mem (d.wo.le_refl a) hz))
      have hzSa : z ∈ closedSumSub (countBlockSub d.κ) Sa := hMa_eq ▸ ⟨ha.2 hz, hz_le⟩
      by_contra hanot
      exact hza (mem_closedSumSub_iff.1 hzSa a hanot)
    exact hSa_S (hSa_low hba ha_in_Sa)
  set U : Set ℕ := I \ S
  set M' : Submodule ℂ (CountSp d.κ) := M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ
  obtain ⟨hM'_cl, hM'_supp, hM'_inv⟩ := comp_inv_of_sub_closedSumSub hd.1 hI hM hMI hHS_le
  have hM'_inter_bot : ∀ q ∈ I, M' ⊓ closedSumSub (countBlockSub d.κ) (leSet d q) = ⊥ := by
    intro q hqI
    obtain ⟨Sq, -, -, hSq_S, hMq_eq⟩ := hSq q hqI
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have hxSq : x ∈ closedSumSub (countBlockSub d.κ) Sq := hMq_eq ▸ ⟨hx.1.1, hx.2⟩
    have hxS : x ∈ closedSumSub (countBlockSub d.κ) S :=
      Submodule.topologicalClosure_mono
        (iSup₂_le fun r hr => le_iSup₂ (f := fun j (_ : j ∈ S) => countBlockSub d.κ j) r (hSq_S hr))
        hxSq
    exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hxS hx.1.2)
  have hinf0 : ∀ i ∈ U, d.κ i = true → ∀ x ∈ M', x i = 0 := by
    intro i
    refine (gb_wf d hd.1).induction
      (C := fun i => i ∈ U → d.κ i = true → ∀ x ∈ M', x i = 0) i fun i ih hiU hiκ => ?_
    refine kill_wf_infinite_block hPath hd (isConvex_of_isWoInit_diff d hd.1 hI hS_low)
      hM'_cl hM'_supp hM'_inv hiU hiκ ?_ ?_
    · intro y hyM hy_high
      have hyle : y ∈ closedSumSub (countBlockSub d.κ) (leSet d i) := by
        rw [mem_closedSumSub_iff]
        intro q hq
        exact hy_high q (@lt_of_not_ge ℕ d.wo _ _ hq)
      have hbot := hM'_inter_bot i hiU.1
      have hmem : y ∈ M' ⊓ closedSumSub (countBlockSub d.κ) (leSet d i) := ⟨hyM, hyle⟩
      rwa [hbot, Submodule.mem_bot] at hmem
    · intro i' hi'U hi'i hi'κ
      exact ih i' hi'i hi'U hi'κ
  -- `M'` is supported in the finite set `Ξ_U = {q ∈ U | d.κ q = false}`, hence `M' = ⊥`.
  set Ξ_U : Set ℕ := {q : ℕ | q ∈ U ∧ d.κ q = false}
  have hΞU_fin : Ξ_U.Finite := (gf_xi_fin hd).subset fun _ h => h.2
  have hM'_bot : M' = ⊥ := by
    by_cases hne : hΞU_fin.toFinset.Nonempty
    · let q₀ : ℕ := @Finset.max' ℕ d.wo hΞU_fin.toFinset hne
      have hq₀ : q₀ ∈ Ξ_U := hΞU_fin.mem_toFinset.1 (@Finset.max'_mem ℕ d.wo _ hne)
      refine (Submodule.eq_bot_iff M').2 fun x hx => ?_
      have hxle : x ∈ closedSumSub (countBlockSub d.κ) (leSet d q₀) := by
        rw [mem_closedSumSub_iff]
        intro q hq
        by_cases hqU : q ∈ U
        · by_cases hqκ : d.κ q = true
          · exact hinf0 q hqU hqκ x hx
          · exact absurd
              (@Finset.le_max' ℕ d.wo hΞU_fin.toFinset q
                (hΞU_fin.mem_toFinset.2 ⟨hqU, Bool.eq_false_iff.2 hqκ⟩)) hq
        · exact hM'_supp x hx q hqU
      have hmem : x ∈ M' ⊓ closedSumSub (countBlockSub d.κ) (leSet d q₀) := ⟨hx, hxle⟩
      rwa [hM'_inter_bot q₀ hq₀.1.1, Submodule.mem_bot] at hmem
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine (Submodule.eq_bot_iff M').2 fun x hx => lp.ext (funext fun q => ?_)
      by_cases hqU : q ∈ U
      · by_cases hqκ : d.κ q = true
        · exact hinf0 q hqU hqκ x hx
        · have hmem : q ∈ hΞU_fin.toFinset :=
            hΞU_fin.mem_toFinset.2 ⟨hqU, Bool.eq_false_iff.2 hqκ⟩
          rw [hne] at hmem
          exact absurd hmem (Finset.notMem_empty q)
      · exact hM'_supp x hx q hqU
  exact ⟨S, hS_low, hS_sub, eq_closedSumSub_of_inf_perp_eq_bot hHS_le hM'_bot⟩

end Transfinite

/-! ### Order-isomorphism and finite-poset realization transport -/

section RealizesTransport

theorem realizesCountable_of_realizes {H P : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [PartialOrder P] {T : H →L[ℂ] H} {K : P → Submodule ℂ H}
    (hR : Realizes T K) : RealizesCountable T K := by
  obtain ⟨hne, hcl, horth, htop, hLat⟩ := hR
  refine ⟨hne, hcl, horth, by rw [htop]; exact eq_top_iff.2 (Submodule.le_topologicalClosure ⊤), ?_⟩
  rw [hLat]
  ext M
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨S, hS, rfl⟩
  · have hmem : sumSub K S ∈ Lat T := by rw [hLat]; exact ⟨S, hS, rfl⟩
    exact ⟨S, hS, hmem.1.submodule_topologicalClosure_eq.symm⟩
  · have hmem : sumSub K S ∈ Lat T := by rw [hLat]; exact ⟨S, hS, rfl⟩
    exact ⟨S, hS, hmem.1.submodule_topologicalClosure_eq⟩

theorem realizesCountable_orderIso {H P Q : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [PartialOrder P] [PartialOrder Q] {T : H →L[ℂ] H}
    {K : Q → Submodule ℂ H} (e : Q ≃o P) (hR : RealizesCountable T K) :
    RealizesCountable T (fun p => K (e.symm p)) := by
  obtain ⟨hne, hcl, horth, htop, hLat⟩ := hR
  refine ⟨fun p => hne _, fun p => hcl _, fun p₁ p₂ h => horth (e.symm.injective.ne h), ?_, ?_⟩
  · have heq : (⨆ p : P, K (e.symm p)) = ⨆ q : Q, K q :=
      le_antisymm (iSup_le fun p => le_iSup K (e.symm p))
        (iSup_le fun q => by simpa only [e.symm_apply_apply] using le_iSup (fun p => K (e.symm p)) (e q))
    rw [heq, htop]
  · rw [hLat]
    ext M
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, hS, rfl⟩
      refine ⟨e '' S, ?_, ?_⟩
      · rintro _ b hba ⟨a, haS, rfl⟩
        exact ⟨e.symm b, hS (e.le_iff_le.1 (by simpa only [e.apply_symm_apply] using hba)) haS,
          e.apply_symm_apply b⟩
      · unfold closedSumSub
        congr 1
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun q hq => ?_
          simpa only [e.symm_apply_apply] using
            le_iSup₂ (f := fun p (_ : p ∈ e '' S) => K (e.symm p)) (e q) ⟨q, hq, rfl⟩
        · refine iSup₂_le fun p hp => ?_
          obtain ⟨q, hqS, rfl⟩ := hp
          simpa only [e.symm_apply_apply] using le_iSup₂ (f := fun r (_ : r ∈ S) => K r) q hqS
    · rintro ⟨S, hS, rfl⟩
      refine ⟨e ⁻¹' S, fun a b hba ha => hS (e.le_iff_le.2 hba) ha, ?_⟩
      unfold closedSumSub
      congr 1
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun p hp => ?_
        exact le_iSup₂ (f := fun q (_ : q ∈ e ⁻¹' S) => K q) (e.symm p)
          (by simpa only [Set.mem_preimage, e.apply_symm_apply] using hp)
      · refine iSup₂_le fun q hq => ?_
        simpa only [e.symm_apply_apply] using
          le_iSup₂ (f := fun p (_ : p ∈ S) => K (e.symm p)) (e q) hq

end RealizesTransport

end WFFinProof

open WFFinProof CountOp

/-- **Theorem 11.1** (finite `δ⁻¹(1)`): `WFBaseData.op` realizes `d.ord` through
`countBlockSub d.κ`, given Lemma 11.3 (`stmt_wf_qn`) and Lemma 11.4 (`stmt_wf_path`). -/
theorem wf_fin_realizes_of (_hQn : stmt_wf_qn) (hPath : stmt_wf_path) : stmt_wf_fin_realizes := by
  intro d hB N hd
  have hall_le : ∀ p : ℕ, RealizesOn d hB (leSet d p) := fun p =>
    (gb_wf d hd.1).induction p fun q ih =>
      successor_step hPath hd q (limit_step hPath hd (isWoInit_ltSet d q) ih)
  have huniv : RealizesOn d hB Set.univ :=
    limit_step hPath hd (isWoInit_univ d) fun q _ => hall_le q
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
    exact wf_closedSumSub_mem_Lat_op d hB hd.1 hS

/-- **Theorem 11.1** (`thm:wellfounded`, finite `δ⁻¹(1)`), assembled from well-founded data
existence (`hData`), Lemma 11.3 (`hQn`), realization (`hReal`), unitary transport (`hTrans`),
Theorem 8.4 for finite posets (`hFin`), and `stmt_tv_supply` (`hSup`). -/
theorem thm_wellfounded_fin_of (hData : stmt_wf_fin_data_exists) (hQn : stmt_wf_qn)
    (hReal : stmt_wf_fin_realizes) (hTrans : stmt_count_transport)
    (hFin : stmt_tv_supply → stmt_thmDist_suff) (hSup : stmt_tv_supply) :
    stmt_thm_wellfounded_fin := by
  intro P _ _ δ hwf hδ hfin_xi hchain hinf
  classical
  rcases finite_or_infinite P with hPfin | hPinf
  · have hδtop : ∃ p : P, δ p = ⊤ := hinf.resolve_left (not_infinite_iff_finite.mpr hPfin)
    obtain ⟨T, K, hTqn, hTreal, hTdim⟩ := hFin hSup P δ hδ hchain hδtop
    exact ⟨T, K, hTqn, realizesCountable_of_realizes hTreal, hTdim⟩
  · obtain ⟨hden⟩ := @nonempty_denumerable P _ hPinf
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
    have hord_wf : WellFounded ord.lt := InvImage.wf e hwf
    have hκ_fin : Set.Finite {q : ℕ | κ q = false} := by
      rw [hκ_false]
      exact hfin_xi.preimage e.injective.injOn
    have hκ_chain : ∀ a b, κ a = false → κ b = false → ord.le a b ∨ ord.le b a := fun a b ha hb =>
      hchain (e a) (e b)
        ((hδ (e a)).resolve_right fun h => by simp [κ, h] at ha)
        ((hδ (e b)).resolve_right fun h => by simp [κ, h] at hb)
    obtain ⟨d, N, hdord, hdκ, hB, hdG⟩ := hData hSup ord κ hord_wf hκ_fin hκ_chain
    obtain ⟨T', K, hT'qn, hT'real, hT'dim⟩ :=
      hTrans d.ord d.κ (d.op hB) (hQn d hB hdG.1) (hReal d hB N hdG)
    have hT'real' : @RealizesCountable _ ℕ _ _ ord T' K := hdord ▸ hT'real
    let eIso : @OrderIso ℕ P ord.toLE _ := { toEquiv := e, map_rel_iff' := Iff.rfl }
    refine ⟨T', fun p => K (e.symm p), hT'qn,
      @realizesCountable_orderIso ell2 P ℕ _ _ _ ord T' K eIso hT'real', fun p => ?_⟩
    have hdim := hT'dim (e.symm p)
    rw [hdκ, hκ_eq (e.symm p), e.apply_symm_apply] at hdim
    exact hdim

end ISP
