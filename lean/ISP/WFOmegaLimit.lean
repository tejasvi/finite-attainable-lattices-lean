import ISP.WFOmegaDonoghue

/-!
# Theorem 11.1 (`ω + k` case): limit step

Proves `omega_limit_step` (`main.tex` l.2144–2165): if `I` is a `d.wo`-initial segment and
`RealizesOn d hB (leSet d q)` holds for every `q ∈ I`, then `RealizesOn d hB I`.

1. `kill_omega_infinite_block` removes all infinite-block coordinates from `M' = M ⊓ H_Sᗮ`.
2. If `R ∩ U` is finite, `(R ∪ F) ∩ U` is finite, so `M' ≤ H_{leSet d q_max}` and `M' = ⊥`.
3. If `R ∩ U` is infinite, `donoghue_kill_R` gives `K_R = M' ⊓ H_{R ∩ U} = ⊥`.
4. Downward induction on `Fin ctx.k` gives `(T_U ^ ctx.k) x ∈ K_R = ⊥` for all `x ∈ M'`, while
   `T_U x = 0` for `x ∈ M'` forces `x = 0` (rows of `F` kill `f_{a+1}`, then (C1) or (C2) kills
   `f_0`). Hence `M' = ⊥` and `M = H_S`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFOmegaProof

open CountOp DistG57 CountReal WFFinProof

/-- Limit step of transfinite induction for Theorem 11.1 (`ω + k` case, `main.tex` l.2144–2165). -/
theorem omega_limit_step (hPath : stmt_wf_path) (hRc : stmt_wf_Rcomp) (hDon : stmt_donoghue)
    {ctx : WFOmegaCtx} {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1} (hd : ctx.GoodOmega d)
    {I : Set ℕ} (hI : IsWoInit d I)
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
      wf_closedSumSub_mem_Lat_op d hB hd.base (isLowerSet_of_isWoInit d hd.base (isWoInit_leSet d q))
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
  set T_U : CountSp d.κ →L[ℂ] CountSp d.κ := lpProjOn d.κ U ∘L d.op hB ∘L lpProjOn d.κ U
  set M' : Submodule ℂ (CountSp d.κ) := M ⊓ (closedSumSub (countBlockSub d.κ) S)ᗮ
  obtain ⟨hM'_cl, hM'_supp, hM'_inv⟩ := comp_inv_of_sub_closedSumSub hd.base hI hM hMI hHS_le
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
  have hNoFin_M' : ∀ F0 : Set ℕ, F0.Finite → F0 ⊆ U → ∀ x ∈ M', (∀ q ∉ F0, x q = 0) → x = 0 := by
    intro F0 hF0 hF0U x hxM' hxF0
    by_cases hne : F0.Nonempty
    · let fs : Finset ℕ := hF0.toFinset
      have hfs_ne : fs.Nonempty := by
        obtain ⟨q, hq⟩ := hne; exact ⟨q, hF0.mem_toFinset.2 hq⟩
      let q_max : ℕ := @Finset.max' ℕ d.wo fs hfs_ne
      have hq_mem : q_max ∈ F0 := hF0.mem_toFinset.1 (@Finset.max'_mem ℕ d.wo fs hfs_ne)
      have hx_le : x ∈ closedSumSub (countBlockSub d.κ) (leSet d q_max) := by
        rw [mem_closedSumSub_iff]
        intro q hq
        by_cases hqF : q ∈ F0
        · exact absurd (@Finset.le_max' ℕ d.wo fs q (hF0.mem_toFinset.2 hqF)) hq
        · exact hxF0 q hqF
      have hxbot : x ∈ M' ⊓ closedSumSub (countBlockSub d.κ) (leSet d q_max) := ⟨hxM', hx_le⟩
      rwa [hM'_inter_bot q_max (hF0U hq_mem).1, Submodule.mem_bot] at hxbot
    · refine lp.ext (funext fun q => hxF0 q fun hq => hne ⟨q, hq⟩)
  -- Step 1: Kill all infinite-block coordinates in `U` by `d.wo`-induction.
  have hinf0 : ∀ i ∈ U, d.κ i = true → ∀ x ∈ M', x i = 0 := by
    intro i
    refine (gb_wf d hd.base).induction
      (C := fun i => i ∈ U → d.κ i = true → ∀ x ∈ M', x i = 0) i fun i ih hiU hiκ => ?_
    refine kill_omega_infinite_block hPath hRc hd (isConvex_of_isWoInit_diff d hd.base hI hS_low)
      hM'_cl hM'_supp hM'_inv hiU hiκ (fun y hy hyhi => ?_)
      (fun i' hi'U hi'i hi'κ => ih i' hi'i hi'U hi'κ)
    have hy_le : y ∈ closedSumSub (countBlockSub d.κ) (leSet d i) := by
      rw [mem_closedSumSub_iff]
      intro q hq
      exact hyhi q (@lt_of_not_ge ℕ d.wo _ _ hq)
    have hmem : y ∈ M' ⊓ closedSumSub (countBlockSub d.κ) (leSet d i) := ⟨hy, hy_le⟩
    rwa [hM'_inter_bot i hiU.1, Submodule.mem_bot] at hmem
  -- Step 2: Prove `M' = ⊥`.
  have hM'_bot : M' = ⊥ := by
    by_cases hRU_fin : (ctx.R ∩ U).Finite
    · have hRF_fin : ((ctx.R ∪ ctx.F) ∩ U).Finite := by
        have hF_fin : ctx.F.Finite := Set.finite_range ctx.f
        have hsub : (ctx.R ∪ ctx.F) ∩ U ⊆ (ctx.R ∩ U) ∪ ctx.F := by
          rintro q ⟨hR | hF, hqU⟩
          · exact Or.inl ⟨hR, hqU⟩
          · exact Or.inr hF
        exact (hRU_fin.union hF_fin).subset hsub
      refine (Submodule.eq_bot_iff M').2 fun x hx =>
        hNoFin_M' _ hRF_fin Set.inter_subset_right x hx fun q hq => ?_
      by_cases hqU : q ∈ U
      · by_cases hqκ : d.κ q = true
        · exact hinf0 q hqU hqκ x hx
        · rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ Bool.eq_false_iff.2 hqκ) with hR | hF
          · exact absurd ⟨Or.inl hR, hqU⟩ hq
          · exact absurd ⟨Or.inr hF, hqU⟩ hq
      · exact hM'_supp x hx q hqU
    · -- `ctx.R ∩ U` is infinite, hence an infinite final segment `{r j | j₀ ≤ j}` of `R`.
      have hR_sub_I : ctx.R ⊆ I := by
        rintro _ ⟨j, rfl⟩
        have hinf : (ctx.R ∩ U).Infinite := hRU_fin
        have hex : ∃ m, j < m ∧ ctx.r m ∈ U := by
          by_contra h
          push Not at h
          apply hinf
          refine ((Finset.range (j + 1)).image ctx.r).finite_toSet.subset ?_
          rintro _ ⟨⟨m, rfl⟩, hmU⟩
          by_cases hjm : j < m
          · exact absurd hmU (h m hjm)
          · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, Finset.mem_range.2 (by omega), rfl⟩)
        obtain ⟨m, hjm, hmU⟩ := hex
        exact hI _ _ hmU.1 (gb_lt d hd.base _ _ (hd.ord_eq ▸ ctx.hr j m hjm))
      have hU_up : ∀ j₁ j₂, j₁ ≤ j₂ → ctx.r j₁ ∈ U → ctx.r j₂ ∈ U := by
        intro j₁ j₂ h12 h1U
        refine ⟨hR_sub_I ⟨j₂, rfl⟩, fun h2S => h1U.2 (hS_low ?_ h2S)⟩
        rcases eq_or_lt_of_le h12 with rfl | hlt
        · exact d.ord.le_refl _
        · exact @le_of_lt ℕ d.ord.toPreorder _ _ (hd.ord_eq ▸ ctx.hr j₁ j₂ hlt)
      have hex_j : ∃ j : ℕ, ctx.r j ∈ U := by
        obtain ⟨q, ⟨j, rfl⟩, hqU⟩ := Set.Infinite.nonempty hRU_fin
        exact ⟨j, hqU⟩
      let j₀ : ℕ := Nat.find hex_j
      have hj₀U : ctx.r j₀ ∈ U := Nat.find_spec hex_j
      have hRU : ∀ j : ℕ, ctx.r j ∈ U ↔ j₀ ≤ j := fun j =>
        ⟨fun hjU => Nat.find_min' hex_j hjU, fun hle => hU_up j₀ j hle hj₀U⟩
      have hF_notS : ∀ a : Fin ctx.k, ctx.f a ∉ S := fun a haS =>
        hj₀U.2 (hS_low (@le_of_lt ℕ d.ord.toPreorder _ _ (hd.ord_eq ▸ ctx.hrf j₀ a)) haS)
      have hM'_proj : ∀ x ∈ M', lpProjOn d.κ U x = x := fun x hx =>
        (lpProjOn_eq_self_iff_mem_closedSumSub d.κ U x).2 (mem_closedSumSub_iff.2 (hM'_supp x hx))
      -- `K_R := M' ⊓ H_{R ∩ U}` is `T_U`-invariant, so Donoghue forces `K_R = ⊥`.
      set K_R : Submodule ℂ (CountSp d.κ) := M' ⊓ closedSumSub (countBlockSub d.κ) (ctx.R ∩ U)
      have hKR_inv : ∀ x ∈ K_R, T_U x ∈ K_R := by
        intro x hx
        refine ⟨hM'_inv x hx.1, mem_closedSumSub_iff.2 fun q hq => ?_⟩
        by_cases hqU : q ∈ U
        · by_cases hqκ : d.κ q = true
          · exact hinf0 q hqU hqκ _ (hM'_inv x hx.1)
          · rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ Bool.eq_false_iff.2 hqκ) with hqR | ⟨a, rfl⟩
            · exact absurd ⟨hqR, hqU⟩ hq
            · change lpProjOn d.κ U (d.op hB (lpProjOn d.κ U x)) (ctx.f a) = 0
              rw [lpProjOn_apply_mem d.κ hqU, hM'_proj x hx.1, wf_op_apply d hB hd.base]
              have hκa : d.κ (ctx.f a) = false := hd.κ_eq ▸ ctx.κ_f a
              have hdiag : d.diag (ctx.f a) (x (ctx.f a)) = 0 := by
                apply (toComplex hκa).injective; rw [WFBaseData.diag, toComplex_diagOp hκa, map_zero]
              rw [hdiag, zero_add]
              refine (tsum_congr fun r => ?_).trans tsum_zero
              split_ifs with hlt
              · have hr_notRU : r ∉ ctx.R ∩ U := fun hr => by
                  obtain ⟨j, rfl⟩ := hr.1
                  exact @lt_irrefl ℕ ctx.ord.toPreorder _
                    (@lt_trans ℕ ctx.ord.toPreorder _ _ _ (ctx.hrf j a) (hd.ord_eq ▸ hlt))
                rw [mem_closedSumSub_iff.1 hx.2 r hr_notRU, map_zero]
              · rfl
        · exact hM'_supp _ (hM'_inv x hx.1) q hqU
      have hKR_bot : K_R = ⊥ := donoghue_kill_R hDon hd hRU
        (hM'_cl.inter (isClosed_closedSumSub d.κ _))
        (fun x hx => mem_closedSumSub_iff.1 hx.2) hKR_inv
        (fun x hx hxs => hNoFin_M' {ctx.r j₀} (Set.finite_singleton _)
          (Set.singleton_subset_iff.2 hj₀U) x hx.1 fun q hq => hxs q hq)
      -- Downward induction on `Fin ctx.k`: `(T_U ^ ctx.k) x ∈ K_R = ⊥` for every `x ∈ M'`.
      have hnilp_F : ∀ m : ℕ, ∀ x ∈ M', ∀ a : Fin ctx.k, ctx.k - m ≤ a.1 →
          ((T_U ^ m) x) (ctx.f a) = 0 := by
        intro m
        induction m with
        | zero => intro _ _ a ha; exact absurd ha (by omega)
        | succ m ih =>
          intro x hx a ha
          have hmem : (T_U ^ m) x ∈ M' := pow_apply_mem T_U hM'_inv m x hx
          by_cases hfaU : ctx.f a ∈ U
          · rw [pow_succ', mul_apply_eq_comp]
            change lpProjOn d.κ U (d.op hB (lpProjOn d.κ U ((T_U ^ m) x))) (ctx.f a) = 0
            rw [lpProjOn_apply_mem d.κ hfaU, hM'_proj _ hmem, wf_op_apply d hB hd.base]
            have hκa : d.κ (ctx.f a) = false := hd.κ_eq ▸ ctx.κ_f a
            have hdiag : d.diag (ctx.f a) (((T_U ^ m) x) (ctx.f a)) = 0 := by
              apply (toComplex hκa).injective; rw [WFBaseData.diag, toComplex_diagOp hκa, map_zero]
            rw [hdiag, zero_add]
            refine (tsum_congr fun q => ?_).trans tsum_zero
            split_ifs with hlt
            · by_cases hqU : q ∈ U
              · by_cases hqκ : d.κ q = true
                · rw [hinf0 q hqU hqκ _ hmem, map_zero]
                · rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ Bool.eq_false_iff.2 hqκ) with
                    ⟨j, rfl⟩ | ⟨b, rfl⟩
                  · exact absurd (@lt_trans ℕ ctx.ord.toPreorder _ _ _ (ctx.hrf j a) (hd.ord_eq ▸ hlt))
                      (@lt_irrefl ℕ ctx.ord.toPreorder _)
                  · have hab : a < b := by
                      by_contra h
                      exact @not_lt_of_ge ℕ ctx.ord.toPreorder _ _ (ctx.hf_le (not_lt.1 h))
                        (hd.ord_eq ▸ hlt)
                    have hba : ctx.k - m ≤ b.1 := by
                      have hab1 : a.1 < b.1 := hab; clear hlt; omega
                    rw [ih x hx b hba, map_zero]
              · rw [hM'_supp _ hmem q hqU, map_zero]
            · rfl
          · exact hM'_supp _ (pow_apply_mem T_U hM'_inv (m + 1) x hx) _ hfaU
      have hpow_k_zero : ∀ x ∈ M', (T_U ^ ctx.k) x = 0 := fun x hx => by
        have hmem : (T_U ^ ctx.k) x ∈ K_R := by
          refine ⟨pow_apply_mem T_U hM'_inv ctx.k x hx, mem_closedSumSub_iff.2 fun q hq => ?_⟩
          by_cases hqU : q ∈ U
          · by_cases hqκ : d.κ q = true
            · exact hinf0 q hqU hqκ _ (pow_apply_mem T_U hM'_inv ctx.k x hx)
            · rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ Bool.eq_false_iff.2 hqκ) with hqR | ⟨a, rfl⟩
              · exact absurd ⟨hqR, hqU⟩ hq
              · exact hnilp_F ctx.k x hx a (by omega)
          · exact hM'_supp _ (pow_apply_mem T_U hM'_inv ctx.k x hx) q hqU
        rwa [hKR_bot, Submodule.mem_bot] at hmem
      -- `ker (T_U|_{M'}) = ⊥`: rows of `F` kill `f_{a+1}`, then (C1)/(C2) kills `f_0`.
      have hker0 : ∀ x ∈ M', T_U x = 0 → x = 0 := by
        intro x hx hTx
        have hF_succ : ∀ b : Fin ctx.k, 0 < b.1 → x (ctx.f b) = 0 := by
          intro b hb
          by_contra hxb
          have hfbU : ctx.f b ∈ U := by
            by_contra hnot; exact hxb (hM'_supp x hx _ hnot)
          have hbk : b.1 < ctx.k := b.2
          let a : Fin ctx.k := ⟨b.1 - 1, by omega⟩
          have ha_val : a.1 + 1 = b.1 := by dsimp only [a]; omega
          have hab : a < b := show a.1 < b.1 by omega
          have hfaU : ctx.f a ∈ U :=
            ⟨hI _ _ hfbU.1 (gb_lt d hd.base _ _ (hd.ord_eq ▸ ctx.hf a b hab)), hF_notS a⟩
          have hrow : T_U x (ctx.f a) = 0 := by rw [hTx]; rfl
          change lpProjOn d.κ U (d.op hB (lpProjOn d.κ U x)) (ctx.f a) = 0 at hrow
          rw [lpProjOn_apply_mem d.κ hfaU, hM'_proj x hx, wf_op_apply d hB hd.base] at hrow
          have hκa : d.κ (ctx.f a) = false := hd.κ_eq ▸ ctx.κ_f a
          have hdiag : d.diag (ctx.f a) (x (ctx.f a)) = 0 := by
            apply (toComplex hκa).injective; rw [WFBaseData.diag, toComplex_diagOp hκa, map_zero]
          rw [hdiag, zero_add] at hrow
          have hts : (∑' q : ℕ, if d.ord.lt (ctx.f a) q then d.coup (ctx.f a) q (x q) else 0) =
              d.coup (ctx.f a) (ctx.f b) (x (ctx.f b)) := by
            rw [tsum_eq_single (ctx.f b)]
            · rw [ite_eq_left (hd.ord_eq ▸ ctx.hf a b hab)]
            · intro q hq
              split_ifs with hlt
              · by_cases hxq : x q = 0
                · rw [hxq, map_zero]
                · have hqU : q ∈ U := by by_contra h; exact hxq (hM'_supp x hx q h)
                  have hqκ : d.κ q = false := by
                    by_cases h : d.κ q = true
                    · exact absurd (hinf0 q hqU h x hx) hxq
                    · exact Bool.eq_false_iff.2 h
                  by_cases hG : ctx.f a ∈ ctx.G q
                  · rcases (ctx.mem_G_of_mem_F_oneDim (hd.κ_eq ▸ hqκ)).1 hG with ⟨hsucc, hqb⟩
                    have hba : (⟨a.1 + 1, hsucc⟩ : Fin ctx.k) = b := Fin.ext ha_val
                    exact absurd (hqb.trans (congrArg ctx.f hba)) hq
                  · rw [hd.coup_zero_of_notMem _ q hG, zero_apply]
              · rfl
          rw [hts] at hrow
          have hG : ctx.f a ∈ ctx.G (ctx.f b) := by
            have hba : b = ⟨a.1 + 1, by omega⟩ := Fin.ext ha_val.symm
            rw [hba, ctx.G_f_succ]; exact Or.inl rfl
          have hκb : d.κ (ctx.f b) = false := hd.κ_eq ▸ ctx.κ_f b
          exact apply_ne_zero_of_oneDim hκb (hd.coup_ne_zero_of_mem _ _ hG) hxb hrow
        have hF_all : ∀ a : Fin ctx.k, x (ctx.f a) = 0 := by
          intro a
          by_cases ha0 : 0 < a.1
          · exact hF_succ a ha0
          · have hk : 0 < ctx.k := Nat.pos_of_ne_zero fun h => by have := a.2; omega
            have ha_eq : a = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_not_pos ha0)
            rw [ha_eq]
            by_contra hxf0
            have hf0U : ctx.f ⟨0, hk⟩ ∈ U := by
              by_contra hnot; exact hxf0 (hM'_supp x hx _ hnot)
            have hκ0 : d.κ (ctx.f ⟨0, hk⟩) = false := hd.κ_eq ▸ ctx.κ_f ⟨0, hk⟩
            by_cases hc2 : ctx.IsC2
            · -- Case (C2): `R`-rows force `‖x (r (l + 1))‖ ≥ (l + 1) ‖x (f 0)‖` for all `l ≥ j₀`.
              set c₀ : ℂ := toComplex hκ0 (x (ctx.f ⟨0, hk⟩))
              have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.2 fun h =>
                hxf0 ((toComplex hκ0).injective (by rwa [map_zero]))
              have hgrow : ∀ l, j₀ ≤ l → ((l : ℝ) + 1) * ‖c₀‖ ≤ ‖x (ctx.r (l + 1))‖ := by
                intro l hl
                have hrlU : ctx.r l ∈ U := (hRU l).2 hl
                have hκl : d.κ (ctx.r l) = false := hd.κ_eq ▸ ctx.κ_r l
                have hκl1 : d.κ (ctx.r (l + 1)) = false := hd.κ_eq ▸ ctx.κ_r (l + 1)
                have hrow : T_U x (ctx.r l) = 0 := by rw [hTx]; rfl
                change lpProjOn d.κ U (d.op hB (lpProjOn d.κ U x)) (ctx.r l) = 0 at hrow
                rw [lpProjOn_apply_mem d.κ hrlU, hM'_proj x hx, wf_op_apply d hB hd.base] at hrow
                have hdiag : d.diag (ctx.r l) (x (ctx.r l)) = 0 := by
                  apply (toComplex hκl).injective
                  rw [WFBaseData.diag, toComplex_diagOp hκl, map_zero]
                rw [hdiag, zero_add] at hrow
                have hne_rf : ctx.r (l + 1) ≠ ctx.f ⟨0, hk⟩ := fun h =>
                  Set.disjoint_left.1 ctx.disjoint_R_F ⟨l + 1, rfl⟩ (h ▸ ⟨⟨0, hk⟩, rfl⟩)
                have hts : (∑' q : ℕ, if d.ord.lt (ctx.r l) q then d.coup (ctx.r l) q (x q) else 0) =
                    d.coup (ctx.r l) (ctx.r (l + 1)) (x (ctx.r (l + 1))) +
                      d.coup (ctx.r l) (ctx.f ⟨0, hk⟩) (x (ctx.f ⟨0, hk⟩)) := by
                  have hfin : (∑' q : ℕ, if d.ord.lt (ctx.r l) q then d.coup (ctx.r l) q (x q) else 0) =
                      ∑ q ∈ ({ctx.r (l + 1), ctx.f ⟨0, hk⟩} : Finset ℕ),
                        if d.ord.lt (ctx.r l) q then d.coup (ctx.r l) q (x q) else 0 := by
                    refine tsum_eq_sum fun q hq => ?_
                    have hq1 : q ≠ ctx.r (l + 1) := fun h => hq (by simp [h])
                    have hq2 : q ≠ ctx.f ⟨0, hk⟩ := fun h => hq (by simp [h])
                    split_ifs with hlt
                    · by_cases hxq : x q = 0
                      · rw [hxq, map_zero]
                      · have hqU : q ∈ U := by by_contra h; exact hxq (hM'_supp x hx q h)
                        have hqκ : d.κ q = false := by
                          by_cases h : d.κ q = true
                          · exact absurd (hinf0 q hqU h x hx) hxq
                          · exact Bool.eq_false_iff.2 h
                        by_cases hG : ctx.r l ∈ ctx.G q
                        · rcases (ctx.mem_G_of_mem_R_oneDim (hd.κ_eq ▸ hqκ)).1 hG with h1 | ⟨_, hk', h2⟩
                          · exact absurd h1 hq1
                          · exact absurd h2 hq2
                        · rw [hd.coup_zero_of_notMem _ q hG, zero_apply]
                    · rfl
                  rw [hfin, Finset.sum_pair hne_rf,
                    ite_eq_left (hd.ord_eq ▸ ctx.hr l (l + 1) (Nat.lt_succ_self l)),
                    ite_eq_left (hd.ord_eq ▸ ctx.hrf l ⟨0, hk⟩)]
                rw [hts] at hrow
                have h1 := congrArg (toComplex hκl) hrow
                rw [map_add, map_zero, ← blockAsC_eq_toComplex hκl, ← blockAsC_eq_toComplex hκl,
                  hd.coup_R_step l, hd.coup_f0_R hc2 hk l, blockAsC_eq_toComplex hκl1,
                  blockAsC_eq_toComplex hκ0] at h1
                have heq : (hd.w l : ℂ) * toComplex hκl1 (x (ctx.r (l + 1))) = -(hd.χ l : ℂ) * c₀ := by
                  have := eq_neg_of_add_eq_zero_left h1; rw [neg_mul]; exact this
                have hnrm := congrArg norm heq
                rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (hd.w_pos l).le, Real.norm_of_nonneg (hd.χ_pos l).le,
                  (toComplex hκl1).norm_map] at hnrm
                have hwχ : ((l : ℝ) + 1) * hd.w l ≤ hd.χ l := by
                  have := (le_div_iff₀ (show (0 : ℝ) < (l : ℝ) + 1 by positivity)).1 (hd.w_le_χ hc2 l)
                  linarith
                have hle : ((l : ℝ) + 1) * hd.w l * ‖c₀‖ ≤ hd.w l * ‖x (ctx.r (l + 1))‖ := by
                  rw [hnrm]; exact mul_le_mul_of_nonneg_right hwχ (norm_nonneg _)
                have hle' : hd.w l * (((l : ℝ) + 1) * ‖c₀‖) ≤ hd.w l * ‖x (ctx.r (l + 1))‖ := by
                  linarith
                exact le_of_mul_le_mul_left hle' (hd.w_pos l)
              let l : ℕ := max j₀ (Nat.ceil (‖x‖ / ‖c₀‖)) + 1
              have h1 := hgrow l (by omega)
              have h2 : ‖x (ctx.r (l + 1))‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x _
              have h3 : ‖x‖ / ‖c₀‖ < (l : ℝ) + 1 := by
                have hceil : ‖x‖ / ‖c₀‖ ≤ (Nat.ceil (‖x‖ / ‖c₀‖) : ℝ) := Nat.le_ceil _
                have hlcast : (Nat.ceil (‖x‖ / ‖c₀‖) : ℝ) < (l : ℝ) + 1 := by
                  exact_mod_cast (show Nat.ceil (‖x‖ / ‖c₀‖) < l + 1 by omega)
                linarith
              have h4 : ‖x‖ < ((l : ℝ) + 1) * ‖c₀‖ := by
                rwa [div_lt_iff₀ hc₀_pos] at h3
              linarith
            · -- Case (C1): a minimal upper bound `p < f 0` has `d.κ p = true`, `p ∈ U`, killing `f 0`.
              obtain ⟨p, hpmin, hpκ, hpf0⟩ := ctx.not_isC2_exists_inf_minUB hc2 hk
              have hpU : p ∈ U := ⟨hI p _ hf0U.1 (gb_lt d hd.base p _ (hd.ord_eq ▸ hpf0)),
                fun hpS => hj₀U.2 (hS_low (hd.ord_eq ▸ hpmin.1 j₀) hpS)⟩
              have hpκd : d.κ p = true := hd.κ_eq ▸ hpκ
              have hrow : T_U x p = 0 := by rw [hTx]; rfl
              change lpProjOn d.κ U (d.op hB (lpProjOn d.κ U x)) p = 0 at hrow
              rw [lpProjOn_apply_mem d.κ hpU, hM'_proj x hx, wf_op_apply d hB hd.base,
                hinf0 p hpU hpκd x hx, map_zero, zero_add] at hrow
              have hts : (∑' q : ℕ, if d.ord.lt p q then d.coup p q (x q) else 0) =
                  d.coup p (ctx.f ⟨0, hk⟩) (x (ctx.f ⟨0, hk⟩)) := by
                rw [tsum_eq_single (ctx.f ⟨0, hk⟩)]
                · rw [ite_eq_left (hd.ord_eq ▸ hpf0)]
                · intro q hq
                  split_ifs with hlt
                  · by_cases hxq : x q = 0
                    · rw [hxq, map_zero]
                    · have hqU : q ∈ U := by by_contra h; exact hxq (hM'_supp x hx q h)
                      have hqκ : d.κ q = false := by
                        by_cases h : d.κ q = true
                        · exact absurd (hinf0 q hqU h x hx) hxq
                        · exact Bool.eq_false_iff.2 h
                      rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ hqκ) with ⟨j, rfl⟩ | ⟨b, rfl⟩
                      · exact absurd (@lt_of_le_of_lt ℕ ctx.ord.toPreorder _ _ _ (hpmin.1 j)
                          (hd.ord_eq ▸ hlt)) (@lt_irrefl ℕ ctx.ord.toPreorder _)
                      · have hb0 : 0 < b.1 := Nat.pos_of_ne_zero fun h => hq (congrArg ctx.f (Fin.ext h))
                        rw [hF_succ b hb0, map_zero]
                  · rfl
              rw [hts] at hrow
              have hpG : p ∈ ctx.G (ctx.f ⟨0, hk⟩) := by
                rw [ctx.G_f_zero hk, ite_eq_right hc2]
                exact ⟨hpf0, ctx.not_belowR_of_mem_UB hpmin.1⟩
              exact apply_ne_zero_of_oneDim hκ0 (hd.coup_ne_zero_of_mem _ _ hpG) hxf0 hrow
        have hxKR : x ∈ K_R := by
          refine ⟨hx, mem_closedSumSub_iff.2 fun q hq => ?_⟩
          by_cases hqU : q ∈ U
          · by_cases hqκ : d.κ q = true
            · exact hinf0 q hqU hqκ x hx
            · rcases ctx.mem_R_or_F_of_false (hd.κ_eq ▸ Bool.eq_false_iff.2 hqκ) with hqR | ⟨a, rfl⟩
              · exact absurd ⟨hqR, hqU⟩ hq
              · exact hF_all a
          · exact hM'_supp x hx q hqU
        rwa [hKR_bot, Submodule.mem_bot] at hxKR
      -- Combine `(T_U ^ ctx.k) x = 0` with `ker (T_U|_{M'}) = ⊥` to get `M' = ⊥`.
      have hpow_inj : ∀ m : ℕ, ∀ x ∈ M', (T_U ^ m) x = 0 → x = 0 := by
        intro m
        induction m with
        | zero => intro x _ h; rwa [pow_zero, one_apply_eq_self] at h
        | succ m ih =>
          intro x hx h
          rw [pow_succ', mul_apply_eq_comp] at h
          exact ih x hx (hker0 _ (pow_apply_mem T_U hM'_inv m x hx) h)
      exact (Submodule.eq_bot_iff M').2 fun x hx => hpow_inj ctx.k x hx (hpow_k_zero x hx)
  refine ⟨S, hS_low, hS_sub, le_antisymm ?_ hHS_le⟩
  intro x hxM
  have hxS : lpProjOn d.κ S x ∈ closedSumSub (countBlockSub d.κ) S :=
    lpProjOn_mem_closedSumSub d.κ S x
  have hxSc_mem : lpProjOn d.κ Sᶜ x ∈ M' := by
    refine ⟨?_, ?_⟩
    · rw [eq_sub_of_add_eq' (lpProjOn_add_compl d.κ S x)]
      exact M.sub_mem hxM (hHS_le hxS)
    · rw [orthogonal_closedSumSub]; exact lpProjOn_mem_closedSumSub d.κ Sᶜ x
  rw [hM'_bot, Submodule.mem_bot] at hxSc_mem
  have hxeq : x = lpProjOn d.κ S x := by
    have := lpProjOn_add_compl d.κ S x
    rw [hxSc_mem, add_zero] at this
    exact this.symm
  rw [hxeq]
  exact hxS

end WFOmegaProof

end ISP
