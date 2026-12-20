import ISP.Spec22
import ISP.CountNec
import ISP.WFFinAux

/-!
# Theorem 11.7: interval compression for Lemma 11.8 (`stmt_runblock`) and `Ξ`-identification

1. For a nonempty well-ordered `(α, <)` and `W` on `ℓ²(α) = lp (fun _ : α => ℂ) 2` satisfying `(W2)`
   (`Lat W = {ell2Sub I | I initial segment of α}`), every nonzero closed subspace `N ≤ ell2Sub Y`
   invariant under the interval compression `W_Y = ell2ProjOn Y ∘L W ∘L ell2ProjOn Y` (for an
   interval `Y ⊆ α`) contains the basis vector `lp.single 2 (min Y) 1`.
2. For `κ : ℕ → Bool` and `α = {q : ℕ // κ q = false}`, the bounded linear maps `xiToLp` and
   `lpToXi` identify `H_Ξ = closedSumSub (countBlockSub κ) {q | κ q = false}` unitarily with
   `ℓ²(α)`, intertwining `lpProjOn κ S` with `ell2ProjOn {γ : α | γ.1 ∈ S}` and preserving powers
   and operator norms of interval compressions.
-/

namespace ISP

open scoped InnerProductSpace

namespace WFThmFProof

open CountOp

/-! ### Subspaces and interval compressions on `ℓ²(α)` -/

section RunblockInterval

variable {α : Type}

/-- Standard basis vector `e_γ` in `ℓ²(α) = lp (fun _ : α => ℂ) 2`. -/
noncomputable def eAlpha (γ : α) : lp (fun _ : α => ℂ) 2 := by
  classical
  exact lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ)

/-- The closed coordinate subspace `H_I ⊆ ℓ²(α)` spanned by `{e_γ : γ ∈ I}`. -/
noncomputable def ell2Sub (I : Set α) : Submodule ℂ (lp (fun _ : α => ℂ) 2) :=
  (⨆ γ ∈ I, Submodule.span ℂ {eAlpha γ}).topologicalClosure

theorem eAlpha_apply_self (γ : α) : eAlpha γ γ = 1 := by
  classical
  unfold eAlpha
  exact lp.single_apply_self (E := fun _ : α => ℂ) 2 γ (1 : ℂ)

theorem eAlpha_apply_ne {γ β : α} (h : β ≠ γ) : eAlpha γ β = 0 := by
  classical
  unfold eAlpha
  rw [lp.single_apply (E := fun _ : α => ℂ) 2 γ (1 : ℂ) β, Pi.single_eq_of_ne h]

theorem isClosed_ell2Sub (I : Set α) : IsClosed (ell2Sub I : Set (lp (fun _ : α => ℂ) 2)) :=
  Submodule.isClosed_topologicalClosure _

theorem single_mem_ell2Sub {I : Set α} {γ : α} (hγ : γ ∈ I) : eAlpha γ ∈ ell2Sub I :=
  Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem γ
    (Submodule.mem_iSup_of_mem hγ (Submodule.mem_span_singleton_self _)))

theorem inner_single_left (γ : α) (x : lp (fun _ : α => ℂ) 2) :
    ⟪eAlpha γ, x⟫_ℂ = x γ := by
  rw [lp.inner_eq_tsum, tsum_eq_single γ]
  · rw [eAlpha_apply_self]; simp [RCLike.inner_apply]
  · intro β hβ; rw [eAlpha_apply_ne hβ, inner_zero_left]

/-- Membership in `ell2Sub I` is equivalent to vanishing outside `I`. -/
theorem mem_ell2Sub_iff {I : Set α} {x : lp (fun _ : α => ℂ) 2} :
    x ∈ ell2Sub I ↔ ∀ γ ∉ I, x γ = 0 := by
  classical
  constructor
  · intro hx
    let ev : α → (lp (fun _ : α => ℂ) 2 →L[ℂ] ℂ) := fun γ =>
      LinearMap.mkContinuous
        { toFun := fun y => y γ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        1 fun y => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) y γ
    let Z : Submodule ℂ (lp (fun _ : α => ℂ) 2) :=
      ⨅ (γ : α) (_ : γ ∉ I), LinearMap.ker (ev γ : lp (fun _ : α => ℂ) 2 →ₗ[ℂ] ℂ)
    have hZ_closed : IsClosed (Z : Set (lp (fun _ : α => ℂ) 2)) := by
      have hcoe : (Z : Set (lp (fun _ : α => ℂ) 2)) = ⋂ (γ : α) (_ : γ ∉ I), (ev γ) ⁻¹' {0} := by
        ext y
        simp only [Z, Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, LinearMap.mem_ker,
          Set.mem_preimage, Set.mem_singleton_iff]
        rfl
      rw [hcoe]
      exact isClosed_iInter fun γ => isClosed_iInter fun _ =>
        isClosed_singleton.preimage (ev γ).continuous
    have hle : (⨆ γ ∈ I, Submodule.span ℂ {eAlpha γ}) ≤ Z := by
      refine iSup₂_le fun γ hγ => (Submodule.span_singleton_le_iff_mem _ _).2 ?_
      refine (Submodule.mem_iInf _).2 fun β => (Submodule.mem_iInf _).2 fun hβ => ?_
      exact eAlpha_apply_ne (fun h => hβ (h ▸ hγ))
    have hmem := (Submodule.topologicalClosure_minimal _ hle hZ_closed) hx
    intro γ hγ
    exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hmem γ) hγ
  · intro hx
    have hcl : (ell2Sub I)ᗮᗮ = ell2Sub I := by
      rw [Submodule.orthogonal_orthogonal_eq_closure,
        (isClosed_ell2Sub I).submodule_topologicalClosure_eq]
    rw [← hcl, Submodule.mem_orthogonal]
    intro z hz
    rw [lp.inner_eq_tsum]
    refine (tsum_congr fun γ => ?_).trans tsum_zero
    by_cases hγ : γ ∈ I
    · have hzγ : z γ = 0 := by
        rw [← inner_single_left γ z]
        exact Submodule.inner_right_of_mem_orthogonal (single_mem_ell2Sub hγ) hz
      rw [hzγ, inner_zero_left]
    · rw [hx γ hγ, inner_zero_right]

theorem ell2ProjOn_apply (Y : Set α) (x : lp (fun _ : α => ℂ) 2) (γ : α) :
    ell2ProjOn Y x γ = by classical exact if γ ∈ Y then x γ else 0 := by
  classical
  change (if γ ∈ Y then x γ else 0) = _
  rfl

theorem ell2ProjOn_apply_mem {Y : Set α} {γ : α} (hγ : γ ∈ Y) (x : lp (fun _ : α => ℂ) 2) :
    ell2ProjOn Y x γ = x γ := by
  classical
  rw [ell2ProjOn_apply, ite_eq_left hγ]

theorem ell2ProjOn_apply_notMem {Y : Set α} {γ : α} (hγ : γ ∉ Y) (x : lp (fun _ : α => ℂ) 2) :
    ell2ProjOn Y x γ = 0 := by
  classical
  rw [ell2ProjOn_apply, ite_eq_right hγ]

theorem ell2ProjOn_eq_self_of_mem {Y : Set α} {x : lp (fun _ : α => ℂ) 2} (hx : x ∈ ell2Sub Y) :
    ell2ProjOn Y x = x := by
  refine lp.ext (funext fun γ => ?_)
  by_cases hγ : γ ∈ Y
  · exact ell2ProjOn_apply_mem hγ x
  · rw [ell2ProjOn_apply_notMem hγ, mem_ell2Sub_iff.1 hx γ hγ]

theorem ell2ProjOn_mem_ell2Sub (Y : Set α) (x : lp (fun _ : α => ℂ) 2) :
    ell2ProjOn Y x ∈ ell2Sub Y :=
  mem_ell2Sub_iff.2 fun _ hγ => ell2ProjOn_apply_notMem hγ x

theorem isOrtho_ell2Sub_of_disjoint {I J : Set α} (h : Disjoint I J) :
    ell2Sub I ⟂ ell2Sub J := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun γ => ?_).trans tsum_zero
  by_cases hγ : γ ∈ I
  · rw [mem_ell2Sub_iff.1 hy γ (Set.disjoint_left.1 h hγ), inner_zero_right]
  · rw [mem_ell2Sub_iff.1 hx γ hγ, inner_zero_left]

/-- Interval-compression corollary of `(W2)`: if `W` satisfies `(W2)` on a well-ordered `α`,
`Y ⊆ α` is a nonempty interval, and `N ≤ ell2Sub Y` is a nonzero closed `W_Y`-invariant subspace,
then `eAlpha (hwf.min Y hYne) ∈ N`. -/
theorem runblock_interval_min [LinearOrder α] (hwf : WellFounded ((· < ·) : α → α → Prop))
    {W : lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2}
    (hW2 : Lat W = {M | ∃ I : Set α, (∀ a b, b ∈ I → a < b → a ∈ I) ∧ M = ell2Sub I})
    {Y : Set α} (hY_int : ∀ a b c, a ∈ Y → c ∈ Y → a ≤ b → b ≤ c → b ∈ Y) (hYne : Y.Nonempty)
    {N : Submodule ℂ (lp (fun _ : α => ℂ) 2)} (hN_cl : IsClosed (N : Set (lp (fun _ : α => ℂ) 2)))
    (hN_le : N ≤ ell2Sub Y) (hN_ne : N ≠ ⊥)
    (hN_inv : ∀ x ∈ N, (ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) x ∈ N) :
    eAlpha (hwf.min Y hYne) ∈ N := by
  set I₁ : Set α := {a : α | ∃ b ∈ Y, a < b} \ Y
  set I₂ : Set α := I₁ ∪ Y
  have hI₁_init : ∀ a b, b ∈ I₁ → a < b → a ∈ I₁ := fun a b ⟨⟨c, hcY, hbc⟩, hbY⟩ hab =>
    ⟨⟨c, hcY, hab.trans hbc⟩, fun haY => hbY (hY_int a b c haY hcY hab.le hbc.le)⟩
  have hI₂_init : ∀ a b, b ∈ I₂ → a < b → a ∈ I₂ := fun a b hb hab => by
    rcases hb with hb1 | hbY
    · exact Or.inl (hI₁_init a b hb1 hab)
    · by_cases haY : a ∈ Y
      · exact Or.inr haY
      · exact Or.inl ⟨⟨b, hbY, hab⟩, haY⟩
  have hdisj : Disjoint I₁ Y := Set.disjoint_left.2 fun _ h => h.2
  have hI₁_lat : ell2Sub I₁ ∈ Lat W := by rw [hW2]; exact ⟨I₁, hI₁_init, rfl⟩
  have hI₂_lat : ell2Sub I₂ ∈ Lat W := by rw [hW2]; exact ⟨I₂, hI₂_init, rfl⟩
  have horth : ell2Sub I₁ ⟂ N :=
    Submodule.isOrtho_iff_inner_eq.2 fun x hx y hy =>
      (isOrtho_ell2Sub_of_disjoint hdisj).inner_eq hx (hN_le hy)
  have hsup_lat : ell2Sub I₁ ⊔ N ∈ Lat W := by
    refine ⟨CountNecProof.isClosed_sup_of_isOrtho (isClosed_ell2Sub I₁) hN_cl horth, fun z hz => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (hI₁_lat.2 a ha)) ?_
    have hb2 : b ∈ ell2Sub I₂ := mem_ell2Sub_iff.2 fun γ hγ =>
      mem_ell2Sub_iff.1 (hN_le hb) γ fun hγY => hγ (Or.inr hγY)
    have hWb2 : W b ∈ ell2Sub I₂ := hI₂_lat.2 b hb2
    have hdecomp : W b = ell2ProjOn I₁ (W b) + (ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) b := by
      change W b = ell2ProjOn I₁ (W b) + ell2ProjOn Y (W (ell2ProjOn Y b))
      rw [ell2ProjOn_eq_self_of_mem (hN_le hb)]
      refine lp.ext (funext fun γ => ?_)
      change W b γ = ell2ProjOn I₁ (W b) γ + ell2ProjOn Y (W b) γ
      by_cases hγ1 : γ ∈ I₁
      · rw [ell2ProjOn_apply_mem hγ1, ell2ProjOn_apply_notMem (Set.disjoint_left.1 hdisj hγ1),
          add_zero]
      · by_cases hγY : γ ∈ Y
        · rw [ell2ProjOn_apply_notMem hγ1, ell2ProjOn_apply_mem hγY, zero_add]
        · rw [ell2ProjOn_apply_notMem hγ1, ell2ProjOn_apply_notMem hγY, add_zero,
            mem_ell2Sub_iff.1 hWb2 γ (fun h => h.elim hγ1 hγY)]
    rw [hdecomp]
    exact Submodule.add_mem_sup (ell2ProjOn_mem_ell2Sub I₁ _) (hN_inv b hb)
  rw [hW2] at hsup_lat
  obtain ⟨I, hI_init, hI_eq⟩ := hsup_lat
  have hI₁I : I₁ ⊆ I := fun γ hγ => by
    by_contra hnot
    have hmem : eAlpha γ ∈ ell2Sub I :=
      hI_eq ▸ Submodule.mem_sup_left (single_mem_ell2Sub hγ)
    have h0 : eAlpha γ γ = 0 := mem_ell2Sub_iff.1 hmem γ hnot
    rw [eAlpha_apply_self] at h0
    exact one_ne_zero h0
  have hII₂ : I ⊆ I₂ := fun γ hγ => by
    by_contra hnot
    have hmem : eAlpha γ ∈ ell2Sub I₁ ⊔ N := hI_eq ▸ single_mem_ell2Sub hγ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
    have h0 : eAlpha γ γ = 0 := by
      rw [← hab]
      change a γ + b γ = 0
      rw [mem_ell2Sub_iff.1 ha γ (fun h => hnot (Or.inl h)),
        mem_ell2Sub_iff.1 (hN_le hb) γ (fun h => hnot (Or.inr h)), add_zero]
    rw [eAlpha_apply_self] at h0
    exact one_ne_zero h0
  have hex : ∃ γ₁ ∈ I, γ₁ ∈ Y := by
    by_contra hall
    push Not at hall
    have hIeq : I = I₁ := Set.Subset.antisymm (fun γ hγ => (hII₂ hγ).resolve_right (hall γ hγ)) hI₁I
    apply hN_ne
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have hx1 : x ∈ ell2Sub I₁ := by rw [← hIeq, ← hI_eq]; exact Submodule.mem_sup_right hx
    exact inner_self_eq_zero.1 (horth.inner_eq hx1 hx)
  obtain ⟨γ₁, hγ₁I, hγ₁Y⟩ := hex
  set γ₀ := hwf.min Y hYne
  have hγ₀Y : γ₀ ∈ Y := hwf.min_mem Y hYne
  have hγ₀_le : γ₀ ≤ γ₁ := le_of_not_gt (hwf.not_lt_min Y hγ₁Y)
  have hγ₀I : γ₀ ∈ I := by
    rcases eq_or_lt_of_le hγ₀_le with rfl | hlt
    · exact hγ₁I
    · exact hI_init γ₀ γ₁ hγ₁I hlt
  have hmem : eAlpha γ₀ ∈ ell2Sub I₁ ⊔ N := hI_eq ▸ single_mem_ell2Sub hγ₀I
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
  have ha0 : a = 0 := by
    have h1 : ⟪a, a + b⟫_ℂ = 0 := by
      rw [hab]
      exact (isOrtho_ell2Sub_of_disjoint hdisj).inner_eq ha (single_mem_ell2Sub hγ₀Y)
    rw [inner_add_right, horth.inner_eq ha hb, add_zero] at h1
    exact inner_self_eq_zero.1 h1
  rw [ha0, zero_add] at hab
  rwa [← hab]

end RunblockInterval

/-! ### Unitary identification between `H_Ξ ≤ CountSp κ` and `ℓ²({q // κ q = false})` -/

section XiEquiv

variable (κ : ℕ → Bool)

/-- Coordinate projection from `CountSp κ` to `ℓ²({q // κ q = false})`. -/
noncomputable def xiToLp : CountSp κ →L[ℂ] lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2 := by
  have hmem : ∀ x : CountSp κ, Memℓp (fun γ : {q : ℕ // κ q = false} => blockAsC (κ γ.1) (x γ.1)) 2 :=
    fun x => by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [memℓp_gen_iff hp]; simp only [h2]
      have hx := (memℓp_gen_iff hp).mp (lp.memℓp x); simp only [h2] at hx
      refine (hx.comp_injective Subtype.val_injective).congr fun γ => ?_
      change ‖x γ.1‖ ^ (2 : ℝ) = ‖blockAsC (κ γ.1) (x γ.1)‖ ^ (2 : ℝ)
      rw [WFFinProof.blockAsC_eq_toComplex γ.2, (DistG57.toComplex γ.2).norm_map]
  refine LinearMap.mkContinuous
    { toFun := fun x => ⟨fun γ => blockAsC (κ γ.1) (x γ.1), hmem x⟩
      map_add' := fun x y => by
        ext γ
        change blockAsC (κ γ.1) (x γ.1 + y γ.1) = blockAsC (κ γ.1) (x γ.1) + blockAsC (κ γ.1) (y γ.1)
        rw [WFFinProof.blockAsC_eq_toComplex γ.2, WFFinProof.blockAsC_eq_toComplex γ.2,
          WFFinProof.blockAsC_eq_toComplex γ.2, map_add]
      map_smul' := fun c x => by
        ext γ
        change blockAsC (κ γ.1) (c • x γ.1) = c * blockAsC (κ γ.1) (x γ.1)
        rw [WFFinProof.blockAsC_eq_toComplex γ.2, WFFinProof.blockAsC_eq_toComplex γ.2,
          map_smul, smul_eq_mul] }
    1 fun x => by
      rw [one_mul]
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]; simp only [h2]
      have hx := (memℓp_gen_iff hp).mp (lp.memℓp x); simp only [h2] at hx
      refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by norm_num)
      change ∑' γ : {q : ℕ // κ q = false}, ‖blockAsC (κ γ.1) (x γ.1)‖ ^ (2 : ℝ) ≤ _
      have heq : ∑' γ : {q : ℕ // κ q = false}, ‖blockAsC (κ γ.1) (x γ.1)‖ ^ (2 : ℝ) =
          ∑' γ : {q : ℕ // κ q = false}, ‖x γ.1‖ ^ (2 : ℝ) :=
        tsum_congr fun γ => by
          rw [WFFinProof.blockAsC_eq_toComplex γ.2, (DistG57.toComplex γ.2).norm_map]
      rw [heq]
      exact tsum_comp_le_tsum_of_inj hx (fun _ => by positivity) Subtype.val_injective

/-- Isometric inclusion of `ℓ²({q // κ q = false})` onto `H_Ξ ≤ CountSp κ`. -/
noncomputable def lpToXi : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2 →L[ℂ] CountSp κ := by
  classical
  have hmem : ∀ y : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2,
      Memℓp (fun q : ℕ => if hq : κ q = false then (DistG57.toComplex hq).symm (y ⟨q, hq⟩) else 0) 2 :=
    fun y => by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [memℓp_gen_iff hp]; simp only [h2]
      have hy := (memℓp_gen_iff hp).mp (lp.memℓp y); simp only [h2] at hy
      have hinj : Function.Injective (Subtype.val : {q : ℕ // κ q = false} → ℕ) :=
        Subtype.val_injective
      have h1 : Summable fun q : ℕ =>
          if hq : κ q = false then ‖y ⟨q, hq⟩‖ ^ (2 : ℝ) else 0 := by
        refine (hinj.summable_iff (f := fun q : ℕ =>
          if hq : κ q = false then ‖y ⟨q, hq⟩‖ ^ (2 : ℝ) else 0) ?_).1 ?_
        · intro q hnot
          have hq : ¬ κ q = false := fun h => hnot ⟨⟨q, h⟩, rfl⟩
          rw [dite_eq_right hq]
        · exact hy.congr fun γ => by simp only [Function.comp_apply, dite_eq_left γ.2]
      exact h1.congr fun q => by
        by_cases hq : κ q = false
        · rw [dite_eq_left hq, dite_eq_left hq, LinearIsometryEquiv.norm_map]
        · rw [dite_eq_right hq, dite_eq_right hq, norm_zero, Real.zero_rpow (by norm_num)]
  refine LinearMap.mkContinuous
    { toFun := fun y =>
        ⟨fun q => if hq : κ q = false then (DistG57.toComplex hq).symm (y ⟨q, hq⟩) else 0, hmem y⟩
      map_add' := fun y₁ y₂ => by
        ext q
        dsimp only [lp.coeFn_add, Pi.add_apply]
        by_cases hq : κ q = false
        · simp only [dite_eq_left hq, ← map_add]
        · simp [dite_eq_right hq]
      map_smul' := fun c y => by
        ext q
        dsimp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        by_cases hq : κ q = false
        · simp only [dite_eq_left hq, ← map_smul]
        · simp [dite_eq_right hq] }
    1 fun y => by
      rw [one_mul]
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]; simp only [h2]
      refine le_of_eq (congrArg (· ^ (1 / (2 : ℝ))) ?_)
      have hinj : Function.Injective (Subtype.val : {q : ℕ // κ q = false} → ℕ) :=
        Subtype.val_injective
      have hts := hinj.tsum_eq
        (f := fun q : ℕ =>
          ‖if hq : κ q = false then (DistG57.toComplex hq).symm (y ⟨q, hq⟩) else 0‖ ^ (2 : ℝ))
        (fun q hsupp => by
          by_cases hκ : κ q = false
          · exact ⟨⟨q, hκ⟩, rfl⟩
          · exfalso
            apply hsupp
            dsimp only
            rw [dite_eq_right hκ, norm_zero, Real.zero_rpow (by norm_num)])
      change ∑' q : ℕ, ‖if hq : κ q = false then (DistG57.toComplex hq).symm (y ⟨q, hq⟩) else 0‖ ^
          (2 : ℝ) = _
      rw [← hts]
      exact tsum_congr fun γ => by simp only [dite_eq_left γ.2, LinearIsometryEquiv.norm_map]

theorem xiToLp_apply (x : CountSp κ) (γ : {q : ℕ // κ q = false}) :
    xiToLp κ x γ = blockAsC (κ γ.1) (x γ.1) := rfl

theorem lpToXi_apply_mem (y : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2) {q : ℕ}
    (hq : κ q = false) : lpToXi κ y q = (DistG57.toComplex hq).symm (y ⟨q, hq⟩) := by
  change (if h : κ q = false then (DistG57.toComplex h).symm (y ⟨q, h⟩) else 0) = _
  rw [dite_eq_left hq]

theorem lpToXi_apply_notMem (y : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2) {q : ℕ}
    (hq : κ q ≠ false) : lpToXi κ y q = 0 := by
  change (if h : κ q = false then (DistG57.toComplex h).symm (y ⟨q, h⟩) else 0) = 0
  rw [dite_eq_right hq]

theorem xiToLp_lpToXi (y : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2) :
    xiToLp κ (lpToXi κ y) = y := by
  refine lp.ext (funext fun γ => ?_)
  rw [xiToLp_apply, lpToXi_apply_mem κ y γ.2, WFFinProof.blockAsC_eq_toComplex γ.2,
    LinearIsometryEquiv.apply_symm_apply]

theorem lpToXi_xiToLp (x : CountSp κ) :
    lpToXi κ (xiToLp κ x) = lpProjOn κ {q : ℕ | κ q = false} x := by
  refine lp.ext (funext fun q => ?_)
  by_cases hq : κ q = false
  · rw [lpToXi_apply_mem κ _ hq, xiToLp_apply, WFFinProof.blockAsC_eq_toComplex hq,
      LinearIsometryEquiv.symm_apply_apply, lpProjOn_apply_mem κ hq]
  · rw [lpToXi_apply_notMem κ _ hq, lpProjOn_apply_notMem κ hq]

theorem norm_xiToLp_le (x : CountSp κ) : ‖xiToLp κ x‖ ≤ ‖x‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]; simp only [h2]
  have hx := (memℓp_gen_iff hp).mp (lp.memℓp x); simp only [h2] at hx
  refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by norm_num)
  have heq : ∑' γ : {q : ℕ // κ q = false}, ‖xiToLp κ x γ‖ ^ (2 : ℝ) =
      ∑' γ : {q : ℕ // κ q = false}, ‖x γ.1‖ ^ (2 : ℝ) :=
    tsum_congr fun γ => by
      rw [xiToLp_apply, WFFinProof.blockAsC_eq_toComplex γ.2, (DistG57.toComplex γ.2).norm_map]
  rw [heq]
  exact tsum_comp_le_tsum_of_inj hx (fun _ => by positivity) Subtype.val_injective

theorem norm_lpToXi (y : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2) :
    ‖lpToXi κ y‖ = ‖y‖ := by
  have h1 : ‖lpToXi κ y‖ ≤ ‖y‖ := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]; simp only [h2]
    refine le_of_eq (congrArg (· ^ (1 / (2 : ℝ))) ?_)
    have hinj : Function.Injective (Subtype.val : {q : ℕ // κ q = false} → ℕ) :=
      Subtype.val_injective
    have hts := hinj.tsum_eq (f := fun q : ℕ => ‖lpToXi κ y q‖ ^ (2 : ℝ)) fun q hsupp => by
      by_cases hκ : κ q = false
      · exact ⟨⟨q, hκ⟩, rfl⟩
      · exfalso; apply hsupp; dsimp only
        rw [lpToXi_apply_notMem κ y hκ, norm_zero, Real.zero_rpow (by norm_num)]
    rw [← hts]
    exact tsum_congr fun γ => by rw [lpToXi_apply_mem κ y γ.2, LinearIsometryEquiv.norm_map]
  have h2 : ‖y‖ ≤ ‖lpToXi κ y‖ := by
    conv_lhs => rw [← xiToLp_lpToXi κ y]
    exact norm_xiToLp_le κ (lpToXi κ y)
  exact le_antisymm h1 h2

theorem xiToLp_lpProjOn_lpToXi (S : Set ℕ) :
    xiToLp κ ∘L lpProjOn κ S ∘L lpToXi κ = ell2ProjOn {γ : {q : ℕ // κ q = false} | γ.1 ∈ S} := by
  refine ContinuousLinearMap.ext fun y => lp.ext (funext fun γ => ?_)
  change blockAsC (κ γ.1) (lpProjOn κ S (lpToXi κ y) γ.1) = _
  by_cases hγ : γ.1 ∈ S
  · rw [lpProjOn_apply_mem κ hγ, lpToXi_apply_mem κ y γ.2, WFFinProof.blockAsC_eq_toComplex γ.2,
      LinearIsometryEquiv.apply_symm_apply, ell2ProjOn_apply_mem (show γ ∈ {γ' | γ'.1 ∈ S} from hγ)]
  · rw [lpProjOn_apply_notMem κ hγ, WFFinProof.blockAsC_eq_toComplex γ.2, map_zero,
      ell2ProjOn_apply_notMem (show γ ∉ {γ' | γ'.1 ∈ S} from hγ)]

theorem lpToXi_single (γ : {q : ℕ // κ q = false}) :
    lpToXi κ (eAlpha γ) = lpIncl κ γ.1 ((DistG57.toComplex γ.2).symm 1) := by
  refine lp.ext (funext fun q => ?_)
  by_cases hq : q = γ.1
  · subst hq
    rw [lpToXi_apply_mem κ _ γ.2, lpIncl_apply_self, eAlpha_apply_self]
  · rw [lpIncl_apply_ne κ hq]
    by_cases hκ : κ q = false
    · rw [lpToXi_apply_mem κ _ hκ,
        eAlpha_apply_ne (show (⟨q, hκ⟩ : {r // κ r = false}) ≠ γ from fun h => hq (congrArg Subtype.val h)),
        map_zero]
    · exact lpToXi_apply_notMem κ _ hκ

/-- Powers of `lpToXi ∘L S ∘L xiToLp` intertwine with `S ^ b` for `b ≥ 1`. -/
theorem lpToXi_comp_pow (S : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2 →L[ℂ]
    lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2) :
    ∀ b : ℕ, 1 ≤ b → (lpToXi κ ∘L S ∘L xiToLp κ) ^ b = lpToXi κ ∘L (S ^ b) ∘L xiToLp κ
  | 0, h => absurd h (by omega)
  | 1, _ => by rw [pow_one, pow_one]
  | b + 2, _ => by
      conv_lhs => rw [pow_succ']
      conv_rhs => rw [pow_succ']
      rw [lpToXi_comp_pow S (b + 1) (by omega)]
      refine ContinuousLinearMap.ext fun x => ?_
      change lpToXi κ (S (xiToLp κ (lpToXi κ ((S ^ (b + 1)) (xiToLp κ x))))) =
        lpToXi κ ((S * S ^ (b + 1)) (xiToLp κ x))
      rw [xiToLp_lpToXi]; rfl

theorem norm_lpToXi_comp_le (S : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2 →L[ℂ]
    lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2) :
    ‖lpToXi κ ∘L S ∘L xiToLp κ‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun x => ?_
  change ‖lpToXi κ (S (xiToLp κ x))‖ ≤ ‖S‖ * ‖x‖
  rw [norm_lpToXi]
  exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_xiToLp_le κ x) (norm_nonneg S))

end XiEquiv

end WFThmFProof

end ISP
