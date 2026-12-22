import ISP.SpecNonQn2
import ISP.SpecSep
import ISP.ExAnti
import ISP.DisjointChainSplit
import ISP.KClassBase
import ISP.CorNecE

/-!
# `prop:nonqn`(ii): spectral blocks and the disjoint sum of two realizations

`HasSpecBlocks T`: finitely many closed, invariant, pairwise orthogonal subspaces `E_j` spanning the space, with
distinct `λ_j` such that `T − λ_j` is quasinilpotent on `E_j` (in the form used by `stmt_spec_sep`). By
`ISP.spec_sep` every closed invariant subspace of such a `T` splits along the `E_j` (`split_of_blocks`).

`combine`: if `T₁` realizes `Q` and `T₂` realizes `R`, both with spectral blocks, then for a shift `c` making the
`λ`'s distinct, `T₁ ⊕ (T₂ + c)` realizes the disjoint union `Q ⊕ R` (through `K_q ⊕ 0` and `0 ⊕ L_r`) and has spectral
blocks; the gaps keep their dimensions (`hasDim_sumFam`).
-/

open Filter Topology
open scoped InnerProductSpace

namespace ISP
namespace NonQn2

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Spectral blocks of `T`. -/
def HasSpecBlocks (T : E →L[ℂ] E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Es : ι → Submodule ℂ E) (lam : ι → ℂ),
    (∀ j, IsClosed (Es j : Set E)) ∧ (∀ j, ∀ v ∈ Es j, T v ∈ Es j) ∧ Pairwise (fun i j => Es i ⟂ Es j) ∧
      (⨆ j, Es j) = ⊤ ∧ Function.Injective lam ∧
        ∀ j, Tendsto (fun k : ℕ => ‖((T - lam j • (1 : E →L[ℂ] E)) ^ k) ∘L (Es j).subtypeL‖ ^ (1 / (k : ℝ)))
          atTop (𝓝 0)

/-- Closed invariant subspaces split along spectral blocks (`ISP.spec_sep`, reindexed). -/
lemma split_of_blocks {T : E →L[ℂ] E} {ι : Type} [Fintype ι] {Es : ι → Submodule ℂ E} {lam : ι → ℂ}
    (hcl : ∀ j, IsClosed (Es j : Set E)) (hinv : ∀ j, ∀ v ∈ Es j, T v ∈ Es j)
    (hor : Pairwise (fun i j => Es i ⟂ Es j)) (hspan : (⨆ j, Es j) = ⊤) (hinj : Function.Injective lam)
    (hqn : ∀ j, Tendsto (fun k : ℕ => ‖((T - lam j • (1 : E →L[ℂ] E)) ^ k) ∘L (Es j).subtypeL‖ ^ (1 / (k : ℝ)))
      atTop (𝓝 0)) : ∀ M ∈ Lat T, M = ⨆ j, M ⊓ Es j := by
  intro M hM
  let e := Fintype.equivFin ι
  have hind : iSupIndep Es := (orthogonalFamily_iff_pairwise.mpr hor).independent
  have h := spec_sep E T (Fintype.card ι) (fun j => Es (e.symm j)) (fun j => lam (e.symm j))
    (fun j => hcl _) (fun j => hinv _) (hind.comp e.symm.injective)
    (by rw [show (⨆ j, Es (e.symm j)) = ⨆ j, Es j from e.symm.iSup_comp (g := Es), hspan])
    (hinj.comp e.symm.injective) (fun j => hqn _) M hM
  calc M = ⨆ j, M ⊓ Es (e.symm j) := h
    _ = ⨆ j, M ⊓ Es j := e.symm.iSup_comp (g := fun j => M ⊓ Es j)

omit [CompleteSpace E] in
/-- Adding a scalar does not change `Lat`. -/
lemma lat_add_smul (T : E →L[ℂ] E) (c : ℂ) : Lat (T + c • (1 : E →L[ℂ] E)) = Lat T := by
  ext M
  constructor
  · rintro ⟨hcl, hinv⟩
    refine ⟨hcl, fun v hv => ?_⟩
    have h := M.sub_mem (hinv v hv) (M.smul_mem c hv)
    simpa using h
  · rintro ⟨hcl, hinv⟩
    refine ⟨hcl, fun v hv => ?_⟩
    simpa using M.add_mem (hinv v hv) (M.smul_mem c hv)

omit [CompleteSpace E] in
lemma realizes_add_smul {Q : Type} [PartialOrder Q] {T : E →L[ℂ] E} {K : Q → Submodule ℂ E}
    (h : Realizes T K) (c : ℂ) : Realizes (T + c • (1 : E →L[ℂ] E)) K := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, by rw [lat_add_smul]; exact h5⟩

lemma tendsto_norm_pow_rpow (T : E →L[ℂ] E) (hqn : spectralRadius ℂ T = 0) :
    Tendsto (fun k : ℕ => ‖T ^ k‖ ^ (1 / (k : ℝ))) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := (AddTopAux.norm_pow_le_of_spectralRadius T hqn (half_pos hε)).exists_forall_of_atTop
  refine ⟨max N 1, fun k hk => ?_⟩
  have hk1 : k ≠ 0 := by have := le_of_max_le_right hk; omega
  have h1 := hN k (le_of_max_le_left hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc ‖T ^ k‖ ^ (1 / (k : ℝ)) ≤ ((ε / 2) ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (norm_nonneg _) h1 (by positivity)
    _ = ε / 2 := by rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hk1]
    _ < ε := half_lt_self hε

/-- A quasinilpotent operator has the spectral block `E` with `λ = 0`. -/
lemma hasSpecBlocks_of_qn {T : E →L[ℂ] E} (hqn : spectralRadius ℂ T = 0) : HasSpecBlocks T := by
  refine ⟨Unit, inferInstance, fun _ => ⊤, fun _ => 0, fun _ => ?_, fun _ _ _ => Submodule.mem_top, ?_, ?_,
    fun a b _ => Subsingleton.elim a b, fun _ => ?_⟩
  · rw [Submodule.top_coe]
    exact isClosed_univ
  · intro a b hab
    exact absurd (Subsingleton.elim a b) hab
  · exact iSup_const
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_norm_pow_rpow T hqn)
      (fun k => by positivity) (fun k => ?_)
    simp only [zero_smul, sub_zero]
    gcongr
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le _))

end Blocks

section Combine

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]

lemma prodSub_isOrtho {L₁ L₁' : Submodule ℂ E₁} {L₂ L₂' : Submodule ℂ E₂} (h₁ : L₁ ⟂ L₁') (h₂ : L₂ ⟂ L₂') :
    prodSub L₁ L₂ ⟂ prodSub L₁' L₂' := by
  rw [Submodule.isOrtho_iff_inner_eq] at h₁ h₂ ⊢
  intro u hu v hv
  rw [WithLp.prod_inner_apply, show ⟪u.ofLp.1, v.ofLp.1⟫_ℂ = 0 from h₁ _ hu.1 _ hv.1,
    show ⟪u.ofLp.2, v.ofLp.2⟫_ℂ = 0 from h₂ _ hu.2 _ hv.2, add_zero]

lemma blockOp_sub_toLp_fst (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) (μ : ℂ) (x : E₁) :
    (blockOp A 0 B - μ • (1 : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂))) (WithLp.toLp 2 (x, 0)) =
      WithLp.toLp 2 ((A - μ • (1 : E₁ →L[ℂ] E₁)) x, 0) := by
  apply GraphCrit.ext_fst_snd
  · simp [GraphCrit.blockOp_fst]
  · simp [GraphCrit.blockOp_snd]

lemma blockOp_sub_toLp_snd (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) (μ : ℂ) (y : E₂) :
    (blockOp A 0 B - μ • (1 : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂))) (WithLp.toLp 2 (0, y)) =
      WithLp.toLp 2 (0, (B - μ • (1 : E₂ →L[ℂ] E₂)) y) := by
  apply GraphCrit.ext_fst_snd
  · simp [GraphCrit.blockOp_fst]
  · simp [GraphCrit.blockOp_snd]

lemma blockOp_sub_pow_fst (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) (μ : ℂ) (k : ℕ) (x : E₁) :
    ((blockOp A 0 B - μ • (1 : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂))) ^ k) (WithLp.toLp 2 (x, 0)) =
      WithLp.toLp 2 (((A - μ • (1 : E₁ →L[ℂ] E₁)) ^ k) x, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, blockOp_sub_toLp_fst, pow_succ',
      mul_apply_eq_comp]

lemma blockOp_sub_pow_snd (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) (μ : ℂ) (k : ℕ) (y : E₂) :
    ((blockOp A 0 B - μ • (1 : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂))) ^ k) (WithLp.toLp 2 (0, y)) =
      WithLp.toLp 2 (0, ((B - μ • (1 : E₂ →L[ℂ] E₂)) ^ k) y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, blockOp_sub_toLp_snd, pow_succ',
      mul_apply_eq_comp]

omit [InnerProductSpace ℂ E₁] [InnerProductSpace ℂ E₂] in
lemma norm_toLp_fst (x : E₁) : ‖(WithLp.toLp 2 (x, (0 : E₂)) : WithLp 2 (E₁ × E₂))‖ = ‖x‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp

omit [InnerProductSpace ℂ E₁] [InnerProductSpace ℂ E₂] in
lemma norm_toLp_snd (y : E₂) : ‖(WithLp.toLp 2 ((0 : E₁), y) : WithLp 2 (E₁ × E₂))‖ = ‖y‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp

lemma squeeze_rpow {a b : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (hab : ∀ k, a k ≤ b k)
    (hb : Tendsto (fun k : ℕ => b k ^ (1 / (k : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => a k ^ (1 / (k : ℝ))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun k => Real.rpow_nonneg (ha k) _)
    (fun k => Real.rpow_le_rpow (ha k) (hab k) (by positivity))

lemma qn_fst (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) (μ : ℂ) (L : Submodule ℂ E₁)
    (h : Tendsto (fun k : ℕ => ‖((A - μ • (1 : E₁ →L[ℂ] E₁)) ^ k) ∘L L.subtypeL‖ ^ (1 / (k : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ‖((blockOp A 0 B - μ • (1 : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂))) ^ k) ∘L
      (prodSub L (⊥ : Submodule ℂ E₂)).subtypeL‖ ^ (1 / (k : ℝ))) atTop (𝓝 0) := by
  refine squeeze_rpow (fun k => by positivity) (fun k => ?_) h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hu1 : (u : WithLp 2 (E₁ × E₂)).fst ∈ L := u.2.1
  have hu2 : (u : WithLp 2 (E₁ × E₂)).snd = 0 := u.2.2
  have hu : (u : WithLp 2 (E₁ × E₂)) = WithLp.toLp 2 ((u : WithLp 2 (E₁ × E₂)).fst, 0) :=
    GraphCrit.ext_fst_snd rfl hu2
  have hnorm : ‖u‖ = ‖(u : WithLp 2 (E₁ × E₂)).fst‖ := by
    calc ‖u‖ = ‖(u : WithLp 2 (E₁ × E₂))‖ := rfl
      _ = ‖(WithLp.toLp 2 ((u : WithLp 2 (E₁ × E₂)).fst, (0 : E₂)) : WithLp 2 (E₁ × E₂))‖ := by rw [← hu]
      _ = _ := norm_toLp_fst _
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hu, blockOp_sub_pow_fst, norm_toLp_fst, hnorm]
  exact ((((A - μ • (1 : E₁ →L[ℂ] E₁)) ^ k) ∘L L.subtypeL).le_opNorm ⟨_, hu1⟩)

lemma qn_snd (A : E₁ →L[ℂ] E₁) (B : E₂ →L[ℂ] E₂) (μ : ℂ) (L : Submodule ℂ E₂)
    (h : Tendsto (fun k : ℕ => ‖((B - μ • (1 : E₂ →L[ℂ] E₂)) ^ k) ∘L L.subtypeL‖ ^ (1 / (k : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ‖((blockOp A 0 B - μ • (1 : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂))) ^ k) ∘L
      (prodSub (⊥ : Submodule ℂ E₁) L).subtypeL‖ ^ (1 / (k : ℝ))) atTop (𝓝 0) := by
  refine squeeze_rpow (fun k => by positivity) (fun k => ?_) h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hu1 : (u : WithLp 2 (E₁ × E₂)).snd ∈ L := u.2.2
  have hu2 : (u : WithLp 2 (E₁ × E₂)).fst = 0 := u.2.1
  have hu : (u : WithLp 2 (E₁ × E₂)) = WithLp.toLp 2 (0, (u : WithLp 2 (E₁ × E₂)).snd) :=
    GraphCrit.ext_fst_snd hu2 rfl
  have hnorm : ‖u‖ = ‖(u : WithLp 2 (E₁ × E₂)).snd‖ := by
    calc ‖u‖ = ‖(u : WithLp 2 (E₁ × E₂))‖ := rfl
      _ = ‖(WithLp.toLp 2 ((0 : E₁), (u : WithLp 2 (E₁ × E₂)).snd) : WithLp 2 (E₁ × E₂))‖ := by rw [← hu]
      _ = _ := norm_toLp_snd _
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hu, blockOp_sub_pow_snd, norm_toLp_snd, hnorm]
  exact ((((B - μ • (1 : E₂ →L[ℂ] E₂)) ^ k) ∘L L.subtypeL).le_opNorm ⟨_, hu1⟩)

/-- **The disjoint sum of two realizations with spectral blocks.** -/
lemma combine [CompleteSpace E₁] [CompleteSpace E₂] {Q R : Type} [PartialOrder Q] [PartialOrder R]
    {T₁ : E₁ →L[ℂ] E₁} {T₂ : E₂ →L[ℂ] E₂}
    {K₁ : Q → Submodule ℂ E₁} {K₂ : R → Submodule ℂ E₂} (hR₁ : Realizes T₁ K₁) (hR₂ : Realizes T₂ K₂)
    (hB₁ : HasSpecBlocks T₁) (hB₂ : HasSpecBlocks T₂) :
    ∃ T : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂), Realizes T (sumFam K₁ K₂) ∧ HasSpecBlocks T := by
  obtain ⟨ι₁, _, Es₁, lam₁, hcl₁, hinv₁, hor₁, hsp₁, hinj₁, hqn₁⟩ := hB₁
  obtain ⟨ι₂, _, Es₂, lam₂, hcl₂, hinv₂, hor₂, hsp₂, hinj₂, hqn₂⟩ := hB₂
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ i j, lam₁ i ≠ lam₂ j + c := by
    refine ⟨((∑ i, ∑ j, ‖lam₁ i - lam₂ j‖ + 1 : ℝ) : ℂ), fun i j h => ?_⟩
    have h1 : ‖lam₁ i - lam₂ j‖ ≤ ∑ i, ∑ j, ‖lam₁ i - lam₂ j‖ :=
      (Finset.single_le_sum (fun j _ => norm_nonneg (lam₁ i - lam₂ j)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ‖lam₁ i - lam₂ j‖)
          (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (lam₁ i - lam₂ j)) (Finset.mem_univ i))
    have h2 : lam₁ i - lam₂ j = ((∑ i, ∑ j, ‖lam₁ i - lam₂ j‖ + 1 : ℝ) : ℂ) := by rw [h]; ring
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
    linarith
  let Es : ι₁ ⊕ ι₂ → Submodule ℂ (WithLp 2 (E₁ × E₂)) :=
    Sum.elim (fun i => prodSub (Es₁ i) ⊥) (fun j => prodSub ⊥ (Es₂ j))
  let lam : ι₁ ⊕ ι₂ → ℂ := Sum.elim lam₁ (fun j => lam₂ j + c)
  have hT₂ : ∀ j, (T₂ + c • (1 : E₂ →L[ℂ] E₂)) - (lam₂ j + c) • (1 : E₂ →L[ℂ] E₂) =
      T₂ - lam₂ j • (1 : E₂ →L[ℂ] E₂) := fun j => by rw [add_smul]; abel
  have hcl : ∀ j, IsClosed (Es j : Set (WithLp 2 (E₁ × E₂))) := by
    rintro (i | j)
    · exact DisjointChain.isClosed_prodSub (hcl₁ i) DisjointChain.isClosed_bot_coe
    · exact DisjointChain.isClosed_prodSub DisjointChain.isClosed_bot_coe (hcl₂ j)
  have hinv : ∀ j, ∀ v ∈ Es j, blockOp T₁ 0 (T₂ + c • (1 : E₂ →L[ℂ] E₂)) v ∈ Es j := by
    rintro (i | j) v ⟨hv1, hv2⟩
    · refine ⟨?_, ?_⟩
      · show T₁ v.fst + (0 : E₂ →L[ℂ] E₁) v.snd ∈ Es₁ i
        rw [zero_apply, add_zero]
        exact hinv₁ i _ hv1
      · show (T₂ + c • (1 : E₂ →L[ℂ] E₂)) v.snd ∈ (⊥ : Submodule ℂ E₂)
        have hv2' : v.snd = 0 := (Submodule.mem_bot ℂ).mp hv2
        rw [hv2', map_zero]
        exact Submodule.zero_mem _
    · refine ⟨?_, ?_⟩
      · show T₁ v.fst + (0 : E₂ →L[ℂ] E₁) v.snd ∈ (⊥ : Submodule ℂ E₁)
        have hv1' : v.fst = 0 := (Submodule.mem_bot ℂ).mp hv1
        rw [hv1', map_zero, zero_apply, add_zero]
        exact Submodule.zero_mem _
      · exact (Submodule.add_mem _ (hinv₂ j _ hv2) (Submodule.smul_mem _ c hv2) : _)
  have hor : Pairwise (fun i j => Es i ⟂ Es j) := by
    rintro (i | j) (i' | j') hne
    · exact prodSub_isOrtho (hor₁ fun h => hne (congrArg Sum.inl h)) (Submodule.isOrtho_bot_left)
    · exact prodSub_isOrtho Submodule.isOrtho_bot_right Submodule.isOrtho_bot_left
    · exact prodSub_isOrtho Submodule.isOrtho_bot_left Submodule.isOrtho_bot_right
    · exact prodSub_isOrtho Submodule.isOrtho_bot_left (hor₂ fun h => hne (congrArg Sum.inr h))
  have hspan : (⨆ j, Es j) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have h1 : (GraphCrit.incl₁ z.fst : WithLp 2 (E₁ × E₂)) ∈ ⨆ j, Es j := by
      have hz : z.fst ∈ ⨆ i, Es₁ i := by rw [hsp₁]; exact Submodule.mem_top
      have hm := Submodule.mem_map_of_mem (f := (GraphCrit.incl₁ (H₂ := E₂)).toLinearMap) hz
      rw [Submodule.map_iSup] at hm
      refine (iSup_le fun i => ?_ : (⨆ i, (Es₁ i).map (GraphCrit.incl₁ (H₂ := E₂)).toLinearMap) ≤ ⨆ j, Es j) hm
      rintro _ ⟨x, hx, rfl⟩
      exact le_iSup Es (Sum.inl i) ⟨hx, Submodule.zero_mem _⟩
    have h2 : (GraphCrit.incl₂ z.snd : WithLp 2 (E₁ × E₂)) ∈ ⨆ j, Es j := by
      have hz : z.snd ∈ ⨆ j, Es₂ j := by rw [hsp₂]; exact Submodule.mem_top
      have hm := Submodule.mem_map_of_mem (f := (GraphCrit.incl₂ (H₁ := E₁)).toLinearMap) hz
      rw [Submodule.map_iSup] at hm
      refine (iSup_le fun j => ?_ : (⨆ j, (Es₂ j).map (GraphCrit.incl₂ (H₁ := E₁)).toLinearMap) ≤ ⨆ j, Es j) hm
      rintro _ ⟨y, hy, rfl⟩
      exact le_iSup Es (Sum.inr j) ⟨Submodule.zero_mem _, hy⟩
    have hz : z = GraphCrit.incl₁ z.fst + GraphCrit.incl₂ z.snd := by
      apply GraphCrit.ext_fst_snd
      · simp [GraphCrit.incl₁_apply, GraphCrit.incl₂_apply]
      · simp [GraphCrit.incl₁_apply, GraphCrit.incl₂_apply]
    rw [hz]
    exact Submodule.add_mem _ h1 h2
  have hinj : Function.Injective lam := by
    rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (hinj₁ h)
    · exact absurd h (hc i j')
    · exact absurd h.symm (hc i' j)
    · exact congrArg Sum.inr (hinj₂ (add_right_cancel h))
  have hqn : ∀ j, Tendsto (fun k : ℕ => ‖((blockOp T₁ 0 (T₂ + c • (1 : E₂ →L[ℂ] E₂)) -
      lam j • (1 : WithLp 2 (E₁ × E₂) →L[ℂ] WithLp 2 (E₁ × E₂))) ^ k) ∘L (Es j).subtypeL‖ ^ (1 / (k : ℝ)))
        atTop (𝓝 0) := by
    rintro (i | j)
    · exact qn_fst T₁ _ (lam₁ i) (Es₁ i) (hqn₁ i)
    · exact qn_snd T₁ _ (lam₂ j + c) (Es₂ j) (by rw [hT₂ j]; exact hqn₂ j)
  refine ⟨blockOp T₁ 0 (T₂ + c • (1 : E₂ →L[ℂ] E₂)), ?_,
    ⟨ι₁ ⊕ ι₂, inferInstance, Es, lam, hcl, hinv, hor, hspan, hinj, hqn⟩⟩
  have hsplitM := split_of_blocks hcl hinv hor hspan hinj hqn
  refine ExAnti.realizes_sumFam_gen (fun M hM => ?_) hR₁ (realizes_add_smul hR₂ c)
  apply DisjointChain.split_of_snd
  intro z hz
  rw [hsplitM M hM] at hz
  refine Submodule.iSup_induction (fun j => M ⊓ Es j) (motive := fun z => z.snd ∈ interSnd M) hz ?_ ?_ ?_
  · rintro (i | j) x ⟨hxM, hx1, hx2⟩
    · have hx2' : x.snd = 0 := (Submodule.mem_bot ℂ).mp hx2
      show x.snd ∈ interSnd M
      rw [hx2']
      exact Submodule.zero_mem _
    · show (WithLp.linearEquiv 2 ℂ (E₁ × E₂)).symm (LinearMap.inr ℂ E₁ E₂ x.snd) ∈ M
      have hx : (WithLp.linearEquiv 2 ℂ (E₁ × E₂)).symm (LinearMap.inr ℂ E₁ E₂ x.snd) = x := by
        apply GraphCrit.ext_fst_snd
        · have hx1' : x.fst = 0 := (Submodule.mem_bot ℂ).mp hx1
          exact hx1'.symm
        · rfl
      rw [hx]
      exact hxM
  · exact Submodule.zero_mem _
  · intro x y hx hy
    exact Submodule.add_mem _ hx hy

/-- The gaps of `sumFam` keep the dimensions `1` and `∞`. -/
lemma hasDim_sumFam {Q R : Type} {K₁ : Q → Submodule ℂ E₁} {K₂ : R → Submodule ℂ E₂} {δ : Q ⊕ R → ℕ∞}
    (hδ : ∀ x, δ x = 1 ∨ δ x = ⊤) (h₁ : ∀ q, HasDim (K₁ q) (δ (Sum.inl q)))
    (h₂ : ∀ r, HasDim (K₂ r) (δ (Sum.inr r))) : ∀ x, HasDim (sumFam K₁ K₂ x) (δ x) := by
  rintro (q | r)
  · rcases hδ (Sum.inl q) with hd | hd
    · have h := h₁ q
      rw [hd] at h ⊢
      obtain ⟨hfin, hrk⟩ := CorNecE.hasDim_one h
      have := hfin
      refine Or.inr ⟨1, rfl, ?_, ?_⟩
      · exact (KClass.equivBotRight (H₂ := E₂) (K₁ q)).finiteDimensional
      · show Module.finrank ℂ (prodSub (K₁ q) (⊥ : Submodule ℂ E₂)) = 1
        rw [KClass.finrank_prodSub_bot_right, hrk]
    · have h := h₁ q
      rw [hd] at h ⊢
      refine Or.inl ⟨rfl, ?_⟩
      rcases h with ⟨-, hinf⟩ | ⟨n, hn, -, -⟩
      · exact KClass.not_finiteDimensional_prodSub_bot_right hinf
      · exact absurd hn.symm (ENat.natCast_ne_top n)
  · rcases hδ (Sum.inr r) with hd | hd
    · have h := h₂ r
      rw [hd] at h ⊢
      obtain ⟨hfin, hrk⟩ := CorNecE.hasDim_one h
      have := hfin
      refine Or.inr ⟨1, rfl, ?_, ?_⟩
      · exact (KClass.equivBotLeft (H₁ := E₁) (K₂ r)).finiteDimensional
      · show Module.finrank ℂ (prodSub (⊥ : Submodule ℂ E₁) (K₂ r)) = 1
        rw [KClass.finrank_prodSub_bot_left, hrk]
    · have h := h₂ r
      rw [hd] at h ⊢
      refine Or.inl ⟨rfl, ?_⟩
      rcases h with ⟨-, hinf⟩ | ⟨n, hn, -, -⟩
      · exact KClass.not_finiteDimensional_prodSub_bot_left hinf
      · exact absurd hn.symm (ENat.natCast_ne_top n)

end Combine

end NonQn2
end ISP
