import ISP.NonQn2A
import ISP.DisjointChainReal
import ISP.JordanCoord

/-!
# `prop:nonqn`(ii): chains with one-dimensional gaps, and realizations along order isomorphisms

* The nilpotent Jordan block `J_k = jordanOp 0 k` on `ℂ^k` realizes the chain `Fin k` through the coordinate lines
  (`realizes_jordan0`): its invariant subspaces are the `jordanSub ℂ k d` (`lat_jordan0`, since `J_k` restricted to an
  invariant subspace of dimension `d` is nilpotent, so `J_k^d = 0` there), and it has spectral blocks.
* `realizes_comp_orderIso`: a realization of `Q'` gives one of `Q` along an order isomorphism `Q ≃o Q'`.
* `realizes_chain`: a finite chain `Q` is realized by `J_{|Q|}` with one-dimensional gaps.
-/

open Filter Topology
open scoped InnerProductSpace

namespace ISP
namespace NonQn2

section Jordan

variable {k : ℕ}

/-- `T` with `‖T^n‖^{1/n} → 0` has the spectral block `E` with `λ = 0`. -/
lemma hasSpecBlocks_of_tendsto {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (h : Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0)) : HasSpecBlocks T := by
  refine ⟨Unit, inferInstance, fun _ => ⊤, fun _ => 0, fun _ => ?_, fun _ _ _ => Submodule.mem_top, ?_, ?_,
    fun a b _ => Subsingleton.elim a b, fun _ => ?_⟩
  · rw [Submodule.top_coe]
    exact isClosed_univ
  · intro a b hab
    exact absurd (Subsingleton.elim a b) hab
  · exact iSup_const
  · refine squeeze_rpow (fun n => by positivity) (fun n => ?_) h
    simp only [zero_smul, sub_zero]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le _))

lemma jordan0_pow_apply (j : ℕ) (z : PiLp 2 (fun _ : Fin k => ℂ)) (i : Fin k) :
    ((jordanOp (0 : ℂ →L[ℂ] ℂ) k) ^ j) z i = if h : i.val + j < k then z ⟨i.val + j, h⟩ else 0 := by
  induction j generalizing i with
  | zero =>
    rw [pow_zero, dite_eq_left (by have := i.isLt; omega)]
    rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, JordanProof.jordanOp_apply, zero_apply, zero_add]
    by_cases h1 : i.val + 1 < k
    · rw [dite_eq_left h1, ih]
      by_cases h2 : i.val + (j + 1) < k
      · rw [dite_eq_left (show (⟨i.val + 1, h1⟩ : Fin k).val + j < k by show i.val + 1 + j < k; omega),
          dite_eq_left h2]
        have hidx : (⟨(⟨i.val + 1, h1⟩ : Fin k).val + j, by show i.val + 1 + j < k; omega⟩ : Fin k) =
            ⟨i.val + (j + 1), h2⟩ := by
          apply Fin.ext
          show i.val + 1 + j = i.val + (j + 1)
          omega
        rw [hidx]
      · rw [dite_eq_right (show ¬ ((⟨i.val + 1, h1⟩ : Fin k).val + j < k) by show ¬ (i.val + 1 + j < k); omega),
          dite_eq_right h2]
    · rw [dite_eq_right h1, dite_eq_right (by omega)]

lemma jordan0_pow_self : (jordanOp (0 : ℂ →L[ℂ] ℂ) k) ^ k = 0 := by
  refine ContinuousLinearMap.ext fun z => PiLp.ext fun i => ?_
  rw [jordan0_pow_apply, dite_eq_right (by have := i.isLt; omega)]
  rfl

lemma mem_jordanSub_iff_pow (d : ℕ) (z : PiLp 2 (fun _ : Fin k => ℂ)) :
    z ∈ jordanSub ℂ k d ↔ ((jordanOp (0 : ℂ →L[ℂ] ℂ) k) ^ d) z = 0 := by
  rw [JordanProof.mem_jordanSub]
  constructor
  · intro h
    refine PiLp.ext fun i => ?_
    rw [jordan0_pow_apply]
    split_ifs with hi
    · exact h _ (by show d ≤ i.val + d; omega)
    · rfl
  · intro h i hi
    have h2 := congrArg (fun w : PiLp 2 (fun _ : Fin k => ℂ) => w ⟨i.val - d, by omega⟩) h
    simp only at h2
    rw [jordan0_pow_apply, dite_eq_left (by show i.val - d + d < k; omega)] at h2
    have hi' : (⟨i.val - d + d, by omega⟩ : Fin k) = i := by
      apply Fin.ext
      show i.val - d + d = i.val
      omega
    rw [hi'] at h2
    exact h2

/-- `jordanSub ℂ k d ≃ ℂ^d` for `d ≤ k`. -/
noncomputable def jordanSubEquiv {d : ℕ} (hd : d ≤ k) : jordanSub ℂ k d ≃ₗ[ℂ] (Fin d → ℂ) where
  toFun z j := (z : PiLp 2 (fun _ : Fin k => ℂ)) ⟨j.val, by omega⟩
  invFun g := ⟨WithLp.toLp 2 (fun i : Fin k => if h : i.val < d then g ⟨i.val, h⟩ else 0), by
    rw [JordanProof.mem_jordanSub]
    intro i hi
    rw [PiLp.toLp_apply, dite_eq_right (by omega)]⟩
  map_add' z w := by
    funext j
    rfl
  map_smul' a z := by
    funext j
    rfl
  left_inv z := by
    apply Subtype.ext
    refine PiLp.ext fun i => ?_
    show (if h : i.val < d then (z : PiLp 2 (fun _ : Fin k => ℂ)) ⟨i.val, by omega⟩ else 0) =
      (z : PiLp 2 (fun _ : Fin k => ℂ)) i
    split_ifs with h
    · rfl
    · exact ((JordanProof.mem_jordanSub _).mp z.2 i (by omega)).symm
  right_inv g := by
    funext j
    show (if h : j.val < d then g ⟨j.val, h⟩ else 0) = g j
    rw [dite_eq_left j.isLt]

lemma finrank_jordanSub {d : ℕ} (hd : d ≤ k) : Module.finrank ℂ (jordanSub ℂ k d) = d := by
  rw [(jordanSubEquiv hd).finrank_eq, Module.finrank_fin_fun]

/-- The invariant subspaces of `J_k`. -/
lemma lat_jordan0 {M : Submodule ℂ (PiLp 2 (fun _ : Fin k => ℂ))}
    (hM : M ∈ Lat (jordanOp (0 : ℂ →L[ℂ] ℂ) k)) : M = jordanSub ℂ k (Module.finrank ℂ M) := by
  obtain ⟨f, hf⟩ : ∃ f : PiLp 2 (fun _ : Fin k => ℂ) →ₗ[ℂ] PiLp 2 (fun _ : Fin k => ℂ),
      f = ((jordanOp (0 : ℂ →L[ℂ] ℂ) k : _ →L[ℂ] _) : _ →ₗ[ℂ] _) := ⟨_, rfl⟩
  have hfpow : ∀ t (z : PiLp 2 (fun _ : Fin k => ℂ)), (f ^ t) z = ((jordanOp (0 : ℂ →L[ℂ] ℂ) k) ^ t) z := by
    intro t z
    rw [hf, ← ContinuousLinearMap.toLinearMap_pow]
    rfl
  have hinv : ∀ v ∈ M, f v ∈ M := fun v hv => by rw [hf]; exact hM.2 v hv
  have hpow : ∀ t (x : M), (((f.restrict hinv) ^ t) x : PiLp 2 (fun _ : Fin k => ℂ)) = (f ^ t) x := by
    intro t
    induction t with
    | zero => intro x; rfl
    | succ t ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, LinearMap.coe_restrict_apply, ih, pow_succ', Module.End.mul_apply]
  have hnil : (f.restrict hinv) ^ k = 0 := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [hpow, hfpow, jordan0_pow_self, LinearMap.zero_apply, Submodule.coe_zero]
    rfl
  have hle : M ≤ jordanSub ℂ k (Module.finrank ℂ M) := by
    intro v hv
    have hker := Module.End.ker_pow_le_ker_pow_finrank (f.restrict hinv) k
    have hx : (⟨v, hv⟩ : M) ∈ LinearMap.ker ((f.restrict hinv) ^ Module.finrank ℂ M) := by
      apply hker
      rw [hnil, LinearMap.ker_zero]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker] at hx
    have h0 := congrArg Subtype.val hx
    rw [hpow, hfpow, Submodule.coe_zero] at h0
    exact (mem_jordanSub_iff_pow _ v).mpr h0
  have hdk : Module.finrank ℂ M ≤ k := by
    have := Submodule.finrank_le M
    rwa [show Module.finrank ℂ (PiLp 2 (fun _ : Fin k => ℂ)) = k from finrank_euclideanSpace_fin] at this
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_jordanSub hdk])

lemma coordSub_isOrtho {i j : Fin k} (hij : i ≠ j) : coordSub ℂ k i ⟂ coordSub ℂ k j := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l = i
  · rw [(DisjointChain.mem_coordSub v).mp hv l (by rw [hl]; exact hij), inner_zero_right]
  · rw [(DisjointChain.mem_coordSub u).mp hu l hl, inner_zero_left]

lemma finrank_coordSub (j : Fin k) : Module.finrank ℂ (coordSub ℂ k j) = 1 := by
  refine finrank_eq_one_iff'.mpr ⟨⟨DisjointChain.singleAt j (1 : ℂ), DisjointChain.singleAt_mem_coordSub j 1⟩,
    fun h => ?_, fun w => ⟨(w : PiLp 2 (fun _ : Fin k => ℂ)) j, ?_⟩⟩
  · have h1 := congrArg (fun z : coordSub ℂ k j => (z : PiLp 2 (fun _ : Fin k => ℂ)) j) h
    simp [DisjointChain.singleAt_apply] at h1
  · apply Subtype.ext
    refine PiLp.ext fun i => ?_
    show ((w : PiLp 2 (fun _ : Fin k => ℂ)) j • DisjointChain.singleAt j (1 : ℂ)) i =
      (w : PiLp 2 (fun _ : Fin k => ℂ)) i
    rw [PiLp.smul_apply, DisjointChain.singleAt_apply, smul_eq_mul]
    split_ifs with hi
    · rw [hi, mul_one]
    · rw [(DisjointChain.mem_coordSub _).mp w.2 i hi, mul_zero]

/-- `J_k` realizes the chain `Fin k` through the coordinate lines. -/
lemma realizes_jordan0 : Realizes (jordanOp (0 : ℂ →L[ℂ] ℂ) k) (coordSub ℂ k) := by
  refine ⟨fun j => DisjointChain.coordSub_ne_bot j one_ne_zero, fun j => DisjointChain.isClosed_coordSub k j,
    fun i j hij => coordSub_isOrtho hij, ?_, ?_⟩
  · have h := DisjointChain.sumSub_coordSub_univ (H := ℂ) k
    rwa [sumSub, iSup_univ] at h
  · ext M
    constructor
    · intro hM
      refine ⟨{r | r.val < Module.finrank ℂ M}, fun a b hba ha =>
        show b.val < Module.finrank ℂ M from lt_of_le_of_lt (show b.val ≤ a.val from hba) ha, ?_⟩
      rw [← DisjointChain.jordanSub_eq_sumSub]
      exact lat_jordan0 hM
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨d, -, rfl⟩ := DisjointChain.isLowerSet_fin hS
      rw [← DisjointChain.jordanSub_eq_sumSub]
      exact JordanProof.jordanSub_mem_Lat 0 k d

lemma hasSpecBlocks_jordan0 : HasSpecBlocks (jordanOp (0 : ℂ →L[ℂ] ℂ) k) := by
  refine hasSpecBlocks_of_tendsto (tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn => ?_)
  rw [show n = k + (n - k) by omega, pow_add, jordan0_pow_self, zero_mul, norm_zero,
    Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

end Jordan

section OrderIso

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma sumSub_preimage {Q Q' : Type} (e : Q ≃ Q') (K : Q' → Submodule ℂ E) (S : Set Q') :
    sumSub (fun q => K (e q)) (e ⁻¹' S) = sumSub K S := by
  unfold sumSub
  apply le_antisymm
  · exact iSup₂_le fun q hq => le_iSup₂ (f := fun q' (_ : q' ∈ S) => K q') (e q) hq
  · refine iSup₂_le fun q' hq' => ?_
    calc K q' = K (e (e.symm q')) := by rw [Equiv.apply_symm_apply]
      _ ≤ _ := le_iSup₂ (f := fun q (_ : q ∈ e ⁻¹' S) => K (e q)) (e.symm q')
          (by show e (e.symm q') ∈ S; rw [Equiv.apply_symm_apply]; exact hq')

/-- A realization of `Q'` gives one of `Q` along an order isomorphism `Q ≃o Q'`. -/
lemma realizes_comp_orderIso {Q Q' : Type} [PartialOrder Q] [PartialOrder Q'] (e : Q ≃o Q') {T : E →L[ℂ] E}
    {K : Q' → Submodule ℂ E} (h : Realizes T K) : Realizes T (fun q => K (e q)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun q => h1 _, fun q => h2 _, fun p q hpq => h3 (e.injective.ne hpq), ?_, ?_⟩
  · rw [← h4]
    exact e.toEquiv.iSup_comp (g := K)
  · rw [h5]
    ext M
    constructor
    · rintro ⟨S', hS', rfl⟩
      exact ⟨e ⁻¹' S', hS'.preimage e.monotone, (sumSub_preimage e.toEquiv K S').symm⟩
    · rintro ⟨S, hS, rfl⟩
      refine ⟨e.symm ⁻¹' S, hS.preimage e.symm.monotone, ?_⟩
      have h := sumSub_preimage e.toEquiv K (e.symm ⁻¹' S)
      have hS2 : e.toEquiv ⁻¹' (e.symm ⁻¹' S) = S := by
        ext q
        simp
      rw [hS2] at h
      exact h

end OrderIso

/-- A finite chain is realized by a nilpotent Jordan block with one-dimensional gaps. -/
lemma realizes_chain (Q : Type) [PartialOrder Q] [Fintype Q] (htot : ∀ p q : Q, p ≤ q ∨ q ≤ p) :
    ∃ (k : ℕ) (K : Q → Submodule ℂ (PiLp 2 (fun _ : Fin k => ℂ))),
      Realizes (jordanOp (0 : ℂ →L[ℂ] ℂ) k) K ∧ ∀ q, HasDim (K q) 1 := by
  classical
  let _ : LinearOrder Q :=
    { (inferInstance : PartialOrder Q) with
      le_total := htot
      toDecidableLE := Classical.decRel _ }
  let e : Q ≃o Fin (Fintype.card Q) := (Fintype.orderIsoFinOfCardEq Q rfl).symm
  refine ⟨Fintype.card Q, fun q => coordSub ℂ _ (e q), realizes_comp_orderIso e realizes_jordan0, fun q => ?_⟩
  exact Or.inr ⟨1, rfl, inferInstance, finrank_coordSub _⟩

end NonQn2
end ISP
