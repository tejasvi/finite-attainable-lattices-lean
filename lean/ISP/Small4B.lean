import ISP.SpecSmall4
import ISP.A5Use2
import ISP.WotCluster
import ISP.GenPosUse
import ISP.FunctorStep3c
import ISP.CountRealizesBound

/-!
# The operator `c_1 A ⊕ … ⊕ c_n A` and its restrictions (Section 9 of version 4)

The statements are in `ISP/SpecSmall4.lean`. Let `A` be an operator on `ℓ²` with `IsKBase A`, `0 < c_1 < … < c_n`, and
`T = c_1 A ⊕ … ⊕ c_n A`.

* `single_mem`: let `M` be a closed invariant subspace of `T`. If some `x ∈ M` has `x_i ≠ 0`, then `M` contains the
  summand `i`. By induction one may assume `x_j = 0` for `j > i`. Then the vectors `T^m x / (c_i^m ‖A^m‖)` have,
  along a subsequence of the exponents `m` with persistent powers, the weak limit `W x_i` in the summand `i`, with an
  injective operator `W`; and `A` is transitive.
* `lat_eq`: so the closed invariant subspaces of `T` are the `H_f`.
* `genpos_sum`: `T` is quasinilpotent, because `‖T^m‖ ≤ C^m ‖A^m‖`. If `H_f ⊆ T H + H_g` and `f i = true`, `g i =
  false`, then `A` is surjective, which is not the case.
* `restriction_real`: Theorem 9.8 (`thm_functor_gap`) for `T` and the gap data of Corollary 9.2(a), (b) and of Examples
  9.3 and 9.4.
-/

namespace ISP

open Filter Topology DisjointChain DistG57
open scoped InnerProductSpace

/-- There is an operator `A` on `ℓ²` with `IsKBase A`. -/
theorem kbase_exists : stmt_kbase_exists := by
  obtain ⟨A, h⟩ := operator_exists
  exact ⟨A, h.2.2.2.2.2.1⟩

namespace Small4

variable {A : ell2 →L[ℂ] ell2} {n : ℕ} {c : Fin n → ℝ}

theorem scaledSum_apply (x : PiLp 2 (fun _ : Fin n => ell2)) (i : Fin n) :
    scaledSum A c x i = (c i : ℂ) • A (x i) := rfl

theorem pow_apply (m : ℕ) (x : PiLp 2 (fun _ : Fin n => ell2)) (i : Fin n) :
    (scaledSum A c ^ m) x i = ((c i : ℂ) ^ m) • (A ^ m) (x i) := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_smul]
    rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, pow_succ]
    change (scaledSum A c ^ m) (scaledSum A c x) i = _ • (A ^ m) (A (x i))
    rw [ih, scaledSum_apply, map_smul, smul_smul]

theorem mem_boolSub {f : Fin n → Bool} {x : PiLp 2 (fun _ : Fin n => ell2)} :
    x ∈ boolSub n f ↔ ∀ i, f i = false → x i = 0 := Iff.rfl

theorem isClosed_boolSub (f : Fin n → Bool) : IsClosed (boolSub n f : Set (PiLp 2 (fun _ : Fin n => ell2))) := by
  have h : (boolSub n f : Set (PiLp 2 (fun _ : Fin n => ell2))) = ⋂ i, ⋂ (_ : f i = false), {x | x i = 0} := by
    ext x
    simp only [Set.mem_iInter]
    exact Iff.rfl
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const

theorem boolSub_mem_Lat (f : Fin n → Bool) : boolSub n f ∈ Lat (scaledSum A c) :=
  ⟨isClosed_boolSub f, fun x hx i hi => by rw [scaledSum_apply, hx i hi, map_zero, smul_zero]⟩

theorem singleAt_same (i : Fin n) (h : ell2) : (singleAt i h : PiLp 2 (fun _ : Fin n => ell2)) i = h := by
  rw [singleAt_apply, ite_eq_left rfl]

theorem singleAt_ne {i j : Fin n} (hij : j ≠ i) (h : ell2) :
    (singleAt i h : PiLp 2 (fun _ : Fin n => ell2)) j = 0 := by
  rw [singleAt_apply, ite_eq_right hij]

theorem scaledSum_singleAt (i : Fin n) (h : ell2) :
    scaledSum A c (singleAt i h) = singleAt i ((c i : ℂ) • A h) := PiLp.ext fun j => by
  rw [scaledSum_apply]
  by_cases hj : j = i
  · subst hj
    rw [singleAt_same, singleAt_same]
  · rw [singleAt_ne hj, singleAt_ne hj, map_zero, smul_zero]

/-- A closed invariant subspace that contains one nonzero vector of a summand contains the summand. -/
theorem block_mem (hA : IsTransitive A) (hc : ∀ i, 0 < c i) {M : Submodule ℂ (PiLp 2 (fun _ : Fin n => ell2))}
    (hM : M ∈ Lat (scaledSum A c)) {i : Fin n} {h : ell2} (h0 : h ≠ 0) (hh : singleAt i h ∈ M) (y : ell2) :
    singleAt i y ∈ M := by
  let N : Submodule ℂ ell2 := M.comap ((singleAt i : ell2 →L[ℂ] PiLp 2 (fun _ : Fin n => ell2)) : ell2 →ₗ[ℂ] _)
  have hN : N ∈ Lat A := ⟨hM.1.preimage (singleAt i : ell2 →L[ℂ] _).continuous, fun z hz => by
    have h1 : singleAt i ((c i : ℂ) • A z) ∈ M := by
      rw [← scaledSum_singleAt]
      exact hM.2 _ hz
    have h2 := M.smul_mem ((c i : ℂ)⁻¹) h1
    rw [← map_smul, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hc i).ne'), one_smul] at h2
    exact h2⟩
  rw [hA] at hN
  rcases hN with h1 | h1
  · have h2 : h ∈ N := hh
    rw [h1] at h2
    exact absurd ((Submodule.mem_bot ℂ).1 h2) h0
  · have h2 : y ∈ N := by
      rw [h1]
      exact Submodule.mem_top
    exact h2

/-- The case in which the components with larger index vanish. -/
theorem top_mem (hK : IsKBase A) (hc : ∀ i, 0 < c i) (hmono : StrictMono c)
    {M : Submodule ℂ (PiLp 2 (fun _ : Fin n => ell2))} (hM : M ∈ Lat (scaledSum A c)) {i : Fin n}
    {x : PiLp 2 (fun _ : Fin n => ell2)} (hx : x ∈ M) (hxi : x i ≠ 0) (htop : ∀ j, i < j → x j = 0) (y : ell2) :
    singleAt i y ∈ M := by
  obtain ⟨-, hA, -, -, m, ξ, ζ, hm, -, -, hpers, -⟩ := hK
  obtain ⟨⟨W, hW⟩, hall⟩ := cor_W_gen ell2 A m ξ ζ hpers
  obtain ⟨-, -, hker⟩ := hall W hW
  have hWx : W (x i) ≠ 0 := fun h => hxi (by
    have h1 : x i ∈ LinearMap.ker (W : ell2 →ₗ[ℂ] ell2) := h
    rw [(hker hA).1] at h1
    exact (Submodule.mem_bot ℂ).1 h1)
  refine block_mem hA hc hM hWx ?_ y
  obtain ⟨𝒰, h𝒰, hlim⟩ := mapClusterPt_iff_ultrafilter.1 hW
  have hlim' := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hlim
  have hpos : ∀ k, 0 < ‖A ^ m k‖ := fun k => (hpers k).1
  refine CountReal.mem_of_weak_tendsto (x := fun k => ((c i : ℂ) ^ m k)⁻¹ • ((‖A ^ m k‖⁻¹ : ℝ) : ℂ) •
    (scaledSum A c ^ m k) x) hM.1 (fun k => M.smul_mem _ (M.smul_mem _ ?_)) (𝒰 := 𝒰) fun w => ?_
  · have h1 : ∀ j : ℕ, (scaledSum A c ^ j) x ∈ M := fun j => by
      induction j with
      | zero => exact hx
      | succ j ih =>
        rw [pow_succ']
        exact hM.2 _ ih
    exact h1 _
  · have hci : (c i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc i).ne'
    -- the limit of one component
    have hcomp : ∀ j : Fin n, Tendsto (fun k => ⟪w j, (((c i : ℂ) ^ m k)⁻¹ • ((‖A ^ m k‖⁻¹ : ℝ) : ℂ) •
        (scaledSum A c ^ m k) x) j⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w j, (singleAt i (W (x i)) : PiLp 2 _) j⟫_ℂ) := fun j => by
      have hval : ∀ k, (((c i : ℂ) ^ m k)⁻¹ • ((‖A ^ m k‖⁻¹ : ℝ) : ℂ) • (scaledSum A c ^ m k) x) j =
          ((c i : ℂ) ^ m k)⁻¹ • ((‖A ^ m k‖⁻¹ : ℝ) : ℂ) • ((c j : ℂ) ^ m k) • (A ^ m k) (x j) := fun k => by
        change ((c i : ℂ) ^ m k)⁻¹ • ((‖A ^ m k‖⁻¹ : ℝ) : ℂ) • (scaledSum A c ^ m k) x j = _
        rw [pow_apply]
      simp only [hval]
      rcases lt_trichotomy j i with hj | rfl | hj
      · rw [singleAt_ne hj.ne, inner_zero_right]
        have hr0 : 0 ≤ c j / c i := (div_pos (hc j) (hc i)).le
        have hr1 : c j / c i < 1 := (div_lt_one (hc i)).2 (hmono hj)
        have h1 : Tendsto (fun k => ‖w j‖ * ((c j / c i) ^ m k * ‖x j‖)) (𝒰 : Filter ℕ) (𝓝 0) := by
          have h2 := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hm).mul_const ‖x j‖).const_mul ‖w j‖
          rw [zero_mul, mul_zero] at h2
          exact h2.mono_left h𝒰
        refine squeeze_zero_norm (fun k => ?_) h1
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        have e1 : ‖((c i : ℂ) ^ m k)⁻¹‖ = (c i ^ m k)⁻¹ := by
          rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc i).le]
        have e2 : ‖((‖A ^ m k‖⁻¹ : ℝ) : ℂ)‖ = ‖A ^ m k‖⁻¹ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hpos k).le)]
        have e3 : ‖(c j : ℂ) ^ m k‖ = c j ^ m k := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc j).le]
        rw [norm_smul, norm_smul, norm_smul, e1, e2, e3]
        have h3 : ‖A ^ m k‖⁻¹ * ‖(A ^ m k) (x j)‖ ≤ ‖x j‖ := by
          rw [inv_mul_le_iff₀ (hpos k)]
          exact (A ^ m k).le_opNorm _
        calc (c i ^ m k)⁻¹ * (‖A ^ m k‖⁻¹ * (c j ^ m k * ‖(A ^ m k) (x j)‖))
            = (c j / c i) ^ m k * (‖A ^ m k‖⁻¹ * ‖(A ^ m k) (x j)‖) := by
              rw [div_pow]
              ring
          _ ≤ (c j / c i) ^ m k * ‖x j‖ := mul_le_mul_of_nonneg_left h3 (pow_nonneg hr0 _)
      · rw [singleAt_same]
        refine (hlim' (x j) (w j)).congr fun k => ?_
        change ⟪w j, (‖A ^ m k‖⁻¹ • A ^ m k) (x j)⟫_ℂ = _
        have h1 : (‖A ^ m k‖⁻¹ • A ^ m k) (x j) = ((‖A ^ m k‖⁻¹ : ℝ) : ℂ) • (A ^ m k) (x j) := rfl
        rw [h1, smul_comm ((‖A ^ m k‖⁻¹ : ℝ) : ℂ) ((c j : ℂ) ^ m k), smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hci),
          one_smul]
      · rw [singleAt_ne hj.ne', htop j hj]
        simp only [map_zero, smul_zero, inner_zero_right]
        exact tendsto_const_nhds
    simp only [PiLp.inner_apply]
    exact tendsto_finsetSum _ fun j _ => hcomp j

/-- **The summands of an invariant subspace.** -/
theorem single_mem (hK : IsKBase A) (hc : ∀ i, 0 < c i) (hmono : StrictMono c)
    {M : Submodule ℂ (PiLp 2 (fun _ : Fin n => ell2))} (hM : M ∈ Lat (scaledSum A c)) (i : Fin n) :
    ∀ x ∈ M, x i ≠ 0 → ∀ y, singleAt i y ∈ M := by
  classical
  induction hk : n - i.val using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    intro x hx hxi
    -- remove the components with larger index
    let x' : PiLp 2 (fun _ : Fin n => ell2) := x - ∑ j ∈ Finset.univ.filter (i < ·), singleAt j (x j)
    have hval : ∀ l, x' l = x l - if i < l then x l else 0 := fun l => by
      change x l - (∑ j ∈ Finset.univ.filter (i < ·), singleAt j (x j) : PiLp 2 (fun _ : Fin n => ell2)) l = _
      congr 1
      have h1 : (∑ j ∈ Finset.univ.filter (i < ·), singleAt j (x j) : PiLp 2 (fun _ : Fin n => ell2)) l =
          ∑ j ∈ Finset.univ.filter (i < ·), (singleAt j (x j) : PiLp 2 (fun _ : Fin n => ell2)) l :=
        map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin n => ell2) l) _ _
      rw [h1]
      split_ifs with hl
      · rw [Finset.sum_eq_single l (fun j _ hj => singleAt_ne hj.symm _)
          (fun h2 => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ l, hl⟩) h2), singleAt_same]
      · exact Finset.sum_eq_zero fun j hj => singleAt_ne (fun h2 => hl (by
          rw [h2]
          exact (Finset.mem_filter.1 hj).2)) _
    have hx' : x' ∈ M := M.sub_mem hx (M.sum_mem fun j hj => by
      by_cases h0 : x j = 0
      · rw [h0, map_zero]
        exact M.zero_mem
      · have h1 : i < j := (Finset.mem_filter.1 hj).2
        exact ih (n - j.val) (by have := j.isLt; have : i.val < j.val := h1; omega) j rfl x hx h0 _)
    refine top_mem hK hc hmono hM hx' ?_ fun j hj => ?_
    · rw [hval, ite_eq_right (lt_irrefl i), sub_zero]
      exact hxi
    · rw [hval, ite_eq_left hj, sub_self]

/-- **The lattice.** -/
theorem lat_eq (hK : IsKBase A) (hc : ∀ i, 0 < c i) (hmono : StrictMono c)
    {M : Submodule ℂ (PiLp 2 (fun _ : Fin n => ell2))} (hM : M ∈ Lat (scaledSum A c)) : ∃ f, boolSub n f = M := by
  classical
  refine ⟨fun i => decide (∃ x ∈ M, x i ≠ 0), le_antisymm (fun x hx => ?_) fun x hx i hi => ?_⟩
  · rw [← DisjointChain.sum_singleAt x]
    refine M.sum_mem fun i _ => ?_
    by_cases h : ∃ z ∈ M, z i ≠ 0
    · obtain ⟨z, hz, hzi⟩ := h
      exact single_mem hK hc hmono hM i z hz hzi _
    · rw [hx i (decide_eq_false h), map_zero]
      exact M.zero_mem
  · by_contra h
    exact of_decide_eq_false hi ⟨x, hx, h⟩

theorem exists_ne_zero : ∃ h : ell2, h ≠ 0 := by
  by_contra h
  push Not at h
  have : Subsingleton ell2 := ⟨fun a b => (h a).trans (h b).symm⟩
  exact ell2_not_finiteDimensional inferInstance

theorem boolSub_le_iff (f g : Fin n → Bool) : boolSub n f ≤ boolSub n g ↔ f ≤ g := by
  refine ⟨fun h i => ?_, fun h x hx i hi => hx i ?_⟩
  · rw [Bool.le_iff_imp]
    intro hf
    by_contra hg
    obtain ⟨z, hz⟩ := exists_ne_zero
    have h1 : singleAt i z ∈ boolSub n f := fun j hj => singleAt_ne (fun h2 => by
      rw [h2, hf] at hj
      exact Bool.false_ne_true hj.symm) z
    have h2 := h h1 i (Bool.eq_false_iff.2 hg)
    rw [singleAt_same] at h2
    exact hz h2
  · by_contra h1
    have h2 := (Bool.le_iff_imp.1 (h i)) (by simpa using h1)
    rw [hi] at h2
    exact Bool.false_ne_true h2

theorem injective_A (hK : IsKBase A) : Function.Injective A := by
  obtain ⟨-, hA, -, -, m, ξ, _, -, -, -, hpers, -⟩ := hK
  have h1 : LinearMap.ker (A : ell2 →ₗ[ℂ] ell2) ∈ Lat A := ⟨A.isClosed_ker, fun x hx => by
    have h2 : A x = 0 := hx
    change A (A x) = 0
    rw [h2, map_zero]⟩
  rw [hA] at h1
  rcases h1 with h1 | h1
  · exact LinearMap.ker_eq_bot.1 h1
  · exfalso
    have hA0 : A = 0 := ContinuousLinearMap.ext fun x => by
      have h2 : x ∈ LinearMap.ker (A : ell2 →ₗ[ℂ] ell2) := by
        rw [h1]
        exact Submodule.mem_top
      exact h2
    have h2 : Lat (0 : ell2 →L[ℂ] ell2) = {⊥, ⊤} := hA0 ▸ hA
    obtain ⟨z, hz⟩ := exists_ne_zero
    have h3 : Submodule.span ℂ {z} ∈ Lat (0 : ell2 →L[ℂ] ell2) :=
      ⟨Submodule.closed_of_finiteDimensional _, fun x _ => Submodule.zero_mem _⟩
    rw [h2] at h3
    rcases h3 with h3 | h3
    · exact hz (Submodule.span_singleton_eq_bot.1 h3)
    · refine ell2_not_finiteDimensional ?_
      have h4 : FiniteDimensional ℂ (⊤ : Submodule ℂ ell2) := h3 ▸ inferInstance
      exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := ell2))

theorem not_surjective (hK : IsKBase A) : ¬ Function.Surjective A := fun hs => by
  have hu : IsUnit A := by
    let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 (injective_A hK))
      (LinearMap.range_eq_top.2 hs)
    exact ⟨ContinuousLinearEquiv.toUnit e, rfl⟩
  have : Nontrivial ell2 := by
    obtain ⟨z, hz⟩ := exists_ne_zero
    exact ⟨⟨z, 0, hz⟩⟩
  obtain ⟨z, hz⟩ := spectrum.nonempty A
  have h0 := DistG2.eq_zero_of_mem_spectrum hK.2.2.2.1 hz
  rw [h0] at hz
  exact (spectrum.zero_mem_iff ℂ).1 hz hu

/-- `T` is quasinilpotent. -/
theorem sr_eq_zero (hK : IsKBase A) (hc : ∀ i, 0 < c i) : spectralRadius ℂ (scaledSum A c) = 0 := by
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ i, c i ≤ C := by
    refine ⟨1 + ∑ i, c i, by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hc i).le], fun i => ?_⟩
    have := Finset.single_le_sum (f := c) (fun i _ => (hc i).le) (Finset.mem_univ i)
    linarith
  have hnorm : ∀ m, ‖scaledSum A c ^ m‖ ≤ C ^ m * ‖A ^ m‖ := fun m => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [pow_apply, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc i).le, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (hc i).le (hC i) m) ((A ^ m).le_opNorm _) (norm_nonneg _) (by positivity)
  refine Functor.spectralRadius_eq_zero_of_forall' _ fun ε hε => ?_
  obtain ⟨b, hb⟩ := eventually_atTop.1 (AddTopAux.norm_pow_le_of_spectralRadius A hK.2.2.2.1 (div_pos hε hC0))
  refine ⟨b, (hnorm _).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (hb (b + 1) (Nat.le_succ b)) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow, mul_div_cancel₀ _ hC0.ne']

theorem gpSetting (hK : IsKBase A) (hn : 1 ≤ n) (hc : ∀ i, 0 < c i) (hmono : StrictMono c) :
    GPSetting (scaledSum A c) (boolSub n) where
  iso := by
    let F : (Fin n → Bool) → ↥(Lat (scaledSum A c)) := fun f => ⟨boolSub n f, boolSub_mem_Lat f⟩
    have hF : Function.Surjective F := fun M => by
      obtain ⟨f, hf⟩ := lat_eq hK hc hmono M.2
      exact ⟨f, Subtype.ext hf⟩
    exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff F fun f g => boolSub_le_iff f g) hF, fun _ => rfl⟩
  gaps := by
    intro L L' hcov hfin
    obtain ⟨f, rfl⟩ := lat_eq hK hc hmono hcov.1
    obtain ⟨g, rfl⟩ := lat_eq hK hc hmono hcov.2.1
    have hnle : ¬ g ≤ f := fun h => hcov.2.2.1.not_ge ((boolSub_le_iff g f).2 h)
    obtain ⟨i, hi⟩ : ∃ i, ¬ g i ≤ f i := by
      by_contra h
      push Not at h
      exact hnle h
    rw [Bool.le_iff_imp] at hi
    push Not at hi
    have hfi : f i = false := by simpa using hi.2
    have hmem : ∀ z, singleAt i z ∈ boolSub n g ⊓ (boolSub n f)ᗮ := fun z => by
      refine ⟨fun j hj => singleAt_ne (fun h => ?_) z, (Submodule.mem_orthogonal _ _).2 fun x hx => ?_⟩
      · rw [h, hi.1] at hj
        exact Bool.false_ne_true hj.symm
      · rw [inner_singleAt, hx i hfi, inner_zero_left]
    let J : ell2 →ₗ[ℂ] ↥(boolSub n g ⊓ (boolSub n f)ᗮ) :=
      LinearMap.codRestrict _ ((singleAt i : ell2 →L[ℂ] PiLp 2 (fun _ : Fin n => ell2)) : ell2 →ₗ[ℂ] _) hmem
    have hJ : Function.Injective J := fun a b h => by
      have h1 : (singleAt i a : PiLp 2 (fun _ : Fin n => ell2)) i = (singleAt i b : PiLp 2 (fun _ : Fin n => ell2)) i :=
        congrArg (fun z : ↥(boolSub n g ⊓ (boolSub n f)ᗮ) => (z : PiLp 2 (fun _ : Fin n => ell2)) i) h
      rwa [singleAt_same, singleAt_same] at h1
    exact ell2_not_finiteDimensional (Module.Finite.of_injective J hJ)
  nontriv := fun h => by
    have h1 := congrFun h ⟨0, hn⟩
    exact Bool.false_ne_true h1
  qn := sr_eq_zero hK hc

theorem inGenPos (hK : IsKBase A) : InGenPos (scaledSum A c) (boolSub n) := by
  intro f g hfg hle
  obtain ⟨i, hi⟩ : ∃ i, ¬ f i ≤ g i := by
    by_contra h
    push Not at h
    exact hfg h
  rw [Bool.le_iff_imp] at hi
  push Not at hi
  have hgi : g i = false := by simpa using hi.2
  refine not_surjective hK fun h => ?_
  have h1 : singleAt i h ∈ boolSub n f := fun j hj => singleAt_ne (fun h2 => by
    rw [h2, hi.1] at hj
    exact Bool.false_ne_true hj.symm) h
  obtain ⟨_, ⟨y, rfl⟩, z, hz, hyz⟩ := Submodule.mem_sup.1 (hle h1)
  have h2 : scaledSum A c y i + z i = (singleAt i h : PiLp 2 (fun _ : Fin n => ell2)) i :=
    congrArg (fun x : PiLp 2 (fun _ : Fin n => ell2) => x i) hyz
  rw [hz i hgi, add_zero, singleAt_same, scaledSum_apply, ← map_smul] at h2
  exact ⟨_, h2⟩

/-- **Restrictions.** An assignment `(L, δ) ≅ L(M; k, κ)`, with `k(0) = 0`, is attained by a restriction of an operator
in general position for `M`. -/
theorem restriction_of_genpos {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {D : GapDatum} {T : H →L[ℂ] H} {Hm : D.M → Submodule ℂ H} (hD : IsGapDatum D)
    (hk : D.k ⊥ = 0) (hGP : GPSetting T Hm) (hGen : InGenPos T Hm) (hT : Function.Injective T)
    (hH : ¬ FiniteDimensional ℂ H) {L : Type} [Lattice L] {δ : L → L → Bool} (instL : Lattice (GapLat D))
    (hL : IsGapLat D instL) (hiso : IsGapIso L δ D instL) : RestrictionRealizes T L δ := by
  obtain ⟨e, he⟩ := hiso
  have hr : ∀ m, D.k m ≤ max 1 (Finset.univ.sup D.k) := fun m => le_max_of_le_right (Finset.le_sup (Finset.mem_univ m))
  obtain ⟨R, _, _, _, X, S, hsepR, hX, hXS, hran, hqn, -, -, φ, hφ, -, hφcov⟩ :=
    thm_functor_gap H D T Hm _ hD hk hGP.toGPBase hGen (le_max_left _ _) hr
  -- `R` is infinite-dimensional
  have hinf : ¬ FiniteDimensional ℂ R := fun hfin => by
    have h1 : FiniteDimensional ℂ ↥(LinearMap.range (X : R →ₗ[ℂ] H)) := inferInstance
    have h2 := Submodule.finiteDimensional_of_le hran
    have hinj : Function.Injective (T ^ max 1 (Finset.univ.sup D.k)) := by
      have h3 : ∀ j : ℕ, Function.Injective (T ^ j) := fun j => by
        induction j with
        | zero => exact fun _ _ h => h
        | succ j ih =>
          rw [pow_succ']
          exact hT.comp ih
      exact h3 _
    exact hH (Module.Finite.of_injective (LinearMap.rangeRestrict ((T ^ max 1 (Finset.univ.sup D.k) : H →L[ℂ] H) :
      H →ₗ[ℂ] H)) fun a b h => hinj (congrArg Subtype.val h))
  have hφs : ∀ x y : GapLat D, φ.symm x ≤ φ.symm y ↔ gapLE D x y := fun x y => by
    rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply]
  have hle : ∀ a b : L, φ.symm (e a) ≤ φ.symm (e b) ↔ a ≤ b := fun a b =>
    (hφs _ _).trans ((hL _ _).symm.trans e.le_iff_le)
  let Θ : L ≃o ↥(Lat S) := OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun a => φ.symm (e a)) hle) fun N =>
    ⟨e.symm (φ N), by
      change φ.symm (e (e.symm (φ N))) = N
      rw [e.apply_symm_apply, φ.symm_apply_apply]⟩
  refine ⟨R, _, _, inferInstance, X, S, hsepR, hinf, hX, hXS, ⟨_, le_max_left _ _, hran⟩, hqn hGP.qn, Θ,
    fun a b hab => ?_⟩
  have hcov : IsCoverIn S (Θ a : Submodule ℂ R) (Θ b) := by
    refine ⟨(Θ a).2, (Θ b).2, Θ.lt_iff_lt.2 hab.lt, fun Y hY h1 h2 => ?_⟩
    rcases ((apply_covBy_apply_iff Θ).2 hab).eq_or_eq (c := ⟨Y, hY⟩) h1 h2 with h3 | h3
    · exact Or.inl (congrArg Subtype.val h3)
    · exact Or.inr (congrArg Subtype.val h3)
  have hΘ : ∀ a, φ (Θ a) = e a := fun a => φ.apply_symm_apply _
  have hc := hφcov (Θ a) (Θ b) hcov
  rw [hΘ, hΘ] at hc
  rw [he a b hab]
  by_cases h : (e a).val.1 = (e b).val.1
  · have hg : gapAssign (e a) (e b) = true := @decide_eq_true _ (Classical.propDecidable _) h
    rw [hg]
    exact hc.1 h
  · have hg : gapAssign (e a) (e b) = false := @decide_eq_false _ (Classical.propDecidable _) h
    rw [hg]
    exact hc.2 h

theorem injective_scaledSum (hK : IsKBase A) (hc : ∀ i, 0 < c i) : Function.Injective (scaledSum A c) := fun x y h =>
  PiLp.ext fun i => by
    have h1 : scaledSum A c x i = scaledSum A c y i := by rw [h]
    rw [scaledSum_apply, scaledSum_apply] at h1
    exact injective_A hK (smul_right_injective _ (Complex.ofReal_ne_zero.2 (hc i).ne') h1)

theorem not_finiteDimensional (hn : 1 ≤ n) : ¬ FiniteDimensional ℂ (PiLp 2 (fun _ : Fin n => ell2)) := fun _ => by
  let J : ell2 →ₗ[ℂ] PiLp 2 (fun _ : Fin n => ell2) :=
    ((singleAt ⟨0, hn⟩ : ell2 →L[ℂ] PiLp 2 (fun _ : Fin n => ell2)) : ell2 →ₗ[ℂ] PiLp 2 (fun _ : Fin n => ell2))
  refine ell2_not_finiteDimensional (Module.Finite.of_injective J fun a b h => ?_)
  have h1 : (singleAt ⟨0, hn⟩ a : PiLp 2 (fun _ : Fin n => ell2)) ⟨0, hn⟩ =
      (singleAt ⟨0, hn⟩ b : PiLp 2 (fun _ : Fin n => ell2)) ⟨0, hn⟩ :=
    congrArg (fun x : PiLp 2 (fun _ : Fin n => ell2) => x ⟨0, hn⟩) h
  rwa [singleAt_same, singleAt_same] at h1

end Small4

open Small4

/-- **Lemma 9.7(a)**, second sentence. -/
theorem genpos_sum : stmt_genpos_sum := fun _ hK _ _ hn hc hmono =>
  ⟨gpSetting hK hn hc hmono, inGenPos hK⟩

/-- **Restrictions of `A ⊕ 2A` and `A ⊕ 2A ⊕ 3A`.** -/
theorem restriction_real : stmt_restriction_real := by
  intro A hK
  have : TopologicalSpace.SeparableSpace ell2 := FunctorIII.ell2_separable
  have h2 : ∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have h3 : ∀ i, 0 < (![1, 2, 3] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have h2m : StrictMono (![1, 2] : Fin 2 → ℝ) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    norm_num
  have h3m : StrictMono (![1, 2, 3] : Fin 3 → ℝ) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num
  obtain ⟨g2, p2⟩ := genpos_sum A hK 2 _ one_le_two h2 h2m
  obtain ⟨g3, p3⟩ := genpos_sum A hK 3 _ (by norm_num) h3 h3m
  have i2 := injective_scaledSum hK h2
  have i3 := injective_scaledSum hK h3
  have k1 : gapPent.k ⊥ = 0 := by
    change (if (⊥ : Fin 2 → Bool) = sqAtom0 then 1 else 0) = 0
    exact ite_eq_right (by decide)
  have k2 : gapTwoChains.k ⊥ = 0 := by
    change (if (⊥ : Fin 2 → Bool) = sqAtom0 ∨ (⊥ : Fin 2 → Bool) = sqAtom1 then 1 else 0) = 0
    exact ite_eq_right (by decide)
  have k3 : gapH2.k ⊥ = 0 := by
    change (if (⊥ : Fin 3 → Bool) = ⊥ ∨ (⊥ : Fin 3 → Bool) = ⊤ then 0 else 1) = 0
    exact ite_eq_left (Or.inl rfl)
  refine ⟨?_, ?_, fun instL hL => ?_, fun instL hL => ?_⟩
  · obtain ⟨hD, hiso⟩ := gapcases_a
    obtain ⟨instL, -, hL⟩ := gap_lattice gapPent hD
    exact restriction_of_genpos (D := gapPent) hD k1 g2 p2 i2
      (not_finiteDimensional one_le_two) instL hL (hiso instL hL)
  · obtain ⟨⟨hD, hiso⟩, -⟩ := gapcases_b
    obtain ⟨instL, -, hL⟩ := gap_lattice gapTwoChains hD
    exact restriction_of_genpos (D := gapTwoChains) hD k2 g2 p2 i2
      (not_finiteDimensional one_le_two) instL hL (hiso instL hL)
  · exact restriction_of_genpos (D := gapH2) ex_H2_gap.1 k3 g3 p3 i3
      (not_finiteDimensional (by norm_num)) instL hL ⟨OrderIso.refl _, fun _ _ _ => rfl⟩
  · exact restriction_of_genpos (D := gap16) ex_sixteen.1 (by decide) g3 p3 i3
      (not_finiteDimensional (by norm_num)) instL hL ⟨OrderIso.refl _, fun _ _ _ => rfl⟩

end ISP
