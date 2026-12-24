import ISP.AllCTv
import ISP.WFAprime
import ISP.Graph

/-!
# The dominant block, second half, in an abstract form (Lemma 10.5)

Let `S` be a Hilbert space, `U ⊆ S` a closed subspace, `ι : ℓ² → S` an isometry, and `M` a closed subspace of `S`. (In
the application the range of `ι` is orthogonal to `U`; this is not needed here.) Let `T_U` map `U` into `U`, let `c ∈
U`, and suppose that `M` is invariant under `[[T_U, c ⊗ v^*], [0, A]]`, that is, `r + ι z ∈ M` implies `T_U r + ⟨v, z⟩ c
+ ι (A z) ∈ M`. Here `A = β B` is an operator as in an infinite block. If the powers of `T_U` are small compared with
those of `A`, and some `r + ι z ∈ M` has `z ≠ 0`, then `ι(ℓ²) ⊆ M` (`range_le`).

Let `M_0 = M ∩ U` and `E = U ⊖ M_0`. The subspace `G = {(k, z) ∈ E ⊕ ℓ² : k + ι z ∈ M}` is invariant under
`[[T', c' ⊗ v^*], [0, A]]`, where `T'` is the compression of `T_U` to `E` and `c'` the projection of `c`; it meets `E ⊕
0` only in `0`, and its projection to `ℓ²` is dense. So `c' = 0` by `wf_Aprime`. Then a weak limit of normalized powers
gives `0 ≠ (0, W_0 z) ∈ G`, and `A` is transitive.
-/

set_option linter.unusedSectionVars false

namespace ISP.AllC

open scoped InnerProductSpace
open Filter Topology DistG57

section Abs

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
variable {B : ell2 →L[ℂ] ell2} {u v : ell2} {m : ℕ → ℕ} {ψ φ : ℕ → ℕ → ell2} {β : ℝ}

theorem range_le (htr : IsTransitive B) (hB1 : ‖B‖ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (htv : TVProps B u m ψ)
    (hdtv : DualTVProps B v m φ) {U : Submodule ℂ S} (hU : IsClosed (U : Set S)) (ι : ell2 →ₗᵢ[ℂ] S)
    {M : Submodule ℂ S} (hM : IsClosed (M : Set S)) {TU : S →L[ℂ] S} (hTU : ∀ r ∈ U, TU r ∈ U) {c : S} (hc : c ∈ U)
    (hact : ∀ r ∈ U, ∀ z, r + ι z ∈ M → TU r + ⟪v, z⟫_ℂ • c + ι (((β : ℂ) • B) z) ∈ M)
    {b : ℕ → ℝ} (hb0 : ∀ a, 0 ≤ b a) (hb : ∀ a, ∀ r ∈ U, ‖(TU ^ a) r‖ ≤ b a * ‖r‖)
    (h1 : Tendsto (fun n => b (m n) / ‖((β : ℂ) • B) ^ m n‖) atTop (𝓝 0))
    (h2 : Summable fun a => ratioConst ((β : ℂ) • B) m (a + 1) * b a)
    (h3 : Tendsto (fun n => ∑' a : ℕ, if m n ≤ a + 2 then ratioConst ((β : ℂ) • B) m (a + 1) * ‖φ n 1‖ * b a else 0)
      atTop (𝓝 0))
    (h3s : ∀ n, Summable fun a : ℕ => if m n ≤ a + 2 then ratioConst ((β : ℂ) • B) m (a + 1) * ‖φ n 1‖ * b a else 0)
    {r₀ : S} (hr₀ : r₀ ∈ U) {z₀ : ell2} (hx₀ : r₀ + ι z₀ ∈ M) (hz₀ : z₀ ≠ 0) : ∀ h, ι h ∈ M := by
  set A := (β : ℂ) • B with hA
  have hAtr : IsTransitive A := isTransitive_smul htr (Complex.ofReal_ne_zero.2 hβ0.ne')
  have hC0 : ∀ s, 0 ≤ ratioConst A m s := ratio_nonneg hB1 htv hβ0
  have hApos : ∀ n, 0 < ‖A ^ m n‖ := norm_pow_pos htv hβ0
  have hι0 : ι 0 = 0 := map_zero ι
  let M₀ : Submodule ℂ S := M ⊓ U
  have hM₀ : IsClosed (M₀ : Set S) := hM.inter hU
  let E : Submodule ℂ S := U ⊓ M₀ᗮ
  have hE : IsClosed (E : Set S) := hU.inter (Submodule.isClosed_orthogonal _)
  have : CompleteSpace M₀ := hM₀.completeSpace_coe
  have : CompleteSpace E := hE.completeSpace_coe
  let Q : S →L[ℂ] E := E.orthogonalProjectionOnto
  have hQE : ∀ k : E, Q k = k := fun k => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self k
  have hQ0 : ∀ n ∈ M₀, Q n = 0 := fun n hn => (Submodule.orthogonalProjectionOnto_eq_zero_iff).2
    ((Submodule.mem_orthogonal _ _).2 fun k hk => Submodule.inner_left_of_mem_orthogonal hn hk.2)
  have hQn : ∀ x, ‖Q x‖ ≤ ‖x‖ := fun x => by
    have h := (Q.le_opNorm x).trans (mul_le_mul_of_nonneg_right (Submodule.orthogonalProjectionOnto_norm_le E)
      (norm_nonneg x))
    rwa [one_mul] at h
  -- every element of `U` is a sum of an element of `M₀` and its projection to `E`
  have hsplit : ∀ r ∈ U, r - (Q r : S) ∈ M₀ := fun r hr => by
    obtain ⟨n, hn, k, hk, rfl⟩ := M₀.exists_add_mem_mem_orthogonal r
    have hkE : k ∈ E := ⟨by have := U.sub_mem hr hn.2; rwa [add_sub_cancel_left] at this, hk⟩
    rw [map_add, hQ0 n hn, zero_add, hQE ⟨k, hkE⟩, add_sub_cancel_right]
    exact hn
  have hTU0 : ∀ n ∈ M₀, TU n ∈ M₀ := fun n hn => ⟨by
    have h := hact n hn.2 0 (by rw [hι0, add_zero]; exact hn.1)
    rwa [inner_zero_right, zero_smul, add_zero, map_zero, hι0, add_zero] at h, hTU n hn.2⟩
  let TY : E →L[ℂ] E := Q ∘L TU ∘L E.subtypeL
  let c' : E := Q c
  -- the powers of the compression
  have hTUa : ∀ a, ∀ r ∈ U, (TU ^ a) r ∈ U := fun a r hr => by
    induction a with
    | zero => exact hr
    | succ a ih =>
      rw [pow_succ']
      exact hTU _ ih
  have hpow : ∀ a (k : E), (TY ^ a) k = Q ((TU ^ a) k) := fun a k => by
    induction a with
    | zero => exact (hQE k).symm
    | succ a ih =>
      have e1 : (TY ^ (a + 1)) k = TY ((TY ^ a) k) := by rw [pow_succ']; rfl
      have e2 : (TU ^ (a + 1)) (k : S) = TU ((TU ^ a) k) := by rw [pow_succ']; rfl
      rw [e1, ih, e2]
      change Q (TU (Q ((TU ^ a) k) : S)) = _
      have h4 := hQ0 _ (hTU0 _ (hsplit _ (hTUa a k k.2.1)))
      rw [map_sub, map_sub, sub_eq_zero] at h4
      exact h4.symm
  have hTYb : ∀ a, ‖TY ^ a‖ ≤ b a := fun a => ContinuousLinearMap.opNorm_le_bound _ (hb0 a) fun k => by
    rw [hpow]
    exact (hQn _).trans (hb a k k.2.1)
  -- the subspace `G`
  let Φ : WithLp 2 (E × ell2) →L[ℂ] S :=
    E.subtypeL ∘L WithLp.fstL 2 ℂ E ell2 + ι.toContinuousLinearMap ∘L WithLp.sndL 2 ℂ E ell2
  have hΦ : ∀ p, Φ p = (p.fst : S) + ι p.snd := fun _ => rfl
  let G : Submodule ℂ (WithLp 2 (E × ell2)) := M.comap (Φ : _ →ₗ[ℂ] S)
  have hG : ∀ p, p ∈ G ↔ (p.fst : S) + ι p.snd ∈ M := fun _ => Iff.rfl
  have hstep : ∀ (k : E) (z : ell2), (k : S) + ι z ∈ M →
      ((TY k + ⟪v, z⟫_ℂ • c' : E) : S) + ι (A z) ∈ M := fun k z hkz => by
    have h4 := hact k k.2.1 z hkz
    have h5 : TU k + ⟪v, z⟫_ℂ • c ∈ U := U.add_mem (hTU k k.2.1) (U.smul_mem _ hc)
    have h6 := (hsplit _ h5).1
    have h7 : Q (TU k + ⟪v, z⟫_ℂ • c) = TY k + ⟪v, z⟫_ℂ • c' := by rw [map_add, map_smul]; rfl
    rw [h7] at h6
    have h8 := M.sub_mem h4 h6
    have h9 : TU k + ⟪v, z⟫_ℂ • c + ι (A z) - (TU k + ⟪v, z⟫_ℂ • c - ((TY k + ⟪v, z⟫_ℂ • c' : E) : S)) =
        ((TY k + ⟪v, z⟫_ℂ • c' : E) : S) + ι (A z) := by abel
    rwa [h9] at h8
  have hGcl : IsClosed (G : Set (WithLp 2 (E × ell2))) := hM.preimage Φ.continuous
  have hGLat : G ∈ Lat (blockOp TY (rankOneCLM c' v) A) := ⟨hGcl, fun p hp => hstep p.fst p.snd hp⟩
  have hGbot : G ⊓ firstSummand = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun p ⟨hp1, hp2⟩ => ?_
    have h4 : p.snd = 0 := hp2
    have h5 : (p.fst : S) ∈ M := by
      have := (hG p).1 hp1
      rwa [h4, hι0, add_zero] at this
    have h6 : (p.fst : S) = 0 := inner_self_eq_zero.1
      (Submodule.inner_right_of_mem_orthogonal (⟨h5, p.fst.2.1⟩ : (p.fst : S) ∈ M₀) p.fst.2.2)
    refine (WithLp.linearEquiv 2 ℂ (E × ell2)).injective (Prod.ext ?_ h4)
    exact Subtype.ext h6
  -- the element of `G` with a nonzero second component
  let k₀ : E := Q r₀
  have hk₀ : (k₀ : S) + ι z₀ ∈ M := by
    have h4 := M.sub_mem hx₀ (hsplit r₀ hr₀).1
    have h5 : r₀ + ι z₀ - (r₀ - (Q r₀ : S)) = (Q r₀ : S) + ι z₀ := by abel
    rwa [h5] at h4
  let D : Submodule ℂ ell2 := G.map (WithLp.sndₗ 2 ℂ E ell2)
  have hDinv : ∀ z ∈ D, A z ∈ D := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨blockOp TY (rankOneCLM c' v) A p, hGLat.2 p hp, rfl⟩
  have hDtop : D.topologicalClosure = ⊤ := by
    have h4 := GraphCrit.topologicalClosure_mem_Lat hDinv
    rw [hAtr] at h4
    rcases h4 with h4 | h4
    · exfalso
      have h5 : z₀ ∈ D.topologicalClosure := D.le_topologicalClosure
        ⟨WithLp.toLp 2 (k₀, z₀), hk₀, rfl⟩
      rw [h4] at h5
      exact hz₀ ((Submodule.mem_bot ℂ).1 h5)
    · exact h4
  -- `c' = 0`
  have hc' : c' = 0 := by
    by_contra hne
    refine wf_Aprime TY c' B u v β m ψ φ hne htr hB1 hβ0 hβ1 htv hdtv ?_ ?_ ?_ G hGLat hGbot hDtop
    · exact squeeze_zero (fun n => div_nonneg (norm_nonneg _) (norm_nonneg _))
        (fun n => div_le_div_of_nonneg_right (hTYb _) (norm_nonneg _)) h1
    · exact Summable.of_nonneg_of_le (fun a => mul_nonneg (hC0 _) (norm_nonneg _))
        (fun a => mul_le_mul_of_nonneg_left (hTYb a) (hC0 _)) h2
    · have hle : ∀ n a, (if m n ≤ a + 2 then ratioConst A m (a + 1) * ‖φ n 1‖ * ‖TY ^ a‖ else 0) ≤
          if m n ≤ a + 2 then ratioConst A m (a + 1) * ‖φ n 1‖ * b a else 0 := fun n a => by
        split_ifs
        · exact mul_le_mul_of_nonneg_left (hTYb a) (mul_nonneg (hC0 _) (norm_nonneg _))
        · exact le_rfl
      have hnn : ∀ n a, 0 ≤ (if m n ≤ a + 2 then ratioConst A m (a + 1) * ‖φ n 1‖ * ‖TY ^ a‖ else 0) := fun n a => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (hC0 _) (norm_nonneg _)) (norm_nonneg (TY ^ a))
        · exact le_rfl
      exact squeeze_zero (fun n => tsum_nonneg (hnn n))
        (fun n => (Summable.of_nonneg_of_le (hnn n) (hle n) (h3s n)).tsum_le_tsum (hle n) (h3s n)) h3
  have hcM : c ∈ M := by
    have h4 := (hsplit c hc).1
    have h5 : (Q c : S) = 0 := congrArg Subtype.val hc'
    rwa [h5, sub_zero] at h4
  -- the powers in `G`
  have hpowG : ∀ a, (((TY ^ a) k₀ : E) : S) + ι ((A ^ a) z₀) ∈ M := fun a => by
    induction a with
    | zero => exact hk₀
    | succ a ih =>
      have h4 := hstep _ _ ih
      rw [hc', smul_zero, add_zero] at h4
      rw [pow_succ', pow_succ']
      exact h4
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨W, hWot, -, -, hWker, -, -, -⟩ := ISP.tv_limits B u m ψ β htr hB1 htv hβ0 hβ1 𝒰 h𝒰
  have hW : ι (W 0 z₀) ∈ M := by
    refine CountReal.mem_of_weak_tendsto (x := fun n => ((‖A ^ m n‖⁻¹ : ℝ) : ℂ) •
      ((((TY ^ m n) k₀ : E) : S) + ι ((A ^ m n) z₀))) hM (fun n => M.smul_mem _ (hpowG _)) (𝒰 := 𝒰) fun w => ?_
    have h4 : Tendsto (fun n => ⟪w, ((‖A ^ m n‖⁻¹ : ℝ) : ℂ) • (((TY ^ m n) k₀ : E) : S)⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 0) := by
      have h5 : Tendsto (fun n => ‖w‖ * (b (m n) / ‖A ^ m n‖ * ‖k₀‖)) (𝒰 : Filter ℕ) (𝓝 0) := by
        have h6 := (h1.mul_const ‖k₀‖).const_mul ‖w‖
        rw [zero_mul, mul_zero] at h6
        exact h6.mono_left h𝒰
      refine squeeze_zero_norm (fun n => ?_) h5
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hApos n).le), inv_mul_eq_div,
        div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (hApos n).le
      exact ((TY ^ m n).le_opNorm k₀).trans (mul_le_mul_of_nonneg_right (hTYb _) (norm_nonneg _))
    have h7 : Tendsto (fun n => ⟪w, ((‖A ^ m n‖⁻¹ : ℝ) : ℂ) • ι ((A ^ m n) z₀)⟫_ℂ) (𝒰 : Filter ℕ)
        (𝓝 ⟪w, ι (W 0 z₀)⟫_ℂ) := by
      let w' : ell2 := ContinuousLinearMap.adjoint ι.toContinuousLinearMap w
      have h8 : ∀ y, ⟪w, ι y⟫_ℂ = ⟪w', y⟫_ℂ := fun y =>
        (ContinuousLinearMap.adjoint_inner_left ι.toContinuousLinearMap y w).symm
      have h9 := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hWot 0)) z₀ w'
      rw [h8]
      refine h9.congr fun n => ?_
      rw [← map_smul, h8]
      change ⟪w', (‖A ^ m n‖⁻¹ • A ^ (m n - 0)) z₀⟫_ℂ = _
      rw [Nat.sub_zero, smul_apply, CountReal.real_inner_smul_right, inner_smul_right]
    have h10 := h4.add h7
    rw [zero_add] at h10
    exact h10.congr fun n => by rw [smul_add, inner_add_right]
  -- the subspace of `ℓ²`
  let H' : Submodule ℂ ell2 := M.comap (ι.toLinearMap)
  have hH' : H' ∈ Lat A := ⟨hM.preimage ι.continuous, fun h hh => by
    have hh' : ι h ∈ M := hh
    have h4 := hact 0 U.zero_mem h (by rwa [zero_add])
    rw [map_zero, zero_add] at h4
    have h5 := M.sub_mem h4 (M.smul_mem ⟪v, h⟫_ℂ hcM)
    rwa [add_sub_cancel_left] at h5⟩
  rw [hAtr] at hH'
  rcases hH' with h4 | h4
  · exfalso
    have h5 : W 0 z₀ ∈ H' := hW
    rw [h4] at h5
    have h6 : z₀ ∈ LinearMap.ker (W 0 : ell2 →ₗ[ℂ] ell2) := (Submodule.mem_bot ℂ).1 h5
    rw [hWker] at h6
    exact hz₀ ((Submodule.mem_bot ℂ).1 h6)
  · intro h
    have h5 : h ∈ H' := by rw [h4]; exact Submodule.mem_top
    exact h5

end Abs

end ISP.AllC
