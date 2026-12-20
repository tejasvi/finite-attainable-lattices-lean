import ISP.Spec22
import ISP.DistLimits
import ISP.Graph

/-!
# Lemma 11.5 (`lem:Aprime`): graph-exclusion for `[[T_Y, c' ⊗ v^*], [0, A]]`

Let `K` be a complex Hilbert space, `T_Y ∈ B(K)`, `0 ≠ c' ∈ K`, and `A = β B` (`0 < β ≤ 1`) with
`B` transitive, `‖B‖ ≤ 1`, and forward and dual test-vector properties `TVProps B u m ψ`,
`DualTVProps B v m φ`. Under the decay hypotheses
1. `‖T_Y^{m_n}‖ / ‖A^{m_n}‖ → 0`,
2. `∑_a C_{a+1} ‖T_Y^a‖ < ∞`,
3. `∑_{a : m_n ≤ a + 2} C_{a+1} ‖φ_n^{(1)}‖ ‖T_Y^a‖ → 0`,
no closed invariant subspace `G` of `[[T_Y, c' ⊗ v^*], [0, A]]` on `K ⊕ ℓ²` meets `K ⊕ 0` only in
`0` and projects densely onto `ℓ²`.

Proof. Along an ultrafilter `𝒰 ≤ atTop`, `‖A^{m_n}‖⁻¹ A^{m_n − s} → W_s` in WOT with
`‖W_s‖ ≤ C_s`. For `(x, z) ∈ G`, dividing `[[T_Y, c' ⊗ v^*], [0, A]]^{m_n} (x, z)` by `‖A^{m_n}‖`
gives first coordinate converging in norm (by dominated convergence) to
`Λ z = ∑'_a ⟨W_{a+1} z, v⟩ T_Y^a c'` and second coordinate converging weakly to `W_0 z`. Since `G`
is closed (hence weakly closed) and projects densely to `ℓ²`, `(Λ z, W_0 z) ∈ G` for all `z ∈ ℓ²`.
Setting `z = φ_n^{(1)}` yields `W_0 (φ_n^{(1)}) → 0` and `Λ (φ_n^{(1)}) → β⁻¹ c'`, whence
`(β⁻¹ c', 0) ∈ G ⊓ (K ⊕ 0) = 0`, contradicting `c' ≠ 0` and `β > 0`.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace WFAprimeProof

section Helpers

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem rankOneCLM_apply (c' : K) (v z : ell2) : rankOneCLM c' v z = ⟪v, z⟫_ℂ • c' := rfl

/-- Power formula for the block upper triangular operator `[[T_Y, c' ⊗ v^*], [0, A]]`. -/
theorem blockOp_rankOne_pow_apply (T_Y : K →L[ℂ] K) (c' : K) (v : ell2) (A : ell2 →L[ℂ] ell2)
    (x : K) (z : ell2) :
    ∀ k : ℕ, (blockOp T_Y (rankOneCLM c' v) A ^ k) (WithLp.toLp 2 (x, z)) =
      WithLp.toLp 2
        ((T_Y ^ k) x + ∑ a ∈ Finset.range k, ⟪v, (A ^ (k - 1 - a)) z⟫_ℂ • (T_Y ^ a) c',
         (A ^ k) z)
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', mul_apply_eq_comp, blockOp_rankOne_pow_apply T_Y c' v A x z k]
      refine GraphCrit.ext_fst_snd ?_ ?_
      · rw [GraphCrit.blockOp_fst, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_fst,
          rankOneCLM_apply, map_add, map_sum, Finset.sum_range_succ',
          show k + 1 - 1 - 0 = k by omega, pow_zero, one_apply_eq_self]
        have h1 : T_Y ((T_Y ^ k) x) = (T_Y ^ (k + 1)) x := by rw [pow_succ', mul_apply_eq_comp]
        have h2 : ∑ a ∈ Finset.range k, T_Y (⟪v, (A ^ (k - 1 - a)) z⟫_ℂ • (T_Y ^ a) c') =
            ∑ a ∈ Finset.range k, ⟪v, (A ^ (k + 1 - 1 - (a + 1))) z⟫_ℂ • (T_Y ^ (a + 1)) c' := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, show k + 1 - 1 - (a + 1) = k - 1 - a by omega, pow_succ', mul_apply_eq_comp]
        rw [h1, h2]
        rw [add_assoc, add_comm _ (⟪v, (A ^ k) z⟫_ℂ • c')]
      · change A ((A ^ k) z) = (A ^ (k + 1)) z
        rw [pow_succ', mul_apply_eq_comp]

theorem tendsto_tsum_tail_real {M : ℕ → ℝ} (hM : Summable M) :
    Tendsto (fun N : ℕ => ∑' a : ℕ, M (a + N)) atTop (𝓝 0) := by
  have heq : (fun N : ℕ => ∑' a : ℕ, M (a + N)) =
      fun N => (∑' a : ℕ, M a) - ∑ a ∈ Finset.range N, M a := funext fun N =>
    eq_sub_of_add_eq' (hM.sum_add_tsum_nat_add N)
  rw [heq, ← sub_self (∑' a : ℕ, M a)]
  exact tendsto_const_nhds.sub hM.hasSum.tendsto_sum_nat

omit [InnerProductSpace ℂ K] in
theorem norm_tsum_sub_tsum_le [CompleteSpace K] {f g : ℕ → K} {M : ℕ → ℝ}
    (hM : Summable M) (hf : ∀ a, ‖f a‖ ≤ M a) (hg : ∀ a, ‖g a‖ ≤ M a) (N : ℕ) :
    ‖(∑' a : ℕ, f a) - ∑' a : ℕ, g a‖ ≤
      ‖(∑ a ∈ Finset.range N, f a) - ∑ a ∈ Finset.range N, g a‖ + 2 * ∑' a : ℕ, M (a + N) := by
  have hM0 : ∀ a, 0 ≤ M a := fun a => (norm_nonneg (f a)).trans (hf a)
  have hfn : Summable fun a => ‖f a‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf hM
  have hgn : Summable fun a => ‖g a‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg hM
  let d : ℕ → K := fun a => f a - g a
  let d₁ : ℕ → K := fun a => if a < N then d a else 0
  let d₂ : ℕ → K := fun a => if a < N then 0 else d a
  have hd_le : ∀ a, ‖d a‖ ≤ 2 * M a := fun a =>
    (norm_sub_le (f a) (g a)).trans (by linarith [hf a, hg a])
  have hd₁ : Summable d₁ := summable_of_ne_finset_zero (s := Finset.range N) fun a ha =>
    ite_eq_right (by simpa [Finset.mem_range] using ha)
  have hM2_tail : Summable fun a : ℕ => if a < N then 0 else 2 * M a :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> linarith [hM0 a])
      (fun a => by split_ifs <;> linarith [hM0 a]) (hM.mul_left 2)
  have hd₂n : Summable fun a => ‖d₂ a‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => by
      change ‖if a < N then (0 : K) else d a‖ ≤ _
      split_ifs
      · rw [norm_zero]
      · exact hd_le a) hM2_tail
  have hsplit : (∑' a : ℕ, f a) - ∑' a : ℕ, g a = (∑' a : ℕ, d₁ a) + ∑' a : ℕ, d₂ a := by
    rw [← hfn.of_norm.tsum_sub hgn.of_norm, ← hd₁.tsum_add hd₂n.of_norm]
    refine tsum_congr fun a => ?_
    change d a = (if a < N then d a else 0) + (if a < N then 0 else d a)
    split_ifs <;> simp
  have hd₁_eq : ∑' a : ℕ, d₁ a = (∑ a ∈ Finset.range N, f a) - ∑ a ∈ Finset.range N, g a := by
    rw [tsum_eq_sum (s := Finset.range N) fun a ha =>
      ite_eq_right (by simpa [Finset.mem_range] using ha), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a ha => ite_eq_left (Finset.mem_range.1 ha)
  have htail_eq : (∑' a : ℕ, if a < N then 0 else 2 * M a) = 2 * ∑' a : ℕ, M (a + N) := by
    have hsp := hM2_tail.sum_add_tsum_nat_add N
    rw [Finset.sum_eq_zero (fun a ha => ite_eq_left (Finset.mem_range.1 ha)), zero_add] at hsp
    rw [← hsp, ← tsum_mul_left]
    exact tsum_congr fun a => ite_eq_right (by omega)
  have hd₂_le : ‖∑' a : ℕ, d₂ a‖ ≤ 2 * ∑' a : ℕ, M (a + N) := by
    rw [← htail_eq]
    refine (norm_tsum_le_tsum_norm hd₂n).trans (Summable.tsum_le_tsum (fun a => ?_) hd₂n hM2_tail)
    change ‖if a < N then (0 : K) else d a‖ ≤ _
    split_ifs
    · rw [norm_zero]
    · exact hd_le a
  rw [hsplit, hd₁_eq]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hd₂_le)

omit [InnerProductSpace ℂ K] in
/-- Dominated convergence for `tsum` along a filter in a Banach space. -/
theorem tendsto_tsum_of_dom [CompleteSpace K] {𝒰 : Filter ℕ} {f : ℕ → ℕ → K} {g : ℕ → K}
    {M : ℕ → ℝ} (hM : Summable M) (hf : ∀ k a, ‖f k a‖ ≤ M a) (hg : ∀ a, ‖g a‖ ≤ M a)
    (hlim : ∀ a, Tendsto (fun k => f k a) 𝒰 (𝓝 (g a))) :
    Tendsto (fun k => ∑' a : ℕ, f k a) 𝒰 (𝓝 (∑' a : ℕ, g a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨N, hN⟩ := ((tendsto_tsum_tail_real hM).eventually (gt_mem_nhds hε3)).exists
  have hfin : Tendsto (fun k => ∑ a ∈ Finset.range N, f k a) 𝒰
      (𝓝 (∑ a ∈ Finset.range N, g a)) :=
    tendsto_finsetSum (Finset.range N) fun a _ => hlim a
  filter_upwards [(Metric.tendsto_nhds.1 hfin) (ε / 3) hε3] with k hk
  rw [dist_eq_norm] at hk ⊢
  have hbd := norm_tsum_sub_tsum_le hM (hf k) hg N
  linarith

/-- Closed subspaces of a Hilbert space are weakly closed along any nontrivial filter. -/
theorem mem_of_weak_tendsto [CompleteSpace K] {G : Submodule ℂ (WithLp 2 (K × ell2))}
    (hGc : IsClosed (G : Set (WithLp 2 (K × ell2)))) {𝒰 : Filter ℕ} [𝒰.NeBot]
    {g : ℕ → WithLp 2 (K × ell2)} (hg : ∀ k, g k ∈ G) {p : WithLp 2 (K × ell2)}
    (hlim : ∀ w : WithLp 2 (K × ell2), Tendsto (fun k => ⟪w, g k⟫_ℂ) 𝒰 (𝓝 ⟪w, p⟫_ℂ)) : p ∈ G := by
  have hGG : Gᗮᗮ = G := by
    rw [Submodule.orthogonal_orthogonal_eq_closure, hGc.submodule_topologicalClosure_eq]
  rw [← hGG, Submodule.mem_orthogonal]
  intro w hw
  have h0 : Tendsto (fun k => ⟪w, g k⟫_ℂ) 𝒰 (𝓝 0) := by
    have e : (fun k => ⟪w, g k⟫_ℂ) = fun _ => 0 :=
      funext fun k => Submodule.inner_left_of_mem_orthogonal (hg k) hw
    rw [e]; exact tendsto_const_nhds
  exact tendsto_nhds_unique (hlim w) h0

/-- Limit form of `DualTVProps` part `(a^*)`: `‖W 0 (φ n t)‖ ≤ 8 / 2 ^ n`. -/
theorem norm_W0_phi_le {B W0 : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {φ : ℕ → ℕ → ell2} {β : ℝ}
    (hβ0 : 0 < β) (hpos : ∀ k, 0 < ‖B ^ m k‖)
    (h76a : ∀ n t k, 2 ≤ n → 1 ≤ t → t + 1 ≤ m n → n ≤ k →
      ‖(B ^ m k) (φ n t)‖ ≤ 8 / 2 ^ n * ‖B ^ m k‖)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hlim0 : Tendsto (fun k => (ContinuousLinearMapWOT.ofCLM
        (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - 0)) : ell2 →WOT[ℂ] ell2))
      (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM W0)))
    {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (htm : t + 1 ≤ m n) :
    ‖W0 (φ n t)‖ ≤ 8 / 2 ^ n := by
  refine DistG3.norm_le_of_forall_norm_inner_le (by positivity) fun x => ?_
  have hconv : Tendsto (fun k => ⟪x,
      (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - 0)) (φ n t)⟫_ℂ)
      (𝒰 : Filter ℕ) (𝓝 ⟪x, W0 (φ n t)⟫_ℂ) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hlim0 (φ n t) x
  refine le_of_tendsto ((continuous_norm.tendsto _).comp hconv) ?_
  filter_upwards [h𝒰 (eventually_ge_atTop n)] with k hnk
  dsimp only [Function.comp_apply]
  rw [DistG3.norm_inv_smul_pow_zero hβ0]
  have h1 : ‖⟪x, (‖B ^ m k‖⁻¹ • B ^ m k) (φ n t)⟫_ℂ‖ =
      ‖B ^ m k‖⁻¹ * ‖⟪x, (B ^ m k) (φ n t)⟫_ℂ‖ := by
    show ‖⟪x, ‖B ^ m k‖⁻¹ • (B ^ m k) (φ n t)⟫_ℂ‖ = _
    rw [inner_smul_right_eq_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos k).le)]
  rw [h1]
  calc ‖B ^ m k‖⁻¹ * ‖⟪x, (B ^ m k) (φ n t)⟫_ℂ‖
      ≤ ‖B ^ m k‖⁻¹ * (‖x‖ * ‖(B ^ m k) (φ n t)‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (inv_nonneg.mpr (hpos k).le)
    _ ≤ ‖B ^ m k‖⁻¹ * (‖x‖ * (8 / 2 ^ n * ‖B ^ m k‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h76a n t k hn ht htm hnk) (norm_nonneg x))
          (inv_nonneg.mpr (hpos k).le)
    _ = (‖B ^ m k‖⁻¹ * ‖B ^ m k‖) * (8 / 2 ^ n * ‖x‖) := by ring
    _ = 8 / 2 ^ n * ‖x‖ := by rw [inv_mul_cancel₀ (hpos k).ne', one_mul]

/-- Limit form of `DualTVProps` part `(b^*)`:
`‖β^s * ⟪v, W s (φ n t)⟫ - δ_{s,t}‖ ≤ 4 / 2 ^ n`. -/
theorem inner_Ws_phi_approx {B Ws : ell2 →L[ℂ] ell2} {v : ell2} {m : ℕ → ℕ} {φ : ℕ → ℕ → ell2}
    {β : ℝ} (hβ0 : 0 < β) (hm : Tendsto m atTop atTop) (hpos : ∀ k, 0 < ‖B ^ m k‖)
    (h76b : ∀ n s t, 2 ≤ n → 1 ≤ s → s + 2 ≤ m n → 1 ≤ t → t + 2 ≤ m n → ∀ e : ℝ, 0 < e →
      ∀ᶠ k in atTop, ‖⟪v, (B ^ (m k - s)) (φ n t)⟫_ℂ -
          (if s = t then (‖B ^ m k‖ : ℂ) else 0)‖ ≤ (4 / 2 ^ n + e) * ‖B ^ m k‖)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {n s t : ℕ}
    (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s + 2 ≤ m n) (ht : 1 ≤ t) (htm : t + 2 ≤ m n)
    (hlims : Tendsto (fun k => (ContinuousLinearMapWOT.ofCLM
        (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - s)) : ell2 →WOT[ℂ] ell2))
      (𝒰 : Filter ℕ) (𝓝 (ContinuousLinearMapWOT.ofCLM Ws))) :
    ‖(β : ℂ) ^ s * ⟪v, Ws (φ n t)⟫_ℂ - (if s = t then 1 else 0)‖ ≤ 4 / 2 ^ n := by
  refine le_of_forall_pos_le_add fun e he => ?_
  have hconv : Tendsto (fun k => ⟪v,
      (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - s)) (φ n t)⟫_ℂ)
      (𝒰 : Filter ℕ) (𝓝 ⟪v, Ws (φ n t)⟫_ℂ) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hlims (φ n t) v
  have htend : Tendsto (fun k => ‖(β : ℂ) ^ s * ⟪v,
      (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - s)) (φ n t)⟫_ℂ -
      (if s = t then (1 : ℂ) else 0)‖) (𝒰 : Filter ℕ)
      (𝓝 ‖(β : ℂ) ^ s * ⟪v, Ws (φ n t)⟫_ℂ - (if s = t then (1 : ℂ) else 0)‖) :=
    ((hconv.const_mul ((β : ℂ) ^ s)).sub tendsto_const_nhds).norm
  refine le_of_tendsto htend ?_
  filter_upwards [h𝒰 (hm.eventually_ge_atTop s), h𝒰 (h76b n s t hn hs hsm ht htm e he)]
    with k hsk hfin
  have hsc : (β : ℂ) ^ s * ⟪v,
      (‖((β : ℂ) • B) ^ m k‖⁻¹ • ((β : ℂ) • B) ^ (m k - s)) (φ n t)⟫_ℂ =
      ((‖B ^ m k‖⁻¹ : ℝ) : ℂ) * ⟪v, (B ^ (m k - s)) (φ n t)⟫_ℂ := by
    rw [← inner_smul_right, ← smul_apply, DistG3.smul_norm_inv_smul_pow hβ0 hsk]
    change ⟪v, ‖B ^ m k‖⁻¹ • (B ^ (m k - s)) (φ n t)⟫_ℂ = _
    rw [DistG3.real_smul_eq_complex_smul, inner_smul_right]
  rw [hsc]
  have hfac : ((‖B ^ m k‖⁻¹ : ℝ) : ℂ) * ⟪v, (B ^ (m k - s)) (φ n t)⟫_ℂ -
      (if s = t then (1 : ℂ) else 0) =
      ((‖B ^ m k‖⁻¹ : ℝ) : ℂ) * (⟪v, (B ^ (m k - s)) (φ n t)⟫_ℂ -
        (if s = t then (‖B ^ m k‖ : ℂ) else 0)) := by
    split_ifs
    · rw [mul_sub, ← Complex.ofReal_mul, inv_mul_cancel₀ (hpos k).ne', Complex.ofReal_one]
    · simp
  rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hpos k).le)]
  calc ‖B ^ m k‖⁻¹ * ‖⟪v, (B ^ (m k - s)) (φ n t)⟫_ℂ -
          (if s = t then (‖B ^ m k‖ : ℂ) else 0)‖
      ≤ ‖B ^ m k‖⁻¹ * ((4 / 2 ^ n + e) * ‖B ^ m k‖) :=
        mul_le_mul_of_nonneg_left hfin (inv_nonneg.mpr (hpos k).le)
    _ = (‖B ^ m k‖⁻¹ * ‖B ^ m k‖) * (4 / 2 ^ n + e) := by ring
    _ = 4 / 2 ^ n + e := by rw [inv_mul_cancel₀ (hpos k).ne', one_mul]

end Helpers

end WFAprimeProof

open WFAprimeProof in
/-- **Lemma 11.5** (`lem:Aprime`): abstract graph-exclusion for `[[T_Y, c' ⊗ v^*], [0, A]]` on
`K ⊕ ℓ²`. -/
theorem wf_Aprime : stmt_wf_Aprime := by
  intro K _ _ _ T_Y c' B u v β m ψ φ hc' hBtr hB1 hβ0 hβ1 hTV hDTV A h1 h2 h3 G hG hGinf hGdense
  obtain ⟨hm, ⟨ξ, ζ, -, -, hpers⟩, hratio, -, -, -⟩ := hTV
  obtain ⟨-, -, h76a, h76b⟩ := hDTV
  have hBpos : ∀ k, 0 < ‖B ^ m k‖ := fun k => (hpers k).1
  have hApos : ∀ k, 0 < ‖A ^ m k‖ := fun k => by
    rw [show A = (β : ℂ) • B from rfl, DistG3.norm_smul_pow hβ0.le]
    exact mul_pos (pow_pos hβ0 _) (hBpos k)
  have hC0 : ∀ s, 0 ≤ ratioConst A m s := fun s =>
    le_trans (inv_nonneg.mpr (pow_nonneg hβ0.le s))
      (DistG3.inv_pow_le_ratioConst hβ0 hB1 hm hBpos hratio s)
  -- Ultrafilter WOT limits `W s` of `‖A^{m_k}‖⁻¹ • A^{m_k - s}`.
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨W, hWnorm, hWlim⟩ := DistG3.exists_W_seq hβ0 hB1 hm hBpos hratio 𝒰 h𝒰
  -- Bounded linear map `Λ z = ∑'_a ⟪v, W (a + 1) z⟫ • T_Y^a c'`.
  have hΛ_term_le : ∀ (z : ell2) (a : ℕ),
      ‖⟪v, W (a + 1) z⟫_ℂ • (T_Y ^ a) c'‖ ≤
        (ratioConst A m (a + 1) * ‖T_Y ^ a‖) * (‖v‖ * ‖c'‖ * ‖z‖) := fun z a => by
    rw [norm_smul]
    calc ‖⟪v, W (a + 1) z⟫_ℂ‖ * ‖(T_Y ^ a) c'‖
        ≤ (‖v‖ * ‖W (a + 1) z‖) * (‖T_Y ^ a‖ * ‖c'‖) :=
          mul_le_mul (norm_inner_le_norm _ _) ((T_Y ^ a).le_opNorm c') (norm_nonneg _) (by positivity)
      _ ≤ (‖v‖ * (ratioConst A m (a + 1) * ‖z‖)) * (‖T_Y ^ a‖ * ‖c'‖) := by
          gcongr
          exact ((W (a + 1)).le_opNorm z).trans
            (mul_le_mul_of_nonneg_right (hWnorm (a + 1)) (norm_nonneg z))
      _ = (ratioConst A m (a + 1) * ‖T_Y ^ a‖) * (‖v‖ * ‖c'‖ * ‖z‖) := by ring
  have hΛ_sumn : ∀ z : ell2, Summable fun a : ℕ => ‖⟪v, W (a + 1) z⟫_ℂ • (T_Y ^ a) c'‖ := fun z =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hΛ_term_le z)
      (h2.mul_right (‖v‖ * ‖c'‖ * ‖z‖))
  have hΛ_sum : ∀ z : ell2, Summable fun a : ℕ => ⟪v, W (a + 1) z⟫_ℂ • (T_Y ^ a) c' := fun z =>
    (hΛ_sumn z).of_norm
  set Msum : ℝ := ∑' a : ℕ, ratioConst A m (a + 1) * ‖T_Y ^ a‖
  have hΛ_bound : ∀ z : ell2, ‖∑' a : ℕ, ⟪v, W (a + 1) z⟫_ℂ • (T_Y ^ a) c'‖ ≤
      (Msum * ‖v‖ * ‖c'‖) * ‖z‖ := fun z => by
    refine (norm_tsum_le_tsum_norm (hΛ_sumn z)).trans ?_
    calc ∑' a : ℕ, ‖⟪v, W (a + 1) z⟫_ℂ • (T_Y ^ a) c'‖
        ≤ ∑' a : ℕ, (ratioConst A m (a + 1) * ‖T_Y ^ a‖) * (‖v‖ * ‖c'‖ * ‖z‖) :=
          Summable.tsum_le_tsum (hΛ_term_le z) (hΛ_sumn z) (h2.mul_right _)
      _ = Msum * (‖v‖ * ‖c'‖ * ‖z‖) := tsum_mul_right
      _ = (Msum * ‖v‖ * ‖c'‖) * ‖z‖ := by ring
  let Λ : ell2 →L[ℂ] K := LinearMap.mkContinuous
    { toFun := fun z => ∑' a : ℕ, ⟪v, W (a + 1) z⟫_ℂ • (T_Y ^ a) c'
      map_add' := fun z₁ z₂ => by
        simpa only [map_add, inner_add_right, add_smul] using (hΛ_sum z₁).tsum_add (hΛ_sum z₂)
      map_smul' := fun α z => by
        have h := (α • ContinuousLinearMap.id ℂ K).map_tsum (hΛ_sum z)
        simpa only [map_smul, inner_smul_right, smul_smul, smul_apply,
          ContinuousLinearMap.id_apply, RingHom.id_apply, mul_comm α] using h.symm }
    (Msum * ‖v‖ * ‖c'‖) hΛ_bound
  -- For every `(x, z) ∈ G`, `(Λ z, W 0 z) ∈ G`.
  have hG_on_dom : ∀ p ∈ G, WithLp.toLp 2 (Λ p.snd, W 0 p.snd) ∈ G := fun p hp => by
    set Tblk := blockOp T_Y (rankOneCLM c' v) A
    let g : ℕ → WithLp 2 (K × ell2) := fun k => ‖A ^ m k‖⁻¹ • (Tblk ^ m k) p
    have hgG : ∀ k, g k ∈ G := fun k => by
      have hpow : (Tblk ^ m k) p ∈ G := by
        have : ∀ r, (Tblk ^ r) p ∈ G := fun r => by
          induction r with
          | zero => rw [pow_zero, one_apply_eq_self]; exact hp
          | succ r ih => rw [pow_succ', mul_apply_eq_comp]; exact hG.2 _ ih
        exact this (m k)
      change ‖A ^ m k‖⁻¹ • (Tblk ^ m k) p ∈ G
      rw [DistG3.real_smul_eq_complex_smul]
      exact G.smul_mem _ hpow
    have hg_fst : Tendsto (fun k => (g k).fst) (𝒰 : Filter ℕ) (𝓝 (Λ p.snd)) := by
      have hdecomp : ∀ k, (g k).fst =
          ‖A ^ m k‖⁻¹ • (T_Y ^ m k) p.fst +
          ∑' a : ℕ, if a < m k then
            ⟪v, (‖A ^ m k‖⁻¹ • A ^ (m k - 1 - a)) p.snd⟫_ℂ • (T_Y ^ a) c' else 0 := fun k => by
        have hp_eq : p = WithLp.toLp 2 (p.fst, p.snd) := GraphCrit.ext_fst_snd rfl rfl
        have h1 := blockOp_rankOne_pow_apply T_Y c' v A p.fst p.snd (m k)
        rw [← hp_eq] at h1
        have h2 : (g k).fst = ‖A ^ m k‖⁻¹ • ((Tblk ^ m k) p).fst := rfl
        rw [h2, h1, WithLp.toLp_fst, smul_add, Finset.smul_sum]
        congr 1
        rw [tsum_eq_sum (s := Finset.range (m k)) fun a ha =>
          ite_eq_right (by simpa [Finset.mem_range] using ha)]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [ite_eq_left (Finset.mem_range.1 ha), DistG3.real_smul_eq_complex_smul,
          smul_smul, ← inner_smul_right, ← DistG3.real_smul_eq_complex_smul]
        rfl
      have hterm1 : Tendsto (fun k => ‖A ^ m k‖⁻¹ • (T_Y ^ m k) p.fst) (𝒰 : Filter ℕ) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1' : Tendsto (fun k => ‖T_Y ^ m k‖ / ‖A ^ m k‖ * ‖p.fst‖) (𝒰 : Filter ℕ) (𝓝 0) := by
          simpa only [zero_mul] using (h1.mul_const ‖p.fst‖).mono_left h𝒰
        refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h1'
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hApos k).le), inv_mul_eq_div]
        calc ‖(T_Y ^ m k) p.fst‖ / ‖A ^ m k‖
            ≤ (‖T_Y ^ m k‖ * ‖p.fst‖) / ‖A ^ m k‖ :=
              div_le_div_of_nonneg_right ((T_Y ^ m k).le_opNorm p.fst) (hApos k).le
          _ = ‖T_Y ^ m k‖ / ‖A ^ m k‖ * ‖p.fst‖ := by ring
      have hterm2 : Tendsto (fun k => ∑' a : ℕ, if a < m k then
          ⟪v, (‖A ^ m k‖⁻¹ • A ^ (m k - 1 - a)) p.snd⟫_ℂ • (T_Y ^ a) c' else 0)
          (𝒰 : Filter ℕ) (𝓝 (Λ p.snd)) := by
        refine tendsto_tsum_of_dom (h2.mul_right (‖v‖ * ‖c'‖ * ‖p.snd‖))
          (fun k a => ?_) (hΛ_term_le p.snd) (fun a => ?_)
        · by_cases ham : a < m k
          · rw [ite_eq_left ham, norm_smul]
            have hle := DistG3.norm_F_le_ratioConst hβ0 hratio (show a + 1 ≤ m k by omega)
            rw [show m k - 1 - a = m k - (a + 1) by omega]
            calc ‖⟪v, (‖A ^ m k‖⁻¹ • A ^ (m k - (a + 1))) p.snd⟫_ℂ‖ * ‖(T_Y ^ a) c'‖
                ≤ (‖v‖ * ‖(‖A ^ m k‖⁻¹ • A ^ (m k - (a + 1))) p.snd‖) * (‖T_Y ^ a‖ * ‖c'‖) :=
                  mul_le_mul (norm_inner_le_norm _ _) ((T_Y ^ a).le_opNorm c')
                    (norm_nonneg _) (by positivity)
              _ ≤ (‖v‖ * (ratioConst A m (a + 1) * ‖p.snd‖)) * (‖T_Y ^ a‖ * ‖c'‖) := by
                  gcongr
                  exact ((‖A ^ m k‖⁻¹ • A ^ (m k - (a + 1))).le_opNorm p.snd).trans
                    (mul_le_mul_of_nonneg_right hle (norm_nonneg p.snd))
              _ = (ratioConst A m (a + 1) * ‖T_Y ^ a‖) * (‖v‖ * ‖c'‖ * ‖p.snd‖) := by ring
          · rw [ite_eq_right ham, norm_zero]
            exact mul_nonneg (mul_nonneg (hC0 (a + 1)) (norm_nonneg _)) (by positivity)
        · have hconv : Tendsto (fun k => ⟪v, (‖A ^ m k‖⁻¹ • A ^ (m k - (a + 1))) p.snd⟫_ℂ)
              (𝒰 : Filter ℕ) (𝓝 ⟪v, W (a + 1) p.snd⟫_ℂ) :=
            ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hWlim (a + 1)) p.snd v
          refine (hconv.smul_const ((T_Y ^ a) c')).congr' ?_
          filter_upwards [h𝒰 (hm.eventually_ge_atTop (a + 1))] with k hk
          rw [ite_eq_left (by omega : a < m k), show m k - 1 - a = m k - (a + 1) by omega]
      simpa only [zero_add, hdecomp] using hterm1.add hterm2
    have hg_snd : ∀ w₂ : ell2,
        Tendsto (fun k => ⟪w₂, (g k).snd⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w₂, W 0 p.snd⟫_ℂ) := fun w₂ => by
      have hconv : Tendsto (fun k => ⟪w₂, (‖A ^ m k‖⁻¹ • A ^ (m k - 0)) p.snd⟫_ℂ)
          (𝒰 : Filter ℕ) (𝓝 ⟪w₂, W 0 p.snd⟫_ℂ) :=
        ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hWlim 0) p.snd w₂
      refine hconv.congr fun k => ?_
      have hp_eq : p = WithLp.toLp 2 (p.fst, p.snd) := GraphCrit.ext_fst_snd rfl rfl
      have h1 := blockOp_rankOne_pow_apply T_Y c' v A p.fst p.snd (m k)
      rw [← hp_eq] at h1
      have h2 : (g k).snd = (‖A ^ m k‖⁻¹ • A ^ m k) p.snd := by
        show ‖A ^ m k‖⁻¹ • ((Tblk ^ m k) p).snd = _
        rw [h1, WithLp.toLp_snd]; rfl
      rw [Nat.sub_zero, h2]
    have : (𝒰 : Filter ℕ).NeBot := 𝒰.neBot
    refine mem_of_weak_tendsto (𝒰 := (𝒰 : Filter ℕ)) hG.1 hgG fun w => ?_
    have hfst_w : Tendsto (fun k => ⟪w.fst, (g k).fst⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w.fst, Λ p.snd⟫_ℂ) :=
      Filter.Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds hg_fst
    show Tendsto (fun k => ⟪w.fst, (g k).fst⟫_ℂ + ⟪w.snd, (g k).snd⟫_ℂ) (𝒰 : Filter ℕ)
      (𝓝 (⟪w.fst, Λ p.snd⟫_ℂ + ⟪w.snd, W 0 p.snd⟫_ℂ))
    exact hfst_w.add (hg_snd w.snd)
  -- Extend `(Λ z, W 0 z) ∈ G` from the dense projection `G.map snd` to all `z ∈ ell2`.
  let Φ : ell2 →L[ℂ] WithLp 2 (K × ell2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ K ell2).symm.toContinuousLinearMap ∘L (Λ.prod (W 0))
  have hG_all : ∀ z : ell2, WithLp.toLp 2 (Λ z, W 0 z) ∈ G := by
    have hle : G.map (WithLp.sndₗ 2 ℂ K ell2) ≤ G.comap Φ.toLinearMap := by
      rintro z ⟨p, hp, rfl⟩
      exact hG_on_dom p hp
    have hcl := Submodule.topologicalClosure_minimal _ hle (hG.1.preimage Φ.continuous)
    rw [hGdense] at hcl
    intro z
    exact hcl Submodule.mem_top
  -- Evaluate at `z = φ n 1` and let `n → ∞`.
  have hW0_tend : Tendsto (fun n => W 0 (φ n 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow0 : Tendsto (fun n : ℕ => (8 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 8
      rw [mul_zero] at h
      refine h.congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow0
    filter_upwards [eventually_ge_atTop 2, hm.eventually_ge_atTop 2] with n hn hmn
    exact norm_W0_phi_le hβ0 hBpos h76a h𝒰 (hWlim 0) hn le_rfl (by omega)
  have hΛ_tend : Tendsto (fun n => Λ (φ n 1)) atTop (𝓝 (((β⁻¹ : ℝ) : ℂ) • c')) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow0 : Tendsto (fun n : ℕ => (4 / 2 ^ n * ‖c'‖) * Msum +
        (‖v‖ * ‖c'‖) * ∑' a : ℕ, if m n ≤ a + 2 then
          ratioConst A m (a + 1) * ‖φ n 1‖ * ‖T_Y ^ a‖ else 0) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n : ℕ => (4 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 4
        rw [mul_zero] at h
        refine h.congr fun n => ?_
        rw [one_div, inv_pow, div_eq_mul_inv]
      have hA := ((h4.mul_const ‖c'‖).mul_const Msum)
      have hB := h3.const_mul (‖v‖ * ‖c'‖)
      simpa only [zero_mul, mul_zero, add_zero] using hA.add hB
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow0
    filter_upwards [eventually_ge_atTop 2, hm.eventually_ge_atTop 3] with n hn hmn
    have hsingle : ((β⁻¹ : ℝ) : ℂ) • c' =
        ∑' a : ℕ, (if a = 0 then ((β⁻¹ : ℝ) : ℂ) else 0) • (T_Y ^ a) c' := by
      rw [tsum_eq_single 0]
      · simp
      · intro a ha; rw [ite_eq_right ha, zero_smul]
    have hsum0 : Summable fun a : ℕ => (if a = 0 then ((β⁻¹ : ℝ) : ℂ) else 0) • (T_Y ^ a) c' :=
      summable_of_ne_finset_zero (s := {0}) fun a ha => by
        rw [ite_eq_right (Finset.notMem_singleton.1 ha), zero_smul]
    have hsub : Λ (φ n 1) - ((β⁻¹ : ℝ) : ℂ) • c' =
        ∑' a : ℕ, (⟪v, W (a + 1) (φ n 1)⟫_ℂ - (if a = 0 then ((β⁻¹ : ℝ) : ℂ) else 0)) •
          (T_Y ^ a) c' := by
      conv_lhs => rw [hsingle]
      change (∑' a : ℕ, ⟪v, W (a + 1) (φ n 1)⟫_ℂ • (T_Y ^ a) c') - _ = _
      rw [← (hΛ_sum (φ n 1)).tsum_sub hsum0]
      exact tsum_congr fun a => (sub_smul _ _ _).symm
    have htail_sum : Summable fun a : ℕ =>
        if m n ≤ a + 2 then ratioConst A m (a + 1) * ‖φ n 1‖ * ‖T_Y ^ a‖ else 0 := by
      refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (h2.mul_right ‖φ n 1‖)
      · split_ifs
        · exact mul_nonneg (mul_nonneg (hC0 (a + 1)) (norm_nonneg _)) (norm_nonneg _)
        · exact le_rfl
      · split_ifs
        · exact le_of_eq (by ring)
        · exact mul_nonneg (mul_nonneg (hC0 (a + 1)) (norm_nonneg _)) (norm_nonneg _)
    have hterm_bd : ∀ a : ℕ,
        ‖(⟪v, W (a + 1) (φ n 1)⟫_ℂ - (if a = 0 then ((β⁻¹ : ℝ) : ℂ) else 0)) • (T_Y ^ a) c'‖ ≤
        (4 / 2 ^ n * ‖c'‖) * (ratioConst A m (a + 1) * ‖T_Y ^ a‖) +
        (‖v‖ * ‖c'‖) * (if m n ≤ a + 2 then
          ratioConst A m (a + 1) * ‖φ n 1‖ * ‖T_Y ^ a‖ else 0) := fun a => by
      by_cases hta : m n ≤ a + 2
      · have ha0 : a ≠ 0 := by omega
        rw [ite_eq_right ha0, sub_zero, ite_eq_left hta]
        have hnonneg1 : 0 ≤ (4 / 2 ^ n * ‖c'‖) * (ratioConst A m (a + 1) * ‖T_Y ^ a‖) :=
          mul_nonneg (by positivity) (mul_nonneg (hC0 (a + 1)) (norm_nonneg _))
        have hbound : ‖⟪v, W (a + 1) (φ n 1)⟫_ℂ • (T_Y ^ a) c'‖ ≤
            (‖v‖ * ‖c'‖) * (ratioConst A m (a + 1) * ‖φ n 1‖ * ‖T_Y ^ a‖) := by
          have := hΛ_term_le (φ n 1) a
          linarith
        linarith
      · have hsm : (a + 1) + 2 ≤ m n := by omega
        have happrox := inner_Ws_phi_approx hβ0 hm hBpos h76b h𝒰 hn
          (Nat.succ_pos a) hsm le_rfl (by omega) (hWlim (a + 1))
        have hβa : (β : ℂ) ^ (a + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hβ0.ne')
        have hfac : ⟪v, W (a + 1) (φ n 1)⟫_ℂ - (if a = 0 then ((β⁻¹ : ℝ) : ℂ) else 0) =
            ((β : ℂ) ^ (a + 1))⁻¹ * ((β : ℂ) ^ (a + 1) * ⟪v, W (a + 1) (φ n 1)⟫_ℂ -
              (if a + 1 = 1 then (1 : ℂ) else 0)) := by
          rcases Nat.eq_zero_or_pos a with rfl | ha
          · simp [mul_sub]
            rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hβ0.ne')]
          · have h1' : a ≠ 0 := by omega
            have h2' : a + 1 ≠ 1 := by omega
            rw [ite_eq_right h1', ite_eq_right h2', sub_zero, sub_zero, inv_mul_cancel_left₀ hβa]
        have hinv_le : (β ^ (a + 1))⁻¹ ≤ ratioConst A m (a + 1) :=
          DistG3.inv_pow_le_ratioConst hβ0 hB1 hm hBpos hratio (a + 1)
        have hdiff_le : ‖⟪v, W (a + 1) (φ n 1)⟫_ℂ - (if a = 0 then ((β⁻¹ : ℝ) : ℂ) else 0)‖ ≤
            ratioConst A m (a + 1) * (4 / 2 ^ n) := by
          rw [hfac, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
          calc (β ^ (a + 1))⁻¹ * ‖(β : ℂ) ^ (a + 1) * ⟪v, W (a + 1) (φ n 1)⟫_ℂ -
                  (if a + 1 = 1 then (1 : ℂ) else 0)‖
              ≤ (β ^ (a + 1))⁻¹ * (4 / 2 ^ n) :=
                mul_le_mul_of_nonneg_left happrox (inv_nonneg.mpr (pow_nonneg hβ0.le _))
            _ ≤ ratioConst A m (a + 1) * (4 / 2 ^ n) :=
                mul_le_mul_of_nonneg_right hinv_le (by positivity)
        rw [ite_eq_right hta, mul_zero, add_zero, norm_smul]
        calc ‖⟪v, W (a + 1) (φ n 1)⟫_ℂ - (if a = 0 then ((β⁻¹ : ℝ) : ℂ) else 0)‖ * ‖(T_Y ^ a) c'‖
            ≤ (ratioConst A m (a + 1) * (4 / 2 ^ n)) * (‖T_Y ^ a‖ * ‖c'‖) :=
              mul_le_mul hdiff_le ((T_Y ^ a).le_opNorm c') (norm_nonneg _)
                (mul_nonneg (hC0 (a + 1)) (by positivity))
          _ = (4 / 2 ^ n * ‖c'‖) * (ratioConst A m (a + 1) * ‖T_Y ^ a‖) := by ring
    have hsum_diffn : Summable fun a : ℕ =>
        ‖(⟪v, W (a + 1) (φ n 1)⟫_ℂ - (if a = 0 then ((β⁻¹ : ℝ) : ℂ) else 0)) • (T_Y ^ a) c'‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd
        ((h2.mul_left _).add (htail_sum.mul_left _))
    rw [hsub]
    refine (norm_tsum_le_tsum_norm hsum_diffn).trans ?_
    calc ∑' a : ℕ, ‖(⟪v, W (a + 1) (φ n 1)⟫_ℂ - (if a = 0 then ((β⁻¹ : ℝ) : ℂ) else 0)) •
            (T_Y ^ a) c'‖
        ≤ ∑' a : ℕ, ((4 / 2 ^ n * ‖c'‖) * (ratioConst A m (a + 1) * ‖T_Y ^ a‖) +
            (‖v‖ * ‖c'‖) * (if m n ≤ a + 2 then
              ratioConst A m (a + 1) * ‖φ n 1‖ * ‖T_Y ^ a‖ else 0)) :=
          Summable.tsum_le_tsum hterm_bd hsum_diffn ((h2.mul_left _).add (htail_sum.mul_left _))
      _ = (4 / 2 ^ n * ‖c'‖) * Msum +
            (‖v‖ * ‖c'‖) * ∑' a : ℕ, if m n ≤ a + 2 then
              ratioConst A m (a + 1) * ‖φ n 1‖ * ‖T_Y ^ a‖ else 0 := by
          rw [(h2.mul_left _).tsum_add (htail_sum.mul_left _), tsum_mul_left, tsum_mul_left]
  -- Pass to the limit in closed `G` to get `(β⁻¹ • c', 0) ∈ G ⊓ firstSummand = ⊥`.
  have hlim_pair : Tendsto (fun n => WithLp.toLp 2 (Λ (φ n 1), W 0 (φ n 1))) atTop
      (𝓝 (WithLp.toLp 2 (((β⁻¹ : ℝ) : ℂ) • c', (0 : ell2)))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ K ell2).symm.continuous.tendsto _).comp
      (hΛ_tend.prodMk_nhds hW0_tend)
  have hmem_G : WithLp.toLp 2 (((β⁻¹ : ℝ) : ℂ) • c', (0 : ell2)) ∈ G :=
    hG.1.mem_of_tendsto hlim_pair (Eventually.of_forall fun n => hG_all (φ n 1))
  have hmem_inf : WithLp.toLp 2 (((β⁻¹ : ℝ) : ℂ) • c', (0 : ell2)) ∈ G ⊓ firstSummand :=
    Submodule.mem_inf.2 ⟨hmem_G, GraphCrit.mem_firstSummand.2 rfl⟩
  rw [hGinf, Submodule.mem_bot] at hmem_inf
  have h0 : ((β⁻¹ : ℝ) : ℂ) • c' = 0 := congrArg WithLp.fst hmem_inf
  have hβinv : ((β⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hβ0.ne')
  exact hc' ((smul_eq_zero.1 h0).resolve_left hβinv)

end ISP
