import ISP.CountOp
import ISP.DistLimits
import ISP.DistCaseOne

/-!
# Theorem 10.1: `CountData.Good` estimates and uniform orbit norm bound

Auxiliary lemmas for the infinite-block elimination (`ISP/CountRealizesInf.lean`):
* `CountData.Good` accessors (`good_w_pos`, `good_v_ne_zero`, `good_v_not_range`, `good_w_anti`,
  `good_zeta`) and `ζ^{(i)}` / `ratioConst` cancellation estimates;
* weak closedness of closed subspaces along ultrafilters (`mem_of_weak_tendsto`);
* `exists_seq_norm_bound`: uniform bound on `‖A_i^{m_n}‖⁻¹ • (T'_V^{m_n} x)` using the path
  estimates of `stmt_count_path` on `j ≥ i` and downward induction on `d' = i - k` for the
  finitely many lower 1-dimensional coordinates `k < i`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace CountReal

open CountOp DistG57

/-! ### Additional `CountData.Good` accessors and elementary bounds -/

section Basic

theorem good_w_pos (d : CountData) (hd : d.Good) :
    ∀ k j, @CovBy ℕ d.ord.toLT k j → 0 < d.w k j :=
  hd.2.2.2.1

theorem good_v_ne_zero (d : CountData) (hd : d.Good) :
    ∀ k j, @CovBy ℕ d.ord.toLT k j → d.κ k = true → d.κ j = true → d.v k j ≠ 0 :=
  hd.2.2.2.2.1

theorem good_v_not_range (d : CountData) (hd : d.Good) :
    ∀ k j, @CovBy ℕ d.ord.toLT k j → d.κ k = false → d.κ j = true →
      d.v k j ∉ Set.range (ContinuousLinearMap.adjoint ((d.β j : ℂ) • d.B j)) :=
  hd.2.2.2.2.2.1

theorem good_w_anti (d : CountData) (hd : d.Good) :
    ∀ k₁ j₁ k₂ j₂, @CovBy ℕ d.ord.toLT k₁ j₁ → @CovBy ℕ d.ord.toLT k₂ j₂ →
      d.κ k₁ = false → d.κ j₁ = false → d.κ k₂ = false → d.κ j₂ = false →
      d.ord.le j₁ k₂ → d.w k₂ j₂ ≤ d.w k₁ j₁ :=
  hd.2.2.2.2.2.2.1

theorem good_zeta (d : CountData) (hd : d.Good) :
    ∀ i, d.κ i = true → Antitone (d.ζ i) ∧ (∀ s, 0 < d.ζ i s) ∧
      ∀ s, d.ζ i s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((d.β i : ℂ) • d.B i) ^ s‖ ∧
        ∀ r, r ≤ s + i + 3 → ∀ M : ℝ,
          (M = 0 ∨ ∃ n, 2 ≤ n ∧ d.m i n ≤ s + 2 ∧ M = ‖d.ψ i n 1‖) →
          d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r * (1 + M) * 2 ^ s *
            ((s : ℝ) + 2) ^ (s + 3) ≤ 1 :=
  hd.2.2.2.2.2.2.2.2.2

theorem blockAsEll2_eq_toEll2 {b : Bool} (hb : b = true) (v : BlockSp b) :
    blockAsEll2 b v = toEll2 hb v := by
  subst hb; rfl

theorem real_inner_smul_right (w v : ell2) (r : ℝ) :
    ⟪w, r • v⟫_ℂ = (r : ℂ) * ⟪w, v⟫_ℂ := by
  rw [← algebraMap_smul ℂ r v, inner_smul_right, RCLike.algebraMap_eq_ofReal]
  rfl

theorem summable_inv_two_pow : Summable fun s : ℕ => (2 ^ s : ℝ)⁻¹ := by
  have h := summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  exact h.congr fun s => inv_pow 2 s

theorem summable_inv_four_pow : Summable fun j : ℕ => ((4 : ℝ)⁻¹) ^ j :=
  summable_geometric_of_lt_one (r := (4 : ℝ)⁻¹) (by positivity) (by norm_num)

theorem one_le_tsum_inv_four_pow : (1 : ℝ) ≤ ∑' j : ℕ, ((4 : ℝ)⁻¹) ^ j := by
  have h := summable_inv_four_pow.le_tsum 0 fun j _ => by positivity
  simpa only [pow_zero] using h

theorem tendsto_const_div_two_pow (c : ℝ) :
    Tendsto (fun n : ℕ => c / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) (by norm_num)
  have h' : Tendsto (fun n : ℕ => c * (1 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [pow_zero, mul_zero] using h.const_mul c
  refine h'.congr fun n => ?_
  ring

theorem tendsto_inv_two_pow : Tendsto (fun n : ℕ => (2 ^ n : ℝ)⁻¹) atTop (𝓝 0) := by
  refine (tendsto_const_div_two_pow 1).congr fun n => ?_
  rw [one_div]

theorem tendsto_sub_one_atTop {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => m n - 1) atTop atTop := by
  rw [tendsto_atTop] at hm ⊢
  intro b
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hm (b + 1))
  exact eventually_atTop.2 ⟨N, fun n hn => by have := hN n hn; omega⟩

theorem mem_of_weak_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {L : Submodule ℂ H} (hL : IsClosed (L : Set H)) {x : ℕ → H}
    (hx : ∀ n, x n ∈ L) {𝒰 : Ultrafilter ℕ} {y : H}
    (hy : ∀ w : H, Tendsto (fun n => ⟪w, x n⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w, y⟫_ℂ)) : y ∈ L := by
  have hyoo : y ∈ Lᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro ξ hξ
    have h0 : (fun n => ⟪ξ, x n⟫_ℂ) = fun _ => (0 : ℂ) := funext fun n => by
      rw [← inner_conj_symm, hξ (x n) (hx n), map_zero]
    have ht := hy ξ
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  rwa [Submodule.orthogonal_orthogonal_eq_closure, hL.submodule_topologicalClosure_eq] at hyoo

theorem pow_apply_mem {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (T : H →L[ℂ] H)
    {L : Submodule ℂ H} (hL : ∀ z ∈ L, T z ∈ L) : ∀ (m : ℕ) (z : H), z ∈ L → (T ^ m) z ∈ L
  | 0, z, hz => by rw [pow_zero, one_apply_eq_self]; exact hz
  | m + 1, z, hz => by
      rw [pow_succ', mul_apply_eq_comp]
      exact hL _ (pow_apply_mem T hL m z hz)

theorem succ_pow_le_add_two_pow (s : ℕ) :
    ((s : ℝ) + 1) ^ s ≤ ((s : ℝ) + 2) ^ (s + 3) := by
  have h1 : ((s : ℝ) + 1) ^ s ≤ ((s : ℝ) + 2) ^ s :=
    pow_le_pow_left₀ (by positivity) (by linarith) s
  have h2 : ((s : ℝ) + 2) ^ s ≤ ((s : ℝ) + 2) ^ (s + 3) :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (s : ℝ) + 2) (by omega)
  exact h1.trans h2

theorem succ_pow_succ_le_add_two_pow (t : ℕ) :
    ((t : ℝ) + 1) ^ (t + 1) ≤ ((t : ℝ) + 2) ^ (t + 3) := by
  have h1 : ((t : ℝ) + 1) ^ (t + 1) ≤ ((t : ℝ) + 2) ^ (t + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) (t + 1)
  have h2 : ((t : ℝ) + 2) ^ (t + 1) ≤ ((t : ℝ) + 2) ^ (t + 3) :=
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (t : ℝ) + 2) (by omega)
  exact h1.trans h2

theorem norm_smul_pow_pos {B : ell2 →L[ℂ] ell2} {β : ℝ} (hβ : 0 < β) {k : ℕ}
    (hB : 0 < ‖B ^ k‖) : 0 < ‖((β : ℂ) • B) ^ k‖ := by
  rw [DistG3.norm_smul_pow hβ.le]
  exact mul_pos (pow_pos hβ k) hB

theorem norm_pow_sub_div_le_ratioConst {B : ell2 →L[ℂ] ell2} {m : ℕ → ℕ} {β : ℝ} (hβ : 0 < β)
    {s : ℕ} (hratio : ∀ t, BddAbove {r : ℝ | ∃ n, t ≤ m n ∧ r = ‖B ^ (m n - t)‖ / ‖B ^ m n‖})
    {n : ℕ} (hsn : s ≤ m n) :
    ‖((β : ℂ) • B) ^ (m n - s)‖ / ‖((β : ℂ) • B) ^ m n‖ ≤
      ratioConst ((β : ℂ) • B) m s :=
  le_csSup (DistG3.ratioConst_bddAbove hβ hratio s) ⟨n, hsn, rfl⟩

theorem ratioConst_nonneg (d : CountData) (hd : d.Good) {i : ℕ} (hi : d.κ i = true) (r : ℕ) :
    0 ≤ ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r := by
  have hinf := good_inf d hd i hi
  have htv := hinf.2.2.2.2.1
  have hβ := hinf.2.2.2.2.2.1
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  exact le_trans (inv_nonneg.2 (pow_nonneg hβ.le r))
    (DistG3.inv_pow_le_ratioConst hβ hinf.2.1 htv.1 (fun n => (hBpos n).1) htv.2.2.1 r)

theorem zeta_mul_succ_pow_succ_le (d : CountData) (hd : d.Good) {i : ℕ} (hi : d.κ i = true)
    (t : ℕ) :
    ((t : ℝ) + 1) ^ (t + 1) * d.ζ i t ≤ (2 ^ t : ℝ)⁻¹ * ‖((d.β i : ℂ) • d.B i) ^ t‖ := by
  have hζ := ((good_zeta d hd i hi).2.2 t).1
  have hζ0 : 0 < d.ζ i t := (good_zeta d hd i hi).2.1 t
  have hpow : ((t : ℝ) + 1) ^ (t + 1) * d.ζ i t * 2 ^ t ≤ ‖((d.β i : ℂ) • d.B i) ^ t‖ := by
    calc ((t : ℝ) + 1) ^ (t + 1) * d.ζ i t * 2 ^ t
        = d.ζ i t * 2 ^ t * ((t : ℝ) + 1) ^ (t + 1) := by ring
      _ ≤ d.ζ i t * 2 ^ t * ((t : ℝ) + 2) ^ (t + 3) :=
          mul_le_mul_of_nonneg_left (succ_pow_succ_le_add_two_pow t) (by positivity)
      _ ≤ ‖((d.β i : ℂ) • d.B i) ^ t‖ := hζ
  rw [← one_div, one_div_mul_eq_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) t)]
  exact hpow

theorem zeta_mul_succ_pow_ratio_le (d : CountData) (hd : d.Good) {i : ℕ} (hi : d.κ i = true)
    {s r : ℕ} (hr : r ≤ s + i + 3) :
    ((s : ℝ) + 1) ^ s * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r ≤ (2 ^ s : ℝ)⁻¹ := by
  have hζ := ((good_zeta d hd i hi).2.2 s).2 r hr 0 (Or.inl rfl)
  have hζ0 : 0 < d.ζ i s := (good_zeta d hd i hi).2.1 s
  have hC0 : 0 ≤ ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r := ratioConst_nonneg d hd hi r
  have hpow : ((s : ℝ) + 1) ^ s * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r * 2 ^ s ≤
      1 := by
    calc ((s : ℝ) + 1) ^ s * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r * 2 ^ s
        = d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r * (1 + 0) * 2 ^ s *
            ((s : ℝ) + 1) ^ s := by ring
      _ ≤ d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) r * (1 + 0) * 2 ^ s *
            ((s : ℝ) + 2) ^ (s + 3) :=
          mul_le_mul_of_nonneg_left (succ_pow_le_add_two_pow s) (by positivity)
      _ ≤ 1 := hζ
  rw [← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)]
  exact hpow

theorem zeta_mul_succ_pow_ratio_psi_le (d : CountData) (hd : d.Good) {i : ℕ} (hi : d.κ i = true)
    {s n : ℕ} (hn : 2 ≤ n) (hms : d.m i n ≤ s + 2) :
    ((s : ℝ) + 1) ^ s * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s * ‖d.ψ i n 1‖ ≤
      (2 ^ s : ℝ)⁻¹ := by
  have hζ := ((good_zeta d hd i hi).2.2 s).2 s (by omega) ‖d.ψ i n 1‖ (Or.inr ⟨n, hn, hms, rfl⟩)
  have hζ0 : 0 < d.ζ i s := (good_zeta d hd i hi).2.1 s
  have hC0 : 0 ≤ ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s := ratioConst_nonneg d hd hi s
  have hpow : ((s : ℝ) + 1) ^ s * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s *
      ‖d.ψ i n 1‖ * 2 ^ s ≤ 1 := by
    calc ((s : ℝ) + 1) ^ s * d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s *
            ‖d.ψ i n 1‖ * 2 ^ s
        = (d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s * ‖d.ψ i n 1‖) * 2 ^ s *
            ((s : ℝ) + 1) ^ s := by ring
      _ ≤ (d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s * (1 + ‖d.ψ i n 1‖)) * 2 ^ s *
            ((s : ℝ) + 2) ^ (s + 3) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (succ_pow_le_add_two_pow s) (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hζ0.le hC0)
      _ = d.ζ i s * ratioConst ((d.β i : ℂ) • d.B i) (d.m i) s * (1 + ‖d.ψ i n 1‖) * 2 ^ s *
            ((s : ℝ) + 2) ^ (s + 3) := by ring
      _ ≤ 1 := hζ
  rw [← one_div, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) s)]
  exact hpow

end Basic

/-! ### Uniform orbit norm bound -/

section OrbitBound

open Classical in
/-- Uniform bound on `‖A_i^{m_n}‖⁻¹ • (T'_V^{m_n} x)` for `n ≥ n₀` using `stmt_count_path` and
downward induction over the finitely many 1-dimensional coordinates `k < i`. -/
theorem exists_seq_norm_bound {d : CountData} {hB : ∀ j, ‖d.diag j‖ ≤ 1} (hd : d.Good)
    {V : Set ℕ} {L : Submodule ℂ (CountSp d.κ)}
    (hL_supp : ∀ x ∈ L, ∀ q ∉ V, x q = 0)
    (hL_inv : ∀ x ∈ L, (lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) x ∈ L)
    {i : ℕ} (hi : d.κ i = true)
    (hIH : ∀ i' ∈ V, i' < i → d.κ i' = true → ∀ x ∈ L, x i' = 0)
    {x : CountSp d.κ} (hx : x ∈ L) {c_i c_hi : ℝ} (hci0 : 0 ≤ c_i) (hchi0 : 0 ≤ c_hi)
    {γ : ℕ → ℂ} (hγ : ∀ s, 1 ≤ s → ‖γ s‖ ≤ c_i * ((s : ℝ) + 1) ^ s * d.ζ i s * ‖x‖)
    (hrow_i : ∀ m : ℕ, 2 ≤ m →
      blockAsEll2 (d.κ i) (((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ m) x i) =
        (((d.β i : ℂ) • d.B i) ^ m) (blockAsEll2 (d.κ i) (x i)) +
          ∑ s ∈ Finset.Icc 1 m, γ s • ((((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i)))
    (hhigh : ∀ m : ℕ, 2 ≤ m → ∀ j, i < j →
      ‖((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ m) x j‖ ≤
        c_hi * ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ((2 : ℝ)⁻¹) ^ j * ‖x‖) :
    ∃ (n₀ : ℕ) (R : ℝ), 0 ≤ R ∧ (∀ n, n₀ ≤ n → i + 2 ≤ d.m i n) ∧
      ∀ n, n₀ ≤ n →
        ‖((‖((d.β i : ℂ) • d.B i) ^ d.m i n‖⁻¹ : ℝ) : ℂ) •
          (((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ d.m i n) x)‖ ≤ R := by
  set T' := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
  set A := (d.β i : ℂ) • d.B i
  have hinf := good_inf d hd i hi
  have htv := hinf.2.2.2.2.1
  have hβ := hinf.2.2.2.2.2.1
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  have hApos : ∀ n, 0 < ‖A ^ d.m i n‖ := fun n => norm_smul_pow_pos hβ (hBpos n).1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (htv.1.eventually_ge_atTop (i + 2))
  set S2 : ℝ := ∑' s : ℕ, (2 ^ s : ℝ)⁻¹
  have hS2 : 0 ≤ S2 := tsum_nonneg fun _ => by positivity
  set S4 : ℝ := ∑' j : ℕ, ((4 : ℝ)⁻¹) ^ j
  have hS4_ge : 1 ≤ S4 := one_le_tsum_inv_four_pow
  have hS4 : 0 ≤ S4 := zero_le_one.trans hS4_ge
  set Cmax : ℝ := ∑ r ∈ Finset.range (i + 1), ratioConst A (d.m i) r
  have hCmax : 0 ≤ Cmax := Finset.sum_nonneg fun r _ => ratioConst_nonneg d hd hi r
  have hCle : ∀ r, r ≤ i → ratioConst A (d.m i) r ≤ Cmax := fun r hr =>
    Finset.single_le_sum (fun j _ => ratioConst_nonneg d hd hi j) (Finset.mem_range.2 (by omega))
  set B_base : ℝ := Cmax * ‖x i‖ + c_i * ‖x‖ * ‖d.u i‖ * S2 + c_hi * ‖x‖ * Cmax
  have hBbase : 0 ≤ B_base := by positivity
  have hcoord_i : ∀ n, n₀ ≤ n → ∀ r, r ≤ i →
      ‖(T' ^ (d.m i n - r)) x i‖ / ‖A ^ d.m i n‖ ≤ B_base := by
    intro n hn r hr
    have hm : i + 2 ≤ d.m i n := hn₀ n hn
    have h2 : 2 ≤ d.m i n - r := by omega
    have hnorm_eq :
        ‖(T' ^ (d.m i n - r)) x i‖ = ‖blockAsEll2 (d.κ i) ((T' ^ (d.m i n - r)) x i)‖ := by
      rw [blockAsEll2_eq_toEll2 hi, (toEll2 hi).norm_map]
    rw [hnorm_eq, hrow_i (d.m i n - r) h2]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) (hApos n).le).trans ?_
    rw [add_div]
    have h1 : ‖(A ^ (d.m i n - r)) (blockAsEll2 (d.κ i) (x i))‖ / ‖A ^ d.m i n‖ ≤
        Cmax * ‖x i‖ := by
      have hxnorm : ‖blockAsEll2 (d.κ i) (x i)‖ = ‖x i‖ := by
        rw [blockAsEll2_eq_toEll2 hi, (toEll2 hi).norm_map]
      calc ‖(A ^ (d.m i n - r)) (blockAsEll2 (d.κ i) (x i))‖ / ‖A ^ d.m i n‖
          ≤ (‖A ^ (d.m i n - r)‖ * ‖x i‖) / ‖A ^ d.m i n‖ :=
            div_le_div_of_nonneg_right (hxnorm ▸ (A ^ (d.m i n - r)).le_opNorm _) (hApos n).le
        _ = (‖A ^ (d.m i n - r)‖ / ‖A ^ d.m i n‖) * ‖x i‖ := mul_div_right_comm _ _ _
        _ ≤ ratioConst A (d.m i) r * ‖x i‖ :=
            mul_le_mul_of_nonneg_right
              (norm_pow_sub_div_le_ratioConst hβ htv.2.2.1 (by omega)) (norm_nonneg _)
        _ ≤ Cmax * ‖x i‖ := mul_le_mul_of_nonneg_right (hCle r hr) (norm_nonneg _)
    have hsum : ‖∑ s ∈ Finset.Icc 1 (d.m i n - r), γ s • ((A ^ (d.m i n - r - s)) (d.u i))‖ /
        ‖A ^ d.m i n‖ ≤ c_i * ‖x‖ * ‖d.u i‖ * S2 := by
      calc ‖∑ s ∈ Finset.Icc 1 (d.m i n - r), γ s • ((A ^ (d.m i n - r - s)) (d.u i))‖ /
              ‖A ^ d.m i n‖
          ≤ (∑ s ∈ Finset.Icc 1 (d.m i n - r), ‖γ s • ((A ^ (d.m i n - r - s)) (d.u i))‖) /
              ‖A ^ d.m i n‖ :=
            div_le_div_of_nonneg_right (norm_sum_le _ _) (hApos n).le
        _ = ∑ s ∈ Finset.Icc 1 (d.m i n - r),
              ‖γ s • ((A ^ (d.m i n - r - s)) (d.u i))‖ / ‖A ^ d.m i n‖ := Finset.sum_div _ _ _
        _ ≤ ∑ s ∈ Finset.Icc 1 (d.m i n - r), c_i * ‖x‖ * ‖d.u i‖ * (2 ^ s : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
            have hsr : s + r ≤ d.m i n := by have := (Finset.mem_Icc.1 hs).2; omega
            have hsub : d.m i n - r - s = d.m i n - (s + r) := by omega
            have hζs : 0 < d.ζ i s := (good_zeta d hd i hi).2.1 s
            rw [norm_smul, hsub]
            calc ‖γ s‖ * ‖(A ^ (d.m i n - (s + r))) (d.u i)‖ / ‖A ^ d.m i n‖
                ≤ ‖γ s‖ * (‖A ^ (d.m i n - (s + r))‖ * ‖d.u i‖) / ‖A ^ d.m i n‖ :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left ((A ^ (d.m i n - (s + r))).le_opNorm _)
                      (norm_nonneg _))
                    (hApos n).le
              _ = ‖γ s‖ * (‖A ^ (d.m i n - (s + r))‖ / ‖A ^ d.m i n‖) * ‖d.u i‖ := by ring
              _ ≤ (c_i * ((s : ℝ) + 1) ^ s * d.ζ i s * ‖x‖) * ratioConst A (d.m i) (s + r) *
                    ‖d.u i‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (hγ s hs1)
                      (norm_pow_sub_div_le_ratioConst hβ htv.2.2.1 hsr)
                      (div_nonneg (norm_nonneg _) (hApos n).le) (by positivity))
                    (norm_nonneg _)
              _ = c_i * ‖x‖ * ‖d.u i‖ *
                    (((s : ℝ) + 1) ^ s * d.ζ i s * ratioConst A (d.m i) (s + r)) := by ring
              _ ≤ c_i * ‖x‖ * ‖d.u i‖ * (2 ^ s : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_left
                    (zeta_mul_succ_pow_ratio_le d hd hi (by omega)) (by positivity)
        _ = c_i * ‖x‖ * ‖d.u i‖ * ∑ s ∈ Finset.Icc 1 (d.m i n - r), (2 ^ s : ℝ)⁻¹ := by
            rw [← Finset.mul_sum]
        _ ≤ c_i * ‖x‖ * ‖d.u i‖ * S2 :=
            mul_le_mul_of_nonneg_left
              (summable_inv_two_pow.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
    have h3 : (0 : ℝ) ≤ c_hi * ‖x‖ * Cmax := by positivity
    dsimp only [B_base]
    linarith
  have hcoord_gt : ∀ n, n₀ ≤ n → ∀ r, r ≤ i → ∀ j, i < j →
      ‖(T' ^ (d.m i n - r)) x j‖ / ‖A ^ d.m i n‖ ≤ B_base * ((2 : ℝ)⁻¹) ^ j := by
    intro n hn r hr j hij
    have hm : i + 2 ≤ d.m i n := hn₀ n hn
    have h2 : 2 ≤ d.m i n - r := by omega
    have hinv : (2 ^ (d.m i n - r) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    calc ‖(T' ^ (d.m i n - r)) x j‖ / ‖A ^ d.m i n‖
        ≤ (c_hi * (((d.m i n - r : ℕ) : ℝ) + 1) ^ (d.m i n - r + 1) * d.ζ i (d.m i n - r) *
            ((2 : ℝ)⁻¹) ^ j * ‖x‖) / ‖A ^ d.m i n‖ :=
          div_le_div_of_nonneg_right (hhigh (d.m i n - r) h2 j hij) (hApos n).le
      _ = c_hi * ‖x‖ * ((2 : ℝ)⁻¹) ^ j *
            (((((d.m i n - r : ℕ) : ℝ) + 1) ^ (d.m i n - r + 1) * d.ζ i (d.m i n - r)) /
              ‖A ^ d.m i n‖) := by ring
      _ ≤ c_hi * ‖x‖ * ((2 : ℝ)⁻¹) ^ j *
            (((2 ^ (d.m i n - r) : ℝ)⁻¹ * ‖A ^ (d.m i n - r)‖) / ‖A ^ d.m i n‖) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (zeta_mul_succ_pow_succ_le d hd hi (d.m i n - r))
              (hApos n).le)
            (by positivity)
      _ = c_hi * ‖x‖ * ((2 : ℝ)⁻¹) ^ j *
            ((2 ^ (d.m i n - r) : ℝ)⁻¹ * (‖A ^ (d.m i n - r)‖ / ‖A ^ d.m i n‖)) := by ring
      _ ≤ c_hi * ‖x‖ * ((2 : ℝ)⁻¹) ^ j * (1 * ratioConst A (d.m i) r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hinv (norm_pow_sub_div_le_ratioConst hβ htv.2.2.1 (by omega))
              (div_nonneg (norm_nonneg _) (hApos n).le) zero_le_one)
            (by positivity)
      _ ≤ (c_hi * ‖x‖ * Cmax) * ((2 : ℝ)⁻¹) ^ j := by
          have := mul_le_mul_of_nonneg_right (hCle r hr)
            (show 0 ≤ c_hi * ‖x‖ * ((2 : ℝ)⁻¹) ^ j by positivity)
          linarith
      _ ≤ B_base * ((2 : ℝ)⁻¹) ^ j := by
          have h1 : 0 ≤ Cmax * ‖x i‖ := by positivity
          have h2 : 0 ≤ c_i * ‖x‖ * ‖d.u i‖ * S2 := by positivity
          have hle : c_hi * ‖x‖ * Cmax ≤ B_base := by dsimp only [B_base]; linarith
          exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hind : ∀ d' : ℕ, d' ≤ i → ∀ n, n₀ ≤ n → ∀ r, r + d' ≤ i → ∀ k, i - d' ≤ k →
      ‖(T' ^ (d.m i n - r)) x k‖ / ‖A ^ d.m i n‖ ≤ S4 ^ d' * B_base := by
    intro d'
    induction d' with
    | zero =>
      intro _ n hn r hr k hk
      rw [pow_zero, one_mul]
      rcases eq_or_lt_of_le (by omega : i ≤ k) with rfl | hlt
      · exact hcoord_i n hn r (by omega)
      · refine (hcoord_gt n hn r (by omega) k hlt).trans ?_
        have h1 : ((2 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        calc B_base * ((2 : ℝ)⁻¹) ^ k ≤ B_base * 1 := mul_le_mul_of_nonneg_left h1 hBbase
          _ = B_base := mul_one _
    | succ d' ih =>
      intro hd' n hn r hr k hk
      by_cases hk' : i - d' ≤ k
      · calc ‖(T' ^ (d.m i n - r)) x k‖ / ‖A ^ d.m i n‖
            ≤ S4 ^ d' * B_base := ih (by omega) n hn r (by omega) k hk'
          _ = S4 ^ d' * 1 * B_base := by ring
          _ ≤ S4 ^ d' * S4 * B_base :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS4_ge (by positivity)) hBbase
          _ = S4 ^ (d' + 1) * B_base := by rw [pow_succ]
      · have hki : k < i := by omega
        have hmem : (T' ^ (d.m i n - r)) x ∈ L := pow_apply_mem T' hL_inv _ x hx
        by_cases hkV : k ∈ V
        · by_cases hkκ : d.κ k = true
          · rw [hIH k hkV hki hkκ _ hmem, norm_zero, zero_div]
            positivity
          · have hkfalse : d.κ k = false := Bool.eq_false_iff.2 hkκ
            have hm : i + 2 ≤ d.m i n := hn₀ n hn
            have hstep_exp : d.m i n - r = (d.m i n - (r + 1)) + 1 := by omega
            have hmem_prev : (T' ^ (d.m i n - (r + 1))) x ∈ L := pow_apply_mem T' hL_inv _ x hx
            have hproj_prev : lpProjOn d.κ V ((T' ^ (d.m i n - (r + 1))) x) =
                (T' ^ (d.m i n - (r + 1))) x :=
              (lpProjOn_eq_self_iff_mem_closedSumSub d.κ V _).2
                (mem_closedSumSub_iff.2 (hL_supp _ hmem_prev))
            have hrow_k : (T' ^ (d.m i n - r)) x k =
                ∑' j : ℕ, if k < j ∧ @CovBy ℕ d.ord.toLT k j then
                  d.coup k j (((T' ^ (d.m i n - (r + 1))) x) j) else 0 := by
              rw [hstep_exp, pow_succ', mul_apply_eq_comp]
              change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V ((T' ^ (d.m i n - (r + 1))) x))) k = _
              rw [lpProjOn_apply_mem d.κ hkV, hproj_prev, op_apply d hB hd]
              have hdiag0 : d.diag k (((T' ^ (d.m i n - (r + 1))) x) k) = 0 := by
                apply (toComplex hkfalse).injective
                rw [CountData.diag, toComplex_diagOp hkfalse, map_zero]
              rw [hdiag0, zero_add]
            rw [div_le_iff₀ (hApos n), hrow_k]
            have hbound_sum : Summable fun j : ℕ =>
                ((4 : ℝ)⁻¹) ^ j * (S4 ^ d' * B_base * ‖A ^ d.m i n‖) :=
              summable_inv_four_pow.mul_right _
            have hts : ‖∑' j : ℕ, if k < j ∧ @CovBy ℕ d.ord.toLT k j then
                  d.coup k j (((T' ^ (d.m i n - (r + 1))) x) j) else 0‖ ≤
                ∑' j : ℕ, ((4 : ℝ)⁻¹) ^ j * (S4 ^ d' * B_base * ‖A ^ d.m i n‖) := by
              refine tsum_of_norm_bounded hbound_sum.hasSum fun j => ?_
              split_ifs with hkj
              · have hj_ge : i - d' ≤ j := by omega
                have hj_bd : ‖(T' ^ (d.m i n - (r + 1))) x j‖ ≤
                    S4 ^ d' * B_base * ‖A ^ d.m i n‖ := by
                  have h := ih (by omega) n hn (r + 1) (by omega) j hj_ge
                  rwa [div_le_iff₀ (hApos n)] at h
                calc ‖d.coup k j (((T' ^ (d.m i n - (r + 1))) x) j)‖
                    ≤ ‖d.coup k j‖ * ‖(T' ^ (d.m i n - (r + 1))) x j‖ :=
                      ContinuousLinearMap.le_opNorm _ _
                  _ ≤ ((4 : ℝ)⁻¹) ^ j * (S4 ^ d' * B_base * ‖A ^ d.m i n‖) :=
                      mul_le_mul (good_coup d hd k j hkj.2).1 hj_bd (norm_nonneg _) (by positivity)
              · rw [norm_zero]
                positivity
            rw [tsum_mul_right] at hts
            calc ‖∑' j : ℕ, if k < j ∧ @CovBy ℕ d.ord.toLT k j then
                    d.coup k j (((T' ^ (d.m i n - (r + 1))) x) j) else 0‖
                ≤ S4 * (S4 ^ d' * B_base * ‖A ^ d.m i n‖) := hts
              _ = S4 ^ (d' + 1) * B_base * ‖A ^ d.m i n‖ := by rw [pow_succ]; ring
        · rw [hL_supp _ hmem k hkV, norm_zero, zero_div]
          positivity
  set R : ℝ := Real.sqrt (((i + 1 : ℕ) : ℝ) * (S4 ^ i * B_base) ^ 2 + B_base ^ 2 * S4)
  refine ⟨n₀, R, Real.sqrt_nonneg _, hn₀, fun n hn => ?_⟩
  set seq_n : CountSp d.κ := ((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x)
  have hsq : ‖seq_n‖ ^ 2 ≤ ((i + 1 : ℕ) : ℝ) * (S4 ^ i * B_base) ^ 2 + B_base ^ 2 * S4 := by
    rw [norm_sq_eq_tsum]
    have hsum_seq : Summable fun k => ‖seq_n k‖ ^ 2 := by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      have := (memℓp_gen_iff hp).mp (lp.memℓp seq_n)
      simp only [h2] at this
      exact this.congr fun k => Real.rpow_two ‖seq_n k‖
    rw [← hsum_seq.sum_add_tsum_nat_add (i + 1)]
    have hcoord_eq : ∀ k, ‖seq_n k‖ = ‖(T' ^ d.m i n) x k‖ / ‖A ^ d.m i n‖ := fun k => by
      change ‖((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x k)‖ = _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hApos n).le),
        inv_mul_eq_div]
    refine add_le_add ?_ ?_
    · calc ∑ k ∈ Finset.range (i + 1), ‖seq_n k‖ ^ 2
          ≤ ∑ _k ∈ Finset.range (i + 1), (S4 ^ i * B_base) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [hcoord_eq]
            have hk_bd := hind i le_rfl n hn 0 (by omega) k (by omega)
            rw [Nat.sub_zero] at hk_bd
            exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hApos n).le) hk_bd 2
        _ = ((i + 1 : ℕ) : ℝ) * (S4 ^ i * B_base) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · have htail_le : ∀ j : ℕ, ‖seq_n (j + (i + 1))‖ ^ 2 ≤
          B_base ^ 2 * ((4 : ℝ)⁻¹) ^ (j + (i + 1)) := fun j => by
        rw [hcoord_eq]
        have hgt := hcoord_gt n hn 0 (Nat.zero_le i) (j + (i + 1)) (by omega)
        rw [Nat.sub_zero] at hgt
        calc (‖(T' ^ d.m i n) x (j + (i + 1))‖ / ‖A ^ d.m i n‖) ^ 2
            ≤ (B_base * ((2 : ℝ)⁻¹) ^ (j + (i + 1))) ^ 2 :=
              pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hApos n).le) hgt 2
          _ = B_base ^ 2 * ((4 : ℝ)⁻¹) ^ (j + (i + 1)) := by
              rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
              norm_num
      have hts_rhs : Summable fun j : ℕ => B_base ^ 2 * ((4 : ℝ)⁻¹) ^ (j + (i + 1)) :=
        ((summable_nat_add_iff (i + 1)).2 summable_inv_four_pow).mul_left _
      have hle1 : ∑' j : ℕ, ‖seq_n (j + (i + 1))‖ ^ 2 ≤
          ∑' j : ℕ, B_base ^ 2 * ((4 : ℝ)⁻¹) ^ (j + (i + 1)) :=
        ((summable_nat_add_iff (i + 1)).2 hsum_seq).tsum_le_tsum htail_le hts_rhs
      have hle2 : ∑' j : ℕ, ((4 : ℝ)⁻¹) ^ (j + (i + 1)) ≤ S4 := by
        have hsp := summable_inv_four_pow.sum_add_tsum_nat_add (i + 1)
        have h0 : 0 ≤ ∑ j ∈ Finset.range (i + 1), ((4 : ℝ)⁻¹) ^ j :=
          Finset.sum_nonneg fun _ _ => by positivity
        dsimp only [S4]
        linarith
      rw [tsum_mul_left] at hle1
      exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (sq_nonneg _))
  calc ‖seq_n‖ = Real.sqrt (‖seq_n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ R := Real.sqrt_le_sqrt hsq

end OrbitBound

end CountReal

end ISP
