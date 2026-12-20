import ISP.WFFinBound

/-!
# Theorem 11.1 (finite `Ξ`): infinite-block elimination (`kill_wf_infinite_block`)

Proves the reusable infinite-block elimination lemma used in both the successor step (Step 1,
`main.tex` l.1975–1993) and the limit step (l.2003–2007) of Theorem 11.1 for finite `Ξ`:

Given `d : WFBaseData` with `d.GoodFin N`, a convex set `V ⊆ ℕ`, the compression
`T_V = lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V`, a closed `T_V`-invariant subspace `L ≤ H_V`,
and an infinite block `i ∈ V` such that every `x ∈ L` vanishes on all infinite blocks `i' ∈ V`
with `d.wo.lt i' i` and every `y ∈ L` vanishing on `{q | d.wo.lt i q}` is `0`, every `x ∈ L`
satisfies `x i = 0`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace WFFinProof

open CountOp DistG57 CountReal

/-- Reusable infinite-block elimination lemma for Theorem 11.1 (finite `Ξ`). -/
theorem kill_wf_infinite_block (hPath : stmt_wf_path) {d : WFBaseData} {hB : ∀ p, ‖d.diag p‖ ≤ 1}
    {N : ℕ} (hd : d.GoodFin N) {V : Set ℕ}
    (hV_conv : ∀ a b c, a ∈ V → c ∈ V → d.ord.le a b → d.ord.le b c → b ∈ V)
    {L : Submodule ℂ (CountSp d.κ)} (hL_cl : IsClosed (L : Set (CountSp d.κ)))
    (hL_supp : ∀ x ∈ L, ∀ q ∉ V, x q = 0)
    (hL_inv : ∀ x ∈ L, (lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) x ∈ L)
    {i : ℕ} (hiV : i ∈ V) (hi : d.κ i = true)
    (hzero : ∀ y ∈ L, (∀ q, d.wo.lt i q → y q = 0) → y = 0)
    (hIH : ∀ i' ∈ V, d.wo.lt i' i → d.κ i' = true → ∀ x ∈ L, x i' = 0) :
    ∀ x ∈ L, x i = 0 := by
  set T' := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
  set A := (d.β i : ℂ) • d.B i
  set s_i : ℕ := 12 * (i + 1) ^ 2
  have hinf := gb_inf d hd.1 i hi
  have htr : IsTransitive (d.B i) := hinf.1
  have hB1 : ‖d.B i‖ ≤ 1 := hinf.2.1
  have htv : TVProps (d.B i) (d.u i) (d.m i) (d.ψ i) := hinf.2.2.2.1
  have hβ0 : 0 < d.β i := hinf.2.2.2.2.1
  have hβ1 : d.β i ≤ 1 := hinf.2.2.2.2.2
  obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
  have hApos : ∀ n, 0 < ‖A ^ d.m i n‖ := fun n => norm_smul_pow_pos hβ0 (hBpos n).1
  obtain ⟨c_i, c_is, hci0, hcis0, hP⟩ := hPath d hB hd.1 V hV_conv i hiV hi
  intro x hx
  obtain ⟨γ, hγ_hi, hγ_lo, hPm⟩ := hP x (hL_supp x hx)
  have hrow_i : ∀ m : ℕ, 2 ≤ m → blockAsEll2 (d.κ i) ((T' ^ m) x i) =
      (A ^ m) (blockAsEll2 (d.κ i) (x i)) +
        ∑ s ∈ Finset.Icc 1 m, γ s • ((A ^ (m - s)) (d.u i)) := fun m hm => (hPm m hm).1
  have hhigh : ∀ m : ℕ, 2 ≤ m → s_i ≤ m →
      ‖lpProjOn d.κ {q | d.wo.lt i q} ((T' ^ m) x)‖ ≤
        c_i * ((m : ℝ) + 1) ^ (m + 2) * d.ζ i m * ‖x‖ := fun m hm => (hPm m hm).2
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨W, hWot, -, hWbd, hWker, hWadj, hWpair, -⟩ :=
    ISP.tv_limits (d.B i) (d.u i) (d.m i) (d.ψ i) (d.β i) htr hB1 htv hβ0 hβ1 𝒰 h𝒰
  obtain ⟨n₀, R, hR0, hm_big, hseq_bd⟩ :=
    wf_exists_seq_norm_bound hd hL_supp hL_inv hi hIH hx hci0 hcis0 hγ_hi hγ_lo hrow_i hhigh
  let seq : ℕ → CountSp d.κ := fun n =>
    if n₀ ≤ n then ((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x) else 0
  have hseq_mem : ∀ n, seq n ∈ L := fun n => by
    dsimp only [seq]
    split_ifs
    · exact L.smul_mem _ (pow_apply_mem T' hL_inv (d.m i n) x hx)
    · exact L.zero_mem
  have hseq_norm : ∀ n, ‖seq n‖ ≤ R := fun n => by
    dsimp only [seq]
    split_ifs with h
    · exact hseq_bd n h
    · rw [norm_zero]; exact hR0
  obtain ⟨y, -, hy⟩ := ISP.weak_lim (CountSp d.κ) seq R hseq_norm 𝒰
  have hyL : y ∈ L := mem_of_weak_tendsto hL_cl hseq_mem hy
  have hy_high : ∀ q, d.wo.lt i q → y q = 0 := by
    intro q hiq
    have hgtend : Tendsto (fun n => ‖y q‖ * (c_i * ‖x‖ * ratioConst A (d.m i) 0 *
        (2 ^ d.m i n : ℝ)⁻¹)) (𝒰 : Filter ℕ) (𝓝 0) := by
      have h1 : Tendsto (fun n => (c_i * ‖x‖ * ratioConst A (d.m i) 0) * (2 ^ d.m i n : ℝ)⁻¹)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using (tendsto_inv_two_pow.comp htv.1).const_mul _
      simpa only [mul_zero] using (h1.const_mul ‖y q‖).mono_left h𝒰
    have ht1 := hy (lpIncl d.κ q (y q))
    have ht2 : Tendsto (fun n => ⟪lpIncl d.κ q (y q), seq n⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hgtend
      filter_upwards [h𝒰 (eventually_ge_atTop n₀)] with n hn
      rw [inner_lpIncl_left]
      have hm := hm_big n hn
      have hseqq : ‖seq n q‖ ≤ c_i * ‖x‖ * ratioConst A (d.m i) 0 * (2 ^ d.m i n : ℝ)⁻¹ := by
        dsimp only [seq]
        rw [ite_eq_left hn]
        change ‖((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x q)‖ ≤ _
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hApos n).le),
          inv_mul_eq_div]
        have hC0 := norm_pow_sub_div_le_ratioConst hβ0 htv.2.2.1 (Nat.zero_le (d.m i n))
        rw [Nat.sub_zero] at hC0
        have hle_proj : ‖(T' ^ d.m i n) x q‖ ≤
            ‖lpProjOn d.κ {r | d.wo.lt i r} ((T' ^ d.m i n) x)‖ := by
          rw [← lpProjOn_apply_mem d.κ (V := {r | d.wo.lt i r}) hiq]
          exact norm_coord_le d.κ _ q
        calc ‖(T' ^ d.m i n) x q‖ / ‖A ^ d.m i n‖
            ≤ (c_i * ((d.m i n : ℝ) + 1) ^ (d.m i n + 2) * d.ζ i (d.m i n) * ‖x‖) /
                ‖A ^ d.m i n‖ :=
              div_le_div_of_nonneg_right
                (hle_proj.trans (hhigh (d.m i n) (by omega) (by omega))) (hApos n).le
          _ = c_i * ‖x‖ *
                ((((d.m i n : ℝ) + 1) ^ (d.m i n + 2) * d.ζ i (d.m i n)) / ‖A ^ d.m i n‖) := by
              ring
          _ ≤ c_i * ‖x‖ * (((2 ^ d.m i n : ℝ)⁻¹ * ‖A ^ d.m i n‖) / ‖A ^ d.m i n‖) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (wf_zeta_tail_le hd hi (d.m i n)) (hApos n).le)
                (by positivity)
          _ = c_i * ‖x‖ * (‖A ^ d.m i n‖ / ‖A ^ d.m i n‖) * (2 ^ d.m i n : ℝ)⁻¹ := by ring
          _ ≤ c_i * ‖x‖ * ratioConst A (d.m i) 0 * (2 ^ d.m i n : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hC0 (by positivity)) (by positivity)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hseqq (norm_nonneg _))
    have h0 : ⟪lpIncl d.κ q (y q), y⟫_ℂ = 0 := tendsto_nhds_unique ht1 ht2
    rw [inner_lpIncl_left] at h0
    exact inner_self_eq_zero.1 h0
  have hy0 : y = 0 := hzero y hyL hy_high
  let γ' : ℕ → ℂ := fun s => if s = 0 then 0 else γ s
  have hγC_sum : Summable fun s : ℕ => ‖γ' s‖ * ratioConst A (d.m i) s := by
    rw [← summable_nat_add_iff s_i]
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (norm_nonneg _) (ratioConst_nonneg_wf d hd.1 hi _))
      (fun k => ?_) (((summable_nat_add_iff s_i).2 summable_inv_two_pow).mul_left (c_i * ‖x‖))
    set s := k + s_i
    have hsne : s ≠ 0 := by
      have : 0 < s_i := Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos i) 2)
      omega
    have hζs : 0 < d.ζ i s := (gb_zeta d hd.1 i hi).2 s
    dsimp only [γ']
    rw [ite_eq_right hsne]
    calc ‖γ s‖ * ratioConst A (d.m i) s
        ≤ (c_i * ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ‖x‖) * ratioConst A (d.m i) s :=
          mul_le_mul_of_nonneg_right (hγ_hi s (by omega)) (ratioConst_nonneg_wf d hd.1 hi s)
      _ = (c_i * ‖x‖) * (((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst A (d.m i) s) := by ring
      _ ≤ (c_i * ‖x‖) * (2 ^ s : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (wf_zeta_ratio_le hd hi (by omega)) (by positivity)
  have hid : ∀ w : ell2, ⟪w, W 0 (toEll2 hi (x i))⟫_ℂ +
      ∑' s : ℕ, γ' s * ⟪w, W s (d.u i)⟫_ℂ = 0 := by
    intro w
    let w' : CountSp d.κ := lpIncl d.κ i ((toEll2 hi).symm w)
    have hyw : Tendsto (fun n => ⟪w, toEll2 hi (seq n i)⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 0) := by
      have ht := hy w'
      have hwy : ⟪w', y⟫_ℂ = 0 := by rw [hy0, inner_zero_right]
      rw [hwy] at ht
      refine ht.congr fun n => ?_
      change ⟪lpIncl d.κ i ((toEll2 hi).symm w), seq n⟫_ℂ = _
      rw [inner_lpIncl_left, ← (toEll2 hi).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    let Fop : ℕ → ℕ → ell2 →L[ℂ] ell2 := fun s n => ‖A ^ d.m i n‖⁻¹ • A ^ (d.m i n - s)
    have hFop_tendsto : ∀ (s : ℕ) (v : ell2),
        Tendsto (fun n => ⟪w, Fop s n v⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w, W s v⟫_ℂ) := fun s v =>
      (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hWot s)) v w
    let term : ℕ → ℕ → ℂ := fun n s => if s ≤ d.m i n then γ' s * ⟪w, Fop s n (d.u i)⟫_ℂ else 0
    have hterm_tendsto : ∀ s : ℕ,
        Tendsto (fun n => term n s) (𝒰 : Filter ℕ) (𝓝 (γ' s * ⟪w, W s (d.u i)⟫_ℂ)) := by
      intro s
      refine ((hFop_tendsto s (d.u i)).const_mul (γ' s)).congr' ?_
      filter_upwards [h𝒰 (htv.1.eventually_ge_atTop s)] with n hn
      dsimp only [term]
      rw [ite_eq_left hn]
    have hterm_bound : ∀ n s : ℕ,
        ‖term n s‖ ≤ (‖w‖ * ‖d.u i‖) * (‖γ' s‖ * ratioConst A (d.m i) s) := by
      intro n s
      dsimp only [term]
      split_ifs with hs
      · have hFnorm : ‖Fop s n‖ ≤ ratioConst A (d.m i) s := by
          dsimp only [Fop]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hApos n).le), inv_mul_eq_div]
          exact norm_pow_sub_div_le_ratioConst hβ0 htv.2.2.1 hs
        rw [norm_mul]
        calc ‖γ' s‖ * ‖⟪w, Fop s n (d.u i)⟫_ℂ‖
            ≤ ‖γ' s‖ * (‖w‖ * (ratioConst A (d.m i) s * ‖d.u i‖)) :=
              mul_le_mul_of_nonneg_left
                ((norm_inner_le_norm _ _).trans
                  (mul_le_mul_of_nonneg_left
                    (((Fop s n).le_opNorm _).trans
                      (mul_le_mul_of_nonneg_right hFnorm (norm_nonneg _)))
                    (norm_nonneg _)))
                (norm_nonneg _)
          _ = (‖w‖ * ‖d.u i‖) * (‖γ' s‖ * ratioConst A (d.m i) s) := by ring
      · rw [norm_zero]
        have := ratioConst_nonneg_wf d hd.1 hi s
        positivity
    have htsum_tendsto := tendsto_tsum_of_dominated_convergence
      (hγC_sum.mul_left (‖w‖ * ‖d.u i‖)) hterm_tendsto (Eventually.of_forall hterm_bound)
    have hsum_tendsto := (hFop_tendsto 0 (toEll2 hi (x i))).add htsum_tendsto
    have hev_eq : ∀ᶠ n in (𝒰 : Filter ℕ),
        ⟪w, Fop 0 n (toEll2 hi (x i))⟫_ℂ + ∑' s : ℕ, term n s = ⟪w, toEll2 hi (seq n i)⟫_ℂ := by
      filter_upwards [h𝒰 (eventually_ge_atTop n₀)] with n hn
      have hm := hm_big n hn
      have hts : ∑' s : ℕ, term n s =
          ∑ s ∈ Finset.Icc 1 (d.m i n), γ s * ⟪w, Fop s n (d.u i)⟫_ℂ := by
        rw [tsum_eq_sum (s := Finset.Icc 1 (d.m i n))]
        · refine Finset.sum_congr rfl fun s hs => ?_
          dsimp only [term, γ']
          have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
          rw [ite_eq_left (Finset.mem_Icc.1 hs).2, ite_eq_right (by omega : s ≠ 0)]
        · intro s hs
          dsimp only [term]
          by_cases hle : s ≤ d.m i n
          · have hs0 : s = 0 := by by_contra hne; exact hs (Finset.mem_Icc.2 ⟨by omega, hle⟩)
            subst hs0; simp [γ']
          · rw [ite_eq_right hle]
      rw [hts]
      dsimp only [seq]
      rw [ite_eq_left hn]
      change _ = ⟪w, toEll2 hi (((‖A ^ d.m i n‖⁻¹ : ℝ) : ℂ) • ((T' ^ d.m i n) x i))⟫_ℂ
      rw [map_smul, ← blockAsEll2_eq_toEll2 hi ((T' ^ d.m i n) x i), hrow_i (d.m i n) (by omega),
        blockAsEll2_eq_toEll2 hi, inner_smul_right, inner_add_right, mul_add, inner_sum,
        Finset.mul_sum]
      congr 1
      · dsimp only [Fop]
        rw [Nat.sub_zero, smul_apply, CountReal.real_inner_smul_right]
      · refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [Fop]
        rw [inner_smul_right, smul_apply, CountReal.real_inner_smul_right]
        ring
    exact tendsto_nhds_unique (hsum_tendsto.congr' hev_eq) hyw
  have hγ'_zero : ∀ t : ℕ, γ' t = 0 := by
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [γ']
    · set SγC : ℝ := ∑' s : ℕ, ‖γ' s‖ * ratioConst A (d.m i) s
      let tail2 : ℕ → ℝ := fun k => ∑' j : ℕ, (2 ^ (j + k) : ℝ)⁻¹
      let E : ℕ → ℝ := fun n =>
        (8 / (2 : ℝ) ^ n) * ‖x i‖ + (4 / (2 : ℝ) ^ n) * SγC +
          (c_i * ‖x‖ * ‖d.u i‖) * tail2 (d.m i n - 1)
      have hE_tendsto : Tendsto E atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (8 / (2 : ℝ) ^ n) * ‖x i‖) atTop (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_const_div_two_pow 8).mul_const ‖x i‖
        have h2 : Tendsto (fun n : ℕ => (4 / (2 : ℝ) ^ n) * SγC) atTop (𝓝 0) := by
          simpa only [zero_mul] using (tendsto_const_div_two_pow 4).mul_const SγC
        have h3 : Tendsto (fun n : ℕ => (c_i * ‖x‖ * ‖d.u i‖) * tail2 (d.m i n - 1))
            atTop (𝓝 0) := by
          have ht0 : Tendsto tail2 atTop (𝓝 0) := tendsto_sum_nat_add fun s : ℕ => (2 ^ s : ℝ)⁻¹
          simpa only [Function.comp_def, mul_zero] using
            (ht0.comp (tendsto_sub_one_atTop htv.1)).const_mul (c_i * ‖x‖ * ‖d.u i‖)
        simpa only [add_zero] using (h1.add h2).add h3
      have hev : ∀ᶠ n in atTop, ‖γ' t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)‖ ≤ E n := by
        obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
          (htv.1.eventually_ge_atTop (max (t + 2) (s_i + 1)))
        refine eventually_atTop.2 ⟨max 2 n₁, fun n hn => ?_⟩
        have hn2 : 2 ≤ n := (le_max_left 2 n₁).trans hn
        have hmn := hn₁ n ((le_max_right 2 n₁).trans hn)
        have htm : t + 2 ≤ d.m i n := (le_max_left _ _).trans hmn
        have hsim : s_i + 1 ≤ d.m i n := (le_max_right _ _).trans hmn
        set K : ℕ := d.m i n - 1
        have htK : t ∈ Finset.range K := Finset.mem_range.2 (by omega)
        let f : ℕ → ℂ := fun s => γ' s * ⟪d.ψ i n t, W s (d.u i)⟫_ℂ
        have hf_sum : Summable f := by
          refine Summable.of_norm_bounded (hγC_sum.mul_left (‖d.ψ i n t‖ * ‖d.u i‖)) fun s => ?_
          dsimp only [f]
          rw [norm_mul]
          calc ‖γ' s‖ * ‖⟪d.ψ i n t, W s (d.u i)⟫_ℂ‖
              ≤ ‖γ' s‖ * (‖d.ψ i n t‖ * (ratioConst A (d.m i) s * ‖d.u i‖)) :=
                mul_le_mul_of_nonneg_left
                  ((norm_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_left
                      (((W s).le_opNorm _).trans
                        (mul_le_mul_of_nonneg_right (hWbd s).1 (norm_nonneg _)))
                      (norm_nonneg _)))
                  (norm_nonneg _)
            _ = (‖d.ψ i n t‖ * ‖d.u i‖) * (‖γ' s‖ * ratioConst A (d.m i) s) := by ring
        have hdecomp : γ' t * (((d.β i ^ t : ℝ) : ℂ)⁻¹) =
            -⟪d.ψ i n t, W 0 (toEll2 hi (x i))⟫_ℂ -
              ((∑ s ∈ Finset.range K, f s) - γ' t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)) -
              ∑' j : ℕ, f (j + K) := by
          have h0 : ⟪d.ψ i n t, W 0 (toEll2 hi (x i))⟫_ℂ +
              ((∑ s ∈ Finset.range K, f s) + ∑' j : ℕ, f (j + K)) = 0 := by
            rw [hf_sum.sum_add_tsum_nat_add K]
            exact hid (d.ψ i n t)
          linear_combination h0
        have hterm1 : ‖⟪d.ψ i n t, W 0 (toEll2 hi (x i))⟫_ℂ‖ ≤ (8 / (2 : ℝ) ^ n) * ‖x i‖ := by
          rw [← ContinuousLinearMap.adjoint_inner_left]
          calc ‖⟪ContinuousLinearMap.adjoint (W 0) (d.ψ i n t), toEll2 hi (x i)⟫_ℂ‖
              ≤ ‖ContinuousLinearMap.adjoint (W 0) (d.ψ i n t)‖ * ‖x i‖ := by
                rw [← (toEll2 hi).norm_map]; exact norm_inner_le_norm _ _
            _ ≤ (8 / (2 : ℝ) ^ n) * ‖x i‖ :=
                mul_le_mul_of_nonneg_right (hWadj n t hn2 ht (by omega)) (norm_nonneg _)
        have hterm2 : ‖(∑ s ∈ Finset.range K, f s) - γ' t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)‖ ≤
            (4 / (2 : ℝ) ^ n) * SγC := by
          have hsing : γ' t * (((d.β i ^ t : ℝ) : ℂ)⁻¹) =
              ∑ s ∈ Finset.range K, if s = t then γ' s * (((d.β i ^ s : ℝ) : ℂ)⁻¹) else 0 := by
            rw [Finset.sum_ite_eq' (Finset.range K) t, ite_eq_left htK]
          rw [hsing, ← Finset.sum_sub_distrib]
          have hsum_le : ‖∑ s ∈ Finset.range K,
                (f s - if s = t then γ' s * (((d.β i ^ s : ℝ) : ℂ)⁻¹) else 0)‖ ≤
              ∑ s ∈ Finset.range K, (4 / (2 : ℝ) ^ n) * (‖γ' s‖ * ratioConst A (d.m i) s) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
            have hsK : s < K := Finset.mem_range.1 hs
            by_cases hs0 : s = 0
            · subst hs0
              have h0t : (0 : ℕ) ≠ t := by omega
              simp only [f, γ', ↓reduceIte, zero_mul, h0t, sub_zero, norm_zero, mul_zero]
              exact le_rfl
            · have hp := hWpair n s t hn2 (by omega) (by omega) ht htm
              have hβs : (d.β i : ℂ) ^ s ≠ 0 := pow_ne_zero s (Complex.ofReal_ne_zero.2 hβ0.ne')
              have hrew : f s - (if s = t then γ' s * (((d.β i ^ s : ℝ) : ℂ)⁻¹) else 0) =
                  γ' s * ((d.β i : ℂ) ^ s)⁻¹ *
                    ((d.β i : ℂ) ^ s * ⟪d.ψ i n t, W s (d.u i)⟫_ℂ - (if s = t then 1 else 0)) := by
                dsimp only [f]
                split_ifs <;> · field_simp [hβs]; push_cast; ring
              rw [hrew, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg hβ0.le]
              calc ‖γ' s‖ * (d.β i ^ s)⁻¹ *
                    ‖(d.β i : ℂ) ^ s * ⟪d.ψ i n t, W s (d.u i)⟫_ℂ - (if s = t then 1 else 0)‖
                  ≤ ‖γ' s‖ * ratioConst A (d.m i) s * (4 / (2 : ℝ) ^ n) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (hWbd s).2 (norm_nonneg _)) hp
                      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (ratioConst_nonneg_wf d hd.1 hi s))
                _ = (4 / (2 : ℝ) ^ n) * (‖γ' s‖ * ratioConst A (d.m i) s) := by ring
          refine hsum_le.trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (hγC_sum.sum_le_tsum (Finset.range K) fun s _ =>
              mul_nonneg (norm_nonneg _) (ratioConst_nonneg_wf d hd.1 hi s))
            (by positivity)
        have hterm3 : ‖∑' j : ℕ, f (j + K)‖ ≤ (c_i * ‖x‖ * ‖d.u i‖) * tail2 K := by
          have htsum_b : Summable fun j : ℕ => (c_i * ‖x‖ * ‖d.u i‖) * (2 ^ (j + K) : ℝ)⁻¹ :=
            ((summable_nat_add_iff K).2 summable_inv_two_pow).mul_left _
          rw [← tsum_mul_left]
          refine tsum_of_norm_bounded htsum_b.hasSum fun j => ?_
          set s := j + K
          have hsis : s_i ≤ s := by omega
          have hms : d.m i n ≤ s + 2 := by omega
          have hψle : ‖d.ψ i n t‖ ≤ ‖d.ψ i n 1‖ := htv.2.2.2.1 n t ht
          have hζs : 0 < d.ζ i s := (gb_zeta d hd.1 i hi).2 s
          have hγs : ‖γ' s‖ ≤ c_i * ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ‖x‖ := by
            dsimp only [γ']; rw [ite_eq_right (by omega : s ≠ 0)]; exact hγ_hi s hsis
          dsimp only [f]
          rw [norm_mul]
          calc ‖γ' s‖ * ‖⟪d.ψ i n t, W s (d.u i)⟫_ℂ‖
              ≤ (c_i * ((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ‖x‖) *
                  (‖d.ψ i n 1‖ * (ratioConst A (d.m i) s * ‖d.u i‖)) :=
                mul_le_mul hγs
                  ((norm_inner_le_norm _ _).trans
                    (mul_le_mul hψle
                      (((W s).le_opNorm _).trans
                        (mul_le_mul_of_nonneg_right (hWbd s).1 (norm_nonneg _)))
                      (norm_nonneg _) (norm_nonneg _)))
                  (norm_nonneg _) (by positivity)
            _ = (c_i * ‖x‖ * ‖d.u i‖) *
                  (((s : ℝ) + 1) ^ (s + 1) * d.ζ i s * ratioConst A (d.m i) s * ‖d.ψ i n 1‖) := by
                ring
            _ ≤ (c_i * ‖x‖ * ‖d.u i‖) * (2 ^ s : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left (wf_zeta_ratio_psi_le hd hi hn2 hms) (by positivity)
        rw [hdecomp]
        calc ‖-⟪d.ψ i n t, W 0 (toEll2 hi (x i))⟫_ℂ -
                ((∑ s ∈ Finset.range K, f s) - γ' t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)) -
                ∑' j : ℕ, f (j + K)‖
            ≤ ‖-⟪d.ψ i n t, W 0 (toEll2 hi (x i))⟫_ℂ -
                ((∑ s ∈ Finset.range K, f s) - γ' t * (((d.β i ^ t : ℝ) : ℂ)⁻¹))‖ +
                ‖∑' j : ℕ, f (j + K)‖ := norm_sub_le _ _
          _ ≤ ‖-⟪d.ψ i n t, W 0 (toEll2 hi (x i))⟫_ℂ‖ +
                ‖(∑ s ∈ Finset.range K, f s) - γ' t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)‖ +
                ‖∑' j : ℕ, f (j + K)‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ = ‖⟪d.ψ i n t, W 0 (toEll2 hi (x i))⟫_ℂ‖ +
                ‖(∑ s ∈ Finset.range K, f s) - γ' t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)‖ +
                ‖∑' j : ℕ, f (j + K)‖ := by rw [norm_neg]
          _ ≤ E n := by dsimp only [E]; linarith
      have hle0 : ‖γ' t * (((d.β i ^ t : ℝ) : ℂ)⁻¹)‖ ≤ 0 := ge_of_tendsto hE_tendsto hev
      have hmul0 : γ' t * (((d.β i ^ t : ℝ) : ℂ)⁻¹) = 0 :=
        norm_eq_zero.1 (le_antisymm hle0 (norm_nonneg _))
      have hne : (((d.β i ^ t : ℝ) : ℂ)⁻¹) ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.2 (pow_pos hβ0 t).ne')
      exact (mul_eq_zero.1 hmul0).resolve_right hne
  have hW0 : W 0 (toEll2 hi (x i)) = 0 := by
    refine ext_inner_left ℂ fun w => ?_
    have hw := hid w
    have hsum0 : (∑' s : ℕ, γ' s * ⟪w, W s (d.u i)⟫_ℂ) = 0 :=
      (tsum_congr fun s => by rw [hγ'_zero s, zero_mul]).trans tsum_zero
    rw [hsum0, add_zero] at hw
    rw [hw, inner_zero_right]
  have hmemker : toEll2 hi (x i) ∈ LinearMap.ker (W 0 : ell2 →ₗ[ℂ] ell2) := hW0
  rw [hWker, Submodule.mem_bot] at hmemker
  exact (toEll2 hi).injective (hmemker.trans (map_zero (toEll2 hi)).symm)

end WFFinProof

end ISP
