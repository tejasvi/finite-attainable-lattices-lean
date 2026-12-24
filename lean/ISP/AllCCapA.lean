import ISP.AllCPow

/-!
# The dominant block, first half (Lemma 10.5)

Let `V = R ∪ {i} ∪ Y` as in `Split` (`ISP/AllCPow.lean`), and let `N` be a closed subspace of `H_V` that is invariant
under the compression `T_V`. If some `x ∈ N` has a nonzero component in the infinite block `i`, then `N` contains a
vector `y` in `H_{R ∪ {i}}` with a nonzero component in `i` (`exists_below`).

The vectors `T_V^{m_n} x / ‖A_i^{m_n}‖` are bounded (`below_bound`); `y` is a weak limit of them. The component in `Y`
tends to `0`. If `y_i = 0`, then `x_i = 0` by the argument with the test vectors (`eq_zero_of_limit_zero`,
`ISP/AllCTv.lean`). The scheme of the proof is that of `ISP/WFFinStep1.lean` and `ISP/WFThmFStep1.lean`.
-/

namespace ISP.AllC

open CountOp Filter Topology Finset DistG57 Dat
open scoped InnerProductSpace

variable {d : Dat} {t : TV}

/-- The powers of the compression on vectors of an invariant subspace of `H_V`. -/
theorem cp_mem (hd : d.Good) {V : Set ℕ} {N : Submodule ℂ (CountSp d.κ)} (hN : ∀ x ∈ N, ∀ q ∉ V, x q = 0)
    (hinv : ∀ x ∈ N, (pr d).cut (d.op hd) V x ∈ N) {x : CountSp d.κ} (hx : x ∈ N) (m : ℕ) :
    (pr d).cp (d.op hd) V m x ∈ N := by
  induction m with
  | zero =>
    have h1 : (pr d).P V x = x := lp.ext (funext fun q => by
      by_cases hq : q ∈ V
      · exact lpProjOn_apply_mem d.κ hq x
      · exact (lpProjOn_apply_notMem d.κ hq x).trans (hN x hx q hq).symm)
    rw [ProjSys.cp_zero, h1]
    exact hx
  | succ m ih =>
    rw [ProjSys.cp_succ]
    exact hinv _ ih

theorem exists_below (hd : d.Good) (ht : t.Good d) {i : ℕ} (hi : d.κ i = true) {R Y : Set ℕ} (hs : Split d i R Y)
    {N : Submodule ℂ (CountSp d.κ)} (hNc : IsClosed (N : Set (CountSp d.κ)))
    (hN : ∀ x ∈ N, ∀ q ∉ R ∪ {i} ∪ Y, x q = 0) (hinv : ∀ x ∈ N, (pr d).cut (d.op hd) (R ∪ {i} ∪ Y) x ∈ N)
    {x : CountSp d.κ} (hx : x ∈ N) (hxi : x i ≠ 0) :
    ∃ y ∈ N, (∀ q ∉ R ∪ {i}, y q = 0) ∧ y i ≠ 0 := by
  set V := R ∪ {i} ∪ Y with hV
  have hiY : i ∉ Y := fun h => hs.notBelow i h (d.ord.le_refl i)
  obtain ⟨g, hg⟩ := exists_functional hd hiY (uVec_ne ht hi)
  obtain ⟨K, hK0, hK⟩ := below_bound hd ht hi hs hg x
  have hA : d.A i = (t.β i : ℂ) • t.B i := ht.A_eq i hi
  have htv := ht.tv i hi
  have hβ0 := ht.β_pos i hi
  have hB1 := ht.B_le i hi
  have hMpos : ∀ n, 0 < ‖d.A i ^ t.m i n‖ := ht.pow_pos' hi
  have hmt : Tendsto (t.m i) atTop atTop := htv.1
  have hbig := hmt.eventually_ge_atTop (4 * (i + 1))
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨W, hWot, -, hWbd, hWker, hWadj, hWpair, -⟩ := ISP.tv_limits (t.B i) (d.u i) (t.m i) (t.ψ i) (t.β i)
    (ht.trans i hi) hB1 htv hβ0 (ht.β_le i hi) 𝒰 h𝒰
  let seq : ℕ → CountSp d.κ := fun n =>
    if 4 * (i + 1) ≤ t.m i n then ((‖d.A i ^ t.m i n‖⁻¹ : ℝ) : ℂ) • (pr d).cp (d.op hd) V (t.m i n) x else 0
  have hseq_mem : ∀ n, seq n ∈ N := fun n => by
    dsimp only [seq]
    split_ifs
    · exact N.smul_mem _ (cp_mem hd hN hinv hx _)
    · exact N.zero_mem
  have hnc : ∀ n, ‖((‖d.A i ^ t.m i n‖⁻¹ : ℝ) : ℂ)‖ = ‖d.A i ^ t.m i n‖⁻¹ := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hMpos n).le)]
  have hseq_norm : ∀ n, ‖seq n‖ ≤ K := fun n => by
    dsimp only [seq]
    split_ifs with h
    · rw [norm_smul, hnc, inv_mul_eq_div, div_le_iff₀ (hMpos n)]
      exact hK n h
    · rw [norm_zero]
      exact hK0
  obtain ⟨y, -, hy⟩ := ISP.weak_lim (CountSp d.κ) seq K hseq_norm 𝒰
  have hyN : y ∈ N := CountReal.mem_of_weak_tendsto hNc hseq_mem hy
  refine ⟨y, hyN, fun q hq => ?_, fun hyi => hxi ?_⟩
  · -- the components in `Y`
    by_cases hqY : q ∈ Y
    · have h1 : ∀ n, 4 * (i + 1) ≤ t.m i n → ‖seq n q‖ ≤ ‖x‖ * (2 ^ t.m i n : ℝ)⁻¹ := fun n hn => by
        dsimp only [seq]
        rw [ite_eq_left hn]
        have h2 : (pr d).cp (d.op hd) V (t.m i n) x q = (pr d).cp (d.op hd) Y (t.m i n) x q := by
          have h3 := DFunLike.congr_fun (comp_Y hd hs (t.m i n)) x
          rw [← h3]
          exact (lpProjOn_apply_mem d.κ hqY _).symm
        change ‖((‖d.A i ^ t.m i n‖⁻¹ : ℝ) : ℂ) • (pr d).cp (d.op hd) V (t.m i n) x q‖ ≤ _
        rw [h2, norm_smul, hnc, inv_mul_eq_div, div_le_iff₀ (hMpos n)]
        have h4 := cp_tail_pow hd ht hi hs.numY hn
        have h5 : ‖d.A i ^ (t.m i n + 1)‖ ≤ ‖d.A i ^ t.m i n‖ := by
          rw [pow_succ']
          exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hd.A_le i hi))
        have h6 : ‖(pr d).cp (d.op hd) Y (t.m i n)‖ ≤ (2 ^ t.m i n : ℝ)⁻¹ * ‖d.A i ^ t.m i n‖ := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
          exact h4.trans h5
        refine (norm_coord_le d.κ _ q).trans ((ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul_of_nonneg_right h6 (norm_nonneg _)).trans (le_of_eq ?_)))
        ring
      have h7 := hy (lpIncl d.κ q (y q))
      have h8 : Tendsto (fun n => ⟪lpIncl d.κ q (y q), seq n⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 0) := by
        have h9 : Tendsto (fun n => ‖y q‖ * (‖x‖ * (2 ^ t.m i n : ℝ)⁻¹)) (𝒰 : Filter ℕ) (𝓝 0) := by
          have h10 := ((CountReal.tendsto_inv_two_pow.comp hmt).const_mul ‖x‖).const_mul ‖y q‖
          simp only [Function.comp_def, mul_zero] at h10
          exact h10.mono_left h𝒰
        refine squeeze_zero_norm' ?_ h9
        filter_upwards [h𝒰 hbig] with n hn
        rw [inner_lpIncl_left]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h1 n hn) (norm_nonneg _))
      have h11 : ⟪lpIncl d.κ q (y q), y⟫_ℂ = 0 := tendsto_nhds_unique h7 h8
      rw [inner_lpIncl_left] at h11
      exact inner_self_eq_zero.1 h11
    · exact hN y hyN q fun h => h.elim hq hqY
  · -- the component in `i`
    have hC : ∀ s, ratioConst (d.A i) (t.m i) s ≤ barRatioConst (d.A i) (t.m i) (2 * s + 1) := fun s =>
      WFFinProof.ratioConst_le_barRatioConst _ _ (by omega)
    have hγC : Summable fun s : ℕ => ‖gam hd g Y x s‖ * ratioConst ((t.β i : ℂ) • t.B i) (t.m i) s := by
      rw [← hA]
      exact Summable.of_nonneg_of_le (fun s => mul_nonneg (norm_nonneg _) (ht.ratio_nonneg hi s))
        (fun s => mul_le_mul_of_nonneg_left (hC s) (norm_nonneg _)) (summable_gam hd ht hi hs x)
    have hγψ : ∀ n s, 2 ≤ n → 4 * (i + 1) + 1 ≤ s → t.m i n ≤ s + 2 →
        ‖gam hd g Y x s‖ * ratioConst ((t.β i : ℂ) • t.B i) (t.m i) s * ‖t.ψ i n 1‖ ≤
          2 * (‖g‖ * ‖x‖) * (2 ^ s : ℝ)⁻¹ := by
      intro n s hn hsi hms
      obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
      rw [← hA]
      have h1 := cp_tail_C hd ht hi hs.numY (r := r) (by omega) (M := ‖t.ψ i n 1‖)
        (Or.inr ⟨n, hn, by omega, Or.inl rfl⟩)
      have h2 := hC (r + 1)
      rw [show 2 * (r + 1) + 1 = 2 * r + 3 by ring] at h2
      have h3 := norm_gam_succ_le hd (g := g) (Y := Y) x r
      have hgx : 0 ≤ ‖g‖ * ‖x‖ := by positivity
      calc _ ≤ ‖g‖ * ‖x‖ * ‖(pr d).cp (d.op hd) Y r‖ * barRatioConst (d.A i) (t.m i) (2 * r + 3) * ‖t.ψ i n 1‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul h3 h2 (ht.ratio_nonneg hi _) (by positivity)) (norm_nonneg _)
        _ = ‖g‖ * ‖x‖ * (‖(pr d).cp (d.op hd) Y r‖ * (barRatioConst (d.A i) (t.m i) (2 * r + 3) * ‖t.ψ i n 1‖)) := by
            ring
        _ ≤ ‖g‖ * ‖x‖ * (2 ^ r : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 hgx
        _ = 2 * (‖g‖ * ‖x‖) * (2 ^ (r + 1) : ℝ)⁻¹ := by
            rw [pow_succ, mul_inv]
            ring
    have hγ0 : gam hd g Y x 0 = 0 := ite_eq_left rfl
    have hz : toEll2 hi (x i) = 0 := by
      refine eq_zero_of_limit_zero hB1 htv hβ0 hWbd hWker hWadj hWpair (toEll2 hi (x i)) hγ0 hγC hγψ
        fun w => ?_
      have h1 := tendsto_row hB1 htv hβ0 h𝒰 hWot (toEll2 hi (x i)) hγ0 hγC w
      have h2 : Tendsto (fun n => ⟪w, toEll2 hi (seq n i)⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 0) := by
        have h3 := hy (lpIncl d.κ i ((toEll2 hi).symm w))
        have h4 : ⟪lpIncl d.κ i ((toEll2 hi).symm w), y⟫_ℂ = 0 := by rw [inner_lpIncl_left, hyi, inner_zero_right]
        rw [h4] at h3
        refine h3.congr fun n => ?_
        rw [inner_lpIncl_left, ← (toEll2 hi).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
      refine tendsto_nhds_unique (h1.congr' ?_) h2
      filter_upwards [h𝒰 hbig] with n hn
      rw [← hA, ← smul_add, ← row hd hi hs hg x (t.m i n)]
      dsimp only [seq]
      rw [ite_eq_left hn, ← map_smul]
      rfl
    exact (toEll2 hi).injective (hz.trans (map_zero (toEll2 hi)).symm)

end ISP.AllC
