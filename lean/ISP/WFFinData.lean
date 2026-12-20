import ISP.WFOrder
import ISP.DistDataExists

/-!
# Construction data for finite-`Ξ` well-founded posets (`stmt_wf_fin_data_exists`)

Given `stmt_tv_supply`, a well-founded partial order `ord` on `ℕ`, and `κ : ℕ → Bool` whose
one-dimensional set `Ξ = {q | κ q = false}` is a finite chain under `ord`, this file constructs
`d : WFBaseData` satisfying `d.GoodFin N` (`N = Ξ.ncard`):

* Infinite blocks `(B p, u p, m p, ψ p, β p, ζ p)` are chosen by well-founded recursion along the
  well-order `wo` from `WFOrder.lean`, applying `stmt_tv_supply` to `wfBlockRho` (whose inner sum
  over `i ≺ p` with `e(i, p) ≤ e` is supported on `Finset.range (max p e)`) and `exists_zeta_wf`
  (using `DistG8.runMin` and `barRatioConst`).
* Couplings `coup q p` are supported on the generating sets `G p` from `WFOrder.lean`, scaled by
  positive real weights so that both `(eq:wf2)` norm bounds hold while keeping all couplings on
  `G p` nonzero and preserving non-membership in `ran (adjoint ((β p : ℂ) • B p))`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter

namespace WFDataProof

/-! ### 1. Nonvanishing of `u` and `ζ`-sequence for `WFBaseData` -/

/-- Under `TVProps B u m ψ`, the vector `u` is nonzero. -/
theorem tvProps_u_ne_zero {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    (hTV : TVProps B u m ψ) : u ≠ 0 := by
  intro hu
  rcases hTV with ⟨hm, ⟨_, _, _, _, hpos⟩, _, _, _, hlim⟩
  obtain ⟨n, hn⟩ := (hm.eventually (Filter.eventually_ge_atTop 3)).and
    (Filter.eventually_ge_atTop 4) |>.exists
  have h1 : 2 ≤ n := by omega
  have h2 : 1 + 2 ≤ m n := hn.1
  obtain ⟨k, hk⟩ := (hlim n 1 1 h1 le_rfl h2 le_rfl h2 (1 / 4 : ℝ) (by norm_num)).exists
  simp only [hu, map_zero, inner_zero_right, ↓reduceIte, zero_sub, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hk
  have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn.2
  have h4 : (4 : ℝ) / (2 : ℝ) ^ n ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hBk : 0 < ‖B ^ m k‖ := (hpos k).1
  nlinarith

/-- Validity predicate for an infinite block choice at position `p : ℕ` with `|Ξ| ≤ N`. -/
def WFBlockGood (N : ℕ) (b : DistG8.BlockChoice) : Prop :=
  IsTransitive b.B ∧ ‖b.B‖ ≤ 1 ∧ spectralRadius ℂ b.B = 0 ∧
  ¬ Function.Surjective (ContinuousLinearMap.adjoint b.B) ∧
  TVProps b.B b.u b.m b.ψ ∧ 0 < b.β ∧ b.β ≤ 1 ∧
  Antitone b.ζ ∧ (∀ s, 0 < b.ζ s) ∧
  ∀ s, b.ζ s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((b.β : ℂ) • b.B) ^ s‖ ∧
    ∀ M : ℝ, (M = 0 ∨ ∃ n, 2 ≤ n ∧ b.m n ≤ s + 2 ∧ M = ‖b.ψ n 1‖) →
      b.ζ s * barRatioConst ((b.β : ℂ) • b.B) b.m (s + N + 2) * (1 + M) *
        2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1

/-- Existence of a positive antitone `ζ : ℕ → ℝ` satisfying the `GoodFin` decay bound. -/
theorem exists_zeta_wf (N : ℕ) {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ}
    {ψ : ℕ → ℕ → ell2} {β : ℝ} (hTV : TVProps B u m ψ) (hβ : 0 < β) :
    ∃ ζ : ℕ → ℝ, Antitone ζ ∧ (∀ s, 0 < ζ s) ∧
      ∀ s, ζ s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((β : ℂ) • B) ^ s‖ ∧
        ∀ M : ℝ, (M = 0 ∨ ∃ n, 2 ≤ n ∧ m n ≤ s + 2 ∧ M = ‖ψ n 1‖) →
          ζ s * barRatioConst ((β : ℂ) • B) m (s + N + 2) * (1 + M) *
            2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1 := by
  have hK : ∀ s, ∃ K : ℕ, ∀ n, K ≤ n → s + 2 < m n := fun s =>
    Filter.eventually_atTop.mp (hTV.1.eventually (Filter.eventually_gt_atTop (s + 2)))
  choose K hK using hK
  let Mmax : ℕ → ℝ := fun s => ∑ n ∈ Finset.range (K s), ‖ψ n 1‖
  have hMmax0 : ∀ s, 0 ≤ Mmax s := fun s => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMmax_ge : ∀ s n, 2 ≤ n → m n ≤ s + 2 → ‖ψ n 1‖ ≤ Mmax s := fun s n _ hmn =>
    Finset.single_le_sum (f := fun k => ‖ψ k 1‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (by by_contra h; exact absurd (hK s n (not_lt.mp h)) (not_lt.mpr hmn)))
  let A : ell2 →L[ℂ] ell2 := (β : ℂ) • B
  let Cmax : ℕ → ℝ := fun s => max 1 (barRatioConst A m (s + N + 2))
  have hCmax_pos : ∀ s, 0 < Cmax s := fun s => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCmax_ge : ∀ s, barRatioConst A m (s + N + 2) ≤ Cmax s := fun s => le_max_right _ _
  let D : ℕ → ℝ := fun s => 2 ^ s * ((s : ℝ) + 2) ^ (s + 3)
  have hD_pos : ∀ s, 0 < D s := fun s => by positivity
  let ζ₀ : ℕ → ℝ := fun s => min (‖A ^ s‖ / D s) (1 / (Cmax s * (1 + Mmax s) * D s))
  have hζ₀_pos : ∀ s, 0 < ζ₀ s := fun s =>
    lt_min (div_pos (DistG8.norm_smul_pow_pos hTV hβ s) (hD_pos s))
      (div_pos zero_lt_one
        (mul_pos (mul_pos (hCmax_pos s) (by linarith [hMmax0 s])) (hD_pos s)))
  refine ⟨DistG8.runMin ζ₀, DistG8.runMin_antitone ζ₀, DistG8.runMin_pos hζ₀_pos, fun s => ?_⟩
  have hle := DistG8.runMin_le ζ₀ s
  refine ⟨by simpa [D, mul_assoc] using (le_div_iff₀ (hD_pos s)).mp (hle.trans (min_le_left _ _)),
    fun M hM => ?_⟩
  have hM0 : 0 ≤ M := hM.elim (fun h => h ▸ le_rfl) fun ⟨_, _, _, h⟩ => h ▸ norm_nonneg _
  have hMle : M ≤ Mmax s :=
    hM.elim (fun h => h ▸ hMmax0 s) fun ⟨n, hn2, hmn, h⟩ => h ▸ hMmax_ge s n hn2 hmn
  have hz0 : 0 ≤ DistG8.runMin ζ₀ s := (DistG8.runMin_pos hζ₀_pos s).le
  rcases le_or_gt (barRatioConst A m (s + N + 2)) 0 with hrc | hrc
  · have hnp : DistG8.runMin ζ₀ s * barRatioConst A m (s + N + 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hz0 hrc
    have hpos2 : 0 ≤ (1 + M) * D s := mul_nonneg (by linarith) (hD_pos s).le
    simpa [D, mul_assoc] using
      (show DistG8.runMin ζ₀ s * barRatioConst A m (s + N + 2) * (1 + M) * D s ≤ 1 by nlinarith)
  · have hden : 0 < Cmax s * (1 + Mmax s) * D s :=
      mul_pos (mul_pos (hCmax_pos s) (by linarith [hMmax0 s])) (hD_pos s)
    have hmul : DistG8.runMin ζ₀ s * (Cmax s * (1 + Mmax s) * D s) ≤ 1 :=
      (le_div_iff₀ hden).mp (hle.trans (min_le_right _ _))
    have h1' : barRatioConst A m (s + N + 2) * (1 + M) * D s ≤ Cmax s * (1 + Mmax s) * D s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hCmax_ge s) (by linarith) (by linarith) (hCmax_pos s).le) (hD_pos s).le
    have hstep : DistG8.runMin ζ₀ s * barRatioConst A m (s + N + 2) * (1 + M) * D s ≤
        DistG8.runMin ζ₀ s * (Cmax s * (1 + Mmax s) * D s) := by
      have := mul_le_mul_of_nonneg_left h1' hz0; linarith
    simpa [D, mul_assoc] using hstep.trans hmul

/-! ### 2. Well-founded recursion for infinite blocks along `wo` -/

/-- Prescribed decay sequence `ρ_p` for block `p` given previous choices on `i ≺ p`. -/
noncomputable def wfBlockRho (wo : LinearOrder ℕ) (κ : ℕ → Bool) (p : ℕ)
    (prev : ∀ i, wo.lt i p → DistG8.BlockChoice) (e : ℕ) : ℝ := by
  classical
  exact min (((4 : ℝ)⁻¹) ^ ((p + 1) * e))
    (1 + ∑ i ∈ (Finset.range (max p e)).filter (fun i => wo.lt i p ∧ κ i = true),
      max 0 (if hi : wo.lt i p then ((prev i hi).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0))⁻¹

lemma wfBlockRho_pos (wo : LinearOrder ℕ) (κ : ℕ → Bool) (p : ℕ)
    (prev : ∀ i, wo.lt i p → DistG8.BlockChoice) (e : ℕ) :
    0 < wfBlockRho wo κ p prev e :=
  lt_min (by positivity) (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => le_max_left _ _)))

/-- One-step selector for `wfBlockSeq p` along `wo`. -/
noncomputable def wfChooseBlock (hsup : stmt_tv_supply) (wo : LinearOrder ℕ) (κ : ℕ → Bool)
    (N : ℕ) (p : ℕ) (prev : ∀ i, wo.lt i p → DistG8.BlockChoice) : DistG8.BlockChoice := by
  classical
  by_cases hκ : κ p = true
  · let h1 := hsup (wfBlockRho wo κ p prev) (wfBlockRho_pos wo κ p prev)
    let B := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let u := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let β := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let h5 := h4.1.2.2.2.2
    let m := Classical.choose h5
    let h6 := Classical.choose_spec h5
    let ψ := Classical.choose h6
    let ζ := Classical.choose (exists_zeta_wf N (Classical.choose_spec h6) h4.2.1)
    exact ⟨B, u, m, ψ, β, ζ⟩
  · exact DistG8.dummyBlock

/-- Well-founded recursive sequence of blocks along `wo`. -/
noncomputable def wfBlockSeq (hsup : stmt_tv_supply) (wo : LinearOrder ℕ)
    (hwf : WellFounded wo.lt) (κ : ℕ → Bool) (N : ℕ) : ℕ → DistG8.BlockChoice :=
  WellFounded.fix hwf (wfChooseBlock hsup wo κ N)

/-- Every infinite block in `wfBlockSeq` satisfies `WFBlockGood N` and `(eq:wf1)`. -/
theorem wfBlockSeq_spec (hsup : stmt_tv_supply) (wo : LinearOrder ℕ)
    (hwf : WellFounded wo.lt) (κ : ℕ → Bool) (N : ℕ) :
    ∀ p, κ p = true →
      WFBlockGood N (wfBlockSeq hsup wo hwf κ N p) ∧
      ∀ e, 1 ≤ e →
        ‖(((wfBlockSeq hsup wo hwf κ N p).β : ℂ) • (wfBlockSeq hsup wo hwf κ N p).B) ^ e‖ ≤
          ((4 : ℝ)⁻¹) ^ ((p + 1) * e) ∧
        ∀ i, wo.lt i p → κ i = true → (if i < p then 1 else i + 1) ≤ e →
          ‖(((wfBlockSeq hsup wo hwf κ N p).β : ℂ) • (wfBlockSeq hsup wo hwf κ N p).B) ^ e‖ ≤
            (wfBlockSeq hsup wo hwf κ N i).ζ (4 * (p + 1) ^ 2 * e) := by
  classical
  intro p
  induction p using hwf.induction with
  | h p ih =>
    intro hκ
    have hfix : wfBlockSeq hsup wo hwf κ N p =
        wfChooseBlock hsup wo κ N p (fun i _ => wfBlockSeq hsup wo hwf κ N i) :=
      WellFounded.fix_eq hwf (wfChooseBlock hsup wo κ N) p
    let prev : ∀ i, wo.lt i p → DistG8.BlockChoice := fun i _ => wfBlockSeq hsup wo hwf κ N i
    have hρ_le_ζ : ∀ e i, wo.lt i p → κ i = true → (if i < p then 1 else i + 1) ≤ e →
        wfBlockRho wo κ p prev e ≤ (wfBlockSeq hsup wo hwf κ N i).ζ (4 * (p + 1) ^ 2 * e) := by
      intro e i hip hκi hcond
      have hi_lt : i < max p e := by
        by_cases h : i < p
        · exact lt_of_lt_of_le h (Nat.le_max_left p e)
        · simp only [h, ↓reduceIte] at hcond
          exact lt_of_lt_of_le (Nat.lt_of_succ_le hcond) (Nat.le_max_right p e)
      have hpos : 0 < (wfBlockSeq hsup wo hwf κ N i).ζ (4 * (p + 1) ^ 2 * e) :=
        (ih i hip hκi).1.2.2.2.2.2.2.2.2.1 _
      have himem : i ∈ (Finset.range (max p e)).filter (fun k => wo.lt k p ∧ κ k = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hip, hκi⟩
      have hterm : ((wfBlockSeq hsup wo hwf κ N i).ζ (4 * (p + 1) ^ 2 * e))⁻¹ ≤
          max 0 (if hi : wo.lt i p then ((prev i hi).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0) := by
        simp only [hip, ↓reduceDIte, prev]; exact le_max_right _ _
      have hsum : max 0 (if hi : wo.lt i p then ((prev i hi).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0) ≤
          ∑ k ∈ (Finset.range (max p e)).filter (fun k => wo.lt k p ∧ κ k = true),
            max 0 (if hk : wo.lt k p then ((prev k hk).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0) :=
        Finset.single_le_sum
          (f := fun k => max 0 (if hk : wo.lt k p then ((prev k hk).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0))
          (fun _ _ => le_max_left _ _) himem
      calc wfBlockRho wo κ p prev e
          ≤ (1 + ∑ k ∈ (Finset.range (max p e)).filter (fun k => wo.lt k p ∧ κ k = true),
              max 0 (if hk : wo.lt k p then ((prev k hk).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0))⁻¹ :=
            min_le_right _ _
        _ ≤ (((wfBlockSeq hsup wo hwf κ N i).ζ (4 * (p + 1) ^ 2 * e))⁻¹)⁻¹ :=
            inv_anti₀ (inv_pos.mpr hpos) (by linarith)
        _ = (wfBlockSeq hsup wo hwf κ N i).ζ (4 * (p + 1) ^ 2 * e) := inv_inv _
    rw [hfix]; unfold wfChooseBlock; simp only [hκ, ↓reduceDIte]
    set h1 := hsup (wfBlockRho wo κ p prev) (wfBlockRho_pos wo κ p prev)
    set h2 := Classical.choose_spec h1
    set h3 := Classical.choose_spec h2
    set h4 := Classical.choose_spec h3
    set h6 := Classical.choose_spec h4.1.2.2.2.2
    set hTV := Classical.choose_spec h6
    set hζ := Classical.choose_spec (exists_zeta_wf N hTV h4.2.1)
    exact ⟨⟨h4.1.1, h4.1.2.1, h4.1.2.2.1, h4.1.2.2.2.1, hTV, h4.2.1, h4.2.2.1,
      hζ.1, hζ.2.1, hζ.2.2⟩, fun e he =>
      ⟨(h4.2.2.2 e he).trans (min_le_left _ _),
        fun i hip hκi hcond => (h4.2.2.2 e he).trans (hρ_le_ζ e i hip hκi hcond)⟩⟩

/-- Nonvanishing of `coupOp a b u v` whenever `u ≠ 0` (if `a = true`) and `v ≠ 0` (if `b = true`). -/
lemma coupOp_ne_zero : ∀ (a b : Bool) (u v : ell2),
    (a = true → u ≠ 0) → (b = true → v ≠ 0) → coupOp a b u v ≠ 0
  | false, false, _, _, _, _, h => by
    have h1 := congrArg (fun L : ℂ →L[ℂ] ℂ => L (1 : ℂ)) h
    change (1 : ℂ) = 0 at h1
    exact one_ne_zero h1
  | false, true, _, v, _, hv, h => by
    have h1 := congrArg (fun L : ell2 →L[ℂ] ℂ => L v) h
    change ⟪v, v⟫_ℂ = 0 at h1
    exact hv rfl (inner_self_eq_zero.mp h1)
  | true, false, u, _, hu, _, h => by
    have h1 := congrArg (fun L : ℂ →L[ℂ] ell2 => L (1 : ℂ)) h
    change (1 : ℂ) • u = 0 at h1
    rw [one_smul] at h1
    exact hu rfl h1
  | true, true, u, v, hu, hv, h => by
    have h1 := congrArg (fun L : ell2 →L[ℂ] ell2 => L v) h
    change ⟪v, v⟫_ℂ • u = 0 at h1
    rcases smul_eq_zero.mp h1 with h' | h'
    · exact hv rfl (inner_self_eq_zero.mp h')
    · exact hu rfl h'

/-- Every coupling `s • coupOp a b u v` into an infinite block (`a = true`) factors through `u`. -/
lemma coupOp_true_factor (a b : Bool) (ha : a = true) (u v : ell2) (s : ℂ) :
    ∃ f : BlockSp b →L[ℂ] ℂ, ∀ x, blockAsEll2 a ((s • coupOp a b u v) x) = f x • u := by
  subst ha
  cases b
  · refine ⟨s • ContinuousLinearMap.id ℂ ℂ, fun (x : ℂ) => ?_⟩
    change s • (x • u) = (s * x) • u
    rw [smul_smul]
  · refine ⟨s • innerSL ℂ v, fun (x : ell2) => ?_⟩
    change s • (⟪v, x⟫_ℂ • u) = (s * ⟪v, x⟫_ℂ) • u
    rw [smul_smul]

/-- Formula for `(s : ℂ) • coupOp a b u v` when `a = false`, `b = true`, and `s : ℝ`. -/
lemma coupOp_false_true_apply (a b : Bool) (ha : a = false) (hb : b = true)
    (u v : ell2) (s : ℝ) (x : BlockSp b) :
    blockAsC a (((s : ℂ) • coupOp a b u v) x) = ⟪(s : ℂ) • v, blockAsEll2 b x⟫_ℂ := by
  subst ha; subst hb
  let x' : ell2 := x
  change (s : ℂ) * ⟪v, x'⟫_ℂ = ⟪(s : ℂ) • v, x'⟫_ℂ
  rw [inner_smul_left, Complex.conj_ofReal]

end WFDataProof

open WFDataProof

/-- **Choice of finite-`Ξ` well-founded construction data** (`stmt_wf_fin_data_exists`,
Theorem 11.1). -/
theorem wf_fin_data_exists : stmt_wf_fin_data_exists := by
  intro hsup ord κ hwf hfin hchain
  classical
  obtain ⟨wo, hwf_wo, hwo_ext⟩ := exists_wf_linearOrder_ext ord hwf
  obtain ⟨G, hG_lt, hG_gen, hG_dag⟩ := exists_genSets ord κ hfin hchain
  let N : ℕ := {q : ℕ | κ q = false}.ncard
  let f := wfBlockSeq hsup wo hwf_wo κ N
  have hf := wfBlockSeq_spec hsup wo hwf_wo κ N
  let vfun : ℕ → ℕ → ell2 := fun q p =>
    if h1 : κ q = true ∧ κ p = true then DistG8.nonzeroEll2
    else if h2 : κ q = false ∧ κ p = true then
      Classical.choose (DistG8.exists_notMem_range_adjoint_smul
        (β := (f p).β) (hf p h2.2).1.2.2.2.1)
    else 0
  let rawCoup : ∀ q p, BlockSp (κ p) →L[ℂ] BlockSp (κ q) :=
    fun q p => coupOp (κ q) (κ p) (f q).u (vfun q p)
  let S_c : ℕ → ℝ := fun p =>
    1 + ∑ i ∈ (Finset.range p).filter (fun i => wo.lt i p ∧ κ i = true), ((f i).ζ (4 * (p + 1)))⁻¹
  have hS_c_ge1 : ∀ p, 1 ≤ S_c p := fun p =>
    le_add_of_nonneg_right <| Finset.sum_nonneg fun i hi =>
      inv_nonneg.mpr ((hf i (Finset.mem_filter.mp hi).2.2).1.2.2.2.2.2.2.2.2.1 _).le
  let budget : ℕ → ℕ → ℝ := fun q p =>
    ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * (S_c p)⁻¹
  let scale : ℕ → ℕ → ℝ := fun q p => budget q p * (1 + ‖rawCoup q p‖)⁻¹
  have hbudget_pos : ∀ q p, 0 < budget q p := fun q p =>
    mul_pos (mul_pos (by positivity) (by positivity))
      (inv_pos.mpr (by linarith [hS_c_ge1 p]))
  have hscale_pos : ∀ q p, 0 < scale q p := fun q p =>
    mul_pos (hbudget_pos q p) (inv_pos.mpr (by linarith [norm_nonneg (rawCoup q p)]))
  let coupFun : ∀ q p, BlockSp (κ p) →L[ℂ] BlockSp (κ q) := fun q p =>
    if q ∈ G p then (scale q p : ℂ) • rawCoup q p else 0
  let d : WFBaseData :=
    { ord := ord, wo := wo, κ := κ, B := fun p => (f p).B, β := fun p => (f p).β,
      u := fun p => (f p).u, m := fun p => (f p).m, ψ := fun p => (f p).ψ,
      coup := coupFun, ζ := fun p => (f p).ζ }
  have hdiag : ∀ p, ‖d.diag p‖ ≤ 1 := fun p => by
    show ‖diagOp (κ p) (((f p).β : ℂ) • (f p).B)‖ ≤ 1
    cases hκ : κ p
    · simp [diagOp]
    · have hG := (hf p hκ).1
      have h1 : ‖((f p).β : ℂ) • (f p).B‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hG.2.2.2.2.2.1.le]
        calc (f p).β * ‖(f p).B‖ ≤ 1 * 1 :=
              mul_le_mul hG.2.2.2.2.2.2.1 hG.2.1 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact h1
  have hv_nmem_of : ∀ q p, κ q = false → κ p = true →
      vfun q p ∉ Set.range (ContinuousLinearMap.adjoint (((f p).β : ℂ) • (f p).B)) := by
    intro q p hκq hκp
    simp only [vfun]; split_ifs with h1 h2
    · exact absurd (hκq.symm.trans h1.1) Bool.false_ne_true
    · exact Classical.choose_spec (DistG8.exists_notMem_range_adjoint_smul
        (β := (f p).β) (hf p hκp).1.2.2.2.1)
    · exact absurd ⟨hκq, hκp⟩ h2
  have hraw_ne : ∀ q p, rawCoup q p ≠ 0 := fun q p =>
    coupOp_ne_zero (κ q) (κ p) (f q).u (vfun q p)
      (fun hκq => tvProps_u_ne_zero (hf q hκq).1.2.2.2.2.1)
      (fun hκp => by
        cases hκq : κ q
        · intro hv0; exact hv_nmem_of q p hκq hκp ⟨0, by rw [map_zero, hv0]⟩
        · have hv_eq : vfun q p = DistG8.nonzeroEll2 := by
            simp only [vfun, hκq, hκp, and_self, ↓reduceDIte]
          rw [hv_eq]; exact DistG8.nonzeroEll2_ne_zero)
  refine ⟨d, N, rfl, rfl, hdiag, ?_, hfin, le_rfl, hchain, ?_, ?_, ?_, ?_⟩
  · -- `d.GoodBase`
    refine ⟨hwf_wo, hwo_ext, ?_, ?_, ?_, fun p hκp e he => (hf p hκp).2 e he, ?_⟩
    · intro p hκp
      have hG := (hf p hκp).1
      exact ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.1, hG.2.2.2.2.2.2.1⟩
    · intro q p _ hκq
      by_cases hqG : q ∈ G p
      · obtain ⟨f', hf'⟩ := coupOp_true_factor (κ q) (κ p) hκq (f q).u (vfun q p) (scale q p : ℂ)
        refine ⟨f', fun x => ?_⟩
        have h1 : d.coup q p = (scale q p : ℂ) • coupOp (κ q) (κ p) (f q).u (vfun q p) := by
          simp only [d, coupFun, rawCoup, hqG, ↓reduceIte]
        rw [h1]; exact hf' x
      · refine ⟨0, fun x => ?_⟩
        have h0 : d.coup q p = 0 := by simp only [d, coupFun, hqG, ↓reduceIte]
        rw [h0]; simp only [zero_apply, zero_smul]
        cases d.κ q <;> rfl
    · intro i hκi
      have hG := (hf i hκi).1
      exact ⟨hG.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.1⟩
    · intro q p _
      have hnorm_le : ‖d.coup q p‖ ≤ budget q p := by
        show ‖coupFun q p‖ ≤ budget q p
        simp only [coupFun]
        split_ifs with hqG
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hscale_pos q p).le]
          have hden : 0 < 1 + ‖rawCoup q p‖ := by linarith [norm_nonneg (rawCoup q p)]
          have hfrac : (1 + ‖rawCoup q p‖)⁻¹ * ‖rawCoup q p‖ ≤ 1 := by
            calc (1 + ‖rawCoup q p‖)⁻¹ * ‖rawCoup q p‖
                ≤ (1 + ‖rawCoup q p‖)⁻¹ * (1 + ‖rawCoup q p‖) :=
                  mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hden.le)
              _ = 1 := inv_mul_cancel₀ hden.ne'
          calc scale q p * ‖rawCoup q p‖
              = budget q p * ((1 + ‖rawCoup q p‖)⁻¹ * ‖rawCoup q p‖) := by simp only [scale]; ring
            _ ≤ budget q p * 1 := mul_le_mul_of_nonneg_left hfrac (hbudget_pos q p).le
            _ = budget q p := mul_one _
        · rw [norm_zero]; exact (hbudget_pos q p).le
      refine ⟨hnorm_le.trans ?_, fun i hip hκi hilt => hnorm_le.trans ?_⟩
      · calc budget q p
            ≤ ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (hS_c_ge1 p)) (by positivity)
          _ = ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) := mul_one _
      · have hζpos : 0 < (f i).ζ (4 * (p + 1)) := (hf i hκi).1.2.2.2.2.2.2.2.2.1 _
        have hterm : ((f i).ζ (4 * (p + 1)))⁻¹ ≤ S_c p := by
          have hs := Finset.single_le_sum
            (s := (Finset.range p).filter (fun l => wo.lt l p ∧ κ l = true))
            (f := fun l => ((f l).ζ (4 * (p + 1)))⁻¹)
            (fun l hl => inv_nonneg.mpr
              ((hf l (Finset.mem_filter.mp hl).2.2).1.2.2.2.2.2.2.2.2.1 _).le)
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, hip, hκi⟩)
          linarith
        have hSinv : (S_c p)⁻¹ ≤ (f i).ζ (4 * (p + 1)) :=
          (inv_anti₀ (inv_pos.mpr hζpos) hterm).trans_eq (inv_inv _)
        exact mul_le_mul_of_nonneg_left hSinv (by positivity)
  · -- Generating set nonvanishing
    intro p q hqp
    obtain ⟨g, hgG, hqg⟩ := hG_gen p q hqp
    refine ⟨g, hqg, hG_lt p g hgG, ?_⟩
    show coupFun g p ≠ 0
    simp only [coupFun, hgG, ↓reduceIte]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (hscale_pos g p).ne') (hraw_ne g p)
  · -- Condition `(†)`
    intro q p₁ p₂ _ _ hκ₁ hκ₂ hc₁ hc₂
    have hq₁ : q ∈ G p₁ := by by_contra h; exact hc₁ (by simp only [d, coupFun, h, ↓reduceIte])
    have hq₂ : q ∈ G p₂ := by by_contra h; exact hc₂ (by simp only [d, coupFun, h, ↓reduceIte])
    exact hG_dag q p₁ p₂ hκ₁ hκ₂ hq₁ hq₂
  · -- Nondegeneracy for `κ q = false, κ p = true`
    intro q p _ hκq hκp hne
    have hqG : q ∈ G p := by by_contra h; exact hne (by simp only [d, coupFun, h, ↓reduceIte])
    refine ⟨(scale q p : ℂ) • vfun q p, ?_, fun x => ?_⟩
    · rintro ⟨y, hy⟩
      apply hv_nmem_of q p hκq hκp
      refine ⟨((scale q p : ℂ)⁻¹) • y, ?_⟩
      rw [map_smul, hy, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hscale_pos q p).ne'),
        one_smul]
    · have h1 : d.coup q p = (scale q p : ℂ) • coupOp (κ q) (κ p) (f q).u (vfun q p) := by
        simp only [d, coupFun, rawCoup, hqG, ↓reduceIte]
      rw [h1]
      exact coupOp_false_true_apply (κ q) (κ p) hκq hκp (f q).u (vfun q p) (scale q p) x
  · -- `ζ` decay condition
    intro i hκi s
    exact (hf i hκi).1.2.2.2.2.2.2.2.2.2 s

end ISP
