import ISP.WFOmegaSpec
import ISP.DistStep2

/-!
# Theorem 11.1 (`ω + k` case): well-founded block recursion and coupling building blocks

Preparation for `ISP.WFOmegaProof.exists_goodOmega` (`ISP/WFOmegaData.lean`):
* `WFBlockChoice`, `exists_zeta_omega`, `WFBlockValid`, `exists_wfBlock`, and `buildBlocks`
  constructing infinite blocks along `ctx.wo` from `stmt_tv_dual_supply`;
* `scalarCoup`, `falseTrueCoup`, `trueFalseCoup`, `trueTrueCoup` and their operator-norm bounds.
-/

namespace ISP

open scoped InnerProductSpace
open Filter

namespace WFOmegaProof

open CountOp DistG57 CountReal WFFinProof

/-! ### Block choice along `ctx.wo` -/

section BlockChoice

/-- Data chosen for a single block (used on infinite blocks `κ p = true`). -/
structure WFBlockChoice where
  B : ell2 →L[ℂ] ell2
  β : ℝ
  u : ell2
  v : ell2
  m : ℕ → ℕ
  ψ : ℕ → ℕ → ell2
  φ : ℕ → ℕ → ell2
  ζ : ℕ → ℝ

/-- Existence of a positive antitone `ζ : ℕ → ℝ` for `GoodOmega.zeta_bd`. -/
theorem exists_zeta_omega (k : ℕ) {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ}
    {ψ : ℕ → ℕ → ell2} {β : ℝ} (hTV : TVProps B u m ψ) (hβ : 0 < β) :
    ∃ ζ : ℕ → ℝ, Antitone ζ ∧ (∀ s, 0 < ζ s) ∧
      ∀ s, ζ s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((β : ℂ) • B) ^ s‖ ∧
        ∀ M : ℝ, (M = 0 ∨ ∃ n, 2 ≤ n ∧ m n ≤ s + 2 ∧ M = ‖ψ n 1‖) →
          ζ s * barRatioConst ((β : ℂ) • B) m (2 * s + 2 * k + 3) * (1 + M) *
            2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1 := by
  have hK : ∀ s, ∃ K : ℕ, ∀ n, K ≤ n → s + 2 < m n := fun s =>
    eventually_atTop.1 (hTV.1.eventually (eventually_gt_atTop (s + 2)))
  choose K hK using hK
  let Mmax : ℕ → ℝ := fun s => ∑ n ∈ Finset.range (K s), ‖ψ n 1‖
  have hMmax0 : ∀ s, 0 ≤ Mmax s := fun s => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMmax_ge : ∀ s n, 2 ≤ n → m n ≤ s + 2 → ‖ψ n 1‖ ≤ Mmax s := fun s n _ hmn =>
    Finset.single_le_sum (f := fun j => ‖ψ j 1‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by by_contra h; exact absurd (hK s n (not_lt.1 h)) (not_lt.2 hmn)))
  let A : ell2 →L[ℂ] ell2 := (β : ℂ) • B
  let Cmax : ℕ → ℝ := fun s => 1 + max 0 (barRatioConst A m (2 * s + 2 * k + 3))
  have hCmax_pos : ∀ s, 0 < Cmax s := fun s => by
    dsimp only [Cmax]; linarith [le_max_left (0 : ℝ) (barRatioConst A m (2 * s + 2 * k + 3))]
  have hCmax_ge : ∀ s, barRatioConst A m (2 * s + 2 * k + 3) ≤ Cmax s := fun s => by
    dsimp only [Cmax]; linarith [le_max_right (0 : ℝ) (barRatioConst A m (2 * s + 2 * k + 3))]
  have hApos : ∀ s : ℕ, 0 < ‖A ^ s‖ := by
    obtain ⟨_, _, _, _, hBpos⟩ := hTV.2.1
    intro s
    obtain ⟨n, hsn⟩ := (hTV.1.eventually_ge_atTop s).exists
    have hB1 : 0 < ‖B ^ s‖ := by
      have hmpos := (hBpos n).1
      have hpow : B ^ m n = B ^ s * B ^ (m n - s) := by rw [← pow_add, Nat.add_sub_of_le hsn]
      by_contra h0
      have hBs0 : ‖B ^ s‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      have : ‖B ^ m n‖ ≤ 0 := by
        calc ‖B ^ m n‖ = ‖B ^ s * B ^ (m n - s)‖ := by rw [hpow]
          _ ≤ ‖B ^ s‖ * ‖B ^ (m n - s)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ = 0 := by rw [hBs0, zero_mul]
      linarith
    exact norm_smul_pow_pos hβ hB1
  let D : ℕ → ℝ := fun s => 2 ^ s * ((s : ℝ) + 2) ^ (s + 3)
  have hD_pos : ∀ s, 0 < D s := fun s => by positivity
  let ζ₀ : ℕ → ℝ := fun s => min (‖A ^ s‖ / D s) (1 / (Cmax s * (1 + Mmax s) * D s))
  have hζ₀_pos : ∀ s, 0 < ζ₀ s := fun s =>
    lt_min (div_pos (hApos s) (hD_pos s))
      (div_pos zero_lt_one
        (mul_pos (mul_pos (hCmax_pos s) (by linarith [hMmax0 s])) (hD_pos s)))
  refine ⟨runMin ζ₀, runMin_antitone ζ₀, runMin_pos hζ₀_pos, fun s => ?_⟩
  have hle := runMin_le ζ₀ s
  refine ⟨by simpa [D, mul_assoc] using (le_div_iff₀ (hD_pos s)).1 (hle.trans (min_le_left _ _)),
    fun M hM => ?_⟩
  have hM0 : 0 ≤ M := hM.elim (fun h => h ▸ le_rfl) fun ⟨_, _, _, h⟩ => h ▸ norm_nonneg _
  have hMle : M ≤ Mmax s :=
    hM.elim (fun h => h ▸ hMmax0 s) fun ⟨n, hn2, hmn, h⟩ => h ▸ hMmax_ge s n hn2 hmn
  have hz0 : 0 ≤ runMin ζ₀ s := (runMin_pos hζ₀_pos s).le
  rcases le_or_gt (barRatioConst A m (2 * s + 2 * k + 3)) 0 with hrc | hrc
  · have hnp : runMin ζ₀ s * barRatioConst A m (2 * s + 2 * k + 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hz0 hrc
    have hpos2 : 0 ≤ (1 + M) * D s := mul_nonneg (by linarith) (hD_pos s).le
    simpa [D, mul_assoc] using (show runMin ζ₀ s * barRatioConst A m (2 * s + 2 * k + 3) *
      (1 + M) * D s ≤ 1 by nlinarith)
  · have hden : 0 < Cmax s * (1 + Mmax s) * D s :=
      mul_pos (mul_pos (hCmax_pos s) (by linarith [hMmax0 s])) (hD_pos s)
    have hmul : runMin ζ₀ s * (Cmax s * (1 + Mmax s) * D s) ≤ 1 :=
      (le_div_iff₀ hden).1 (hle.trans (min_le_right _ _))
    have h1 : barRatioConst A m (2 * s + 2 * k + 3) * (1 + M) * D s ≤
        Cmax s * (1 + Mmax s) * D s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hCmax_ge s) (by linarith) (by linarith) (hCmax_pos s).le) (hD_pos s).le
    have h2 : runMin ζ₀ s * (barRatioConst A m (2 * s + 2 * k + 3) * (1 + M) * D s) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1 hz0).trans hmul
    simpa [D, mul_assoc] using h2

/-- Validity predicate for the block chosen at an infinite index `p`. -/
def WFBlockValid (ctx : WFOmegaCtx) (p : ℕ) (f : ∀ i, ctx.wo.lt i p → WFBlockChoice)
    (b : WFBlockChoice) : Prop :=
  IsTransitive b.B ∧ ‖b.B‖ ≤ 1 ∧ spectralRadius ℂ b.B = 0 ∧
  TVProps b.B b.u b.m b.ψ ∧ DualTVProps b.B b.v b.m b.φ ∧
  0 < b.β ∧ b.β ≤ 1 ∧ Antitone b.ζ ∧ (∀ s, 0 < b.ζ s) ∧
  (∀ s, b.ζ s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((b.β : ℂ) • b.B) ^ s‖ ∧
    ∀ M : ℝ, (M = 0 ∨ ∃ n, 2 ≤ n ∧ b.m n ≤ s + 2 ∧ M = ‖b.ψ n 1‖) →
      b.ζ s * barRatioConst ((b.β : ℂ) • b.B) b.m (2 * s + 2 * ctx.k + 3) * (1 + M) *
        2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1) ∧
  ∀ e, 1 ≤ e →
    ‖((b.β : ℂ) • b.B) ^ e‖ ≤ ((4 : ℝ)⁻¹) ^ ((p + 1) * e) ∧
    ∀ (i : ℕ) (hip : ctx.wo.lt i p), ctx.κ i = true → (if i < p then 1 else i + 1) ≤ e →
      ‖((b.β : ℂ) • b.B) ^ e‖ ≤ (f i hip).ζ (4 * (p + 1) ^ 2 * e)

theorem exists_wfBlock (ctx : WFOmegaCtx) (hDualSup : stmt_tv_dual_supply)
    (p : ℕ) (f : ∀ i, ctx.wo.lt i p → WFBlockChoice)
    (hf : ∀ i (hip : ctx.wo.lt i p), ctx.κ i = true → ∀ s, 0 < (f i hip).ζ s) :
    ∃ b : WFBlockChoice, WFBlockValid ctx p f b := by
  classical
  let invSum : ℕ → ℝ := fun e =>
    ∑ i ∈ Finset.range (max p e),
      if h : ctx.wo.lt i p ∧ ctx.κ i = true then ((f i h.1).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0
  have hinv_nonneg : ∀ e, 0 ≤ invSum e := fun e => Finset.sum_nonneg fun i _ => by
    split_ifs with h
    · exact inv_nonneg.2 (hf i h.1 h.2 _).le
    · exact le_rfl
  let ρ : ℕ → ℝ := fun e =>
    min (((4 : ℝ)⁻¹) ^ ((p + 1) * e)) (1 / (1 + invSum e))
  have hρ_pos : ∀ e, 0 < ρ e := fun e =>
    lt_min (by positivity) (div_pos zero_lt_one (by linarith [hinv_nonneg e]))
  obtain ⟨B, u, v, β, ⟨htr, hB1, hqn, -, m, ψ, φ, hTV, hDual⟩, hβ0, hβ1, hdec⟩ :=
    hDualSup ρ hρ_pos
  obtain ⟨ζ, hζ_anti, hζ_pos, hζ_bd⟩ := exists_zeta_omega ctx.k hTV hβ0
  refine ⟨⟨B, β, u, v, m, ψ, φ, ζ⟩, htr, hB1, hqn, hTV, hDual, hβ0, hβ1, hζ_anti, hζ_pos,
    hζ_bd, fun e he => ⟨(hdec e he).trans (min_le_left _ _), fun i hip hiκ hie => ?_⟩⟩
  have himax : i < max p e := by
    by_cases h : i < p
    · exact lt_of_lt_of_le h (le_max_left p e)
    · rw [ite_eq_right h] at hie
      exact lt_of_lt_of_le (Nat.lt_of_succ_le hie) (le_max_right p e)
  have hterm_le : ((f i hip).ζ (4 * (p + 1) ^ 2 * e))⁻¹ ≤ invSum e := by
    have h1 := Finset.single_le_sum
      (f := fun j => if h : ctx.wo.lt j p ∧ ctx.κ j = true then
        ((f j h.1).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0)
      (fun j _ => by
        split_ifs with h
        · exact inv_nonneg.2 (hf j h.1 h.2 _).le
        · exact le_rfl)
      (Finset.mem_range.2 himax)
    rwa [dite_eq_left ⟨hip, hiκ⟩] at h1
  have hζi_pos : 0 < (f i hip).ζ (4 * (p + 1) ^ 2 * e) := hf i hip hiκ _
  have hrec : 1 / (1 + invSum e) ≤ (f i hip).ζ (4 * (p + 1) ^ 2 * e) := by
    rw [div_le_iff₀ (by linarith [hinv_nonneg e])]
    have hinv_mul : ((f i hip).ζ (4 * (p + 1) ^ 2 * e))⁻¹ * (f i hip).ζ (4 * (p + 1) ^ 2 * e) = 1 :=
      inv_mul_cancel₀ hζi_pos.ne'
    have : 1 + ((f i hip).ζ (4 * (p + 1) ^ 2 * e))⁻¹ ≤ 1 + invSum e := by linarith
    nlinarith
  exact (hdec e he).trans ((min_le_right _ _).trans hrec)

/-- Chosen infinite block family constructed along `ctx.wo`. -/
noncomputable def buildBlocks (ctx : WFOmegaCtx) (hDualSup : stmt_tv_dual_supply) :
    ∀ p : ℕ, {b : WFBlockChoice // ctx.κ p = true → ∀ s, 0 < b.ζ s} :=
  ctx.wo_wf.fix fun p ih =>
    let b := Classical.choose (exists_wfBlock ctx hDualSup p (fun i h => (ih i h).1)
      (fun i h => (ih i h).2))
    have hb : WFBlockValid ctx p (fun i h => (ih i h).1) b :=
      Classical.choose_spec (exists_wfBlock ctx hDualSup p (fun i h => (ih i h).1)
        (fun i h => (ih i h).2))
    ⟨b, fun _ => hb.2.2.2.2.2.2.2.2.1⟩

theorem buildBlocks_valid (ctx : WFOmegaCtx) (hDualSup : stmt_tv_dual_supply) (p : ℕ) :
    WFBlockValid ctx p (fun i _ => (buildBlocks ctx hDualSup i).1)
      (buildBlocks ctx hDualSup p).1 := by
  have hfix : buildBlocks ctx hDualSup p =
      (let b := Classical.choose (exists_wfBlock ctx hDualSup p
        (fun i _ => (buildBlocks ctx hDualSup i).1) (fun i _ => (buildBlocks ctx hDualSup i).2))
      ⟨b, fun _ => (Classical.choose_spec (exists_wfBlock ctx hDualSup p
        (fun i _ => (buildBlocks ctx hDualSup i).1)
        (fun i _ => (buildBlocks ctx hDualSup i).2))).2.2.2.2.2.2.2.2.1⟩) :=
    WellFounded.fix_eq _ _ p
  have hval : (buildBlocks ctx hDualSup p).1 =
      Classical.choose (exists_wfBlock ctx hDualSup p
        (fun i _ => (buildBlocks ctx hDualSup i).1) (fun i _ => (buildBlocks ctx hDualSup i).2)) :=
    congrArg Subtype.val hfix
  rw [hval]
  exact Classical.choose_spec (exists_wfBlock ctx hDualSup p
    (fun i _ => (buildBlocks ctx hDualSup i).1) (fun i _ => (buildBlocks ctx hDualSup i).2))

end BlockChoice

/-! ### Elementary coupling operators and norm bounds -/

section CoupBuilders

/-- The operator `x ↦ (c : ℂ) • x` between two 1-dimensional blocks `BlockSp a` and `BlockSp b`. -/
noncomputable def scalarCoup {a b : Bool} (ha : a = false) (hb : b = false) (c : ℝ) :
    BlockSp b →L[ℂ] BlockSp a :=
  (c : ℂ) • ((toComplex ha).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (toComplex hb).toContinuousLinearEquiv.toContinuousLinearMap)

theorem norm_scalarCoup {a b : Bool} (ha : a = false) (hb : b = false) {c : ℝ} (hc : 0 ≤ c) :
    ‖scalarCoup ha hb c‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  change ‖(c : ℂ) • (toComplex ha).symm (toComplex hb x)‖ ≤ c * ‖x‖
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]

theorem scalarCoup_ne_zero {a b : Bool} (ha : a = false) (hb : b = false) {c : ℝ} (hc : 0 < c) :
    scalarCoup ha hb c ≠ 0 := by
  intro h0
  have h1 := congrArg (fun f : BlockSp b →L[ℂ] BlockSp a => toComplex ha (f ((toComplex hb).symm 1)))
    h0
  change toComplex ha ((c : ℂ) • (toComplex ha).symm (toComplex hb ((toComplex hb).symm 1))) =
    toComplex ha 0 at h1
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    map_zero, smul_eq_mul, mul_one] at h1
  exact Complex.ofReal_ne_zero.2 hc.ne' h1

/-- Rank-one coupling from an infinite block to a 1-dimensional block using `v`. -/
noncomputable def falseTrueCoup {a b : Bool} (ha : a = false) (hb : b = true) (c : ℝ) (v : ell2) :
    BlockSp b →L[ℂ] BlockSp a :=
  (c : ℂ) • ((toComplex ha).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    innerSL ℂ v ∘L (toEll2 hb).toContinuousLinearEquiv.toContinuousLinearMap)

theorem norm_falseTrueCoup {a b : Bool} (ha : a = false) (hb : b = true) {c : ℝ} (hc : 0 ≤ c)
    (v : ell2) : ‖falseTrueCoup ha hb c v‖ ≤ c * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg v)) fun x => ?_
  change ‖(c : ℂ) • (toComplex ha).symm ⟪v, toEll2 hb x⟫_ℂ‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, LinearIsometryEquiv.norm_map]
  calc c * ‖⟪v, toEll2 hb x⟫_ℂ‖ ≤ c * (‖v‖ * ‖toEll2 hb x‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hc
    _ = c * ‖v‖ * ‖x‖ := by rw [(toEll2 hb).norm_map]; ring

/-- Rank-one coupling from a 1-dimensional block to an infinite block along `u`. -/
noncomputable def trueFalseCoup {a b : Bool} (ha : a = true) (hb : b = false) (c : ℝ) (u : ell2) :
    BlockSp b →L[ℂ] BlockSp a :=
  (c : ℂ) • ((toEll2 ha).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ContinuousLinearMap.toSpanSingleton ℂ u ∘L
      (toComplex hb).toContinuousLinearEquiv.toContinuousLinearMap)

theorem norm_trueFalseCoup {a b : Bool} (ha : a = true) (hb : b = false) {c : ℝ} (hc : 0 ≤ c)
    (u : ell2) : ‖trueFalseCoup ha hb c u‖ ≤ c * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg u)) fun x => ?_
  change ‖(c : ℂ) • (toEll2 ha).symm (toComplex hb x • u)‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, LinearIsometryEquiv.norm_map,
    norm_smul, (toComplex hb).norm_map]
  ring_nf; exact le_rfl

/-- Rank-one coupling between two infinite blocks along `u` and `e₀`. -/
noncomputable def trueTrueCoup {a b : Bool} (ha : a = true) (hb : b = true) (c : ℝ) (u : ell2) :
    BlockSp b →L[ℂ] BlockSp a :=
  (c : ℂ) • ((toEll2 ha).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (innerSL ℂ (lp.single 2 (0 : ℕ) (1 : ℂ))).smulRight u ∘L
      (toEll2 hb).toContinuousLinearEquiv.toContinuousLinearMap)

theorem norm_trueTrueCoup {a b : Bool} (ha : a = true) (hb : b = true) {c : ℝ} (hc : 0 ≤ c)
    (u : ell2) : ‖trueTrueCoup ha hb c u‖ ≤ c * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg u)) fun x => ?_
  change ‖(c : ℂ) • (toEll2 ha).symm (⟪lp.single 2 (0 : ℕ) (1 : ℂ), toEll2 hb x⟫_ℂ • u)‖ ≤ _
  have he0 : ‖(lp.single 2 (0 : ℕ) (1 : ℂ) : ell2)‖ = 1 := by simp [lp.norm_single]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, LinearIsometryEquiv.norm_map, norm_smul]
  calc c * (‖⟪lp.single 2 (0 : ℕ) (1 : ℂ), toEll2 hb x⟫_ℂ‖ * ‖u‖)
      ≤ c * ((‖(lp.single 2 (0 : ℕ) (1 : ℂ) : ell2)‖ * ‖toEll2 hb x‖) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _)
          (norm_nonneg u)) hc
    _ = c * ‖u‖ * ‖x‖ := by rw [he0, one_mul, (toEll2 hb).norm_map]; ring

end CoupBuilders

end WFOmegaProof

end ISP
