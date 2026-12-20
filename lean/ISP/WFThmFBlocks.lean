import ISP.Spec22
import ISP.WFFinAux
import ISP.WFThmFRun

/-!
# Theorem 11.7: well-order extension, infinite block selection, and couplings

Prepares the infinite-block data and coupling helpers for Theorem 11.7:
1. `woOfOrd`: extends a well-founded partial order `ord` on `ℕ` to a well-order on `ℕ` via
   `WellFounded.rank` with `ℕ` tie-breaking.
2. `xiLinearOrder`: the induced well-ordered linear order on the `ord`-chain
   `α = {q : ℕ // κ q = false}`.
3. `exists_zeta_wfF` and `dualBlockSeq`: builds infinite blocks
   `(B p, u p, v p, m p, ψ p, φ p, β p, ζ p)` along `woOfOrd ord hwf` via `WellFounded.fix` and
   `stmt_tv_dual_supply`, with `barRatioConst (2 * s + 3)` in the `ζ` estimate.
4. `wfThmFCoup` and `norm_wfThmFCoup_le`: coupling operators across all four block-type pairs with
   the `(eq:wf2)` norm bound.
5. `WFThmFGood`: packages all properties of `d : WFBaseData` and `W` on `ℓ²(Ξ)` used by the
   transfinite induction of Theorem 11.7.
-/

namespace ISP

open scoped InnerProductSpace Topology
open Filter

namespace WFThmFProof

open CountOp DistG57 WFFinProof

/-! ### Well-order extending `ord`, induced chain order on `Ξ`, and `ζ` choice -/

section OrderAndZeta

/-- Running minimum of a real sequence. -/
noncomputable def runMin (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ n)⟩ f

theorem runMin_le (f : ℕ → ℝ) (n : ℕ) : runMin f n ≤ f n :=
  Finset.inf'_le f (Finset.mem_range.2 (Nat.lt_succ_self n))

theorem runMin_antitone (f : ℕ → ℝ) : Antitone (runMin f) := fun _ _ hmn =>
  Finset.inf'_mono f (Finset.range_subset_range.2 (Nat.succ_le_succ hmn)) _

theorem runMin_pos {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) (n : ℕ) : 0 < runMin f n :=
  (Finset.lt_inf'_iff _).2 fun k _ => hf k

/-- Well-order on `ℕ` extending a well-founded partial order `ord`, built from `hwf.rank` with
`ℕ` as tie-breaker. -/
@[instance_reducible]
noncomputable def woOfOrd (ord : PartialOrder ℕ) (hwf : WellFounded ord.lt) : LinearOrder ℕ := by
  classical
  have : WellFounded ord.lt := hwf
  let rk : ℕ → Ordinal.{0} := WellFounded.rank ord.lt
  let woLe : ℕ → ℕ → Prop := fun a b => rk a < rk b ∨ (rk a = rk b ∧ Nat.le a b)
  let woLt : ℕ → ℕ → Prop := fun a b => rk a < rk b ∨ (rk a = rk b ∧ Nat.lt a b)
  exact
    { le := woLe
      lt := woLt
      le_refl := fun a => Or.inr ⟨rfl, Nat.le_refl a⟩
      le_trans := fun a b c hab hbc => by
        rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hbc with h2 | ⟨e2, h2⟩
        · exact Or.inl (h1.trans h2)
        · exact Or.inl (e2 ▸ h1)
        · exact Or.inl (e1.symm ▸ h2)
        · exact Or.inr ⟨e1.trans e2, Nat.le_trans h1 h2⟩
      le_antisymm := fun a b hab hba => by
        rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hba with h2 | ⟨e2, h2⟩
        · exact absurd (h1.trans h2) (lt_irrefl _)
        · exact absurd (e2 ▸ h1) (lt_irrefl _)
        · exact absurd (e1 ▸ h2) (lt_irrefl _)
        · exact Nat.le_antisymm h1 h2
      lt_iff_le_not_ge := fun a b => by
        constructor
        · rintro (h | ⟨e, h⟩)
          · exact ⟨Or.inl h, fun hba => hba.elim (fun h2 => lt_irrefl _ (h.trans h2))
              (fun ⟨e, _⟩ => lt_irrefl _ (e ▸ h))⟩
          · exact ⟨Or.inr ⟨e, Nat.le_of_lt h⟩, fun hba => hba.elim (fun h2 => lt_irrefl _ (e ▸ h2))
              (fun ⟨_, h2⟩ => Nat.not_le.2 h h2)⟩
        · rintro ⟨hab, hnba⟩
          rcases hab with h | ⟨e, h⟩
          · exact Or.inl h
          · refine Or.inr ⟨e, Nat.lt_of_le_of_ne h fun heq =>
              hnba (Or.inr ⟨e.symm, heq ▸ Nat.le_refl a⟩)⟩
      le_total := fun a b => by
        rcases lt_trichotomy (rk a) (rk b) with h | e | h
        · exact Or.inl (Or.inl h)
        · rcases Nat.le_total a b with hab | hba
          · exact Or.inl (Or.inr ⟨e, hab⟩)
          · exact Or.inr (Or.inr ⟨e.symm, hba⟩)
        · exact Or.inr (Or.inl h)
      toDecidableLE := Classical.decRel _
      min := fun a b => if woLe a b then a else b
      max := fun a b => if woLe a b then b else a
      min_def := fun _ _ => by split_ifs <;> rfl
      max_def := fun _ _ => by split_ifs <;> rfl
      compare := fun a b => if woLt a b then .lt else if a = b then .eq else .gt
      compare_eq_compareOfLessAndEq := fun a b => by
        dsimp only [compareOfLessAndEq]; split_ifs <;> rfl }

theorem woOfOrd_wf (ord : PartialOrder ℕ) (hwf : WellFounded ord.lt) :
    WellFounded (woOfOrd ord hwf).lt := by
  have : WellFounded ord.lt := hwf
  refine ⟨fun a => ?_⟩
  suffices h : ∀ (o : Ordinal.{0}) (n : ℕ), WellFounded.rank ord.lt n = o →
      Acc (woOfOrd ord hwf).lt n from
    h (WellFounded.rank ord.lt a) a rfl
  intro o
  induction o using (wellFounded_lt (α := Ordinal.{0})).induction with
  | h o iho =>
    intro n
    induction n using Nat.lt_wfRel.wf.induction with
    | h n ihn =>
      intro hno
      refine Acc.intro n fun m hmn => ?_
      rcases hmn with hlt | ⟨heq, hlt⟩
      · exact iho (WellFounded.rank ord.lt m) (hno ▸ hlt) m rfl
      · exact ihn m hlt (heq.trans hno)

theorem woOfOrd_lt_of_ord_lt (ord : PartialOrder ℕ) (hwf : WellFounded ord.lt)
    {q p : ℕ} (hqp : ord.lt q p) : (woOfOrd ord hwf).lt q p := by
  have : WellFounded ord.lt := hwf
  exact Or.inl (WellFounded.rank_lt_of_rel (r := ord.lt) hqp)

/-- Induced linear order on the `ord`-chain `α = {q : ℕ // κ q = false}`. -/
@[instance_reducible]
noncomputable def xiLinearOrder (ord : PartialOrder ℕ) (κ : ℕ → Bool)
    (hchain : ∀ a b, κ a = false → κ b = false → ord.le a b ∨ ord.le b a) :
    LinearOrder {q : ℕ // κ q = false} := by
  classical
  let po : PartialOrder {q : ℕ // κ q = false} :=
    @Subtype.partialOrder ℕ ord (fun q => κ q = false)
  exact
    { toPartialOrder := po
      le_total := fun a b => hchain a.1 b.1 a.2 b.2
      toDecidableLE := Classical.decRel _
      min := fun a b => if po.le a b then a else b
      max := fun a b => if po.le a b then b else a
      min_def := fun _ _ => rfl
      max_def := fun _ _ => rfl
      compare := fun a b => if po.lt a b then .lt else if a = b then .eq else .gt
      compare_eq_compareOfLessAndEq := fun a b => by
        dsimp only [compareOfLessAndEq]; split_ifs <;> rfl }

theorem xiLinearOrder_wf (ord : PartialOrder ℕ) (κ : ℕ → Bool)
    (hchain : ∀ a b, κ a = false → κ b = false → ord.le a b ∨ ord.le b a)
    (hwf : WellFounded ord.lt) :
    WellFounded (xiLinearOrder ord κ hchain).lt :=
  InvImage.wf (f := Subtype.val) (r := ord.lt) hwf

theorem eAlpha_eq_single {α : Type} [DecidableEq α] (γ : α) :
    eAlpha γ = lp.single (E := fun _ : α => ℂ) 2 γ (1 : ℂ) := by
  refine lp.ext (funext fun β => ?_)
  by_cases h : β = γ
  · subst h; rw [eAlpha_apply_self, lp.single_apply_self]
  · rw [eAlpha_apply_ne h, lp.single_apply, Pi.single_eq_of_ne h]

theorem norm_smul_pow_pos_of_tv {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ}
    {ψ : ℕ → ℕ → ell2} {β : ℝ} (hTV : TVProps B u m ψ) (hβ : 0 < β) (s : ℕ) :
    0 < ‖((β : ℂ) • B) ^ s‖ := by
  rw [DistG3.norm_smul_pow hβ.le]
  refine mul_pos (pow_pos hβ s) ?_
  by_contra h0
  have hBs : B ^ s = 0 := norm_le_zero_iff.1 (not_lt.1 h0)
  obtain ⟨_, _, _, _, hpers⟩ := hTV.2.1
  obtain ⟨n, hsn⟩ := (hTV.1.eventually_ge_atTop s).exists
  have hBm : B ^ m n = 0 := by rw [← Nat.add_sub_of_le hsn, pow_add, hBs, zero_mul]
  have hpos := (hpers n).1
  rw [hBm, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Choice of `ζ : ℕ → ℝ` for an infinite block in Theorem 11.7 (`barRatioConst (2 * s + 3)`). -/
theorem exists_zeta_wfF {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    {β : ℝ} (hTV : TVProps B u m ψ) (hβ : 0 < β) :
    ∃ ζ : ℕ → ℝ, Antitone ζ ∧ (∀ s, 0 < ζ s) ∧
      ∀ s, ζ s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((β : ℂ) • B) ^ s‖ ∧
        ∀ M : ℝ, (M = 0 ∨ ∃ n, 2 ≤ n ∧ m n ≤ s + 2 ∧ M = ‖ψ n 1‖) →
          ζ s * barRatioConst ((β : ℂ) • B) m (2 * s + 3) * (1 + M) *
            2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1 := by
  have hK : ∀ s, ∃ K : ℕ, ∀ n, K ≤ n → s + 2 < m n := fun s =>
    eventually_atTop.1 (hTV.1.eventually (eventually_gt_atTop (s + 2)))
  choose K hK using hK
  let Mmax : ℕ → ℝ := fun s => ∑ n ∈ Finset.range (K s), ‖ψ n 1‖
  have hMmax0 : ∀ s, 0 ≤ Mmax s := fun s => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMmax_ge : ∀ s n, 2 ≤ n → m n ≤ s + 2 → ‖ψ n 1‖ ≤ Mmax s := fun s n _ hmn =>
    Finset.single_le_sum (f := fun k => ‖ψ k 1‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by by_contra h; exact absurd (hK s n (not_lt.1 h)) (not_lt.2 hmn)))
  let A : ell2 →L[ℂ] ell2 := (β : ℂ) • B
  let Cmax : ℕ → ℝ := fun s => 1 + max 0 (barRatioConst A m (2 * s + 3))
  have hCmax_pos : ∀ s, 0 < Cmax s := fun s => add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)
  let D : ℕ → ℝ := fun s => 2 ^ s * ((s : ℝ) + 2) ^ (s + 3)
  have hD_pos : ∀ s, 0 < D s := fun s => by positivity
  let ζ₀ : ℕ → ℝ := fun s => min (‖A ^ s‖ / D s) (1 / (Cmax s * (1 + Mmax s) * D s))
  have hζ₀_pos : ∀ s, 0 < ζ₀ s := fun s =>
    lt_min (div_pos (norm_smul_pow_pos_of_tv hTV hβ s) (hD_pos s))
      (div_pos zero_lt_one (mul_pos (mul_pos (hCmax_pos s) (by linarith [hMmax0 s])) (hD_pos s)))
  refine ⟨runMin ζ₀, runMin_antitone ζ₀, runMin_pos hζ₀_pos, fun s => ?_⟩
  have hle := runMin_le ζ₀ s
  refine ⟨by simpa [D, mul_assoc] using (le_div_iff₀ (hD_pos s)).1 (hle.trans (min_le_left _ _)),
    fun M hM => ?_⟩
  have hM0 : 0 ≤ M := hM.elim (fun h => h ▸ le_rfl) fun ⟨_, _, _, h⟩ => h ▸ norm_nonneg _
  have hMle : M ≤ Mmax s :=
    hM.elim (fun h => h ▸ hMmax0 s) fun ⟨n, hn2, hmn, h⟩ => h ▸ hMmax_ge s n hn2 hmn
  have hz0 : 0 ≤ runMin ζ₀ s := (runMin_pos hζ₀_pos s).le
  rcases le_or_gt (barRatioConst A m (2 * s + 3)) 0 with hrc | hrc
  · have hnp : runMin ζ₀ s * barRatioConst A m (2 * s + 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz0 hrc
    have hpos2 : 0 ≤ (1 + M) * D s := mul_nonneg (by linarith) (hD_pos s).le
    simpa [D, mul_assoc] using
      (show runMin ζ₀ s * barRatioConst A m (2 * s + 3) * (1 + M) * D s ≤ 1 by nlinarith)
  · have hden : 0 < Cmax s * (1 + Mmax s) * D s :=
      mul_pos (mul_pos (hCmax_pos s) (by linarith [hMmax0 s])) (hD_pos s)
    have hmul : runMin ζ₀ s * (Cmax s * (1 + Mmax s) * D s) ≤ 1 :=
      (le_div_iff₀ hden).1 (hle.trans (min_le_right _ _))
    have hCge : barRatioConst A m (2 * s + 3) ≤ Cmax s := by
      dsimp only [Cmax]; linarith [le_max_right (0 : ℝ) (barRatioConst A m (2 * s + 3))]
    have h1' : barRatioConst A m (2 * s + 3) * (1 + M) * D s ≤ Cmax s * (1 + Mmax s) * D s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hCge (by linarith) (by linarith) (hCmax_pos s).le) (hD_pos s).le
    have hstep := mul_le_mul_of_nonneg_left h1' hz0
    simpa [D, mul_assoc] using (by linarith : runMin ζ₀ s * barRatioConst A m (2 * s + 3) *
      (1 + M) * D s ≤ 1)

end OrderAndZeta

/-! ### Recursive selection of infinite blocks and couplings -/

section BlockSelection

/-- Choice data for one infinite block (with both forward and dual test vectors). -/
structure DualBlockChoice where
  B : ell2 →L[ℂ] ell2
  u : ell2
  v : ell2
  m : ℕ → ℕ
  ψ : ℕ → ℕ → ell2
  φ : ℕ → ℕ → ell2
  β : ℝ
  ζ : ℕ → ℝ

noncomputable def dummyDualBlock : DualBlockChoice where
  B := 0; u := 0; v := 0; m := fun _ => 0; ψ := fun _ _ => 0; φ := fun _ _ => 0; β := 1; ζ := fun _ => 1

/-- Validity predicate for an infinite block choice in Theorem 11.7. -/
def DualBlockGood (b : DualBlockChoice) : Prop :=
  IsTransitive b.B ∧ ‖b.B‖ ≤ 1 ∧ spectralRadius ℂ b.B = 0 ∧
  ¬ Function.Surjective (ContinuousLinearMap.adjoint b.B) ∧
  TVProps b.B b.u b.m b.ψ ∧ DualTVProps b.B b.v b.m b.φ ∧
  0 < b.β ∧ b.β ≤ 1 ∧ Antitone b.ζ ∧ (∀ s, 0 < b.ζ s) ∧
  ∀ s, b.ζ s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((b.β : ℂ) • b.B) ^ s‖ ∧
    ∀ M : ℝ, (M = 0 ∨ ∃ n, 2 ≤ n ∧ b.m n ≤ s + 2 ∧ M = ‖b.ψ n 1‖) →
      b.ζ s * barRatioConst ((b.β : ℂ) • b.B) b.m (2 * s + 3) * (1 + M) *
        2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1

theorem exists_dualBlock (hDualSup : stmt_tv_dual_supply) (ρ : ℕ → ℝ) (hρ : ∀ e, 0 < ρ e) :
    ∃ b : DualBlockChoice, DualBlockGood b ∧ ∀ e, 1 ≤ e → ‖((b.β : ℂ) • b.B) ^ e‖ ≤ ρ e := by
  obtain ⟨B, u, v, β, ⟨htr, hB1, hqn, hns, m, ψ, φ, hTV, hDTV⟩, hβ0, hβ1, hbd⟩ := hDualSup ρ hρ
  obtain ⟨ζ, hζa, hζp, hζb⟩ := exists_zeta_wfF hTV hβ0
  exact ⟨⟨B, u, v, m, ψ, φ, β, ζ⟩, ⟨htr, hB1, hqn, hns, hTV, hDTV, hβ0, hβ1, hζa, hζp, hζb⟩, hbd⟩

/-- Prescribed decay bound `ρ` for infinite block `p` given `lt`-earlier choices `prev`. -/
noncomputable def wfBlockRho (lt : ℕ → ℕ → Prop) (κ : ℕ → Bool) (p : ℕ)
    (prev : ∀ i, lt i p → DualBlockChoice) (e : ℕ) : ℝ := by
  classical
  exact min (((4 : ℝ)⁻¹) ^ ((p + 1) * e))
    (1 + ∑ i ∈ (Finset.range (max p e)).filter (fun i => lt i p ∧ κ i = true),
      max 0 (if hi : lt i p then ((prev i hi).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0))⁻¹

theorem wfBlockRho_pos (lt : ℕ → ℕ → Prop) (κ : ℕ → Bool) (p : ℕ)
    (prev : ∀ i, lt i p → DualBlockChoice) (e : ℕ) : 0 < wfBlockRho lt κ p prev e := by
  classical
  exact lt_min (by positivity) (inv_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => le_max_left _ _)))

/-- One-step selector for infinite blocks along `lt`. -/
noncomputable def chooseDualBlock (hDualSup : stmt_tv_dual_supply) (lt : ℕ → ℕ → Prop)
    (κ : ℕ → Bool) (p : ℕ) (prev : ∀ i, lt i p → DualBlockChoice) : DualBlockChoice :=
  if κ p = true then
    Classical.choose (exists_dualBlock hDualSup (wfBlockRho lt κ p prev) (wfBlockRho_pos lt κ p prev))
  else dummyDualBlock

theorem chooseDualBlock_spec (hDualSup : stmt_tv_dual_supply) (lt : ℕ → ℕ → Prop)
    (κ : ℕ → Bool) (p : ℕ) (prev : ∀ i, lt i p → DualBlockChoice) (hκ : κ p = true) :
    let b := chooseDualBlock hDualSup lt κ p prev
    DualBlockGood b ∧ ∀ e, 1 ≤ e → ‖((b.β : ℂ) • b.B) ^ e‖ ≤ wfBlockRho lt κ p prev e := by
  have heq : chooseDualBlock hDualSup lt κ p prev =
      Classical.choose (exists_dualBlock hDualSup (wfBlockRho lt κ p prev)
        (wfBlockRho_pos lt κ p prev)) := by
    unfold chooseDualBlock; rw [ite_eq_left hκ]
  rw [heq]
  exact Classical.choose_spec (exists_dualBlock hDualSup (wfBlockRho lt κ p prev)
    (wfBlockRho_pos lt κ p prev))

/-- Infinite block choices built by well-founded recursion along `woOfOrd ord hwf`. -/
noncomputable def dualBlockSeq (hDualSup : stmt_tv_dual_supply) (ord : PartialOrder ℕ)
    (hwf : WellFounded ord.lt) (κ : ℕ → Bool) : ℕ → DualBlockChoice :=
  WellFounded.fix (woOfOrd_wf ord hwf) (chooseDualBlock hDualSup (woOfOrd ord hwf).lt κ)

theorem dualBlockSeq_spec (hDualSup : stmt_tv_dual_supply) (ord : PartialOrder ℕ)
    (hwf : WellFounded ord.lt) (κ : ℕ → Bool) :
    ∀ p, κ p = true →
      let b := dualBlockSeq hDualSup ord hwf κ p
      DualBlockGood b ∧
      ∀ e, 1 ≤ e →
        ‖((b.β : ℂ) • b.B) ^ e‖ ≤ ((4 : ℝ)⁻¹) ^ ((p + 1) * e) ∧
        ∀ i, (woOfOrd ord hwf).lt i p → κ i = true → (if i < p then 1 else i + 1) ≤ e →
          ‖((b.β : ℂ) • b.B) ^ e‖ ≤ (dualBlockSeq hDualSup ord hwf κ i).ζ (4 * (p + 1) ^ 2 * e) := by
  classical
  intro p
  induction p using (woOfOrd_wf ord hwf).induction with
  | h p ih =>
    intro hκ
    set prev : ∀ i, (woOfOrd ord hwf).lt i p → DualBlockChoice :=
      fun i _ => dualBlockSeq hDualSup ord hwf κ i
    have hfix : dualBlockSeq hDualSup ord hwf κ p =
        chooseDualBlock hDualSup (woOfOrd ord hwf).lt κ p prev :=
      WellFounded.fix_eq (woOfOrd_wf ord hwf) (chooseDualBlock hDualSup (woOfOrd ord hwf).lt κ) p
    rw [hfix]
    obtain ⟨hgood, hbd_all⟩ := chooseDualBlock_spec hDualSup (woOfOrd ord hwf).lt κ p prev hκ
    refine ⟨hgood, fun e he => ?_⟩
    have hbd := hbd_all e he
    refine ⟨hbd.trans (min_le_left _ _), fun i hi hκi he_cond => ?_⟩
    have hi_lt : i < max p e := by
      by_cases hlt : i < p
      · exact Nat.lt_of_lt_of_le hlt (Nat.le_max_left p e)
      · rw [ite_eq_right hlt] at he_cond
        exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le he_cond) (Nat.le_max_right p e)
    have himem : i ∈ (Finset.range (max p e)).filter
        (fun j => (woOfOrd ord hwf).lt j p ∧ κ j = true) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hi_lt, hi, hκi⟩
    have hζi_pos : 0 < (dualBlockSeq hDualSup ord hwf κ i).ζ (4 * (p + 1) ^ 2 * e) :=
      (ih i hi hκi).1.2.2.2.2.2.2.2.2.2.1 _
    have hle_sum : ((dualBlockSeq hDualSup ord hwf κ i).ζ (4 * (p + 1) ^ 2 * e))⁻¹ ≤
        1 + ∑ j ∈ (Finset.range (max p e)).filter
              (fun j => (woOfOrd ord hwf).lt j p ∧ κ j = true),
          max 0 (if hj : (woOfOrd ord hwf).lt j p then
            ((prev j hj).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0) := by
      have hsingle := Finset.single_le_sum
        (f := fun j => max 0 (if hj : (woOfOrd ord hwf).lt j p then
          ((prev j hj).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0))
        (fun _ _ => le_max_left _ _) himem
      rw [dite_eq_left hi] at hsingle
      linarith [le_max_right (0 : ℝ) (((dualBlockSeq hDualSup ord hwf κ i).ζ (4 * (p + 1) ^ 2 * e))⁻¹)]
    have hinv_le : (1 + ∑ j ∈ (Finset.range (max p e)).filter
            (fun j => (woOfOrd ord hwf).lt j p ∧ κ j = true),
          max 0 (if hj : (woOfOrd ord hwf).lt j p then
            ((prev j hj).ζ (4 * (p + 1) ^ 2 * e))⁻¹ else 0))⁻¹ ≤
        (dualBlockSeq hDualSup ord hwf κ i).ζ (4 * (p + 1) ^ 2 * e) := by
      have h := inv_anti₀ (inv_pos.2 hζi_pos) hle_sum
      rwa [inv_inv] at h
    exact hbd.trans ((min_le_right _ _).trans hinv_le)

/-- Helper: finite weight `w_p ∈ (0, 1]` satisfying `w_p ≤ ζ_i (4 (p + 1))` for `i < p`, `lt i p`. -/
noncomputable def wfWeight (lt : ℕ → ℕ → Prop) (κ : ℕ → Bool) (blk : ℕ → DualBlockChoice)
    (p : ℕ) : ℝ := by
  classical
  exact (1 + ∑ i ∈ (Finset.range p).filter (fun i => lt i p ∧ κ i = true),
    max 0 ((blk i).ζ (4 * (p + 1)))⁻¹)⁻¹

theorem wfWeight_pos (lt : ℕ → ℕ → Prop) (κ : ℕ → Bool) (blk : ℕ → DualBlockChoice) (p : ℕ) :
    0 < wfWeight lt κ blk p := by
  classical
  exact inv_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => le_max_left _ _))

theorem wfWeight_le_one (lt : ℕ → ℕ → Prop) (κ : ℕ → Bool) (blk : ℕ → DualBlockChoice) (p : ℕ) :
    wfWeight lt κ blk p ≤ 1 := by
  classical
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => le_max_left _ _))

theorem wfWeight_le_zeta (lt : ℕ → ℕ → Prop) (κ : ℕ → Bool) (blk : ℕ → DualBlockChoice)
    {i p : ℕ} (hi_lt : i < p) (hi_wo : lt i p) (hκi : κ i = true)
    (hζpos : 0 < (blk i).ζ (4 * (p + 1))) :
    wfWeight lt κ blk p ≤ (blk i).ζ (4 * (p + 1)) := by
  classical
  have himem : i ∈ (Finset.range p).filter (fun j => lt j p ∧ κ j = true) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hi_lt, hi_wo, hκi⟩
  have hle : ((blk i).ζ (4 * (p + 1)))⁻¹ ≤
      1 + ∑ j ∈ (Finset.range p).filter (fun j => lt j p ∧ κ j = true),
        max 0 ((blk j).ζ (4 * (p + 1)))⁻¹ := by
    have hs := Finset.single_le_sum (f := fun j => max 0 ((blk j).ζ (4 * (p + 1)))⁻¹)
      (fun _ _ => le_max_left _ _) himem
    linarith [le_max_right (0 : ℝ) ((blk i).ζ (4 * (p + 1)))⁻¹]
  have h := inv_anti₀ (inv_pos.2 hζpos) hle
  rwa [inv_inv] at h

/-- Coupling constructor for Theorem 11.7 given `W` on `ℓ²(Ξ)` and infinite blocks `blk`. -/
noncomputable def wfThmFCoup (ord : PartialOrder ℕ) (hwf : WellFounded ord.lt) (κ : ℕ → Bool)
    (blk : ℕ → DualBlockChoice)
    (W : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2 →L[ℂ]
      lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2)
    (q p : ℕ) : BlockSp (κ p) →L[ℂ] BlockSp (κ q) := by
  classical
  let wlt := (woOfOrd ord hwf).lt
  let needsXi : ℕ → Prop := fun p =>
    ¬ ∀ r, κ r = false → ord.lt r p → ∃ s, ord.lt s p ∧ κ s = true ∧ ord.le r s
  let epsInf : ℕ → ℕ → ℝ := fun q p =>
    ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * wfWeight wlt κ blk p / (1 + ‖(blk q).u‖)
  let epsXi : ℕ → ℕ → ℝ := fun q p =>
    ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * wfWeight wlt κ blk p / (1 + ‖(blk p).v‖)
  let e0 : ell2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  exact if hlt : ord.lt q p then
    if hq : κ q = false then
      if hp : κ p = false then
        (W (eAlpha ⟨p, hp⟩) ⟨q, hq⟩) •
          ((toComplex hq).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            (toComplex hp).toContinuousLinearEquiv.toContinuousLinearMap)
      else
        if needsXi p then
          (epsXi q p : ℂ) •
            ((toComplex hq).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
              innerSL ℂ (blk p).v ∘L
                (toEll2 (Bool.eq_true_of_not_eq_false hp)).toContinuousLinearEquiv.toContinuousLinearMap)
        else 0
    else
      if hp : κ p = false then
        if ∀ q', κ q' = false → ord.lt q' p → ¬ ord.le q q' then
          (epsInf q p : ℂ) •
            ((toEll2 (Bool.eq_true_of_not_eq_false hq)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
              ContinuousLinearMap.toSpanSingleton ℂ (blk q).u ∘L
                (toComplex hp).toContinuousLinearEquiv.toContinuousLinearMap)
        else 0
      else
        (epsInf q p : ℂ) •
          ((toEll2 (Bool.eq_true_of_not_eq_false hq)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
            (innerSL ℂ e0).smulRight (blk q).u ∘L
              (toEll2 (Bool.eq_true_of_not_eq_false hp)).toContinuousLinearEquiv.toContinuousLinearMap)
  else 0

theorem norm_wfThmFCoup_le (ord : PartialOrder ℕ) (hwf : WellFounded ord.lt) (κ : ℕ → Bool)
    (blk : ℕ → DualBlockChoice)
    (W : lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2 →L[ℂ]
      lp (fun _ : {q : ℕ // κ q = false} => ℂ) 2)
    (hW_entry : ∀ (q p : ℕ) (hq : κ q = false) (hp : κ p = false), ord.lt q p →
      ‖W (eAlpha ⟨p, hp⟩) ⟨q, hq⟩‖ ≤
        ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p)
    (q p : ℕ) (hlt : ord.lt q p) :
    ‖wfThmFCoup ord hwf κ blk W q p‖ ≤
      ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * wfWeight (woOfOrd ord hwf).lt κ blk p := by
  classical
  set wlt := (woOfOrd ord hwf).lt
  set base : ℝ := ((4 : ℝ)⁻¹) ^ (p + 1) * ((2 : ℝ)⁻¹) ^ (q + 1) * wfWeight wlt κ blk p
  have hbase0 : 0 ≤ base := mul_nonneg (by positivity) (wfWeight_pos wlt κ blk p).le
  unfold wfThmFCoup; dsimp only; rw [dite_eq_left hlt]
  by_cases hq : κ q = false
  · rw [dite_eq_left hq]
    by_cases hp : κ p = false
    · rw [dite_eq_left hp]
      refine ContinuousLinearMap.opNorm_le_bound _ hbase0 fun x => ?_
      rw [smul_apply, norm_smul, ContinuousLinearMap.comp_apply]
      change ‖W (eAlpha ⟨p, hp⟩) ⟨q, hq⟩‖ * ‖(toComplex hq).symm (toComplex hp x)‖ ≤ base * ‖x‖
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hW_entry q p hq hp hlt) (norm_nonneg x)
    · rw [dite_eq_right hp]
      by_cases hnx : ¬ ∀ r, κ r = false → ord.lt r p → ∃ s, ord.lt s p ∧ κ s = true ∧ ord.le r s
      · rw [ite_eq_left hnx]
        refine ContinuousLinearMap.opNorm_le_bound _ hbase0 fun x => ?_
        rw [smul_apply, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hbase0 (by positivity)),
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        change (base / (1 + ‖(blk p).v‖)) *
            ‖(toComplex hq).symm (⟪(blk p).v, toEll2 (Bool.eq_true_of_not_eq_false hp) x⟫_ℂ)‖ ≤ _
        rw [LinearIsometryEquiv.norm_map]
        have h1 : ‖⟪(blk p).v, toEll2 (Bool.eq_true_of_not_eq_false hp) x⟫_ℂ‖ ≤
            ‖(blk p).v‖ * ‖x‖ := by
          rw [← (toEll2 (Bool.eq_true_of_not_eq_false hp)).norm_map]; exact norm_inner_le_norm _ _
        calc (base / (1 + ‖(blk p).v‖)) * ‖⟪(blk p).v, toEll2 _ x⟫_ℂ‖
            ≤ (base / (1 + ‖(blk p).v‖)) * (‖(blk p).v‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg hbase0 (by positivity))
          _ = base * (‖(blk p).v‖ / (1 + ‖(blk p).v‖)) * ‖x‖ := by ring
          _ ≤ base * 1 * ‖x‖ := by gcongr; rw [div_le_one (by positivity)]; linarith
          _ = base * ‖x‖ := by ring
      · rw [ite_eq_right hnx, norm_zero]; exact hbase0
  · rw [dite_eq_right hq]
    by_cases hp : κ p = false
    · rw [dite_eq_left hp]
      by_cases hNq : ∀ q', κ q' = false → ord.lt q' p → ¬ ord.le q q'
      · rw [ite_eq_left hNq]
        refine ContinuousLinearMap.opNorm_le_bound _ hbase0 fun x => ?_
        rw [smul_apply, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hbase0 (by positivity)),
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        change (base / (1 + ‖(blk q).u‖)) *
            ‖(toEll2 (Bool.eq_true_of_not_eq_false hq)).symm ((toComplex hp x) • (blk q).u)‖ ≤ _
        rw [LinearIsometryEquiv.norm_map, norm_smul, LinearIsometryEquiv.norm_map]
        calc (base / (1 + ‖(blk q).u‖)) * (‖x‖ * ‖(blk q).u‖)
            = base * (‖(blk q).u‖ / (1 + ‖(blk q).u‖)) * ‖x‖ := by ring
          _ ≤ base * 1 * ‖x‖ := by gcongr; rw [div_le_one (by positivity)]; linarith
          _ = base * ‖x‖ := by ring
      · rw [ite_eq_right hNq, norm_zero]; exact hbase0
    · rw [dite_eq_right hp]
      refine ContinuousLinearMap.opNorm_le_bound _ hbase0 fun x => ?_
      rw [smul_apply, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hbase0 (by positivity)),
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change (base / (1 + ‖(blk q).u‖)) *
          ‖(toEll2 (Bool.eq_true_of_not_eq_false hq)).symm
            (⟪(lp.single 2 (0 : ℕ) (1 : ℂ) : ell2),
              toEll2 (Bool.eq_true_of_not_eq_false hp) x⟫_ℂ • (blk q).u)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map, norm_smul]
      have he0 : ‖(lp.single 2 (0 : ℕ) (1 : ℂ) : ell2)‖ = 1 := by simp [lp.norm_single]
      have h1 : ‖⟪(lp.single 2 (0 : ℕ) (1 : ℂ) : ell2),
          toEll2 (Bool.eq_true_of_not_eq_false hp) x⟫_ℂ‖ ≤ ‖x‖ := by
        have := norm_inner_le_norm (𝕜 := ℂ) (lp.single 2 (0 : ℕ) (1 : ℂ) : ell2)
          (toEll2 (Bool.eq_true_of_not_eq_false hp) x)
        rw [he0, one_mul, LinearIsometryEquiv.norm_map] at this; exact this
      calc (base / (1 + ‖(blk q).u‖)) *
              (‖⟪(lp.single 2 (0 : ℕ) (1 : ℂ) : ell2), toEll2 _ x⟫_ℂ‖ * ‖(blk q).u‖)
          ≤ (base / (1 + ‖(blk q).u‖)) * (‖x‖ * ‖(blk q).u‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
              (div_nonneg hbase0 (by positivity))
        _ = base * (‖(blk q).u‖ / (1 + ‖(blk q).u‖)) * ‖x‖ := by ring
        _ ≤ base * 1 * ‖x‖ := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = base * ‖x‖ := by ring

/-- Bundled construction data for Theorem 11.7 when `Ξ = {q | κ q = false}` is an infinite chain. -/
structure WFThmFGood (d : WFBaseData) (hB : ∀ p, ‖d.diag p‖ ≤ 1) where
  goodBase : d.GoodBase
  hchain : ∀ a b, d.κ a = false → d.κ b = false → d.ord.le a b ∨ d.ord.le b a
  vInf : ℕ → ell2
  φ : ℕ → ℕ → ℕ → ell2
  hDualTV : ∀ p, d.κ p = true → DualTVProps (d.B p) (vInf p) (d.m p) (φ p)
  hZeta : ∀ i, d.κ i = true → ∀ s,
    d.ζ i s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((d.β i : ℂ) • d.B i) ^ s‖ ∧
    ∀ M : ℝ, (M = 0 ∨ ∃ n, 2 ≤ n ∧ d.m i n ≤ s + 2 ∧ M = ‖d.ψ i n 1‖) →
      d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * s + 3) * (1 + M) *
        2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1
  W : lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 →L[ℂ]
      lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2
  hW1 : ∀ γ γ' : {q : ℕ // d.κ q = false}, ¬ d.ord.lt γ'.1 γ.1 → W (eAlpha γ) γ' = 0
  hW2 : Lat W = {M | ∃ I : Set {q : ℕ // d.κ q = false},
    (∀ a b, b ∈ I → d.ord.lt a.1 b.1 → a ∈ I) ∧ M = ell2Sub I}
  hW_conj : ∀ y : lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2,
    xiToLp d.κ (d.op hB (lpToXi d.κ y)) = W y
  hW_int_norm : ∀ (Y : Set {q : ℕ // d.κ q = false}),
    (∀ a b c, a ∈ Y → c ∈ Y → d.ord.le a.1 b.1 → d.ord.le b.1 c.1 → b ∈ Y) →
    ∀ b, 1 ≤ b → ‖(ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) ^ b‖ ≤ ‖W ^ b‖
  hW_decay_R : ∀ i, d.κ i = true → ∀ b, i + 1 ≤ b →
    ‖W ^ b‖ ≤ ((2 : ℝ)⁻¹) ^ b * ‖((d.β i : ℂ) • d.B i) ^ b‖ ∧
    ‖W ^ b‖ * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * b + 2) ≤ ((2 : ℝ)⁻¹) ^ b
  hW_decay_Aprime : ∀ i, d.κ i = true →
    Tendsto (fun n => ∑' a : ℕ, if d.m i n ≤ a + 2 then
      ratioConst ((d.β i : ℂ) • d.B i) (d.m i) (a + 1) * ‖φ i n 1‖ * ‖W ^ a‖ else 0)
      atTop (𝓝 0)
  hInf_inf_ne : ∀ q p, d.ord.lt q p → d.κ q = true → d.κ p = true → d.coup q p ≠ 0
  hInf_xi_rankOne : ∀ p (hp : d.κ p = true), ∃ c_vec : CountSp d.κ,
    (∀ q, d.κ q = true → c_vec q = 0) ∧
    (∀ q, ¬ d.ord.lt q p → c_vec q = 0) ∧
    (∀ (h : ell2), lpProjOn d.κ {q | d.κ q = false}
      (d.op hB (lpIncl d.κ p ((toEll2 hp).symm h))) = ⟪vInf p, h⟫_ℂ • c_vec) ∧
    ((∀ q, d.κ q = false → d.ord.lt q p → ∃ r, d.ord.lt r p ∧ d.κ r = true ∧ d.ord.le q r) ∨
      ∀ q, d.κ q = false → d.ord.lt q p → c_vec q ≠ 0)
  hXi_inf_Nq : ∀ q p, d.ord.lt q p → d.κ q = true → d.κ p = false →
    (∀ q', d.κ q' = false → d.ord.lt q' p → ¬ d.ord.le q q') → d.coup q p ≠ 0
  hXi_inf_disj : ∀ q p, d.ord.lt q p → d.κ q = true → d.κ p = false →
    d.coup q p ≠ 0 → ∀ q', d.κ q' = false → d.ord.lt q' p → ¬ d.ord.le q q'

end BlockSelection

end WFThmFProof

end ISP
