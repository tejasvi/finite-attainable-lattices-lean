import ISP.RunElemB

/-!
# Upper triangular operators with the entries `α_r c_{rq} β_q`

This file and `ISP/RunSinB.lean` extend `ISP/RunElemA.lean` and `ISP/RunElemB.lean`, where the kernel `c` is `1`. Let
`Ξ` be a chain and let `c_{rq}`, `r, q ∈ Ξ`, be real numbers with `|c_{rq}| ≤ 1`, and `c_{rq} > 0` for `r < q` (`Ker`).

* `kop c α β`: the operator `(T x)_r = α_r ∑_{q > r} c_{rq} conj(β_q) x_q` on `ℓ²(Ξ)`, with norm at most `‖α‖ ‖β‖`.
* `reach`: let `s` be nonzero exactly on a finite set `F`, and `T = kop c s s`. If `x` is supported in `F`, `x_t ≠ 0`
  and `r < t`, `r ∈ F`, then `e_r = p(T) x` for a polynomial `p` with `p(0) = 0`. The proof is that of `RunElem.reach`;
  it uses only that the entries above the diagonal are not `0` on `F`.
* `pow_eq_zero`: `T ^ n = 0` if `F` has at most `n` elements, `n ≥ 1`.
* `comp_pow`: if `W` maps `ℓ²(D)` into itself for every down-set `D`, then `(P_Y W P_Y)^n = P_Y W^n P_Y` for every
  convex set `Y` and `n ≥ 1`.
-/

set_option linter.unusedSectionVars false

namespace ISP.RunSin

open RunElem WFThmFProof RunBlockElemProof Polynomial
open scoped InnerProductSpace

variable {Ξ : Type} [LinearOrder Ξ]

/-- Real numbers `c_{rq}` with `|c_{rq}| ≤ 1`, and `c_{rq} > 0` for `r < q`. The values for `q ≤ r` are not used. -/
structure Ker (Ξ : Type) [LinearOrder Ξ] where
  c : Ξ → Ξ → ℝ
  abs_le : ∀ r q, |c r q| ≤ 1
  pos : ∀ r q, r < q → 0 < c r q

section Kop

variable (k : Ker Ξ)

open Classical in
theorem row_bound (r : Ξ) (β : E Ξ) (q : Ξ) : ‖(if r < q then ((k.c r q : ℝ) : ℂ) * β q else 0)‖ ^ 2 ≤ ‖β q‖ ^ 2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  split_ifs
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_left (norm_nonneg _) (k.abs_le r q)
  · rw [norm_zero]
    exact norm_nonneg _

open Classical in
/-- The vector `(c_{rq} β_q)_{q > r}`. -/
noncomputable def row (r : Ξ) (β : E Ξ) : E Ξ :=
  ⟨fun q => if r < q then ((k.c r q : ℝ) : ℂ) * β q else 0, memℓp_of_summable_norm_sq
    (Summable.of_nonneg_of_le (fun _ => by positivity) (row_bound k r β) (lp_summable_norm_sq β))⟩

theorem row_lt {r q : Ξ} {β : E Ξ} (h : r < q) : row k r β q = ((k.c r q : ℝ) : ℂ) * β q := by
  classical
  exact ite_eq_left h

theorem row_not {r q : Ξ} {β : E Ξ} (h : ¬ r < q) : row k r β q = 0 := by
  classical
  exact ite_eq_right h

theorem norm_row_le (r : Ξ) (β : E Ξ) : ‖row k r β‖ ≤ ‖β‖ := by
  classical
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
  exact (lp_summable_norm_sq _).tsum_le_tsum (row_bound k r β) (lp_summable_norm_sq β)

theorem row_sub (r : Ξ) (a b : E Ξ) : row k r (a - b) = row k r a - row k r b := lp.ext (funext fun q => by
  change row k r (a - b) q = row k r a q - row k r b q
  by_cases h : r < q
  · rw [row_lt k h, row_lt k h, row_lt k h, ← mul_sub]
    rfl
  · rw [row_not k h, row_not k h, row_not k h, sub_zero])

theorem kop_bound (α β x : E Ξ) (r : Ξ) : ‖α r * ⟪row k r β, x⟫_ℂ‖ ^ 2 ≤ (‖β‖ * ‖x‖) ^ 2 * ‖α r‖ ^ 2 := by
  rw [norm_mul, mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_row_le k _ _) (norm_nonneg _))

theorem kop_summable (α β x : E Ξ) : Summable fun r => ‖α r * ⟪row k r β, x⟫_ℂ‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (kop_bound k α β x) ((lp_summable_norm_sq α).mul_left _)

/-- The operator with the entries `α_r c_{rq} conj(β_q)` for `r < q`, and `0` otherwise. -/
noncomputable def kop (α β : E Ξ) : E Ξ →L[ℂ] E Ξ :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun r => α r * ⟪row k r β, x⟫_ℂ, memℓp_of_summable_norm_sq (kop_summable k α β x)⟩
      map_add' := fun x y => lp.ext (funext fun r => by
        change α r * ⟪_, x + y⟫_ℂ = α r * ⟪_, x⟫_ℂ + α r * ⟪_, y⟫_ℂ
        rw [inner_add_right, mul_add])
      map_smul' := fun c x => lp.ext (funext fun r => by
        change α r * ⟪_, c • x⟫_ℂ = c * (α r * ⟪_, x⟫_ℂ)
        rw [inner_smul_right]
        ring) }
    (‖α‖ * ‖β‖) fun x => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [lp_norm_sq_eq_tsum]
      refine ((kop_summable k α β x).tsum_le_tsum (kop_bound k α β x) ((lp_summable_norm_sq α).mul_left _)).trans ?_
      rw [tsum_mul_left, ← lp_norm_sq_eq_tsum]
      exact le_of_eq (by ring)

theorem kop_apply (α β x : E Ξ) (r : Ξ) : kop k α β x r = α r * ⟪row k r β, x⟫_ℂ := rfl

theorem norm_kop_le (α β : E Ξ) : ‖kop k α β‖ ≤ ‖α‖ * ‖β‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_kop_sub_le (a b : E Ξ) : ‖kop k a a - kop k b b‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have h1 : kop k a a - kop k b b = kop k a (a - b) + kop k (a - b) b := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun r => ?_)
    change kop k a a x r - kop k b b x r = kop k a (a - b) x r + kop k (a - b) b x r
    rw [kop_apply, kop_apply, kop_apply, kop_apply, row_sub, inner_sub_left]
    change _ = _ + (a r - b r) * _
    ring
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add (norm_kop_le k _ _) (norm_kop_le k _ _)).trans (le_of_eq (by ring)))

/-- The operator on finitely many points is nilpotent. -/
theorem pow_eq_zero {F : Finset Ξ} {s : E Ξ} (hs0 : ∀ q ∉ F, s q = 0) {n : ℕ} (hn : 1 ≤ n) (hF : F.card ≤ n) :
    kop k s s ^ n = 0 := by
  classical
  have h1 : ∀ (j : ℕ) (x : E Ξ), ∀ r ∈ F, (F.filter (r < ·)).card < j → (kop k s s ^ j) x r = 0 := fun j => by
    induction j with
    | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ j ih =>
      intro x r hr hcard
      rw [pow_succ']
      change kop k s s ((kop k s s ^ j) x) r = 0
      rw [kop_apply, inner_zero, mul_zero]
      intro q
      by_cases hrq : r < q
      · by_cases hq : q ∈ F
        · refine Or.inr (ih x q hq (lt_of_lt_of_le (Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset fun p hp => ?_).2 ⟨q, ?_, ?_⟩)) (Nat.lt_succ_iff.1 hcard)))
          · have := Finset.mem_filter.1 hp
            exact Finset.mem_filter.2 ⟨this.1, hrq.trans this.2⟩
          · exact Finset.mem_filter.2 ⟨hq, hrq⟩
          · exact fun h => lt_irrefl q (Finset.mem_filter.1 h).2
        · left
          rw [row_lt k hrq, hs0 q hq, mul_zero]
      · exact Or.inl (row_not k hrq)
  refine ContinuousLinearMap.ext fun x => lp.ext (funext fun r => ?_)
  change (kop k s s ^ n) x r = 0
  by_cases hr : r ∈ F
  · refine h1 n x r hr (lt_of_lt_of_le (Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
      ⟨r, hr, fun h => lt_irrefl r (Finset.mem_filter.1 h).2⟩)) hF)
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ']
    change kop k s s ((kop k s s ^ j) x) r = 0
    rw [kop_apply, hs0 r hr, zero_mul]

end Kop

/-! ### Compressions to convex sets -/

/-- The powers of the compression to a convex set. -/
theorem comp_pow {W : E Ξ →L[ℂ] E Ξ} (hW : ∀ D : Set Ξ, IsLowerSet D → ell2Sub D ∈ Lat W) {Y : Set Ξ}
    (hY : ∀ a b c, a ∈ Y → c ∈ Y → a ≤ b → b ≤ c → b ∈ Y) {n : ℕ} (hn : 1 ≤ n) :
    (ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) ^ n = ell2ProjOn Y ∘L (W ^ n) ∘L ell2ProjOn Y := by
  -- the down-set generated by `Y`, and its part outside `Y`
  let D₂ : Set Ξ := {a | ∃ c ∈ Y, a ≤ c}
  let D₁ : Set Ξ := D₂ \ Y
  have hD₂ : IsLowerSet D₂ := fun a b hba ⟨c, hc, hac⟩ => ⟨c, hc, hba.trans hac⟩
  have hD₁ : IsLowerSet D₁ := fun a b hba ⟨h1, h2⟩ => ⟨hD₂ hba h1, fun hb => by
    obtain ⟨c, hc, hac⟩ := h1
    exact h2 (hY b a c hb hc hba hac)⟩
  have hYD : Y ⊆ D₂ := fun a ha => ⟨a, ha, le_rfl⟩
  have hpow : ∀ (j : ℕ) (x : E Ξ), (W ^ j) (ell2ProjOn Y x) ∈ ell2Sub D₂ := fun j x => by
    induction j with
    | zero => exact mem_ell2Sub_iff.2 fun q hq => proj_notMem fun h => hq (hYD h)
    | succ j ih =>
      rw [pow_succ']
      exact (hW D₂ hD₂).2 _ ih
  have key : ∀ (j : ℕ) (x : E Ξ), ((ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) ^ j) (ell2ProjOn Y x) =
      ell2ProjOn Y ((W ^ j) (ell2ProjOn Y x)) := fun j x => by
    induction j with
    | zero =>
      refine lp.ext (funext fun q => ?_)
      change ell2ProjOn Y x q = ell2ProjOn Y (ell2ProjOn Y x) q
      by_cases hq : q ∈ Y
      · rw [proj_mem (x := ell2ProjOn Y x) hq]
      · rw [proj_notMem hq, proj_notMem hq]
    | succ j ih =>
      rw [pow_succ', pow_succ']
      change ell2ProjOn Y (W (ell2ProjOn Y (((ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) ^ j) (ell2ProjOn Y x)))) =
        ell2ProjOn Y (W ((W ^ j) (ell2ProjOn Y x)))
      rw [ih]
      set z := (W ^ j) (ell2ProjOn Y x) with hz
      have h1 : z - ell2ProjOn Y (ell2ProjOn Y z) ∈ ell2Sub D₁ := mem_ell2Sub_iff.2 fun q hq => by
        change z q - ell2ProjOn Y (ell2ProjOn Y z) q = 0
        by_cases hqY : q ∈ Y
        · rw [proj_mem hqY, proj_mem hqY, sub_self]
        · rw [proj_notMem hqY, sub_zero]
          exact mem_ell2Sub_iff.1 (hpow j x) q fun h => hq ⟨h, hqY⟩
      have h2 := (hW D₁ hD₁).2 _ h1
      rw [map_sub] at h2
      refine lp.ext (funext fun q => ?_)
      by_cases hq : q ∈ Y
      · rw [proj_mem hq, proj_mem hq]
        exact (sub_eq_zero.1 (mem_ell2Sub_iff.1 h2 q fun h => h.2 hq)).symm
      · rw [proj_notMem hq, proj_notMem hq]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : (ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) (ell2ProjOn Y x) = (ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) x := by
    change ell2ProjOn Y (W (ell2ProjOn Y (ell2ProjOn Y x))) = ell2ProjOn Y (W (ell2ProjOn Y x))
    have h3 : ell2ProjOn Y (ell2ProjOn Y x) = ell2ProjOn Y x := (key 0 x).symm
    rw [h3]
  have h2 := key (j + 1) x
  rw [pow_succ] at h2 ⊢
  change ((ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) ^ j) ((ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) (ell2ProjOn Y x)) = _ at h2
  rw [h1] at h2
  exact h2

/-! ### The finite part -/

section Reach

variable {F : Finset Ξ} {s : E Ξ} (k : Ker Ξ)
  (hs0 : ∀ q ∉ F, s q = 0) (hs : ∀ q ∈ F, s q ≠ 0)
include hs0 hs

theorem reach_top (n : ℕ) : ∀ (t : Ξ) (x : E Ξ), (F.filter (· < t)).card = n → (∀ q ∉ F, x q = 0) → t ∈ F → x t ≠ 0 →
    (∀ q, t < q → x q = 0) → ∀ r ∈ F, r < t → eAlpha r ∈ cyc (kop k s s) x := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t x hn hxF htF hxt hx r hr hrt
    have hne : (F.filter (· < t)).Nonempty := ⟨r, Finset.mem_filter.2 ⟨hr, hrt⟩⟩
    -- the predecessor of `t` in `F`
    set t' := (F.filter (· < t)).max' hne with ht'
    obtain ⟨ht'F, ht't⟩ := Finset.mem_filter.1 ((F.filter (· < t)).max'_mem hne)
    have hmax : ∀ q ∈ F, q < t → q ≤ t' := fun q hq hqt => Finset.le_max' _ q (Finset.mem_filter.2 ⟨hq, hqt⟩)
    set y := kop k s s x with hy
    have hyF : ∀ q ∉ F, y q = 0 := fun q hq => by rw [hy, kop_apply, hs0 q hq, zero_mul]
    have hyt : ∀ q, t' < q → y q = 0 := fun q hq => by
      by_cases hqF : q ∈ F
      · have h1 : t ≤ q := not_lt.1 fun h => not_lt.2 (hmax q hqF h) hq
        rw [hy, kop_apply, inner_zero, mul_zero]
        intro p
        by_cases hp : q < p
        · exact Or.inr (hx p (lt_of_le_of_lt h1 hp))
        · exact Or.inl (row_not k hp)
      · exact hyF q hqF
    have hyt' : y t' ≠ 0 := by
      rw [hy, kop_apply, inner_single (t := t)]
      · refine mul_ne_zero (hs t' ht'F) ?_
        rw [row_lt k ht't]
        exact fun h => (mul_ne_zero hxt ((map_ne_zero (starRingEnd ℂ)).2
          (mul_ne_zero (Complex.ofReal_ne_zero.2 (k.pos _ _ ht't).ne') (hs t htF)))) (by
          rw [RCLike.inner_apply] at h
          exact h)
      · intro q hq
        by_cases h1 : t' < q
        · rcases lt_or_gt_of_ne hq with h2 | h2
          · left
            rw [row_lt k h1, hs0 q fun h => not_lt.2 (hmax q h h2) h1, mul_zero]
          · exact Or.inr (hx q h2)
        · exact Or.inl (row_not k h1)
    have hcard : (F.filter (· < t')).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2 ⟨t', ?_, ?_⟩)
      · have := Finset.mem_filter.1 hq
        exact Finset.mem_filter.2 ⟨this.1, this.2.trans ht't⟩
      · exact Finset.mem_filter.2 ⟨ht'F, ht't⟩
      · exact fun h => lt_irrefl t' (Finset.mem_filter.1 h).2
    have hlow : ∀ q ∈ F, q < t' → eAlpha q ∈ cyc (kop k s s) x := fun q hq hqt =>
      cyc_le _ x (ih _ hcard t' y rfl hyF ht'F hyt' hyt q hq hqt)
    rcases lt_or_eq_of_le (hmax r hr hrt) with h1 | h1
    · exact hlow r hr h1
    · -- the predecessor itself
      rw [h1]
      have h2 : y = y t' • eAlpha t' + ∑ q ∈ F.filter (· < t'), y q • eAlpha q := by
        refine lp.ext (funext fun p => ?_)
        rw [← inner_single_left p y, ← inner_single_left p, inner_add_right, inner_sum, inner_smul_right]
        simp only [inner_smul_right, inner_single_left]
        by_cases hpF : p ∈ F.filter (· < t')
        · obtain ⟨-, hpt⟩ := Finset.mem_filter.1 hpF
          rw [Finset.sum_eq_single p (fun q _ hq => by rw [eAlpha_apply_ne hq.symm, mul_zero])
            (fun h => absurd hpF h), eAlpha_apply_self, eAlpha_apply_ne hpt.ne, mul_zero, zero_add, mul_one]
        · rw [Finset.sum_eq_zero fun q hq => by
            rw [eAlpha_apply_ne (fun h => hpF (by rw [h]; exact hq)), mul_zero], add_zero]
          rcases lt_trichotomy p t' with h | h | h
          · rw [eAlpha_apply_ne h.ne, mul_zero]
            exact hyF p fun h3 => hpF (Finset.mem_filter.2 ⟨h3, h⟩)
          · rw [h, eAlpha_apply_self, mul_one]
          · rw [eAlpha_apply_ne h.ne', mul_zero]
            exact hyt p h
      have h3 : y t' • eAlpha t' ∈ cyc (kop k s s) x := by
        rw [eq_sub_of_add_eq h2.symm]
        exact Submodule.sub_mem _ (self_mem_cyc _ x) (Submodule.sum_mem _ fun q hq =>
          Submodule.smul_mem _ _ (hlow q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2))
      have h4 := Submodule.smul_mem _ (y t')⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ hyt', one_smul] at h4

/-- **The finite part.** -/
theorem reach {x : E Ξ} (hxF : ∀ q ∉ F, x q = 0) {r t : Ξ} (hr : r ∈ F) (hxt : x t ≠ 0) (hrt : r < t) :
    eAlpha r ∈ cyc (kop k s s) x := by
  classical
  have hmem : ∀ q, x q ≠ 0 → q ∈ F.filter (fun q => x q ≠ 0) := fun q hq =>
    Finset.mem_filter.2 ⟨by_contra fun h => hq (hxF q h), hq⟩
  have hne : (F.filter fun q => x q ≠ 0).Nonempty := ⟨t, hmem t hxt⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ((F.filter fun q => x q ≠ 0).max'_mem hne)
  refine reach_top k hs0 hs _ _ x rfl hxF h1 h2 (fun q hq => ?_) r hr (hrt.trans_le (Finset.le_max' _ t (hmem t hxt)))
  by_contra h
  exact not_lt.2 (Finset.le_max' _ q (hmem q h)) hq

end Reach

end ISP.RunSin
