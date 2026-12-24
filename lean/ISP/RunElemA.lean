import ISP.Base41A
import ISP.RunBlockElem
import ISP.WFThmFRun

/-!
# Upper triangular operators with the entries `α_r β_q`, and their polynomials on a finite chain

Let `Ξ` be a chain, and let `α, β ∈ ℓ²(Ξ)`.
* `tri α β`: the operator `(T x)_r = α_r ∑_{q > r} conj(β_q) x_q`. Its norm is at most `‖α‖ ‖β‖` (`norm_tri_le`), and
  `tri a a - tri b b` is at most `‖a - b‖ (‖a‖ + ‖b‖)` in norm (`norm_tri_sub_le`).
* `cyc T x`: the vectors `p(T) x` for the polynomials `p` with `p(0) = 0`.
* `reach`: let `s` be nonzero exactly on a finite set `F`, and `T = tri s s`. If `x` is supported in `F`, `x_t ≠ 0` and
  `r < t`, `r ∈ F`, then `e_r ∈ cyc T x`. The proof is by induction on the number of elements of `F` below the largest
  element of the support of `x`.
* `cost p`: the number `∑ j |c_j|` for `p = ∑ c_j X^j`; `‖p(T) - p(S)‖ ≤ cost p ‖T - S‖` for contractions
  (`norm_aeval_sub_le`).
-/

namespace ISP.RunElem

open WFThmFProof RunBlockElemProof Polynomial
open scoped InnerProductSpace

variable {Ξ : Type}

/-- `ℓ²(Ξ)`. -/
abbrev E (Ξ : Type) : Type := lp (fun _ : Ξ => ℂ) 2

theorem inner_single {a x : E Ξ} {t : Ξ} (h : ∀ q, q ≠ t → a q = 0 ∨ x q = 0) : ⟪a, x⟫_ℂ = ⟪a t, x t⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_single t]
  intro q hq
  rcases h q hq with h1 | h1
  · rw [h1, inner_zero_left]
  · rw [h1, inner_zero_right]

theorem inner_zero {a x : E Ξ} (h : ∀ q, a q = 0 ∨ x q = 0) : ⟪a, x⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun q => ?_).trans tsum_zero
  rcases h q with h1 | h1
  · rw [h1, inner_zero_left]
  · rw [h1, inner_zero_right]

theorem proj_mem {Y : Set Ξ} {x : E Ξ} {q : Ξ} (h : q ∈ Y) : ell2ProjOn Y x q = x q := by
  classical
  rw [RunBlockElemProof.ell2ProjOn_apply]
  exact ite_eq_left h

theorem proj_notMem {Y : Set Ξ} {x : E Ξ} {q : Ξ} (h : q ∉ Y) : ell2ProjOn Y x q = 0 := by
  classical
  rw [RunBlockElemProof.ell2ProjOn_apply]
  exact ite_eq_right h

theorem norm_proj_le (Y : Set Ξ) (x : E Ξ) : ‖ell2ProjOn Y x‖ ≤ ‖x‖ := by
  have h := (ell2ProjOn Y).le_opNorm x
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (norm_ell2ProjOn_le Y))

section Tri

variable [LinearOrder Ξ]

theorem tri_bound (α β x : E Ξ) (r : Ξ) :
    ‖α r * ⟪ell2ProjOn (Set.Ioi r) β, x⟫_ℂ‖ ^ 2 ≤ (‖β‖ * ‖x‖) ^ 2 * ‖α r‖ ^ 2 := by
  rw [norm_mul, mul_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_proj_le _ _) (norm_nonneg _))

theorem tri_summable (α β x : E Ξ) : Summable fun r => ‖α r * ⟪ell2ProjOn (Set.Ioi r) β, x⟫_ℂ‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (tri_bound α β x) ((lp_summable_norm_sq α).mul_left _)

/-- The operator with the entries `α_r conj(β_q)` for `r < q`, and `0` otherwise. -/
noncomputable def tri (α β : E Ξ) : E Ξ →L[ℂ] E Ξ :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun r => α r * ⟪ell2ProjOn (Set.Ioi r) β, x⟫_ℂ, memℓp_of_summable_norm_sq (tri_summable α β x)⟩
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
      refine ((tri_summable α β x).tsum_le_tsum (tri_bound α β x) ((lp_summable_norm_sq α).mul_left _)).trans ?_
      rw [tsum_mul_left, ← lp_norm_sq_eq_tsum]
      exact le_of_eq (by ring)

theorem tri_apply (α β x : E Ξ) (r : Ξ) : tri α β x r = α r * ⟪ell2ProjOn (Set.Ioi r) β, x⟫_ℂ := rfl

theorem norm_tri_le (α β : E Ξ) : ‖tri α β‖ ≤ ‖α‖ * ‖β‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_tri_sub_le (a b : E Ξ) : ‖tri a a - tri b b‖ ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have h1 : tri a a - tri b b = tri a (a - b) + tri (a - b) b := by
    refine ContinuousLinearMap.ext fun x => lp.ext (funext fun r => ?_)
    change tri a a x r - tri b b x r = tri a (a - b) x r + tri (a - b) b x r
    rw [tri_apply, tri_apply, tri_apply, tri_apply, map_sub, inner_sub_left]
    change _ = _ + (a r - b r) * _
    ring
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add (norm_tri_le _ _) (norm_tri_le _ _)).trans (le_of_eq (by ring)))

end Tri

/-! ### Polynomials without constant term -/

/-- The vectors `p(T) x`, `p(0) = 0`. -/
noncomputable def cyc (T : E Ξ →L[ℂ] E Ξ) (x : E Ξ) : Submodule ℂ (E Ξ) where
  carrier := {y | ∃ q : ℂ[X], aeval T (X * q) x = y}
  add_mem' := by
    rintro _ _ ⟨q, rfl⟩ ⟨q', rfl⟩
    exact ⟨q + q', by rw [mul_add, map_add, add_apply]⟩
  zero_mem' := ⟨0, by rw [mul_zero, map_zero, zero_apply]⟩
  smul_mem' := by
    rintro c _ ⟨q, rfl⟩
    exact ⟨c • q, by rw [mul_smul_comm, map_smul, smul_apply]⟩

theorem self_mem_cyc (T : E Ξ →L[ℂ] E Ξ) (x : E Ξ) : T x ∈ cyc T x := ⟨1, by rw [mul_one, aeval_X]⟩

theorem cyc_le (T : E Ξ →L[ℂ] E Ξ) (x : E Ξ) : cyc T (T x) ≤ cyc T x := by
  rintro _ ⟨q, rfl⟩
  refine ⟨q * X, ?_⟩
  rw [← mul_assoc, map_mul, aeval_X]
  rfl

section Reach

variable [LinearOrder Ξ] {F : Finset Ξ} {s : E Ξ} (hs0 : ∀ q ∉ F, s q = 0) (hs : ∀ q ∈ F, s q ≠ 0)
include hs0 hs

theorem reach_top (n : ℕ) : ∀ (t : Ξ) (x : E Ξ), (F.filter (· < t)).card = n → (∀ q ∉ F, x q = 0) → t ∈ F → x t ≠ 0 →
    (∀ q, t < q → x q = 0) → ∀ r ∈ F, r < t → eAlpha r ∈ cyc (tri s s) x := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t x hn hxF htF hxt hx r hr hrt
    have hne : (F.filter (· < t)).Nonempty := ⟨r, Finset.mem_filter.2 ⟨hr, hrt⟩⟩
    -- the predecessor of `t` in `F`
    set t' := (F.filter (· < t)).max' hne with ht'
    obtain ⟨ht'F, ht't⟩ := Finset.mem_filter.1 ((F.filter (· < t)).max'_mem hne)
    have hmax : ∀ q ∈ F, q < t → q ≤ t' := fun q hq hqt => Finset.le_max' _ q (Finset.mem_filter.2 ⟨hq, hqt⟩)
    set y := tri s s x with hy
    have hyF : ∀ q ∉ F, y q = 0 := fun q hq => by rw [hy, tri_apply, hs0 q hq, zero_mul]
    have hyt : ∀ q, t' < q → y q = 0 := fun q hq => by
      by_cases hqF : q ∈ F
      · have h1 : t ≤ q := not_lt.1 fun h => not_lt.2 (hmax q hqF h) hq
        rw [hy, tri_apply, inner_zero, mul_zero]
        intro p
        by_cases hp : q < p
        · exact Or.inr (hx p (lt_of_le_of_lt h1 hp))
        · exact Or.inl (proj_notMem hp)
      · exact hyF q hqF
    have hyt' : y t' ≠ 0 := by
      rw [hy, tri_apply, inner_single (t := t)]
      · refine mul_ne_zero (hs t' ht'F) ?_
        rw [proj_mem (Set.mem_Ioi.2 ht't)]
        exact fun h => (mul_ne_zero hxt ((map_ne_zero (starRingEnd ℂ)).2 (hs t htF))) (by
          rw [RCLike.inner_apply] at h
          exact h)
      · intro q hq
        by_cases h1 : t' < q
        · rcases lt_or_gt_of_ne hq with h2 | h2
          · left
            rw [proj_mem (Set.mem_Ioi.2 h1)]
            exact hs0 q fun h => not_lt.2 (hmax q h h2) h1
          · exact Or.inr (hx q h2)
        · exact Or.inl (proj_notMem h1)
    have hcard : (F.filter (· < t')).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2 ⟨t', ?_, ?_⟩)
      · have := Finset.mem_filter.1 hq
        exact Finset.mem_filter.2 ⟨this.1, this.2.trans ht't⟩
      · exact Finset.mem_filter.2 ⟨ht'F, ht't⟩
      · exact fun h => lt_irrefl t' (Finset.mem_filter.1 h).2
    have hlow : ∀ q ∈ F, q < t' → eAlpha q ∈ cyc (tri s s) x := fun q hq hqt =>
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
      have h3 : y t' • eAlpha t' ∈ cyc (tri s s) x := by
        rw [eq_sub_of_add_eq h2.symm]
        exact Submodule.sub_mem _ (self_mem_cyc _ x) (Submodule.sum_mem _ fun q hq =>
          Submodule.smul_mem _ _ (hlow q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2))
      have h4 := Submodule.smul_mem _ (y t')⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ hyt', one_smul] at h4

/-- **The finite part.** -/
theorem reach {x : E Ξ} (hxF : ∀ q ∉ F, x q = 0) {r t : Ξ} (hr : r ∈ F) (hxt : x t ≠ 0) (hrt : r < t) :
    eAlpha r ∈ cyc (tri s s) x := by
  classical
  have hmem : ∀ q, x q ≠ 0 → q ∈ F.filter (fun q => x q ≠ 0) := fun q hq =>
    Finset.mem_filter.2 ⟨by_contra fun h => hq (hxF q h), hq⟩
  have hne : (F.filter fun q => x q ≠ 0).Nonempty := ⟨t, hmem t hxt⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ((F.filter fun q => x q ≠ 0).max'_mem hne)
  refine reach_top hs0 hs _ _ x rfl hxF h1 h2 (fun q hq => ?_) r hr (hrt.trans_le (Finset.le_max' _ t (hmem t hxt)))
  by_contra h
  exact not_lt.2 (Finset.le_max' _ q (hmem q h)) hq

end Reach

/-! ### The cost of a polynomial -/

/-- `∑ j |c_j|` for `p = ∑ c_j X^j`. -/
noncomputable def cost (p : ℂ[X]) : ℝ := ∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖ * j

theorem cost_nonneg (p : ℂ[X]) : 0 ≤ cost p := Finset.sum_nonneg fun _ _ => by positivity

theorem norm_aeval_sub_le {T S : E Ξ →L[ℂ] E Ξ} (hT : ‖T‖ ≤ 1) (hS : ‖S‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval T p - aeval S p‖ ≤ cost p * ‖T - S‖ := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib, cost, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Base41.norm_pow_sub_pow_le hT hS j) (norm_nonneg _)

/-- An invariant subspace is invariant under polynomials. -/
theorem aeval_mem {T : E Ξ →L[ℂ] E Ξ} {M : Submodule ℂ (E Ξ)} (hM : ∀ x ∈ M, T x ∈ M) (p : ℂ[X]) {x : E Ξ}
    (hx : x ∈ M) : aeval T p x ∈ M := by
  have h1 : ∀ j : ℕ, (T ^ j) x ∈ M := fun j => by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [pow_succ']
      exact hM _ ih
  rw [aeval_eq_sum_range, _root_.sum_apply]
  exact M.sum_mem fun j _ => M.smul_mem _ (h1 j)

end ISP.RunElem
