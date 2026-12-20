import ISP.Spec20
import ISP.DistTestVec

/-!
# Lemma 7.5 and dual test vectors

For data `c` of the construction satisfying `IsA5Construction c` and `c.HasP7Jordan`:
1. Slotwise induction on `r` shows that `(y_{n+1}^r [w]_0)_j` vanishes for `j > r`, equals
   `τ_{n+1}^r w` for `j = r`, and lies in `ran T_n^{r - j}` for `j < r`; applying `x^{d_n - 1}` at
   `r = D_{n+1} - 1` yields `τ_{n+1}^{D_{n+1} - 1} [T_n^{d_n - 1} w]_{D_{n+1} - 1}`.
2. From `HasP7Jordan`, `T_{n+1}^k e_{n+1} = ε_{n+1}^{k / d_n} g_{k % d_n, k / d_n}` for
   `k < d_{n+1}`; induction on `n` gives `T_n^{d_n - 1} e_n = α_n k_n` (`α_n ≠ 0`), hence
   `ker T_n = ℂ k_n` (`n ≥ 1`) and `v^{(k+1)} ∉ ran T_{k+1}^* ↔ v ∉ ran T_1^*`.
3. Applying `DistC2.orbitBasis` to `T_n^*` gives existence, uniqueness, the shift formula
   `φ_n^{(t)} = T_n^{t - 1} φ_n^{(1)}`, and `‖φ_n^{(t)}‖ ≤ ‖φ_n^{(1)}‖`.
-/

namespace ISP

open scoped InnerProductSpace

namespace DualTest

/-! ### Slot formulas for `xOp` and `yOp` -/

section Slots

theorem slot_slotVec (c : A5Data) (n k : ℕ) (b : Blk c.D n) (j : Fin (c.D (n + 1))) :
    c.slot n (c.slotVec n k b) j = if j.val = k then b else 0 := by
  simp [A5Data.slotVec]

theorem slot_xOp_pow (c : A5Data) (n : ℕ) :
    ∀ (r : ℕ) (v : Blk c.D (n + 1)) (j : Fin (c.D (n + 1))),
      c.slot n ((c.xOp n ^ r) v) j = (c.T n ^ r) (c.slot n v j)
  | 0, v, j => by rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
  | r + 1, v, j => by
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      have hx : c.slot n (c.xOp n ((c.xOp n ^ r) v)) j = c.T n (c.slot n ((c.xOp n ^ r) v) j) := by
        simp [A5Data.xOp, A5Data.viaSlot]
      rw [hx, slot_xOp_pow c n r]

theorem slot_yOp (c : A5Data) (n : ℕ) (v : Blk c.D (n + 1)) (j : Fin (c.D (n + 1))) :
    c.slot n (c.yOp n v) j =
      c.u (n + 1) j • c.T n (c.slot n v j) +
        if h : 1 ≤ j.val then (c.τ (n + 1) : ℂ) • c.slot n v ⟨j.val - 1, by omega⟩ else 0 := by
  by_cases h : 1 ≤ j.val <;> simp [A5Data.yOp, A5Data.viaSlot, h]

/-- Slotwise description of `y_{n+1}^r [w]_0`: slots `j > r` vanish, slot `j = r` equals
`τ_{n+1}^r w`, and slots `j < r` lie in `ran T_n^{r - j}`. -/
theorem slot_yOp_pow_slotVec (c : A5Data) (n : ℕ) (w : Blk c.D n) :
    ∀ (r : ℕ) (j : Fin (c.D (n + 1))),
      (r < j.val → c.slot n ((c.yOp n ^ r) (c.slotVec n 0 w)) j = 0) ∧
      (j.val = r → c.slot n ((c.yOp n ^ r) (c.slotVec n 0 w)) j = ((c.τ (n + 1) : ℂ) ^ r) • w) ∧
      (j.val < r → ∃ x : Blk c.D n,
        c.slot n ((c.yOp n ^ r) (c.slotVec n 0 w)) j = (c.T n ^ (r - j.val)) x)
  | 0, j => by
      rw [pow_zero, one_apply_eq_self, slot_slotVec]
      refine ⟨fun h => ite_eq_right (by omega), fun h => ?_, fun h => (Nat.not_lt_zero _ h).elim⟩
      rw [ite_eq_left h, pow_zero, one_smul]
  | r + 1, j => by
      set v := (c.yOp n ^ r) (c.slotVec n 0 w)
      rw [pow_succ', mul_apply_eq_comp, slot_yOp]
      refine ⟨fun hlt => ?_, fun heq => ?_, fun hlt => ?_⟩
      · have hj1 : 1 ≤ j.val := by omega
        have h1 := (slot_yOp_pow_slotVec c n w r j).1 (by omega)
        have h2 := (slot_yOp_pow_slotVec c n w r ⟨j.val - 1, by omega⟩).1 (show r < j.val - 1 by omega)
        rw [dite_eq_left hj1, h1, h2, map_zero, smul_zero, smul_zero, add_zero]
      · have hj1 : 1 ≤ j.val := by omega
        have h1 := (slot_yOp_pow_slotVec c n w r j).1 (by omega)
        have h2 := (slot_yOp_pow_slotVec c n w r ⟨j.val - 1, by omega⟩).2.1 (show j.val - 1 = r by omega)
        rw [dite_eq_left hj1, h1, h2, map_zero, smul_zero, zero_add, smul_smul, pow_succ']
      · have hfirst : ∃ x₁ : Blk c.D n,
            c.u (n + 1) j • c.T n (c.slot n v j) = (c.T n ^ (r + 1 - j.val)) x₁ := by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with hlt' | heq'
          · obtain ⟨x, hx⟩ := (slot_yOp_pow_slotVec c n w r j).2.2 hlt'
            refine ⟨c.u (n + 1) j • x, ?_⟩
            rw [hx, map_smul, ← mul_apply_eq_comp, ← pow_succ',
              show r + 1 - j.val = r - j.val + 1 by omega]
          · have h2 := (slot_yOp_pow_slotVec c n w r j).2.1 heq'
            refine ⟨c.u (n + 1) j • (((c.τ (n + 1) : ℂ) ^ r) • w), ?_⟩
            rw [h2, show r + 1 - j.val = 1 by omega, pow_one, map_smul, map_smul, map_smul]
        obtain ⟨x₁, hx₁⟩ := hfirst
        by_cases hj1 : 1 ≤ j.val
        · obtain ⟨x₂, hx₂⟩ :=
            (slot_yOp_pow_slotVec c n w r ⟨j.val - 1, by omega⟩).2.2 (show j.val - 1 < r by omega)
          refine ⟨x₁ + (c.τ (n + 1) : ℂ) • x₂, ?_⟩
          rw [dite_eq_left hj1, hx₁, hx₂, map_add, map_smul,
            show r - (j.val - 1) = r + 1 - j.val by omega]
        · exact ⟨x₁, by rw [dite_eq_right hj1, add_zero, hx₁]⟩

/-- `x^{d_n - 1} y_{n+1}^{D_{n+1} - 1} [w]_0 = τ_{n+1}^{D_{n+1} - 1} [T_n^{d_n - 1} w]_{D_{n+1} - 1}`. -/
theorem xOp_yOp_last_slotVec (c : A5Data) (n : ℕ) (hd : 1 ≤ blockDim c.D n)
    (hTd : c.T n ^ blockDim c.D n = 0) (w : Blk c.D n) :
    (c.xOp n ^ (blockDim c.D n - 1)) ((c.yOp n ^ (c.D (n + 1) - 1)) (c.slotVec n 0 w)) =
      ((c.τ (n + 1) : ℂ) ^ (c.D (n + 1) - 1)) •
        c.slotVec n (c.D (n + 1) - 1) ((c.T n ^ (blockDim c.D n - 1)) w) := by
  apply (c.slot n).injective
  refine PiLp.ext fun j => ?_
  rw [map_smul, PiLp.smul_apply, slot_xOp_pow, slot_slotVec]
  by_cases hj : j.val = c.D (n + 1) - 1
  · rw [ite_eq_left hj, (slot_yOp_pow_slotVec c n w (c.D (n + 1) - 1) j).2.1 hj, map_smul]
  · rw [ite_eq_right hj, smul_zero]
    obtain ⟨x, hx⟩ := (slot_yOp_pow_slotVec c n w (c.D (n + 1) - 1) j).2.2 (by omega)
    rw [hx, ← mul_apply_eq_comp, ← pow_add, DistC2.pow_eq_zero_of_ge hTd (by omega), zero_apply]

end Slots

/-! ### Jordan chain, `ker T_n = ℂ k_n`, and `ran T_n^*` -/

section KerTn

theorem kerVec_ne_zero (c : A5Data) (hD : ∀ n, 1 ≤ n → 3 ≤ c.D n) : ∀ n, c.kerVec n ≠ 0
  | 0 => fun h => by
      have h0 := congrArg (fun x : Blk c.D 0 => x ⟨0, Nat.zero_lt_one⟩) h
      simp [A5Data.kerVec] at h0
  | n + 1 => fun h => by
      have hDn : 3 ≤ c.D (n + 1) := hD (n + 1) (by omega)
      have h1 := congrArg (fun x : Blk c.D (n + 1) => c.slot n x ⟨c.D (n + 1) - 1, by omega⟩) h
      rw [map_zero, PiLp.zero_apply] at h1
      change c.slot n (c.slotVec n (c.D (n + 1) - 1) (c.kerVec n)) ⟨c.D (n + 1) - 1, by omega⟩ = 0 at h1
      rw [slot_slotVec, ite_eq_left rfl] at h1
      exact kerVec_ne_zero c hD n h1

/-- Shift formula along the Jordan chain: `T_{n+1}^k e_{n+1} = ε_{n+1}^{k / d_n} g_{k % d_n, k / d_n}`. -/
theorem T_pow_e_eq (c : A5Data) (n : ℕ) (hd : 1 ≤ blockDim c.D n)
    (e : ∀ m, Blk c.D m) (hesucc : e (n + 1) = c.slotVec n 0 (e n))
    (h1 : ∀ i j, i + 1 < blockDim c.D n → j < c.D (n + 1) →
      c.T (n + 1) ((c.xOp n ^ i) ((c.yOp n ^ j) (c.slotVec n 0 (e n)))) =
        (c.xOp n ^ (i + 1)) ((c.yOp n ^ j) (c.slotVec n 0 (e n))))
    (h2 : ∀ j, j + 1 < c.D (n + 1) →
      c.T (n + 1) ((c.xOp n ^ (blockDim c.D n - 1)) ((c.yOp n ^ j) (c.slotVec n 0 (e n)))) =
        (c.ε (n + 1) : ℂ) • (c.xOp n ^ 0) ((c.yOp n ^ (j + 1)) (c.slotVec n 0 (e n)))) :
    ∀ k < blockDim c.D (n + 1),
      (c.T (n + 1) ^ k) (e (n + 1)) =
        ((c.ε (n + 1) : ℂ) ^ (k / blockDim c.D n)) •
          (c.xOp n ^ (k % blockDim c.D n)) ((c.yOp n ^ (k / blockDim c.D n)) (c.slotVec n 0 (e n)))
  | 0, _ => by simp [hesucc]
  | k + 1, hk => by
      set d := blockDim c.D n; set D := c.D (n + 1)
      have hd0 : 0 < d := by omega
      have hk' : k < d * D := by show k < blockDim c.D (n + 1); omega
      have ih := T_pow_e_eq c n hd e hesucc h1 h2 k hk'
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
      set q := k / d; set r := k % d
      have hdiv : d * q + r = k := Nat.div_add_mod k d
      have hr : r < d := Nat.mod_lt k hd0
      have hq : q < D := Nat.lt_of_mul_lt_mul_left (show d * q < d * D by omega)
      by_cases hr1 : r + 1 < d
      · have e1 : k + 1 = d * q + (r + 1) := by omega
        have hq' : (k + 1) / d = q := by rw [e1, Nat.mul_add_div hd0, Nat.div_eq_of_lt hr1, add_zero]
        have hr' : (k + 1) % d = r + 1 := by rw [e1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
        rw [h1 r q hr1 hq, hq', hr']
      · have hreq : r = d - 1 := by omega
        have e1 : k + 1 = d * (q + 1) := by rw [Nat.mul_add, mul_one]; omega
        have hq' : (k + 1) / d = q + 1 := by rw [e1, Nat.mul_div_cancel_left _ hd0]
        have hr' : (k + 1) % d = 0 := by rw [e1, Nat.mul_mod_right]
        have hq1 : q + 1 < D := Nat.lt_of_mul_lt_mul_left (show d * (q + 1) < d * D by rw [← e1]; exact hk)
        rw [hreq, h2 q hq1, smul_smul, ← pow_succ, hq', hr']

/-- For every `n`, `T_n^{d_n - 1} e_n = α_n k_n` for some nonzero `α_n : ℂ`. -/
theorem exists_alpha_kerVec (c : A5Data) (hc : IsA5Construction c) (hJ : c.HasP7Jordan) :
    ∀ n, ∃ (e : Blk c.D n) (α : ℂ), α ≠ 0 ∧ (c.T n ^ (blockDim c.D n - 1)) e = α • c.kerVec n := by
  obtain ⟨hT0, hτ, hε1, e, he0, hesucc, hP7⟩ := hJ
  suffices hall : ∀ n, ∃ α : ℂ, α ≠ 0 ∧ (c.T n ^ (blockDim c.D n - 1)) (e n) = α • c.kerVec n from
    fun n => let ⟨α, hα, heq⟩ := hall n; ⟨e n, α, hα, heq⟩
  intro n
  induction n with
  | zero =>
      exact ⟨1, one_ne_zero, by
        rw [show blockDim c.D 0 - 1 = 0 from rfl, pow_zero, one_apply_eq_self, one_smul, he0]; rfl⟩
  | succ n ih =>
      obtain ⟨α, hα, hih⟩ := ih
      have hTd : c.T n ^ blockDim c.D n = 0 := match n with
        | 0 => by change c.T 0 ^ 1 = 0; rw [pow_one, hT0]
        | m + 1 => (hc.2.1 (m + 1) (by omega)).1
      have hε : c.ε (n + 1) ≠ 0 := match n with
        | 0 => hε1
        | m + 1 => (hc.2.2.1 (m + 1) (by omega)).1.ne'
      set d := blockDim c.D n; set D := c.D (n + 1)
      have hd : 1 ≤ d := Persist.one_le_blockDim hc.1 n
      have hD : 3 ≤ D := hc.1 (n + 1) (by omega)
      have hd1 : 1 ≤ d * D := by nlinarith
      have hstep := T_pow_e_eq c n hd e (hesucc n) (hP7 n).1 (hP7 n).2.1 (d * D - 1)
        (by show d * D - 1 < d * D; omega)
      have heq_mul : d * D - 1 = d * (D - 1) + (d - 1) := by zify [hd, show 1 ≤ D by omega, hd1]; ring
      have hq : (d * D - 1) / d = D - 1 := by
        rw [heq_mul, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
      have hr : (d * D - 1) % d = d - 1 := by
        rw [heq_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : d - 1 < d)]
      rw [hq, hr] at hstep
      have hxy := xOp_yOp_last_slotVec c n hd hTd (e n)
      refine ⟨((c.ε (n + 1) : ℂ) ^ (D - 1)) * ((c.τ (n + 1) : ℂ) ^ (D - 1)) * α,
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε))
          (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hτ n)))) hα, ?_⟩
      change (c.T (n + 1) ^ (d * D - 1)) (e (n + 1)) = _
      rw [hstep, hxy, hih, DistC2.slotVec_smul, smul_smul, smul_smul]; rfl

/-- `ker T_n = ℂ k_n` for `n ≥ 1`. -/
theorem ker_T_eq_span_kerVec (c : A5Data) (hc : IsA5Construction c) (hJ : c.HasP7Jordan)
    (n : ℕ) (hn : 1 ≤ n) :
    LinearMap.ker (c.T n : Blk c.D n →ₗ[ℂ] Blk c.D n) = Submodule.span ℂ {c.kerVec n} := by
  set d := blockDim c.D n
  have hd : 1 ≤ d := Persist.one_le_blockDim hc.1 n
  have hTd : c.T n ^ d = 0 := (hc.2.1 n hn).1
  obtain ⟨e, α, hα, he⟩ := exists_alpha_kerVec c hc hJ n
  have he_ne : (c.T n ^ (d - 1)) e ≠ 0 := by rw [he]; exact smul_ne_zero hα (kerVec_ne_zero c hc.1 n)
  have hTk : c.T n (c.kerVec n) = 0 := by
    have h0 : α • c.T n (c.kerVec n) = 0 := by
      rw [← map_smul, ← he, ← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hd, hTd, zero_apply]
    exact (smul_eq_zero.1 h0).resolve_left hα
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    let b := DistC2.orbitBasis hTd he_ne
    have hxrep : x = ∑ j : Fin d, b.repr x j • (c.T n ^ j.val) e := by
      have h := (b.sum_repr x).symm; simpa only [b, DistC2.orbitBasis_apply] using h
    have hzero : ∀ (k : ℕ) (hk : k < d - 1), b.repr x ⟨k, by omega⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        have h0 : (c.T n ^ (d - 1 - k)) x = 0 := by
          rw [show d - 1 - k = (d - 2 - k) + 1 by omega, pow_succ, mul_apply_eq_comp, hx, map_zero]
        rw [hxrep, map_sum] at h0
        have hterm : ∀ j : Fin d, (c.T n ^ (d - 1 - k)) (b.repr x j • (c.T n ^ j.val) e) =
            b.repr x j • (c.T n ^ (d - 1 - k + j.val)) e := fun j => by
          rw [map_smul, ← mul_apply_eq_comp, ← pow_add]
        simp_rw [hterm] at h0
        rw [Finset.sum_eq_single ⟨k, by omega⟩] at h0
        · rw [show d - 1 - k + k = d - 1 by omega] at h0
          exact (smul_eq_zero.1 h0).resolve_right he_ne
        · intro j _ hjk
          rcases lt_or_gt_of_ne (show j.val ≠ k from fun h => hjk (Fin.ext h)) with hlt | hgt
          · rw [ih j.val hlt (by omega), zero_smul]
          · rw [DistC2.pow_eq_zero_of_ge hTd (by omega), zero_apply, smul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hxlast : x = b.repr x ⟨d - 1, by omega⟩ • (c.T n ^ (d - 1)) e := by
      conv_lhs => rw [hxrep]
      rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
      · intro j _ hjne
        have hjlt : j.val < d - 1 := by
          have hne : j.val ≠ d - 1 := fun h => hjne (Fin.ext h); omega
        rw [hzero j.val hjlt, zero_smul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hxlast, he, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨b.repr x ⟨d - 1, by omega⟩ * α, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact hTk

/-- On finite-dimensional `ℂ^d`, `ran T^* = (ker T)^⊥`. -/
theorem range_adjoint_eq_ker_orth {d : ℕ} (T : DistC2.ESp d →L[ℂ] DistC2.ESp d) :
    LinearMap.range (ContinuousLinearMap.adjoint T : DistC2.ESp d →ₗ[ℂ] DistC2.ESp d) =
      (LinearMap.ker (T : DistC2.ESp d →ₗ[ℂ] DistC2.ESp d))ᗮ := by
  set R := LinearMap.range (ContinuousLinearMap.adjoint T : DistC2.ESp d →ₗ[ℂ] DistC2.ESp d)
  have hRorth : Rᗮ = LinearMap.ker (T : DistC2.ESp d →ₗ[ℂ] DistC2.ESp d) := by
    ext x
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨fun hx => inner_self_eq_zero.1 (show ⟪T x, T x⟫_ℂ = 0 by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hx _ (LinearMap.mem_range_self _ (T x))), fun hx y hy => ?_⟩
    · obtain ⟨z, rfl⟩ := LinearMap.mem_range.1 hy
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left, hx, inner_zero_right]
  rw [← hRorth, Submodule.orthogonal_orthogonal_eq_closure,
    (Submodule.closed_of_finiteDimensional R).submodule_topologicalClosure_eq]

theorem mem_range_adjoint_iff_inner_kerVec (c : A5Data) (hc : IsA5Construction c)
    (hJ : c.HasP7Jordan) (n : ℕ) (hn : 1 ≤ n) (w : Blk c.D n) :
    w ∈ LinearMap.range (ContinuousLinearMap.adjoint (c.T n) : Blk c.D n →ₗ[ℂ] Blk c.D n) ↔
      ⟪c.kerVec n, w⟫_ℂ = 0 := by
  rw [range_adjoint_eq_ker_orth, ker_T_eq_span_kerVec c hc hJ n hn,
    Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem inner_kerVec_embedBlk (c : A5Data) (n : ℕ) (hD : 3 ≤ c.D (n + 1)) (w : Blk c.D n) :
    ⟪c.kerVec (n + 1), c.embedBlk n w⟫_ℂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ⟪c.kerVec n, w⟫_ℂ := by
  rw [← (c.slot n).inner_map_map, PiLp.inner_apply]
  have hlast : c.D (n + 1) - 1 < c.D (n + 1) := by omega
  rw [Finset.sum_eq_single ⟨c.D (n + 1) - 1, hlast⟩]
  · change ⟪c.slot n (c.slotVec n (c.D (n + 1) - 1) (c.kerVec n)) ⟨c.D (n + 1) - 1, hlast⟩,
      c.slot n (c.embedBlk n w) ⟨c.D (n + 1) - 1, hlast⟩⟫_ℂ = _
    rw [slot_slotVec, ite_eq_left rfl]
    have hemb : c.slot n (c.embedBlk n w) ⟨c.D (n + 1) - 1, hlast⟩ =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • w := by simp [A5Data.embedBlk]
    rw [hemb, inner_smul_right]
  · intro j _ hj
    change ⟪c.slot n (c.slotVec n (c.D (n + 1) - 1) (c.kerVec n)) j, _⟫_ℂ = 0
    rw [slot_slotVec, ite_eq_right (show j.val ≠ c.D (n + 1) - 1 from fun h => hj (Fin.ext h)),
      inner_zero_left]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem inner_kerVec_iterEmbed (c : A5Data) (hc : IsA5Construction c) (v : Blk c.D 1) :
    ∀ k, ⟪c.kerVec (k + 1), c.iterEmbed k v⟫_ℂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k * ⟪c.kerVec 1, v⟫_ℂ
  | 0 => by rw [pow_zero, one_mul]; rfl
  | k + 1 => by
      change ⟪c.kerVec (k + 2), c.embedBlk (k + 1) (c.iterEmbed k v)⟫_ℂ = _
      rw [inner_kerVec_embedBlk c (k + 1) (hc.1 (k + 2) (by omega)),
        inner_kerVec_iterEmbed c hc v k, pow_succ', mul_assoc]

end KerTn

/-! ### Dual test vectors -/

section DualTestSet

theorem adjoint_pow {d : ℕ} (T : DistC2.ESp d →L[ℂ] DistC2.ESp d) (r : ℕ) :
    ContinuousLinearMap.adjoint (T ^ r) = ContinuousLinearMap.adjoint T ^ r := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]

theorem pow_inner_left_adjoint {d : ℕ} (T : DistC2.ESp d →L[ℂ] DistC2.ESp d) (r : ℕ)
    (x y : DistC2.ESp d) : ⟪(T ^ r) x, y⟫_ℂ = ⟪x, (ContinuousLinearMap.adjoint T ^ r) y⟫_ℂ := by
  rw [← adjoint_pow, ContinuousLinearMap.adjoint_inner_right]

theorem mem_dualTestSet_iff_basis (c : A5Data) (v : Blk c.D 1) (k t : ℕ)
    (hSd : ContinuousLinearMap.adjoint (c.T (k + 1)) ^ blockDim c.D (k + 1) = 0)
    (hm1 : 1 ≤ mSeq c.D (k + 1)) (hm : mSeq c.D (k + 1) < blockDim c.D (k + 1)) (ht : 1 ≤ t)
    (hw : (ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (blockDim c.D (k + 1) - 1))
      (c.iterEmbed k v) ≠ 0) (φ : Blk c.D (k + 1)) :
    φ ∈ c.dualTestSet v k t ↔
      ∀ j : Fin (blockDim c.D (k + 1)), ⟪φ, DistC2.orbitBasis hSd hw j⟫_ℂ =
        if j.val = mSeq c.D (k + 1) - t then (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) else 0 := by
  set S := ContinuousLinearMap.adjoint (c.T (k + 1))
  constructor
  · rintro ⟨h1, h2⟩ j
    rw [DistC2.orbitBasis_apply]
    by_cases hjm : j.val < mSeq c.D (k + 1)
    · exact h2 j.val hjm
    · rw [ite_eq_right (show j.val ≠ mSeq c.D (k + 1) - t by omega),
        show j.val = mSeq c.D (k + 1) + (j.val - mSeq c.D (k + 1)) by omega,
        pow_add, mul_apply_eq_comp, ← pow_inner_left_adjoint, h1, inner_zero_left]
  · intro hb
    refine ⟨ext_inner_right ℂ fun x => ?_, fun j hjm => ?_⟩
    · rw [inner_zero_left, pow_inner_left_adjoint]
      have hx : x = ∑ i : Fin (blockDim c.D (k + 1)),
          (DistC2.orbitBasis hSd hw).repr x i • (S ^ i.val) (c.iterEmbed k v) := by
        have h := ((DistC2.orbitBasis hSd hw).sum_repr x).symm
        simpa only [DistC2.orbitBasis_apply] using h
      rw [hx, map_sum, inner_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, inner_smul_right, ← mul_apply_eq_comp, ← pow_add]
      by_cases hid : mSeq c.D (k + 1) + i.val < blockDim c.D (k + 1)
      · have hbi := hb ⟨mSeq c.D (k + 1) + i.val, hid⟩
        rw [DistC2.orbitBasis_apply,
          ite_eq_right (show mSeq c.D (k + 1) + i.val ≠ mSeq c.D (k + 1) - t by omega)] at hbi
        rw [hbi, mul_zero]
      · rw [DistC2.pow_eq_zero_of_ge hSd (by omega), zero_apply, inner_zero_right, mul_zero]
    · have hbj := hb ⟨j, by omega⟩; rwa [DistC2.orbitBasis_apply] at hbj

theorem pow_mem_dualTestSet (c : A5Data) (v : Blk c.D 1) (k t : ℕ)
    (hSd : ContinuousLinearMap.adjoint (c.T (k + 1)) ^ blockDim c.D (k + 1) = 0)
    (hm1 : 1 ≤ mSeq c.D (k + 1)) (hm : mSeq c.D (k + 1) < blockDim c.D (k + 1))
    (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ mSeq c.D (k + 1))
    (hw : (ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (blockDim c.D (k + 1) - 1))
      (c.iterEmbed k v) ≠ 0) {φ₁ : Blk c.D (k + 1)} (hφ₁ : φ₁ ∈ c.dualTestSet v k 1) :
    (c.T (k + 1) ^ (t - 1)) φ₁ ∈ c.dualTestSet v k t := by
  rw [mem_dualTestSet_iff_basis c v k t hSd hm1 hm ht1 hw]
  have h1 := (mem_dualTestSet_iff_basis c v k 1 hSd hm1 hm le_rfl hw φ₁).1 hφ₁
  intro j
  rw [DistC2.orbitBasis_apply, pow_inner_left_adjoint, ← mul_apply_eq_comp, ← pow_add]
  by_cases hlt : t - 1 + j.val < blockDim c.D (k + 1)
  · have hb := h1 ⟨t - 1 + j.val, hlt⟩
    rw [DistC2.orbitBasis_apply] at hb; rw [hb]
    by_cases hjeq : j.val = mSeq c.D (k + 1) - t
    · rw [ite_eq_left hjeq, ite_eq_left (show t - 1 + j.val = mSeq c.D (k + 1) - 1 by omega)]
    · rw [ite_eq_right hjeq, ite_eq_right (show t - 1 + j.val ≠ mSeq c.D (k + 1) - 1 by omega)]
  · rw [DistC2.pow_eq_zero_of_ge hSd (by omega), zero_apply, inner_zero_right,
      ite_eq_right (show j.val ≠ mSeq c.D (k + 1) - t by omega)]

end DualTestSet

end DualTest

/-- **Lemma 7.5** (`lem:kerTn`): `ker T_n = ℂ k_n` for `n ≥ 1`, and for `v ∈ K_1`,
`v^{(k+1)} ∉ ran T_{k+1}^*` for all `k` iff `v ∉ ran T_1^*`. -/
theorem lem_kerTn : stmt_lem_kerTn := by
  intro c hc hJ
  refine ⟨fun n hn => DualTest.ker_T_eq_span_kerVec c hc hJ n hn, fun v => ⟨fun h => h 0, fun hv k => ?_⟩⟩
  rw [DualTest.mem_range_adjoint_iff_inner_kerVec c hc hJ (k + 1) (by omega),
    DualTest.inner_kerVec_iterEmbed c hc v k]
  rw [DualTest.mem_range_adjoint_iff_inner_kerVec c hc hJ 1 le_rfl] at hv
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)))
  exact mul_ne_zero (pow_ne_zero k hsqrt) hv

/-- Existence, uniqueness, shift formula, and norm bound for the dual test vectors `φ_n^{(t)}`. -/
theorem dual_testvectors : stmt_dual_testvectors := by
  intro c v hc hJ hv k _
  have hnotMem : c.iterEmbed k v ∉ Set.range (ContinuousLinearMap.adjoint (c.T (k + 1))) :=
    fun hmem => ((lem_kerTn c hc hJ).2 v).2 hv k (LinearMap.mem_range.2 hmem)
  have hn : 1 ≤ k + 1 := by omega
  have hd : 1 ≤ blockDim c.D (k + 1) := Persist.one_le_blockDim hc.1 (k + 1)
  have hSd : ContinuousLinearMap.adjoint (c.T (k + 1)) ^ blockDim c.D (k + 1) = 0 := by
    rw [← DualTest.adjoint_pow, (hc.2.1 (k + 1) hn).1, map_zero]
  have hSd1 : ContinuousLinearMap.adjoint (c.T (k + 1)) ^ (blockDim c.D (k + 1) - 1) ≠ 0 := fun h0 => by
    rw [← DualTest.adjoint_pow] at h0
    exact (hc.2.1 (k + 1) hn).2 _ (by omega) (ContinuousLinearMap.adjoint.map_eq_zero_iff.1 h0)
  have hm1 : 1 ≤ mSeq c.D (k + 1) := le_trans (by norm_num) (Persist.mSeq_bounds hc.1 k).1
  have hm : mSeq c.D (k + 1) < blockDim c.D (k + 1) := (Persist.mSeq_bounds hc.1 k).2
  have hw := DistC2.pow_pred_ne_zero_of_notMem_range hd hSd hSd1 hnotMem
  let b := DistC2.orbitBasis hSd hw
  obtain ⟨φ₁, hφ₁, hφ₁u⟩ := DistC2.existsUnique_inner_basis b
    fun j => if j.val = mSeq c.D (k + 1) - 1 then (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) else 0
  have hφ₁mem : φ₁ ∈ c.dualTestSet v k 1 :=
    (DualTest.mem_dualTestSet_iff_basis c v k 1 hSd hm1 hm le_rfl hw φ₁).2 hφ₁
  refine ⟨φ₁, ?_, fun t ht1 ht2 => ⟨?_, ?_⟩⟩
  · ext φ; simp only [Set.mem_singleton_iff]
    rw [DualTest.mem_dualTestSet_iff_basis c v k 1 hSd hm1 hm le_rfl hw φ]
    exact ⟨fun h => hφ₁u φ h, fun h => h ▸ hφ₁⟩
  · have hmemt := DualTest.pow_mem_dualTestSet c v k t hSd hm1 hm ht1 ht2 hw hφ₁mem
    obtain ⟨φt, hφt, hφtu⟩ := DistC2.existsUnique_inner_basis b
      fun j => if j.val = mSeq c.D (k + 1) - t then (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) else 0
    have heq : (c.T (k + 1) ^ (t - 1)) φ₁ = φt :=
      hφtu _ ((DualTest.mem_dualTestSet_iff_basis c v k t hSd hm1 hm ht1 hw _).1 hmemt)
    ext φ; simp only [Set.mem_singleton_iff]
    rw [DualTest.mem_dualTestSet_iff_basis c v k t hSd hm1 hm ht1 hw φ, heq]
    exact ⟨fun h => hφtu φ h, fun h => h ▸ hφt⟩
  · calc ‖(c.T (k + 1) ^ (t - 1)) φ₁‖
        ≤ ‖c.T (k + 1) ^ (t - 1)‖ * ‖φ₁‖ := (c.T (k + 1) ^ (t - 1)).le_opNorm _
      _ ≤ 1 * ‖φ₁‖ := mul_le_mul_of_nonneg_right
          (Persist.norm_pow_le_one (hc.2.2.2.2.1 (k + 1) hn) _) (norm_nonneg _)
      _ = ‖φ₁‖ := one_mul _

end ISP
