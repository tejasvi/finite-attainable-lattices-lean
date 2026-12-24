import ISP.Base41G
import ISP.Base41H

/-!
# One step of the construction with the multipliers `-1` and `1`

Let `S` be an operator on a finite-dimensional Hilbert space `E` with a cyclic vector `v`, `S^d = 0` and `‖S‖ < 1`; in
the terms of `ISP/Base41D.lean` this is a level with one block. The next operator acts on `N + 2` copies of `E`. Let
`X = S ⊕ … ⊕ S` and `(Y ξ)_j = a_j S ξ_j + τ ξ_{j-1}` with `a_0 = -1`, `a_{N+1} = 1` and `|a_j| ≤ τ` for the other `j`.

* `StepOp`: the properties of the next operator `W` in terms of `X` and `Y`: `W^d = ς Y`, `‖W - X‖ ≤ τ`, the relations
  of `W` on the vectors `X^r Y^s (v, 0, …, 0)`, and `Y^{N+2} = 0`.
* `exists_step`: there is `τ₀ > 0`, which depends on `S` and `δ`, such that for every `τ ∈ (0, τ₀]` there are `N` and
  the `a_j`, and for them there is `ς₀ > 0`, such that for every `ς ∈ (0, ς₀]` there is an operator `W` as above with
  the two properties that give transitivity in the limit: the transfer from the first to the last copy, and the
  approximation of `diag (U, 0, …, 0, U')` by polynomials in `W`, for `U, U'` in the unit ball of `z² ℂ[z]` at `S`.

So `τ` and `ς` can be taken below any bounds that are known before they are chosen. The proof is that of `exists_lift_W`
(`ISP/Base41G.lean`), where the multipliers are other numbers and are not part of the statement; the proof only needs
that the multipliers of the first and the last copy are distinct, not `0` and of modulus at most `1`. That their squares
are equal is used for the powers of the limit operator, not here.

The construction itself is that of [10]; the form used here is the one-block case of the argument of Liu and Guo.
-/

set_option linter.unusedSectionVars false

namespace ISP.A5C

open Polynomial Base41

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {S : E →L[ℂ] E} {v : E} {d : ℕ}

/-- The one block is the whole space. -/
theorem pr_unit {w : Unit → E} (h : IsLevel S w d) (i : Unit) : h.pr i = 1 := by
  have h1 := h.sum_pr
  rwa [Finset.univ_unique, Finset.sum_singleton] at h1

theorem yg_unit (h : IsLevel S (fun _ : Unit => v) d) (τ : ℝ) (a : ℕ → ℂ) (m : ℕ) :
    yg h τ (fun _ => a) m = yop S τ a m := by
  unfold yg yop
  simp only [Finset.univ_unique, Finset.sum_singleton, pr_unit h, mul_one]

/-- The multipliers: `a_0 = -1`, `a_{N+1} = 1`, the others of modulus at most `τ`. -/
structure Nodes (N : ℕ) (τ : ℝ) (a : ℕ → ℂ) : Prop where
  first : a 0 = -1
  last : a (N + 1) = 1
  mid : ∀ j, 0 < j → j ≤ N → ‖a j‖ ≤ τ

theorem Nodes.le_one {N : ℕ} {τ : ℝ} {a : ℕ → ℂ} (h : Nodes N τ a) (hτ : τ ≤ 1) {j : ℕ} (hj : j ≤ N + 1) :
    ‖a j‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [h.first, norm_neg, norm_one]
  · rcases Nat.eq_or_lt_of_le hj with rfl | hj1
    · rw [h.last, norm_one]
    · exact (h.mid j hj0 (by omega)).trans hτ

/-- The operator `W` of the next level in terms of `X = S ⊕ … ⊕ S` and `Y`. -/
structure StepOp (S : E →L[ℂ] E) (v : E) (d N : ℕ) (τ ς : ℝ) (a : ℕ → ℂ) (W : Cop E (N + 1) →L[ℂ] Cop E (N + 1)) :
    Prop where
  pow : W ^ d = (ς : ℂ) • yop S τ a (N + 1)
  near : ‖W - xop S (N + 1)‖ ≤ τ
  chain : ∀ r s, r + 1 < d → s ≤ N + 1 → W (evec S τ a (N + 1) v r s) = evec S τ a (N + 1) v (r + 1) s
  chain_last : ∀ r s, r + 1 = d → s ≤ N + 1 → W (evec S τ a (N + 1) v r s) = (ς : ℂ) • evec S τ a (N + 1) v 0 (s + 1)
  nil : yop S τ a (N + 1) ^ (N + 2) = 0

/-- Every vector with a nonzero first component is mapped onto every vector of the last copy by some `q(W)`. -/
def Transfer {N : ℕ} (W : Cop E (N + 1) →L[ℂ] Cop E (N + 1)) : Prop :=
  ∀ (ξ : Cop E (N + 1)) (g : E), ξ 0 ≠ 0 →
    ∃ q : ℂ[X], X ^ Fintype.card (Unit × Bool) ∣ q ∧ aeval W q ξ = emb (Fin.last (N + 1)) g

/-- A polynomial whose value is close to an operator of norm at most `1` can be scaled so that its value has norm at
most `1`. -/
theorem exists_scaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {W Δ : F →L[ℂ] F} {q : ℂ[X]} {B : ℕ}
    {C η : ℝ} (hη : 0 < η) (hq : X ^ B ∣ q) (hC : wt q ≤ C) (hΔ : ‖Δ‖ ≤ 1) (h : ‖aeval W q - Δ‖ ≤ η) :
    ∃ q' : ℂ[X], X ^ B ∣ q' ∧ wt q' ≤ C ∧ ‖aeval W q'‖ ≤ 1 ∧ ‖aeval W q' - Δ‖ ≤ 2 * η := by
  have h6 : ‖aeval W q‖ ≤ 1 + η := by
    have : ‖aeval W q‖ ≤ ‖aeval W q - Δ‖ + ‖Δ‖ := by simpa using norm_add_le (aeval W q - Δ) Δ
    linarith
  set s : ℝ := (1 + η)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hs2 : s * (1 + η) = 1 := inv_mul_cancel₀ (by positivity)
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
  refine ⟨(s : ℂ) • q, ?_, ?_, ?_, ?_⟩
  · rw [smul_eq_C_mul]
    exact hq.mul_left _
  · rw [wt_smul, hsn]
    nlinarith [wt_nonneg q]
  · rw [map_smul, norm_smul, hsn]
    nlinarith
  · have e : aeval W ((s : ℂ) • q) - Δ = (s : ℂ) • (aeval W q - Δ) - ((1 - s : ℝ) : ℂ) • Δ := by
      rw [map_smul, smul_sub, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
      abel
    have h7 : ‖((1 - s : ℝ) : ℂ) • Δ‖ ≤ (1 - s) * 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hΔ (by linarith)
    have h8 : ‖(s : ℂ) • (aeval W q - Δ)‖ ≤ η := by
      rw [norm_smul, hsn]
      nlinarith [norm_nonneg (aeval W q - Δ)]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    nlinarith

/-- **One step.** First `δ`, then `τ`, then `N` and the `a_j`, then `ς`. -/
theorem exists_step (h : IsLevel S (fun _ : Unit => v) d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∃ (N : ℕ) (a : ℕ → ℂ), Nodes N τ a ∧ d ≤ N ∧
      ∃ ς₀ : ℝ, 0 < ς₀ ∧ ∀ ς : ℝ, 0 < ς → ς ≤ ς₀ → ∃ W : Cop E (N + 1) →L[ℂ] Cop E (N + 1),
        StepOp S v d N τ ς a W ∧ Transfer W ∧
        ∃ hW : IsLevel W (fun _ : Unit => (emb 0 v : Cop E (N + 1))) ((N + 2) * d), ∃ C : ℝ, 1 ≤ C ∧
          ∀ U ∈ h.WW (Fintype.card (Unit × Bool)), ∀ U' ∈ h.WW (Fintype.card (Unit × Bool)), ∃ q : ℂ[X],
            X ^ Fintype.card (Unit × Bool) ∣ q ∧ wt q ≤ C ∧ aeval W q ∈ hW.WW (Fintype.card (Unit × Bool)) ∧
            ‖aeval W q - dl (N + 1) U U'‖ ≤ δ := by
  have hd := h.pos
  -- the multipliers of the first and the last copy, and the interpolation polynomials
  let u : Unit × Bool → ℂ := fun k => if k.2 then 1 else -1
  have hu0 : ∀ k, u k ≠ 0 := by
    rintro ⟨_, _ | _⟩
    · exact neg_ne_zero.2 one_ne_zero
    · exact one_ne_zero
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  have hu : Function.Injective u := by
    rintro ⟨_, _ | _⟩ ⟨_, _ | _⟩ hk
    · rfl
    · exact absurd hk hne
    · exact absurd hk.symm hne
    · rfl
  obtain ⟨L, hL⟩ := exists_interp u hu hu0
  set B := Fintype.card (Unit × Bool) with hBdef
  obtain ⟨c, hc0, hc⟩ := h.exists_coeff_bound B
  -- the constants
  set κ := ∑ i, ‖S * h.pr i‖ with hκ
  have hκ0 : 0 ≤ κ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let M : Unit × Bool → ℕ → ℝ := fun k l => ∑ r ∈ Finset.range (B + 1), ‖(L k).coeff r‖ * ((κ + 2) ^ B * (l + B))
  have hM0 : ∀ k l, 0 ≤ M k l := fun k l => Finset.sum_nonneg fun _ _ => by positivity
  set MM := ∑ i : Unit, ∑ l ∈ Finset.range d, (c * M (i, false) l + c * M (i, true) l) with hMM
  have hMM0 : 0 ≤ MM := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
    add_nonneg (mul_nonneg hc0 (hM0 _ _)) (mul_nonneg hc0 (hM0 _ _))
  set e := δ / (8 * (MM + 1)) with he
  have he0 : 0 < e := by positivity
  have heM : MM * e ≤ δ / 8 := by
    rw [he, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set τ₀ := min 1 (e / (κ + 1)) with hτ₀
  refine ⟨τ₀, lt_min one_pos (by positivity), min_le_left _ _, fun τ hτ hττ => ?_⟩
  have hτ1 : τ ≤ 1 := hττ.trans (min_le_left _ _)
  have hτκ : τ * κ + τ ≤ e := by
    have h1 := hττ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- the numbers `a_j`
  obtain ⟨n₀, hn₀⟩ := exists_cancel hτ (-1) 1 d
  set N := n₀ + (2 * d ^ 2 + B) with hN
  obtain ⟨a, ha0, ham, haτ, hprod⟩ := hn₀ N (Nat.le_add_right _ _)
  have hnod : Nodes N τ a := ⟨ha0, ham, haτ⟩
  have ha1 : ∀ i : Unit, ∀ j ≤ N + 1, ‖(fun _ : Unit => a) i j‖ ≤ 1 := fun _ j hj => hnod.le_one hτ1 hj
  have hY : yg h τ (fun _ => a) (N + 1) ^ (N + 1 + 1) = 0 := yg_pow h τ (fun _ => a) fun _ => hprod
  -- `ς` and `W`
  set e₁ := min (min e τ) ((1 - ‖S‖) / 2) with he₁
  have hS1 := h.norm
  have he₁0 : 0 < e₁ := lt_min (lt_min he0 hτ) (by linarith)
  set G := gg h (fun _ => a) hτ.ne' (N + 1) with hG
  refine ⟨N, a, hnod, by nlinarith [Nat.le_add_left (2 * d ^ 2 + B) n₀], e₁ / (‖G‖ + 1), by positivity,
    fun ς hς0 hςG => ?_⟩
  have hςc : (ς : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hς0.ne'
  set W := wg h (fun _ => a) hτ.ne' (N + 1) (ς : ℂ) with hWdef
  have hWX : ‖W - xop S (N + 1)‖ ≤ e₁ := by
    rw [le_div_iff₀ (by positivity)] at hςG
    rw [hWdef, wg, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hς0.le, ← hG]
    nlinarith [norm_nonneg G]
  have hX : ‖xop S (N + 1)‖ ≤ ‖S‖ := norm_dg_le (norm_nonneg _) fun _ => le_rfl
  have hW1 : ‖W‖ < 1 := by
    have h1 : ‖W‖ ≤ ‖W - xop S (N + 1)‖ + ‖xop S (N + 1)‖ := by
      simpa using norm_add_le (W - xop S (N + 1)) (xop S (N + 1))
    have h2 := min_le_right (min e τ) ((1 - ‖S‖) / 2)
    linarith
  have hWe : ‖W - xop S (N + 1)‖ ≤ e := (hWX.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hL' := isLevel_wg h (fun _ => a) hτ.ne' hY hςc hW1
  have hWd := wg_pow h (fun _ => a) hτ.ne' hY (ς : ℂ)
  have hBn : 2 * d ^ 2 + B ≤ (N + 1 + 1) * d := by
    have h1 : 2 * d ^ 2 + B ≤ N := Nat.le_add_left _ _
    nlinarith
  have hbe : ∀ r s, bvec h τ (fun _ => a) (N + 1) () r s = evec S τ a (N + 1) v r s := fun r s =>
    bvec_eq_evec h τ (fun _ => a) () r s
  refine ⟨W, ⟨by rw [← yg_unit h]; exact hWd, (hWX.trans (min_le_left _ _)).trans (min_le_right _ _),
    fun r s hr hs => ?_, fun r s hr hs => ?_, by rw [← yg_unit h]; exact hY⟩, fun ξ g hξ => ?_, hL', ?_⟩
  · rw [← hbe, ← hbe]
    exact wg_bvec h (fun _ => a) hτ.ne' (ς : ℂ) () hr hs
  · rw [← hbe, ← hbe]
    exact wg_bvec_last h (fun _ => a) hτ.ne' (ς : ℂ) () hr hs
  · refine exists_transfer h (fun _ => a) hτ.ne' hY hL' hBn (i := ()) ?_ hξ (by rw [pr_unit h]; rfl)
    refine Cop.ext fun j => ?_
    rw [pg_apply, pr_unit h]
    rfl
  suffices hsuff : ∃ C : ℝ, 1 ≤ C ∧ ∀ U ∈ h.WW B, ∀ U' ∈ h.WW B, ∃ q : ℂ[X],
      X ^ B ∣ q ∧ wt q ≤ C ∧ ‖aeval W q - dl (N + 1) U U'‖ ≤ δ / 8 by
    obtain ⟨C, hC, hsuff⟩ := hsuff
    refine ⟨C, hC, fun U hU U' hU' => ?_⟩
    obtain ⟨q, h1, h2, h3⟩ := hsuff U hU U' hU'
    obtain ⟨q', k1, k2, k3, k4⟩ := exists_scaled (by positivity) h1 h2 (norm_dl_le zero_le_one hU.1 hU'.1) h3
    exact ⟨q', k1, k2, hL'.aeval_mem_WW k1 k3, k4.trans (by linarith)⟩
  -- the polynomials
  have hA0 : ∀ i : Unit, a 0 = u (i, false) := fun _ => ha0
  have hA1 : ∀ i : Unit, a (N + 1) = u (i, true) := fun _ => ham
  let Q : Unit × Bool → ℕ → ℂ[X] := fun k l => qpoly (L k) B d (ς : ℂ) l
  have hest : ∀ (k : Unit × Bool) (l : ℕ), B ≤ l → ‖aeval W (Q k l) -
      dl (N + 1) (∑ i, (L k).eval (a 0) • (S ^ l * h.pr i)) (∑ i, (L k).eval (a (N + 1)) • (S ^ l * h.pr i))‖ ≤
        M k l * e := fun k l hl =>
    norm_qpoly_sub_le h hd hςc hWd (hL k).1 (hL k).2.1 hl (by linarith) hW1.le (hX.trans hS1.le)
      ((norm_yg_le h hτ.le ha1).trans (by linarith)) ((norm_zg_le h ha1).trans (by linarith))
      hWe
      ((norm_yg_sub_zg_le h hτ.le fun _ j h1 h2 => haτ j h1 (by omega)).trans hτκ)
  have hfirst : ∀ (i : Unit) (l : ℕ) (b : Bool), ∑ k, (L (i, b)).eval (a 0) • (S ^ l * h.pr k) =
      if b = false then S ^ l * h.pr i else 0 := fun i l b => by
    have h1 : ∀ k : Unit, (L (i, b)).eval (a 0) = if k = i ∧ b = false then 1 else 0 := fun k => by
      rw [hA0 k, (hL (i, b)).2.2 (k, false)]
      simp [Prod.ext_iff, eq_comm]
    refine (Finset.sum_congr rfl fun k _ => congrArg (· • (S ^ l * h.pr k)) (h1 k)).trans ?_
    cases b
    · simp
    · simp
  have hlast : ∀ (i : Unit) (l : ℕ) (b : Bool), ∑ k, (L (i, b)).eval (a (N + 1)) • (S ^ l * h.pr k) =
      if b = true then S ^ l * h.pr i else 0 := fun i l b => by
    have h1 : ∀ k : Unit, (L (i, b)).eval (a (N + 1)) = if k = i ∧ b = true then 1 else 0 := fun k => by
      rw [hA1 k, (hL (i, b)).2.2 (k, true)]
      simp [Prod.ext_iff, eq_comm]
    refine (Finset.sum_congr rfl fun k _ => congrArg (· • (S ^ l * h.pr k)) (h1 k)).trans ?_
    cases b
    · simp
    · simp
  have hestf : ∀ (i : Unit) (l : ℕ), B ≤ l →
      ‖aeval W (Q (i, false) l) - dl (N + 1) (S ^ l * h.pr i) 0‖ ≤ M (i, false) l * e := fun i l hl => by
    have h1 := hest (i, false) l hl
    rwa [hfirst, hlast, ite_eq_left rfl, ite_eq_right (by decide)] at h1
  have hestt : ∀ (i : Unit) (l : ℕ), B ≤ l →
      ‖aeval W (Q (i, true) l) - dl (N + 1) 0 (S ^ l * h.pr i)‖ ≤ M (i, true) l * e := fun i l hl => by
    have h1 := hest (i, true) l hl
    rwa [hfirst, hlast, ite_eq_right (by decide), ite_eq_left rfl] at h1
  refine ⟨(∑ i : Unit, ∑ l ∈ Finset.range d, (c * wt (Q (i, false) l) + c * wt (Q (i, true) l))) + 1, ?_, ?_⟩
  · have : 0 ≤ ∑ i : Unit, ∑ l ∈ Finset.range d, (c * wt (Q (i, false) l) + c * wt (Q (i, true) l)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
        add_nonneg (mul_nonneg hc0 (wt_nonneg _)) (mul_nonneg hc0 (wt_nonneg _))
    linarith
  intro U hU U' hU'
  obtain ⟨t, ht1, ht2, rfl⟩ := hc U hU
  obtain ⟨t', ht1', ht2', rfl⟩ := hc U' hU'
  refine ⟨∑ i : Unit, ∑ l ∈ Finset.range d, (t i l • Q (i, false) l + t' i l • Q (i, true) l), ?_, ?_, ?_⟩
  · refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun l _ => ?_
    rcases Nat.lt_or_ge l B with hl | hl
    · rw [ht2 i l hl, ht2' i l hl, zero_smul, zero_smul, add_zero]
      exact dvd_zero _
    · rw [smul_eq_C_mul, smul_eq_C_mul]
      exact dvd_add ((dvd_qpoly _ d _ hl).mul_left _) ((dvd_qpoly _ d _ hl).mul_left _)
  · refine le_trans ((wt_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (wt_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => ?_))) (le_add_of_nonneg_right zero_le_one)
    refine (wt_add_le _ _).trans ?_
    rw [wt_smul, wt_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right (ht1 i l) (wt_nonneg _))
      (mul_le_mul_of_nonneg_right (ht1' i l) (wt_nonneg _))
  · have e1 : dl (N + 1) (∑ i, ∑ l ∈ Finset.range d, t i l • (S ^ l * h.pr i))
        (∑ i, ∑ l ∈ Finset.range d, t' i l • (S ^ l * h.pr i)) =
        ∑ i, ∑ l ∈ Finset.range d,
          (t i l • dl (N + 1) (S ^ l * h.pr i) 0 + t' i l • dl (N + 1) 0 (S ^ l * h.pr i)) := by
      rw [dl_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dl_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← dl_smul, ← dl_smul, ← dl_add, smul_zero, smul_zero, add_zero, zero_add]
    rw [e1, map_sum, ← Finset.sum_sub_distrib]
    refine le_trans ?_ heM
    rw [hMM, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have e2 : aeval W (t i l • Q (i, false) l + t' i l • Q (i, true) l) -
        (t i l • dl (N + 1) (S ^ l * h.pr i) 0 + t' i l • dl (N + 1) 0 (S ^ l * h.pr i)) =
        t i l • (aeval W (Q (i, false) l) - dl (N + 1) (S ^ l * h.pr i) 0) +
          t' i l • (aeval W (Q (i, true) l) - dl (N + 1) 0 (S ^ l * h.pr i)) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      abel
    rw [e2, add_mul, mul_assoc, mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      rcases Nat.lt_or_ge l B with hl | hl
      · rw [ht2 i l hl, norm_zero, zero_mul]
        exact mul_nonneg hc0 (mul_nonneg (hM0 _ _) he0.le)
      · exact mul_le_mul (ht1 i l) (hestf i l hl) (norm_nonneg _) hc0
    · rw [norm_smul]
      rcases Nat.lt_or_ge l B with hl | hl
      · rw [ht2' i l hl, norm_zero, zero_mul]
        exact mul_nonneg hc0 (mul_nonneg (hM0 _ _) he0.le)
      · exact mul_le_mul (ht1' i l) (hestt i l hl) (norm_nonneg _) hc0

end ISP.A5C
