import ISP.AllCOp
import ISP.AllCTv

/-!
# The powers of the compressions of `T` (Lemma 10.4)

`TV d` are the operators `B_i`, scalings `β_i`, exponents and test vectors of the infinite blocks, `A_i = β_i B_i`, and
`TV.Good` contains the bounds for `ζ^i`: `3 (r+2)^{r+1} ζ^i_r 2^r` is at most `‖A_i^{r+1}‖`, and at most `1/(C̄_{2r+3}
M)` for `M = 1` and for the norms `M` of the first test vectors with `m_l ≤ r + 3`. The constants in the estimates, and
so the conditions for `ζ^i`, differ from those in the paper, which has `(r+1)^{r+1}`; the form is the same.

Let `i` be an infinite block and `Z` a set of blocks all of whose infinite members have numbers `> i`.
* `norm_cp_tail`: `‖T_Z^r P_Z‖ ≤ 3 (r+2)^{r+1} ζ^i_r` for `r ≥ 4 (i+1)`; `cp_tail_pow`, `cp_tail_C`: the consequences.

Let `Split d i V R Y` hold: `V = R ∪ {i} ∪ Y`, where `R` are the blocks of `V` below `i`, and all infinite blocks of `V`
other than `i` have numbers `> i`.
* `row`: the component in `i` is `A_i^m x_i + ∑_{1 ≤ s ≤ m} γ_s A_i^{m-s} u_i`, where `γ_s` does not depend on `m`.
* `below_bound`: for the exponents `m_n` the vector `T_V^{m_n} x` is `O(‖A_i^{m_n}‖)`.
-/

set_option linter.unusedSectionVars false

namespace ISP.AllC

open CountOp Filter Topology Finset DistG57
open scoped InnerProductSpace

/-! ### Blocks -/

theorem toEll2_diag {b : Bool} (hb : b = true) (X : ell2 →L[ℂ] ell2) (k : ℕ) (y : BlockSp b) :
    toEll2 hb ((diagOp b X ^ k) y) = (X ^ k) (toEll2 hb y) := by
  subst hb
  rfl

theorem toEll2_uB {b : Bool} (hb : b = true) (x : ell2) : toEll2 hb (uB b x) = x := by
  subst hb
  rfl

/-! ### A sum of inverse squares -/

theorem sum_sq_le (F : Finset ℕ) (hF : 0 ∉ F) : ∑ k ∈ F, 1 / (4 * ((k : ℝ) + 1) ^ 2) ≤ 1 / 4 := by
  let g : ℕ → ℝ := fun k => if k = 0 then 0 else 1 / (4 * ((k : ℝ) + 1) ^ 2)
  have h1 : ∀ M : ℕ, ∑ k ∈ range (M + 1), g k ≤ 1 / 4 * (1 - 1 / ((M : ℝ) + 1)) := fun M => by
    induction M with
    | zero => simp [g]
    | succ M ih =>
      rw [sum_range_succ]
      have h2 : g (M + 1) ≤ 1 / 4 * (1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 2)) := by
        have h3 : g (M + 1) = 1 / (4 * ((M : ℝ) + 2) ^ 2) := by
          simp only [g, Nat.succ_ne_zero, ite_false]
          push_cast
          ring
        rw [h3, div_sub_div _ _ (by positivity) (by positivity), mul_one, one_mul, ← mul_div_assoc,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) M]
      have h4 : ((M + 1 : ℕ) : ℝ) + 1 = (M : ℝ) + 2 := by push_cast; ring
      rw [h4]
      linarith
  have h5 : ∑ k ∈ F, 1 / (4 * ((k : ℝ) + 1) ^ 2) = ∑ k ∈ F, g k := sum_congr rfl fun k hk => by
    have : k ≠ 0 := fun h => hF (h ▸ hk)
    simp [g, this]
  obtain ⟨M, hM⟩ := F.exists_nat_subset_range
  rw [h5]
  refine (sum_le_sum_of_subset_of_nonneg (hM.trans (range_subset_range.2 (Nat.le_succ M))) fun k _ _ => ?_).trans
    ((h1 M).trans ?_)
  · dsimp only [g]
    split_ifs <;> positivity
  · have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith

/-! ### The operators in the infinite blocks -/

/-- Operators, scalings, exponents and test vectors of the infinite blocks. -/
structure TV where
  B : ℕ → ell2 →L[ℂ] ell2
  β : ℕ → ℝ
  m : ℕ → ℕ → ℕ
  ψ : ℕ → ℕ → ℕ → ell2
  φ : ℕ → ℕ → ℕ → ell2

/-- `M` is `1` or the norm of a first test vector with exponent at most `r + 3`. -/
def TV.Mu (t : TV) (i r : ℕ) (M : ℝ) : Prop :=
  M = 1 ∨ ∃ l, 2 ≤ l ∧ t.m i l ≤ r + 3 ∧ (M = ‖t.ψ i l 1‖ ∨ M = ‖t.φ i l 1‖)

/-- The properties of the blocks, and the bounds for `ζ`. -/
structure TV.Good (t : TV) (d : Dat) : Prop where
  trans : ∀ i, d.κ i = true → IsTransitive (t.B i)
  B_le : ∀ i, d.κ i = true → ‖t.B i‖ ≤ 1
  β_pos : ∀ i, d.κ i = true → 0 < t.β i
  β_le : ∀ i, d.κ i = true → t.β i ≤ 1
  A_eq : ∀ i, d.κ i = true → d.A i = (t.β i : ℂ) • t.B i
  tv : ∀ i, d.κ i = true → TVProps (t.B i) (d.u i) (t.m i) (t.ψ i)
  dtv : ∀ i, d.κ i = true → DualTVProps (t.B i) (d.v i) (t.m i) (t.φ i)
  u_ne : ∀ i, d.κ i = true → d.u i ≠ 0
  v_ne : ∀ i, d.κ i = true → d.v i ≠ 0
  ζ_pow : ∀ i, d.κ i = true → ∀ r : ℕ, 3 * ((r : ℝ) + 2) ^ (r + 1) * d.ζ i r * 2 ^ r ≤ ‖d.A i ^ (r + 1)‖
  ζ_C : ∀ i, d.κ i = true → ∀ (r : ℕ) (M : ℝ), t.Mu i r M →
    3 * ((r : ℝ) + 2) ^ (r + 1) * d.ζ i r * 2 ^ r * (barRatioConst (d.A i) (t.m i) (2 * r + 3) * M) ≤ 1

theorem bar_mono (A : ell2 →L[ℂ] ell2) (m : ℕ → ℕ) : Monotone (barRatioConst A m) := fun _ _ h =>
  Finset.sup'_le _ _ fun _ hk => WFFinProof.ratioConst_le_barRatioConst A m
    ((Nat.lt_succ_iff.1 (mem_range.1 hk)).trans h)

namespace TV.Good

variable {d : Dat} {t : TV}

theorem ratio_nonneg (h : t.Good d) {i : ℕ} (hi : d.κ i = true) (s : ℕ) : 0 ≤ ratioConst (d.A i) (t.m i) s := by
  rw [h.A_eq i hi]
  exact AllC.ratio_nonneg (h.B_le i hi) (h.tv i hi) (h.β_pos i hi) s

theorem one_le_bar (h : t.Good d) {i : ℕ} (hi : d.κ i = true) (n : ℕ) : 1 ≤ barRatioConst (d.A i) (t.m i) n := by
  refine le_trans ?_ (WFFinProof.ratioConst_le_barRatioConst _ _ (Nat.zero_le n))
  rw [h.A_eq i hi]
  obtain ⟨_, _, _, _, hBpos⟩ := (h.tv i hi).2.1
  have h1 := DistG3.inv_pow_le_ratioConst (h.β_pos i hi) (h.B_le i hi) (h.tv i hi).1 (fun n => (hBpos n).1)
    (h.tv i hi).2.2.1 0
  rwa [pow_zero, inv_one] at h1

theorem pow_pos' (h : t.Good d) {i : ℕ} (hi : d.κ i = true) (n : ℕ) : 0 < ‖d.A i ^ t.m i n‖ := by
  rw [h.A_eq i hi]
  exact norm_pow_pos (h.tv i hi) (h.β_pos i hi) n

/-- `‖A^{m_n - s}‖ ≤ C_s ‖A^{m_n}‖`. -/
theorem pow_sub_le (h : t.Good d) {i : ℕ} (hi : d.κ i = true) {n s : ℕ} (hs : s ≤ t.m i n) :
    ‖d.A i ^ (t.m i n - s)‖ ≤ ratioConst (d.A i) (t.m i) s * ‖d.A i ^ t.m i n‖ := by
  have h1 := h.pow_pos' hi n
  rw [← div_le_iff₀ h1]
  have h2 := CountReal.norm_pow_sub_div_le_ratioConst (h.β_pos i hi) (h.tv i hi).2.2.1 hs
  rwa [← h.A_eq i hi] at h2

end TV.Good

/-! ### The tail bound -/

section Tail

variable {d : Dat} {t : TV} (hd : d.Good) (ht : t.Good d) {i : ℕ} (hi : d.κ i = true) {Z : Set ℕ}
  (hZ : ∀ k ∈ Z, d.κ k = true → i < k)
include hd ht hi hZ

open Dat

theorem norm_cp_tail {r : ℕ} (hr : 4 * (i + 1) ≤ r) :
    ‖(pr d).cp (d.op hd) Z r‖ ≤ 3 * ((r : ℝ) + 2) ^ (r + 1) * d.ζ i r := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set Λ : Finset ℕ := (range r).filter fun k => k ∈ Z ∧ 4 * (k + 1) ≤ r with hΛ
  have hmem : ∀ k, k ∈ Λ ↔ k ∈ Z ∧ 4 * (k + 1) ≤ r := fun k => by
    rw [hΛ, mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hcard : 4 * Λ.card ≤ r := by
    have h1 : Λ ⊆ range (r / 4) := fun k hk => mem_range.2 (by have := ((hmem k).1 hk).2; omega)
    have h2 := card_le_card h1
    rw [card_range] at h2
    omega
  have hcard' : (Λ.card : ℝ) ≤ r / 2 := by
    have : (4 * Λ.card : ℝ) ≤ r := by exact_mod_cast hcard
    linarith [Nat.cast_nonneg (α := ℝ) Λ.card]
  have hζ0 := hd.ζ_nonneg i r
  let a : ℕ → ℝ := fun k => if d.κ k = true then 1 / (4 * ((k : ℝ) + 1) ^ 2) else 0
  have ha : ∀ k, 0 ≤ a k := fun k => by
    dsimp only [a]
    split_ifs <;> positivity
  have hsum : ∑ k ∈ Λ, a k ≤ 1 / 2 := by
    dsimp only [a]
    rw [← sum_filter]
    refine (sum_sq_le _ fun h => ?_).trans (by norm_num)
    have h1 := mem_filter.1 h
    exact Nat.not_lt_zero i (hZ 0 ((hmem 0).1 h1.1).1 h1.2)
  have hoff : ∀ (A : Set ℕ) (k : ℕ), k ∉ A → ‖(pr d).P A * d.op hd * (pr d).P {k}‖ ≤ 1 := fun A k hk =>
    (norm_off_le hd (Set.disjoint_singleton_right.2 hk)).trans (by norm_num)
  have h1 := (pr d).norm_cp_le (d.op hd) (triangular hd) ha hζ0 hoff (norm_op_le hd) (Z := Z) hr1 hcard' hsum
    (fun k _ b => (norm_cp_single_le hd k b).trans (norm_diag_pow_le_one hd k b))
    (fun k hk b hb hab => by
      refine (norm_cp_single_le hd k b).trans ?_
      rcases Bool.eq_false_or_eq_true (d.κ k) with hκ | hκ
      · refine (diag_pow_true hκ b).trans ((hd.A_ζ k hκ i (hZ k ((hmem k).1 hk).1 hκ) hi b hb).trans
          (hd.ζ_anti i hi ?_))
        dsimp only [a] at hab
        rw [ite_eq_left hκ, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at hab
        have h2 : (r : ℝ) ≤ ((4 * (k + 1) ^ 2 * b : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast h2
      · rw [diag_pow_false hκ hb, norm_zero]
        exact hζ0)
    (norm_cut_sub_le hd (fun k hk => ((hmem k).1 (mem_coe.1 hk)).1) hζ0
      (fun k hk hkΛ => by
        have h3 : r < 4 * (k + 1) := by
          by_contra h
          exact hkΛ (mem_coe.2 ((hmem k).2 ⟨hk, not_lt.1 h⟩))
        rcases Bool.eq_false_or_eq_true (d.κ k) with hκ | hκ
        · have h4 := diag_pow_true hκ 1
          rw [pow_one, pow_one] at h4
          have h5 := hd.A_ζ k hκ i (hZ k hk hκ) hi 1 le_rfl
          rw [pow_one] at h5
          refine h4.trans (h5.trans (hd.ζ_anti i hi ?_))
          nlinarith
        · have h4 := diag_pow_false hκ le_rfl
          rw [pow_one] at h4
          rw [h4, norm_zero]
          exact hζ0)
      (fun q hq p hp hqp hlt => by
        have h3 : r < 4 * (max q p + 1) := by
          by_contra h
          have h4 := not_lt.1 h
          have h5 : 4 * (q + 1) ≤ r := le_trans (by have := le_max_left q p; omega) h4
          have h6 : 4 * (p + 1) ≤ r := le_trans (by have := le_max_right q p; omega) h4
          rcases hqp with h7 | h7
          · exact h7 (mem_coe.2 ((hmem q).2 ⟨hq, h5⟩))
          · exact h7 (mem_coe.2 ((hmem p).2 ⟨hp, h6⟩))
        have h4 : i < max q p := by omega
        exact ((coup_le_max hd hlt h4).2 hi).trans
          (mul_le_mul_of_nonneg_right (hd.ζ_anti i hi h3.le) (q4_nonneg _))))
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hζ0)
  have hbase : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith
  have h2 : ((r : ℝ) + 2) ^ Λ.card ≤ ((r : ℝ) + 2) ^ (r + 1) := pow_le_pow_right₀ hbase (by omega)
  have h3 : (2 : ℝ) ^ r ≤ ((r : ℝ) + 2) ^ r := pow_le_pow_left₀ (by norm_num) (by linarith) r
  have h4 : (r : ℝ) * 2 ^ r ≤ ((r : ℝ) + 2) ^ (r + 1) := by
    rw [pow_succ']
    exact mul_le_mul (by linarith) h3 (by positivity) (by positivity)
  linarith

theorem cp_tail_pow {r : ℕ} (hr : 4 * (i + 1) ≤ r) :
    ‖(pr d).cp (d.op hd) Z r‖ * 2 ^ r ≤ ‖d.A i ^ (r + 1)‖ :=
  (mul_le_mul_of_nonneg_right (norm_cp_tail hd ht hi hZ hr) (by positivity)).trans (ht.ζ_pow i hi r)

theorem cp_tail_C {r : ℕ} (hr : 4 * (i + 1) ≤ r) {M : ℝ} (hM : t.Mu i r M) :
    ‖(pr d).cp (d.op hd) Z r‖ * (barRatioConst (d.A i) (t.m i) (2 * r + 3) * M) ≤ (2 ^ r : ℝ)⁻¹ := by
  have hM0 : 0 ≤ M := by
    rcases hM with rfl | ⟨l, _, _, rfl | rfl⟩
    · exact zero_le_one
    · exact norm_nonneg _
    · exact norm_nonneg _
  have hC0 : 0 ≤ barRatioConst (d.A i) (t.m i) (2 * r + 3) := zero_le_one.trans (ht.one_le_bar hi _)
  have h1 := ht.ζ_C i hi r M hM
  have h2 := norm_cp_tail hd ht hi hZ hr
  rw [← one_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ h1
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hC0 hM0)
  have h4 : (0 : ℝ) ≤ 2 ^ r := by positivity
  calc _ ≤ 3 * ((r : ℝ) + 2) ^ (r + 1) * d.ζ i r * (barRatioConst (d.A i) (t.m i) (2 * r + 3) * M) * 2 ^ r :=
        mul_le_mul_of_nonneg_right h3 h4
    _ = _ := by ring

theorem summable_cp : Summable fun r : ℕ => ‖(pr d).cp (d.op hd) Z r‖ * barRatioConst (d.A i) (t.m i) (2 * r + 3) := by
  rw [← summable_nat_add_iff (4 * (i + 1))]
  refine Summable.of_nonneg_of_le (fun r => mul_nonneg (norm_nonneg _) (zero_le_one.trans (ht.one_le_bar hi _)))
    (fun r => ?_) ((summable_nat_add_iff (4 * (i + 1))).2 CountReal.summable_inv_two_pow)
  have h1 := cp_tail_C hd ht hi hZ (r := r + 4 * (i + 1)) (Nat.le_add_left _ _) (Or.inl rfl)
  rwa [mul_one] at h1

end Tail

/-! ### The component in one block -/

/-- `V = R ∪ {i} ∪ Y`; `R` lies below `i`, no block of `Y` is below or equal to `i`, and the other infinite blocks of
`V` have numbers `> i`. -/
structure Split (d : Dat) (i : ℕ) (R Y : Set ℕ) : Prop where
  below : ∀ q ∈ R, d.ord.lt q i
  notBelow : ∀ q ∈ Y, ¬ d.ord.le q i
  numR : ∀ k ∈ R, d.κ k = true → i < k
  numY : ∀ k ∈ Y, d.κ k = true → i < k

namespace Split

variable {d : Dat} {i : ℕ} {R Y : Set ℕ} (h : Split d i R Y)
include h

theorem notMem : i ∉ R := fun hi => @lt_irrefl ℕ d.ord.toPreorder i (h.below i hi)

theorem disj : Disjoint (R ∪ {i}) Y := by
  refine Set.disjoint_left.2 fun k hk hkY => h.notBelow k hkY ?_
  rcases hk with hk | hk
  · exact @le_of_lt ℕ d.ord.toPreorder _ _ (h.below k hk)
  · rw [Set.mem_singleton_iff.1 hk]
    exact d.ord.le_refl i

/-- A block that is not below `i` is not below a block of `R ∪ {i}`. -/
theorem tri (hd : d.Good) {B A : Set ℕ} (hB : ∀ k ∈ B, ¬ d.ord.le k i) (hA : A ⊆ R ∪ {i}) :
    (Dat.pr d).P B * d.op hd * (Dat.pr d).P A = 0 :=
  Dat.triangular hd _ _ fun k hk p hp hle => hB k hk (d.ord.le_trans _ _ _ hle (by
    rcases hA hp with hp | hp
    · exact @le_of_lt ℕ d.ord.toPreorder _ _ (h.below p hp)
    · rw [Set.mem_singleton_iff.1 hp]
      exact d.ord.le_refl i))

theorem tri_i (hd : d.Good) : (Dat.pr d).P {i} * d.op hd * (Dat.pr d).P R = 0 :=
  Dat.triangular hd _ _ fun k hk p hp hle => by
    rw [Set.mem_singleton_iff.1 hk] at hle
    exact @lt_irrefl ℕ d.ord.toPreorder i (@lt_of_le_of_lt ℕ d.ord.toPreorder _ _ _ hle (h.below p hp))

theorem tri_iY (hd : d.Good) : (Dat.pr d).P ({i} ∪ Y) * d.op hd * (Dat.pr d).P R = 0 := by
  rw [(Dat.pr d).add _ _ (h.disj.mono_left Set.subset_union_right), add_mul, add_mul, h.tri_i hd,
    h.tri hd h.notBelow Set.subset_union_left, add_zero]

end Split

section Row

variable {d : Dat} {t : TV} (hd : d.Good) (ht : t.Good d) {i : ℕ} (hi : d.κ i = true) {R Y : Set ℕ}
  (hs : Split d i R Y)

open Dat

/-- The vector `u_i` in the block space. -/
noncomputable def uVec (d : Dat) (i : ℕ) : CountSp d.κ := lpIncl d.κ i (uB (d.κ i) (d.u i))

/-- The part of `T` from `Y` to the block `i` has range in `ℂ u_i`. -/
theorem exists_functional (hiY : i ∉ Y) (hu : uVec d i ≠ 0) :
    ∃ g : CountSp d.κ →L[ℂ] ℂ, ∀ x, ((pr d).P {i} * d.op hd * (pr d).P Y) x = g x • uVec d i := by
  classical
  set X := (pr d).P {i} * d.op hd * (pr d).P Y with hX
  let S : Submodule ℂ (CountSp d.κ) := Submodule.span ℂ {uVec d i}
  have hS : IsClosed (S : Set (CountSp d.κ)) := Submodule.closed_of_finiteDimensional S
  have hmem : ∀ x, X x ∈ S := fun x => by
    have h1 : X = ∑' z, (pr d).P {i} * d.cop z * (pr d).P Y := by
      rw [hX, comp_op, proj_diag hd (Set.disjoint_singleton_left.2 hiY), zero_add]
    have h2 : Summable fun z => (pr d).P {i} * d.cop z * (pr d).P Y := ((summable_cop hd).mul_left _).mul_right _
    have h3 : HasSum (fun z => ((pr d).P {i} * d.cop z * (pr d).P Y) x) (X x) := by
      rw [h1]
      exact h2.hasSum.mapL (ContinuousLinearMap.apply ℂ (CountSp d.κ) x)
    refine hS.mem_of_tendsto h3 (Eventually.of_forall fun s => S.sum_mem fun z _ => ?_)
    by_cases hz : z.1 ∈ ({i} : Set ℕ) ∧ z.2 ∈ Y
    · rw [proj_cop_mem z _ _ hz.1 hz.2]
      obtain ⟨q, p⟩ := z
      have hq : q = i := Set.mem_singleton_iff.1 hz.1
      subst hq
      rw [cop]
      split_ifs
      · change lpIncl d.κ q (d.coup q p (x p)) ∈ S
        have h4 : d.coup q p (x p) = (d.e q p * fB (d.κ p) (d.v p) (x p)) • uB (d.κ q) (d.u q) := by
          rw [coup, smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
        rw [h4, map_smul]
        exact S.smul_mem _ (Submodule.mem_span_singleton_self _)
      · exact S.zero_mem
    · rw [proj_cop z _ _ (not_and_or.1 hz)]
      exact S.zero_mem
  have hne : (⟪uVec d i, uVec d i⟫_ℂ : ℂ) ≠ 0 := inner_self_ne_zero.2 hu
  refine ⟨(⟪uVec d i, uVec d i⟫_ℂ)⁻¹ • (innerSL ℂ (uVec d i) ∘L X), fun x => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hmem x)
  rw [smul_apply, ContinuousLinearMap.comp_apply, ← hc]
  change c • uVec d i = ((⟪uVec d i, uVec d i⟫_ℂ)⁻¹ * ⟪uVec d i, c • uVec d i⟫_ℂ) • uVec d i
  rw [inner_smul_right, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

theorem uVec_ne (ht : t.Good d) (hi : d.κ i = true) : uVec d i ≠ 0 := fun h => by
  have h1 : uB (d.κ i) (d.u i) = 0 := lpIncl_injective d.κ i (h.trans (map_zero _).symm)
  refine ht.u_ne i hi ?_
  rw [← toEll2_uB hi (d.u i), h1, map_zero]

/-- The coefficients `γ_s`. -/
noncomputable def gam (g : CountSp d.κ →L[ℂ] ℂ) (Y : Set ℕ) (x : CountSp d.κ) (s : ℕ) : ℂ :=
  if s = 0 then 0 else g ((pr d).cp (d.op hd) Y (s - 1) x)

include hs in
/-- **The component in the block `i`.** -/
theorem row {g : CountSp d.κ →L[ℂ] ℂ} (hg : ∀ x, ((pr d).P {i} * d.op hd * (pr d).P Y) x = g x • uVec d i)
    (x : CountSp d.κ) (m : ℕ) :
    toEll2 hi ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x i) = (d.A i ^ m) (toEll2 hi (x i)) +
      ∑ s ∈ Icc 1 m, gam hd g Y x s • (d.A i ^ (m - s)) (d.u i) := by
  have h1 := DFunLike.congr_fun ((pr d).cp_comp (d.op hd) hs.notMem hs.disj (hs.tri_i hd)
    (hs.tri hd hs.notBelow subset_rfl) m) x
  have h2 : ∀ y : CountSp d.κ, ((pr d).P {i} y) i = y i := fun y => lpProjOn_apply_mem d.κ (Set.mem_singleton i) y
  have h3 : (pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x i = (d.diag i ^ m) (x i) +
      ∑ j ∈ range m, g ((pr d).cp (d.op hd) Y (m - 1 - j) x) • (d.diag i ^ j) (uB (d.κ i) (d.u i)) := by
    rw [← h2, show (pr d).P {i} ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x) =
      ((pr d).P {i} * (pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m) x from rfl, h1, add_apply, _root_.sum_apply]
    change (pr d).cp (d.op hd) {i} m x i + _ = _
    rw [cp_single, lpIncl_apply_self, lp_sum_apply]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    change (pr d).cp (d.op hd) {i} j (((pr d).P {i} * d.op hd * (pr d).P Y) ((pr d).cp (d.op hd) Y (m - 1 - j) x)) i = _
    rw [hg, map_smul]
    change g _ • (pr d).cp (d.op hd) {i} j (uVec d i) i = _
    rw [cp_single, lpIncl_apply_self, uVec, lpIncl_apply_self]
  rw [h3, map_add, map_sum, Dat.diag, toEll2_diag]
  congr 1
  refine sum_nbij' (fun j => m - j) (fun s => m - s) (fun j hj => ?_) (fun s hs => ?_) (fun j hj => ?_) (fun s hs => ?_)
    fun j hj => ?_
  · have := mem_range.1 hj
    exact mem_Icc.2 ⟨by omega, by omega⟩
  · have := mem_Icc.1 hs
    exact mem_range.2 (by omega)
  · have := mem_range.1 hj
    omega
  · have := mem_Icc.1 hs
    omega
  · have := mem_range.1 hj
    rw [map_smul, toEll2_diag, toEll2_uB, gam, ite_eq_right (by omega), show m - (m - j) = j by omega,
      show m - j - 1 = m - 1 - j by omega]

include hs in
/-- The component in `Y`. -/
theorem comp_Y (m : ℕ) : (pr d).P Y * (pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m = (pr d).cp (d.op hd) Y m := by
  rw [(pr d).cp_union (d.op hd) hs.disj (hs.tri hd hs.notBelow subset_rfl), mul_add, mul_add,
    ← (pr d).P_cp (d.op hd) (R ∪ {i}) m, ← mul_assoc, (pr d).mul_disj hs.disj.symm, zero_mul, zero_add, (pr d).P_cp,
    mul_sum]
  refine (add_eq_left).2 (sum_eq_zero fun j _ => ?_)
  have h0 : (pr d).P Y * (pr d).cp (d.op hd) (R ∪ {i}) j = 0 := by
    rw [← (pr d).P_cp (d.op hd) (R ∪ {i}) j, ← mul_assoc, (pr d).mul_disj hs.disj.symm, zero_mul]
  rw [← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]

variable {g : CountSp d.κ →L[ℂ] ℂ}

theorem norm_gam_succ_le (x : CountSp d.κ) (r : ℕ) :
    ‖gam hd g Y x (r + 1)‖ ≤ ‖g‖ * ‖x‖ * ‖(pr d).cp (d.op hd) Y r‖ := by
  rw [gam, ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel]
  refine (g.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans
    (le_of_eq ?_))
  ring

include ht hi hs in
/-- `∑ |γ_s| C̄_{2s+1} < ∞`. -/
theorem summable_gam (x : CountSp d.κ) :
    Summable fun s : ℕ => ‖gam hd g Y x s‖ * barRatioConst (d.A i) (t.m i) (2 * s + 1) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun r => mul_nonneg (norm_nonneg _) (zero_le_one.trans (ht.one_le_bar hi _)))
    (fun r => ?_) ((summable_cp hd ht hi hs.numY).mul_left (‖g‖ * ‖x‖))
  have h1 := mul_le_mul_of_nonneg_right (norm_gam_succ_le hd (g := g) (Y := Y) x r)
    (zero_le_one.trans (ht.one_le_bar hi (2 * r + 3)))
  rw [show 2 * (r + 1) + 1 = 2 * r + 3 by ring]
  exact h1.trans (le_of_eq (mul_assoc _ _ _))

include ht hi hs in
/-- The size of the component in the block `i`. -/
theorem norm_row_le (hg : ∀ x, ((pr d).P {i} * d.op hd * (pr d).P Y) x = g x • uVec d i) (x : CountSp d.κ) (m : ℕ) :
    ‖(pr d).P {i} ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x)‖ ≤
      ∑ s ∈ range (m + 1), (if s = 0 then ‖x‖ else ‖gam hd g Y x s‖ * ‖d.u i‖) * ‖d.A i ^ (m - s)‖ := by
  have h1 : (pr d).P {i} ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x) =
      lpIncl d.κ i ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x i) := by
    have h2 := cp_single hd i 0 ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x)
    rwa [ProjSys.cp_zero, pow_zero] at h2
  have hb : ∑ s ∈ Icc 1 m, ‖gam hd g Y x s‖ * ‖d.u i‖ * ‖d.A i ^ (m - s)‖ =
      ∑ r ∈ range m, ‖gam hd g Y x (r + 1)‖ * ‖d.u i‖ * ‖d.A i ^ (m - (r + 1))‖ :=
    sum_nbij' (fun s => s - 1) (fun r => r + 1) (fun s hs => mem_range.2 (by have := mem_Icc.1 hs; omega))
      (fun r hr => mem_Icc.2 (by have := mem_range.1 hr; omega)) (fun s hs => by have := mem_Icc.1 hs; omega)
      (fun r _ => Nat.add_sub_cancel r 1) fun s hs => by
        have := mem_Icc.1 hs
        rw [show s - 1 + 1 = s by omega]
  rw [h1, norm_lpIncl, ← (toEll2 hi).norm_map, row hd hi hs hg, sum_range_succ']
  refine (norm_add_le _ _).trans ((add_comm _ _).trans_le (add_le_add ?_ ?_))
  · simp only [Nat.succ_ne_zero, ite_false]
    rw [← hb]
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    rw [norm_smul, mul_assoc, mul_comm ‖d.u i‖]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
  · rw [ite_eq_left rfl, Nat.sub_zero, mul_comm]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [(toEll2 hi).norm_map]
    exact norm_coord_le d.κ x i

include ht hi hs in
/-- **The powers for the exponents `m_n`**: the vector `T_V^{m_n} x` is `O(‖A_i^{m_n}‖)`. -/
theorem below_bound (hg : ∀ x, ((pr d).P {i} * d.op hd * (pr d).P Y) x = g x • uVec d i) (x : CountSp d.κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 4 * (i + 1) ≤ t.m i n →
      ‖(pr d).cp (d.op hd) (R ∪ {i} ∪ Y) (t.m i n) x‖ ≤ K * ‖d.A i ^ t.m i n‖ := by
  set C := barRatioConst (d.A i) (t.m i) with hC
  have hC1 : ∀ n, 1 ≤ C n := ht.one_le_bar hi
  have hC0 : ∀ n, 0 ≤ C n := fun n => zero_le_one.trans (hC1 n)
  have hCm : Monotone C := bar_mono _ _
  let ρ : ℕ → ℝ := fun j => ‖(pr d).cp (d.op hd) R j‖
  let γ : ℕ → ℝ := fun s => if s = 0 then ‖x‖ else ‖gam hd g Y x s‖ * ‖d.u i‖
  have hγ0 : ∀ s, 0 ≤ γ s := fun s => by
    dsimp only [γ]
    split_ifs <;> positivity
  have hsR := summable_cp hd ht hi hs.numR
  have hsG := (summable_gam hd ht hi hs (g := g) x).mul_right ‖d.u i‖
  set S1 := ∑' r, ‖(pr d).cp (d.op hd) R r‖ * C (2 * r + 3) with hS1
  set S2 := ‖x‖ * C 1 + ∑' s, ‖gam hd g Y x s‖ * C (2 * s + 1) * ‖d.u i‖ with hS2
  have hR : ∀ n, ∑ j ∈ range n, ρ j * C (2 * j + 1) ≤ S1 := fun n => by
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hCm (by omega : 2 * j + 1 ≤ 2 * j + 3))
      (norm_nonneg _)).trans ?_
    exact hsR.sum_le_tsum _ fun j _ => mul_nonneg (norm_nonneg _) (hC0 _)
  have hG : ∀ n, ∑ s ∈ range n, γ s * C (2 * s + 1) ≤ S2 := fun n => by
    have h1 : ∀ s ∈ range n, γ s * C (2 * s + 1) ≤
        (if s = 0 then ‖x‖ * C 1 else 0) + ‖gam hd g Y x s‖ * C (2 * s + 1) * ‖d.u i‖ := fun s _ => by
      dsimp only [γ]
      split_ifs with h0
      · subst h0
        have : 0 ≤ ‖gam hd g Y x 0‖ * C (2 * 0 + 1) * ‖d.u i‖ :=
          mul_nonneg (mul_nonneg (norm_nonneg _) (hC0 _)) (norm_nonneg _)
        simpa using this
      · rw [zero_add]
        exact le_of_eq (by ring)
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ (hsG.sum_le_tsum _ fun s _ => mul_nonneg (mul_nonneg (norm_nonneg _) (hC0 _)) (norm_nonneg _))
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (norm_nonneg _) (hC0 _)
  have hS1' : 0 ≤ S1 := by simpa using hR 0
  have hS2' : 0 ≤ S2 := by simpa using hG 0
  refine ⟨‖x‖ + S1 * S2 + S2 + ‖x‖, by positivity, fun n hn => ?_⟩
  set m := t.m i n with hm
  set M := ‖d.A i ^ m‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  have hα : ∀ r ≤ m, ‖d.A i ^ (m - r)‖ ≤ C r * M := fun r hr =>
    (ht.pow_sub_le hi hr).trans (mul_le_mul_of_nonneg_right (WFFinProof.ratioConst_le_barRatioConst _ _ le_rfl) hM0)
  have hA1 : ‖d.A i ^ (m + 1)‖ ≤ M := by
    rw [pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left hM0 (hd.A_le i hi))
  have htail : ∀ {Z : Set ℕ}, (∀ k ∈ Z, d.κ k = true → i < k) → ‖(pr d).cp (d.op hd) Z m x‖ ≤ ‖x‖ * M := fun hZ => by
    have h1 := (cp_tail_pow hd ht hi hZ hn).trans hA1
    have h2 := (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_two (α := ℝ)))).trans h1
    rw [mul_comm]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
  -- the three components
  have hY : ‖(pr d).P Y ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x)‖ ≤ ‖x‖ * M := by
    have h1 := DFunLike.congr_fun (comp_Y hd hs m) x
    change (pr d).P Y ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x) = _ at h1
    rw [h1]
    exact htail hs.numY
  have hI : ‖(pr d).P {i} ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x)‖ ≤ S2 * M := by
    refine (norm_row_le hd ht hi hs hg x m).trans ?_
    have h1 : ∀ s ∈ range (m + 1), γ s * ‖d.A i ^ (m - s)‖ ≤ γ s * C (2 * s + 1) * M := fun s hsm => by
      have h2 := hα s (Nat.lt_succ_iff.1 (mem_range.1 hsm))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (hCm (by omega)) hM0)) (hγ0 s)
    refine (sum_le_sum h1).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hG _) hM0
  have hRb : ‖(pr d).P R ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x)‖ ≤ ‖x‖ * M + S1 * S2 * M := by
    have h1 := DFunLike.congr_fun ((pr d).cp_below (d.op hd) hs.notMem hs.disj (hs.tri_i hd)
      (hs.tri hd hs.notBelow subset_rfl) (hs.tri_iY hd) (hs.tri hd hs.notBelow Set.subset_union_right)
      (hs.tri hd hs.notBelow Set.subset_union_left) m) x
    change (pr d).P R ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x) = _ at h1
    rw [h1, add_apply, _root_.sum_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
    · change ‖(pr d).P R ((pr d).cp (d.op hd) (R ∪ Y) m x)‖ ≤ _
      refine (norm_lpProjOn_apply_le d.κ R _).trans (htail fun k hk hκ => ?_)
      rcases hk with hk | hk
      · exact hs.numR k hk hκ
      · exact hs.numY k hk hκ
    · refine le_trans (sum_le_sum fun j hj => ?_) (sum_conv_le (α := fun k => ‖d.A i ^ k‖)
        (fun j => norm_nonneg _) hγ0 hC1 hCm hR hG hM0 hα)
      have hj' := mem_range.1 hj
      change ‖(pr d).cp (d.op hd) R j (((pr d).P R * d.op hd * (pr d).P {i})
        ((pr d).P {i} ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) (m - 1 - j) x)))‖ ≤ _
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have h2 : ‖(pr d).P R * d.op hd * (pr d).P {i}‖ ≤ 1 :=
        (norm_off_le hd (Set.disjoint_singleton_right.2 hs.notMem)).trans (by norm_num)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h2).trans ?_)
      refine (norm_row_le hd ht hi hs hg x (m - 1 - j)).trans (le_of_eq ?_)
      rw [show m - 1 - j + 1 = m - j by omega]
  have hsplit : (pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x = (pr d).P R ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x) +
      (pr d).P {i} ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x) + (pr d).P Y ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x) := by
    have h1 := DFunLike.congr_fun ((pr d).P_cp (d.op hd) (R ∪ {i} ∪ Y) m) x
    change (pr d).P (R ∪ {i} ∪ Y) ((pr d).cp (d.op hd) (R ∪ {i} ∪ Y) m x) = _ at h1
    conv_lhs => rw [← h1, (pr d).add _ _ hs.disj, (pr d).add _ _ (Set.disjoint_singleton_right.2 hs.notMem)]
    rfl
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hRb hI)) hY).trans (le_of_eq ?_))
  ring

end Row

end ISP.AllC
