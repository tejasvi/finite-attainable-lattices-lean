import ISP.Base41F

/-!
# Powers of a block triangular operator with infinitely many blocks

This is the main step of Lemma 10.4 (`lem:Gpath`) of "Attainable lattices after a counterexample to the invariant
subspace problem", version 4, in an abstract form. The blocks are numbered by `ℕ`; the numbering is not related to the
partial order `ord` for which the operator `T` is triangular.

* `ProjSys H`: projections `P A` of norm at most `1` onto the sums of the blocks in `A ⊆ ℕ`. `cut A = P_A T P_A` is the
  compression `T_A`, and `cp A m = T_A^m P_A`.
* `cp_union`: the powers of a `2 × 2` block triangular operator.
* `norm_cp_fin_le`: for a finite set `F` of blocks, `‖T_F^m P_F‖ ≤ (m + 2)^{|F|} ζ` if `m ≥ |F| + r ∑_{k ∈ F} a_k`. Here
  the numbers `a_k` are such that `‖A_k^b‖ ≤ ζ` for `b ≥ 1`, `b ≥ a_k r`. The proof is by induction: a maximal block is
  split off.
* `norm_cp_le`: the bound for an arbitrary set `Z`. The blocks with small numbers form a finite set `Λ` and are treated
  by `norm_cp_fin_le`; the rest `T_Z - T_Λ` is small in norm.
* `cp_comp`: the component of `T_Z^m x` in a block `i`; `cp_below`: the component in the blocks below `i`.

In `norm_cp_fin_le` and `norm_cp_le` it is also assumed that `‖A_k^b‖ ≤ 1` for all `b` and `‖P_A T P_k‖ ≤ 1` for
`k ∉ A`.

In the paper `T_Z^m` is expanded into paths. The decomposition used here gives an estimate of the same form with other
constants, `3 (m + 2)^{m + 1}` in place of `(m + 1)^{m + 1}`, with fewer cases.
-/

set_option linter.unusedSectionVars false

namespace ISP.AllC

open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The projections onto the sums of blocks. -/
structure ProjSys (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The projection onto the sum of the blocks in `A`. -/
  P : Set ℕ → H →L[ℂ] H
  mul : ∀ A B, P A * P B = P (A ∩ B)
  add : ∀ A B, Disjoint A B → P (A ∪ B) = P A + P B
  norm_le : ∀ A, ‖P A‖ ≤ 1

namespace ProjSys

variable (𝒬 : ProjSys H) (T : H →L[ℂ] H)

theorem empty : 𝒬.P ∅ = 0 := by
  have h := 𝒬.add ∅ ∅ (Set.disjoint_empty ∅)
  rw [Set.union_self] at h
  exact left_eq_add.1 h

theorem idem (A : Set ℕ) : 𝒬.P A * 𝒬.P A = 𝒬.P A := by rw [𝒬.mul, Set.inter_self]

theorem mul_sub {A B : Set ℕ} (h : A ⊆ B) : 𝒬.P A * 𝒬.P B = 𝒬.P A := by rw [𝒬.mul, Set.inter_eq_left.2 h]

theorem sub_mul {A B : Set ℕ} (h : A ⊆ B) : 𝒬.P B * 𝒬.P A = 𝒬.P A := by rw [𝒬.mul, Set.inter_eq_right.2 h]

theorem mul_disj {A B : Set ℕ} (h : Disjoint A B) : 𝒬.P A * 𝒬.P B = 0 := by
  rw [𝒬.mul, Set.disjoint_iff_inter_eq_empty.1 h, 𝒬.empty]

/-- The compression `T_A`. -/
def cut (A : Set ℕ) : H →L[ℂ] H := 𝒬.P A * T * 𝒬.P A

/-- `T_A^m P_A`. -/
def cp (A : Set ℕ) (m : ℕ) : H →L[ℂ] H := 𝒬.cut T A ^ m * 𝒬.P A

theorem cp_zero (A : Set ℕ) : 𝒬.cp T A 0 = 𝒬.P A := by rw [cp, pow_zero, one_mul]

theorem cp_succ (A : Set ℕ) (m : ℕ) : 𝒬.cp T A (m + 1) = 𝒬.cut T A * 𝒬.cp T A m := by
  rw [cp, cp, pow_succ', mul_assoc]

theorem P_cp (A : Set ℕ) (m : ℕ) : 𝒬.P A * 𝒬.cp T A m = 𝒬.cp T A m := by
  cases m with
  | zero => rw [cp_zero, 𝒬.idem]
  | succ m => rw [cp_succ, cut, ← mul_assoc, ← mul_assoc, ← mul_assoc, 𝒬.idem]

theorem cp_P (A : Set ℕ) (m : ℕ) : 𝒬.cp T A m * 𝒬.P A = 𝒬.cp T A m := by rw [cp, mul_assoc, 𝒬.idem]

theorem cp_empty (m : ℕ) : 𝒬.cp T ∅ m = 0 := by rw [cp, 𝒬.empty, mul_zero]

/-- For `m ≥ 1` the projection is not needed. -/
theorem cp_eq_pow (A : Set ℕ) {m : ℕ} (hm : 1 ≤ m) : 𝒬.cp T A m = 𝒬.cut T A ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [cp, pow_succ, mul_assoc, cut, mul_assoc (𝒬.P A * T), 𝒬.idem]

/-- The powers of a block triangular operator: `P_B T P_A = 0`. -/
theorem cp_union {A B : Set ℕ} (h : Disjoint A B) (hBA : 𝒬.P B * T * 𝒬.P A = 0) (m : ℕ) :
    𝒬.cp T (A ∪ B) m = 𝒬.cp T A m + 𝒬.cp T B m +
      ∑ j ∈ range m, 𝒬.cp T A j * (𝒬.P A * T * 𝒬.P B) * 𝒬.cp T B (m - 1 - j) := by
  have hA : 𝒬.cut T (A ∪ B) * 𝒬.P A = 𝒬.cut T A := by
    rw [cut, mul_assoc, 𝒬.sub_mul Set.subset_union_left, 𝒬.add A B h, add_mul, add_mul, hBA, add_zero]
    rfl
  have hB : 𝒬.cut T (A ∪ B) * 𝒬.P B = 𝒬.P A * T * 𝒬.P B + 𝒬.cut T B := by
    rw [cut, mul_assoc, 𝒬.sub_mul Set.subset_union_right, 𝒬.add A B h, add_mul, add_mul]
    rfl
  have hA' : ∀ j, 𝒬.cut T (A ∪ B) * 𝒬.cp T A j = 𝒬.cp T A (j + 1) := fun j => by
    rw [← 𝒬.P_cp T A j, ← mul_assoc, hA, ← cp_succ]
  induction m with
  | zero => rw [cp_zero, cp_zero, cp_zero, range_zero, sum_empty, add_zero, 𝒬.add A B h]
  | succ m ih =>
    have h1 : ∀ j, 𝒬.cut T (A ∪ B) * (𝒬.cp T A j * (𝒬.P A * T * 𝒬.P B) * 𝒬.cp T B (m - 1 - j)) =
        𝒬.cp T A (j + 1) * (𝒬.P A * T * 𝒬.P B) * 𝒬.cp T B (m + 1 - 1 - (j + 1)) := fun j => by
      rw [← mul_assoc, ← mul_assoc, hA', show m + 1 - 1 - (j + 1) = m - 1 - j by omega]
    have h2 : 𝒬.cut T (A ∪ B) * 𝒬.cp T B m =
        𝒬.cp T A 0 * (𝒬.P A * T * 𝒬.P B) * 𝒬.cp T B (m + 1 - 1 - 0) + 𝒬.cp T B (m + 1) := by
      rw [← 𝒬.P_cp T B m, ← mul_assoc, hB, add_mul, cp_zero, cp_succ, ← mul_assoc (𝒬.P A), ← mul_assoc (𝒬.P A),
        𝒬.idem]
      rfl
    rw [cp_succ, ih, mul_add, mul_add, hA', h2, mul_sum, sum_congr rfl fun j _ => h1 j, sum_range_succ']
    abel

/-! ### Finite sets of blocks -/

/-- `P_k T P_p = 0` unless `k ≤ p` for the order `ord`. -/
def Triangular (ord : PartialOrder ℕ) : Prop :=
  ∀ A B : Set ℕ, (∀ k ∈ B, ∀ p ∈ A, ¬ ord.le k p) → 𝒬.P B * T * 𝒬.P A = 0

/-- A finite set that is not empty has a maximal element, which is split off. -/
theorem exists_split {ord : PartialOrder ℕ} (htri : 𝒬.Triangular T ord) {n : ℕ} {F : Finset ℕ} (hF : F.card = n + 1) :
    ∃ k ∈ F, ∃ G : Finset ℕ, k ∉ G ∧ insert k G = F ∧ G.card = n ∧ ∀ m, 𝒬.cp T F m = 𝒬.cp T G m + 𝒬.cp T {k} m +
      ∑ j ∈ range m, 𝒬.cp T G j * (𝒬.P G * T * 𝒬.P {k}) * 𝒬.cp T {k} (m - 1 - j) := by
  have hne : F.Nonempty := card_pos.1 (by omega)
  obtain ⟨k, hk, hmax⟩ : ∃ k ∈ F, ∀ p ∈ F, p ≠ k → ¬ ord.le k p := by
    let i : PartialOrder ℕ := ord
    obtain ⟨k, hk⟩ := @Finset.exists_maximal ℕ i.toPreorder.toLE inferInstance F hne
    exact ⟨k, hk.1, fun p hp hpk hle => hpk (ord.le_antisymm _ _ (hk.2 hp hle) hle)⟩
  have hkG : k ∉ F.erase k := notMem_erase k F
  have hGF : insert k (F.erase k) = F := insert_erase hk
  refine ⟨k, hk, F.erase k, hkG, hGF, by rw [card_erase_of_mem hk, hF]; rfl, fun m => ?_⟩
  have hU : (F : Set ℕ) = (F.erase k : Set ℕ) ∪ {k} := by
    conv_lhs => rw [← hGF, coe_insert]
    rw [Set.union_singleton]
  have hdisj : Disjoint (F.erase k : Set ℕ) {k} := Set.disjoint_singleton_right.2 fun h => hkG (mem_coe.1 h)
  have hBA : 𝒬.P {k} * T * 𝒬.P (F.erase k : Set ℕ) = 0 := htri _ _ fun q hq p hp => by
    rw [Set.mem_singleton_iff.1 hq]
    have h1 := mem_erase.1 (mem_coe.1 hp)
    exact hmax p h1.2 h1.1
  conv_lhs => rw [hU]
  exact 𝒬.cp_union T hdisj hBA m

theorem norm_mul3_le {X Y Z : H →L[ℂ] H} {x z : ℝ} (hX : ‖X‖ ≤ x) (hY : ‖Y‖ ≤ 1) (hZ : ‖Z‖ ≤ z) :
    ‖X * Y * Z‖ ≤ x * z := by
  have hx := (norm_nonneg X).trans hX
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ hZ (norm_nonneg _) hx)
  exact (norm_mul_le _ _).trans ((mul_le_mul hX hY (norm_nonneg _) hx).trans (mul_one x).le)

/-- The bounds for the parts of `cp_union` give the bound for the union. -/
theorem norm_split_le {X Y : H →L[ℂ] H} {S : ℕ → H →L[ℂ] H} {n m : ℕ} {ζ : ℝ} (h1 : ‖X‖ ≤ ((m : ℝ) + 2) ^ n * ζ)
    (h2 : ‖Y‖ ≤ ((m : ℝ) + 2) ^ n * ζ) (h3 : ∀ j ∈ range m, ‖S j‖ ≤ ((m : ℝ) + 2) ^ n * ζ) :
    ‖X + Y + ∑ j ∈ range m, S j‖ ≤ ((m : ℝ) + 2) ^ (n + 1) * ζ := by
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
    ((norm_sum_le _ _).trans (sum_le_sum h3))).trans (le_of_eq ?_))
  rw [sum_const, card_range, nsmul_eq_mul, pow_succ]
  ring

/-- All powers grow at most polynomially if the powers of the diagonal blocks are bounded by `1`. -/
theorem norm_cp_fin_le_one {ord : PartialOrder ℕ} (htri : 𝒬.Triangular T ord)
    (hoff : ∀ (A : Set ℕ) (k : ℕ), k ∉ A → ‖𝒬.P A * T * 𝒬.P {k}‖ ≤ 1) (n : ℕ) :
    ∀ F : Finset ℕ, F.card = n → (∀ k ∈ F, ∀ b, ‖𝒬.cp T {k} b‖ ≤ 1) → ∀ m : ℕ, ‖𝒬.cp T F m‖ ≤ ((m : ℝ) + 2) ^ n := by
  induction n with
  | zero =>
    intro F hF _ m
    rw [card_eq_zero.1 hF, coe_empty, cp_empty, norm_zero]
    positivity
  | succ n ih =>
    intro F hF hdiag m
    obtain ⟨k, hk, G, hkG, hGF, hGc, hsplit⟩ := 𝒬.exists_split T htri hF
    have hIH := ih G hGc fun j hj => hdiag j (hGF ▸ mem_insert_of_mem hj)
    have hM : (1 : ℝ) ≤ (m : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    rw [hsplit, ← mul_one (((m : ℝ) + 2) ^ (n + 1))]
    refine norm_split_le (by rw [mul_one]; exact hIH m) (by rw [mul_one]; exact (hdiag k hk m).trans (one_le_pow₀ hM))
      fun j hj => ?_
    refine (norm_mul3_le (hIH j) (hoff _ k fun h => hkG (mem_coe.1 h)) (hdiag k hk _)).trans ?_
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast (mem_range.1 hj).le
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg j) zero_le_two) (by linarith) n) zero_le_one

/-- **Finite sets of blocks.** -/
theorem norm_cp_fin_le {ord : PartialOrder ℕ} (htri : 𝒬.Triangular T ord) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {r ζ : ℝ}
    (hr : 0 ≤ r) (hζ : 0 ≤ ζ) (hoff : ∀ (A : Set ℕ) (k : ℕ), k ∉ A → ‖𝒬.P A * T * 𝒬.P {k}‖ ≤ 1) (n : ℕ) :
    ∀ F : Finset ℕ, F.card = n → (∀ k ∈ F, ∀ b, ‖𝒬.cp T {k} b‖ ≤ 1) →
      (∀ k ∈ F, ∀ b : ℕ, 1 ≤ b → a k * r ≤ b → ‖𝒬.cp T {k} b‖ ≤ ζ) →
      ∀ m : ℕ, (n : ℝ) + r * ∑ k ∈ F, a k ≤ m → ‖𝒬.cp T F m‖ ≤ ((m : ℝ) + 2) ^ n * ζ := by
  induction n with
  | zero =>
    intro F hF _ _ m _
    rw [card_eq_zero.1 hF, coe_empty, cp_empty, norm_zero]
    positivity
  | succ n ih =>
    intro F hF hdiag1 hdiag m hm
    obtain ⟨k, hk, G, hkG, hGF, hGc, hsplit⟩ := 𝒬.exists_split T htri hF
    have hmem : ∀ j ∈ G, j ∈ F := fun j hj => hGF ▸ mem_insert_of_mem hj
    have hIH := ih G hGc (fun j hj => hdiag1 j (hmem j hj)) fun j hj => hdiag j (hmem j hj)
    have hIH1 := 𝒬.norm_cp_fin_le_one T htri hoff n G hGc fun j hj => hdiag1 j (hmem j hj)
    have hS0 : 0 ≤ ∑ j ∈ G, a j := sum_nonneg fun j _ => ha j
    have hrS := mul_nonneg hr hS0
    have hak : 0 ≤ a k * r := mul_nonneg (ha k) hr
    have hn0 := Nat.cast_nonneg (α := ℝ) n
    have hm2 : (n : ℝ) + 1 + a k * r + r * ∑ j ∈ G, a j ≤ m := by
      rw [← hGF, sum_insert hkG] at hm
      push_cast at hm
      linarith
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) ≤ m := by linarith
      exact_mod_cast this
    have hM : (1 : ℝ) ≤ (m : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    rw [hsplit]
    refine norm_split_le (hIH m (by linarith)) ((hdiag k hk m hm1 (by linarith)).trans
      (le_mul_of_one_le_left hζ (one_le_pow₀ hM))) fun j hj => ?_
    have hjm := mem_range.1 hj
    have hjm' : (j : ℝ) ≤ m := by exact_mod_cast hjm.le
    have hoff' := hoff (G : Set ℕ) k fun h => hkG (mem_coe.1 h)
    have hpow : ((j : ℝ) + 2) ^ n ≤ ((m : ℝ) + 2) ^ n :=
      pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg j) zero_le_two) (by linarith) n
    by_cases hb : 1 ≤ m - 1 - j ∧ a k * r ≤ (m - 1 - j : ℕ)
    · exact (norm_mul3_le (hIH1 j) hoff' (hdiag k hk _ hb.1 hb.2)).trans (mul_le_mul_of_nonneg_right hpow hζ)
    · have hcast : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hm1, Nat.cast_one]
      have hj' : (n : ℝ) + r * ∑ j ∈ G, a j ≤ j := by
        rw [not_and_or, not_le, not_le, hcast] at hb
        rcases hb with hb | hb
        · have h0 : m - 1 - j = 0 := by omega
          rw [h0, Nat.cast_zero] at hcast
          linarith
        · linarith
      refine (norm_mul3_le (hIH j hj') hoff' (hdiag1 k hk _)).trans ?_
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right hpow hζ

/-! ### Arbitrary sets of blocks -/

/-- **The tail bound.** `T_Z` differs little in norm from `T_Λ` for a finite set `Λ` of at most `m / 2` blocks. -/
theorem norm_cp_le {ord : PartialOrder ℕ} (htri : 𝒬.Triangular T ord) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hoff : ∀ (A : Set ℕ) (k : ℕ), k ∉ A → ‖𝒬.P A * T * 𝒬.P {k}‖ ≤ 1) (hT : ‖T‖ ≤ 2) {Z : Set ℕ} {m : ℕ}
    (hm : 1 ≤ m) {Λ : Finset ℕ} (hcard : (Λ.card : ℝ) ≤ m / 2) (hsum : ∑ k ∈ Λ, a k ≤ 1 / 2)
    (hdiag1 : ∀ k ∈ Λ, ∀ b, ‖𝒬.cp T {k} b‖ ≤ 1)
    (hdiag : ∀ k ∈ Λ, ∀ b : ℕ, 1 ≤ b → a k * m ≤ b → ‖𝒬.cp T {k} b‖ ≤ ζ) (hrest : ‖𝒬.cut T Z - 𝒬.cut T Λ‖ ≤ 2 * ζ) :
    ‖𝒬.cp T Z m‖ ≤ (((m : ℝ) + 2) ^ Λ.card + m * 2 ^ m * 2) * ζ := by
  have hm0 := Nat.cast_nonneg (α := ℝ) m
  have hcut : ∀ A, ‖𝒬.cut T A‖ ≤ 2 := fun A => by
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (𝒬.norm_le A) hT (norm_nonneg _)
      zero_le_one)) (𝒬.norm_le A) (norm_nonneg _) (by norm_num)).trans (le_of_eq ?_))
    norm_num
  have h1 := 𝒬.norm_cp_fin_le T htri ha hm0 hζ hoff Λ.card Λ rfl hdiag1 hdiag m (by nlinarith)
  rw [𝒬.cp_eq_pow T _ hm] at h1 ⊢
  have h2 := Base41.norm_pow_sub_pow_le' (by norm_num : (1 : ℝ) ≤ 2) (hcut Z) (hcut Λ) m
  have h3 : ‖𝒬.cut T Z ^ m‖ ≤ ‖𝒬.cut T Λ ^ m‖ + ‖𝒬.cut T Z ^ m - 𝒬.cut T Λ ^ m‖ := by
    have := norm_add_le (𝒬.cut T Λ ^ m) (𝒬.cut T Z ^ m - 𝒬.cut T Λ ^ m)
    rwa [add_sub_cancel] at this
  have h4 : (m : ℝ) * 2 ^ m * ‖𝒬.cut T Z - 𝒬.cut T Λ‖ ≤ m * 2 ^ m * (2 * ζ) :=
    mul_le_mul_of_nonneg_left hrest (by positivity)
  linarith

/-! ### The component in one block, and the components below it -/

variable {R Y : Set ℕ} {i : ℕ}

/-- The component in the block `i`: `(T_Z^m x)_i = A_i^m x_i + ∑_j A_i^j c T_Y^{m-1-j} x_Y`, where `Z = R ∪ {i} ∪ Y`, no
block in `R` is mapped into `{i} ∪ Y`, and `i` is not mapped into `Y`. -/
theorem cp_comp (hRi : i ∉ R) (hRY : Disjoint (R ∪ {i}) Y) (h1 : 𝒬.P {i} * T * 𝒬.P R = 0)
    (h2 : 𝒬.P Y * T * 𝒬.P (R ∪ {i}) = 0) (m : ℕ) :
    𝒬.P {i} * 𝒬.cp T (R ∪ {i} ∪ Y) m = 𝒬.cp T {i} m +
      ∑ j ∈ range m, 𝒬.cp T {i} j * (𝒬.P {i} * T * 𝒬.P Y) * 𝒬.cp T Y (m - 1 - j) := by
  have hR : Disjoint R {i} := Set.disjoint_singleton_right.2 hRi
  have hiR : ∀ X, 𝒬.P {i} * (𝒬.P R * X) = 0 := fun X => by rw [← mul_assoc, 𝒬.mul_disj hR.symm, zero_mul]
  have hiY : Disjoint ({i} : Set ℕ) Y := hRY.mono_left Set.subset_union_right
  have h3 : ∀ j, 𝒬.P {i} * 𝒬.cp T (R ∪ {i}) j = 𝒬.cp T {i} j := fun j => by
    rw [𝒬.cp_union T hR h1, mul_add, mul_add, ← 𝒬.P_cp T R j, hiR, 𝒬.P_cp T {i}, zero_add, mul_sum]
    refine (add_eq_left).2 (sum_eq_zero fun l _ => ?_)
    rw [← 𝒬.P_cp T R l, mul_assoc, mul_assoc, hiR]
  rw [𝒬.cp_union T hRY h2, mul_add, mul_add, h3, ← 𝒬.P_cp T Y m, ← mul_assoc, 𝒬.mul_disj hiY, zero_mul, add_zero,
    mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have h4 : 𝒬.cp T {i} j * (𝒬.P (R ∪ {i}) * T * 𝒬.P Y) = 𝒬.cp T {i} j * (𝒬.P {i} * T * 𝒬.P Y) := by
    have e1 : 𝒬.P {i} * (𝒬.P (R ∪ {i}) * T * 𝒬.P Y) = 𝒬.P {i} * T * 𝒬.P Y := by
      rw [← mul_assoc, ← mul_assoc, 𝒬.mul_sub Set.subset_union_right]
    have e2 : 𝒬.P {i} * (𝒬.P {i} * T * 𝒬.P Y) = 𝒬.P {i} * T * 𝒬.P Y := by rw [← mul_assoc, ← mul_assoc, 𝒬.idem]
    rw [← 𝒬.cp_P T {i} j, mul_assoc (𝒬.cp T {i} j) (𝒬.P {i}) (𝒬.P (R ∪ {i}) * T * 𝒬.P Y), e1,
      mul_assoc (𝒬.cp T {i} j) (𝒬.P {i}) (𝒬.P {i} * T * 𝒬.P Y), e2]
  rw [← mul_assoc, ← mul_assoc, h3, h4]

/-- The components in `R` below the block `i`: those of `T_{R ∪ Y}^m x`, and `∑_j R^j X (T_Z^{m-1-j} x)_i`. -/
theorem cp_below (hRi : i ∉ R) (hRY : Disjoint (R ∪ {i}) Y) (h1 : 𝒬.P {i} * T * 𝒬.P R = 0)
    (h2 : 𝒬.P Y * T * 𝒬.P (R ∪ {i}) = 0) (h3 : 𝒬.P ({i} ∪ Y) * T * 𝒬.P R = 0) (h4 : 𝒬.P Y * T * 𝒬.P {i} = 0)
    (h5 : 𝒬.P Y * T * 𝒬.P R = 0) (m : ℕ) :
    𝒬.P R * 𝒬.cp T (R ∪ {i} ∪ Y) m = 𝒬.P R * 𝒬.cp T (R ∪ Y) m +
      ∑ j ∈ range m, 𝒬.cp T R j * (𝒬.P R * T * 𝒬.P {i}) * (𝒬.P {i} * 𝒬.cp T (R ∪ {i} ∪ Y) (m - 1 - j)) := by
  have hR : Disjoint R {i} := Set.disjoint_singleton_right.2 hRi
  have hRY' : Disjoint R Y := hRY.mono_left Set.subset_union_left
  have hiY : Disjoint ({i} : Set ℕ) Y := hRY.mono_left Set.subset_union_right
  have hRiY : Disjoint R ({i} ∪ Y) := Set.disjoint_union_right.2 ⟨hR, hRY'⟩
  have hkill : ∀ {A B : Set ℕ}, Disjoint A B → ∀ X, 𝒬.P A * (𝒬.P B * X) = 0 := fun h X => by
    rw [← mul_assoc, 𝒬.mul_disj h, zero_mul]
  have hP : ∀ {A B : Set ℕ}, Disjoint A B → 𝒬.P B * T * 𝒬.P A = 0 → ∀ m, 𝒬.P A * 𝒬.cp T (A ∪ B) m = 𝒬.cp T A m +
      ∑ j ∈ range m, 𝒬.cp T A j * (𝒬.P A * T * 𝒬.P B) * 𝒬.cp T B (m - 1 - j) := fun {A B} h h' m => by
    rw [𝒬.cp_union T h h', mul_add, mul_add, 𝒬.P_cp, ← 𝒬.P_cp T B m, hkill h, add_zero, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← mul_assoc, 𝒬.P_cp]
  have hPY : ∀ n, 𝒬.P Y * 𝒬.cp T ({i} ∪ Y) n = 𝒬.cp T Y n := fun n => by
    rw [𝒬.cp_union T hiY h4, mul_add, mul_add, ← 𝒬.P_cp T {i} n, hkill hiY.symm, 𝒬.P_cp T Y, zero_add, mul_sum]
    refine (add_eq_left).2 (sum_eq_zero fun l _ => ?_)
    rw [← 𝒬.P_cp T {i} l, mul_assoc, mul_assoc, hkill hiY.symm]
  have hPi : ∀ n, 𝒬.P {i} * 𝒬.cp T ({i} ∪ Y) n = 𝒬.P {i} * 𝒬.cp T (R ∪ {i} ∪ Y) n := fun n => by
    rw [𝒬.cp_comp T hRi hRY h1 h2, hP hiY h4]
  have hassoc : R ∪ {i} ∪ Y = R ∪ ({i} ∪ Y) := Set.union_assoc _ _ _
  rw [hP hRY' h5, hassoc, hP hRiY h3, ← hassoc, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have e1 : ∀ X : H →L[ℂ] H, 𝒬.P R * T * 𝒬.P ({i} ∪ Y) * X =
      𝒬.P R * T * 𝒬.P {i} * (𝒬.P {i} * X) + 𝒬.P R * T * 𝒬.P Y * (𝒬.P Y * X) := fun X => by
    rw [𝒬.add _ _ hiY, mul_add, add_mul, mul_assoc _ (𝒬.P {i}) (𝒬.P {i} * X), mul_assoc _ (𝒬.P Y) (𝒬.P Y * X),
      ← mul_assoc (𝒬.P {i}) (𝒬.P {i}), ← mul_assoc (𝒬.P Y) (𝒬.P Y), 𝒬.idem, 𝒬.idem, mul_assoc _ (𝒬.P {i}),
      mul_assoc _ (𝒬.P Y)]
  rw [mul_assoc, e1, hPi, hPY, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  simp only [mul_assoc]
  exact add_comm _ _

end ProjSys

end ISP.AllC
