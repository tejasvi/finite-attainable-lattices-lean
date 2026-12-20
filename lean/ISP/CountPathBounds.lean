import ISP.CountPathAux

/-!
# Lemma 10.2: single-path norm bounds and path counting

Elementary series (`∑ 1/d² ≤ 2`, geometric sums for `2⁻¹`), the unified single-path norm bound
`‖pathOp d p‖ ≤ 4^{-k₀} · ζ^{(i)}_s` for valid grouped paths starting at `k₀ > i` with all
nontrivial diagonal steps above `i`, and cardinality bounds for filtered sets of grouped paths.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace CountPath

/-! ### Elementary real series -/

/-- Telescoping bound `∑_{d=1}^N 1/d² ≤ 2 - 1/N` for `N ≥ 1`. -/
lemma sum_inv_sq_le_two_sub_inv : ∀ N : ℕ, 1 ≤ N →
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hih := ih hm
      have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hdiff : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hkey : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 + 1 / ((m + 2 : ℕ) : ℝ) ≤
          1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hpos1]
        nlinarith
      linarith

/-- For any finite set `S` of positive integers, `∑_{d ∈ S} 1/d² ≤ 2`. -/
lemma sum_inv_sq_le_two (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d) :
    ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
  by_cases hne : S.Nonempty
  · let N := S.sup id
    have hN : 1 ≤ N := by
      obtain ⟨d, hd⟩ := hne
      exact le_trans (hS d hd) (Finset.le_sup (f := id) hd)
    have hsub : S ⊆ Finset.Icc 1 N := fun d hd =>
      Finset.mem_Icc.mpr ⟨hS d hd, Finset.le_sup (f := id) hd⟩
    calc ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ^ 2
        ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 - 1 / (N : ℝ) := sum_inv_sq_le_two_sub_inv N hN
      _ ≤ 2 := by
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    norm_num

lemma summable_inv_two_pow : Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n) :=
  summable_geometric_of_lt_one (by positivity) (by norm_num)

lemma tsum_inv_two_pow : ∑' n : ℕ, ((2 : ℝ)⁻¹) ^ n = 2 := by
  rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

lemma tsum_inv_two_pow_ge (j : ℕ) :
    ∑' k : ℕ, (if j ≤ k then ((2 : ℝ)⁻¹) ^ k else 0) = 2 * ((2 : ℝ)⁻¹) ^ j := by
  have hs : Summable (fun k : ℕ => if j ≤ k then ((2 : ℝ)⁻¹) ^ k else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; positivity]) summable_inv_two_pow
  have hsp := hs.sum_add_tsum_nat_add j
  have hfin : ∑ k ∈ Finset.range j, (if j ≤ k then ((2 : ℝ)⁻¹) ^ k else 0) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hnot : ¬ j ≤ k := by have := Finset.mem_range.mp hk; omega
      simp [hnot]
  rw [hfin, zero_add] at hsp
  rw [← hsp]
  have hshift : (fun n : ℕ => if j ≤ n + j then ((2 : ℝ)⁻¹) ^ (n + j) else 0) =
      (fun n : ℕ => ((2 : ℝ)⁻¹) ^ n * ((2 : ℝ)⁻¹) ^ j) := by
    ext n
    have hle : j ≤ n + j := Nat.le_add_left j n
    simp [hle, pow_add]
  rw [hshift, tsum_mul_right, tsum_inv_two_pow]

/-! ### Product bounds along lists -/

lemma list_prod_le_one {l : List ℝ} (h0 : ∀ x ∈ l, 0 ≤ x) (h1 : ∀ x ∈ l, x ≤ 1) :
    l.prod ≤ 1 := by
  induction l with
  | nil => exact le_rfl
  | cons a t ih =>
    rw [List.prod_cons]
    have ha0 := h0 a List.mem_cons_self
    have ha1 := h1 a List.mem_cons_self
    have ht0 : 0 ≤ t.prod := List.prod_nonneg fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    have ht1 : t.prod ≤ 1 := ih (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
    nlinarith

lemma list_prod_le_mem {l : List ℝ} {a : ℝ} (ha : a ∈ l)
    (h0 : ∀ x ∈ l, 0 ≤ x) (h1 : ∀ x ∈ l, x ≤ 1) : l.prod ≤ a := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    rw [List.prod_cons]
    have hb0 := h0 b List.mem_cons_self
    have hb1 := h1 b List.mem_cons_self
    have ht0 : 0 ≤ t.prod := List.prod_nonneg fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp ha with rfl | hat
    · have ht1 : t.prod ≤ 1 := list_prod_le_one
        (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      nlinarith
    · have hrec : t.prod ≤ a := ih hat
        (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      nlinarith

/-! ### Diagonal and coupling product bounds -/

section NormBounds

variable (d : CountData)

lemma norm_diag_pow_le_one (hB : ∀ j, ‖d.diag j‖ ≤ 1) (q e : ℕ) :
    ‖d.diag q ^ e‖ ≤ 1 := by
  cases e with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  | succ k =>
    calc ‖d.diag q ^ (k + 1)‖
        ≤ ‖d.diag q‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
      _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) (hB q) _
      _ = 1 := one_pow _

lemma diagNorms_le_one (hB : ∀ j, ‖d.diag j‖ ≤ 1) (p : List (ℕ × ℕ)) :
    diagNorms d p ≤ 1 := by
  unfold diagNorms
  exact list_prod_le_one
    (fun x hx => by rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact norm_nonneg _)
    (fun x hx => by rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact norm_diag_pow_le_one d hB y.1 y.2)

lemma diagNorms_le_mem (hB : ∀ j, ‖d.diag j‖ ≤ 1) {p : List (ℕ × ℕ)} {x : ℕ × ℕ} (hx : x ∈ p) :
    diagNorms d p ≤ ‖d.diag x.1 ^ x.2‖ := by
  unfold diagNorms
  exact list_prod_le_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
    (fun y hy => by rcases List.mem_map.mp hy with ⟨z, _, rfl⟩; exact norm_nonneg _)
    (fun y hy => by rcases List.mem_map.mp hy with ⟨z, _, rfl⟩; exact norm_diag_pow_le_one d hB z.1 z.2)

lemma coupNorms_le_inv_four_pow (hd : d.Good) :
    ∀ {p : List (ℕ × ℕ)} (h2 : 2 ≤ p.length)
      (_hc : List.IsChain (fun a b => @CovBy ℕ d.ord.toLT a.1 b.1) p),
      coupNorms d p ≤ ((4 : ℝ)⁻¹) ^ (p.getLast (by intro h; simp [h] at h2)).1 := by
  intro p
  induction p with
  | nil => intro h2; simp at h2
  | cons a t ih =>
    intro h2 hc
    cases t with
    | nil => simp at h2
    | cons b r =>
      rw [List.isChain_cons_cons] at hc
      have hcov : @CovBy ℕ d.ord.toLT a.1 b.1 := hc.1
      have h1 : ‖d.coup a.1 b.1‖ ≤ ((4 : ℝ)⁻¹) ^ b.1 := (CountOp.good_coup d hd a.1 b.1 hcov).1
      cases r with
      | nil =>
        simpa [coupNorms] using h1
      | cons c r' =>
        have hih := ih (by simp) hc.2
        have hab1 : ‖d.coup a.1 b.1‖ ≤ 1 := h1.trans (pow_le_one₀ (by positivity) (by norm_num))
        have hlast : ((a :: b :: c :: r').getLast (List.cons_ne_nil _ _)).1 =
            ((b :: c :: r').getLast (List.cons_ne_nil _ _)).1 := rfl
        rw [hlast]
        change ‖d.coup a.1 b.1‖ * coupNorms d (b :: c :: r') ≤ _
        calc ‖d.coup a.1 b.1‖ * coupNorms d (b :: c :: r')
            ≤ 1 * ((4 : ℝ)⁻¹) ^ ((b :: c :: r').getLast (List.cons_ne_nil _ _)).1 :=
              mul_le_mul hab1 hih (coupNorms_nonneg d _) zero_le_one
          _ = ((4 : ℝ)⁻¹) ^ ((b :: c :: r').getLast (List.cons_ne_nil _ _)).1 := one_mul _

lemma coupNorms_le_inv_four_pow_mul_zeta (hd : d.Good) {i : ℕ} (hi : d.κ i = true) :
    ∀ {p : List (ℕ × ℕ)} (h2 : 2 ≤ p.length)
      (_hc : List.IsChain (fun a b => @CovBy ℕ d.ord.toLT a.1 b.1) p)
      (_hlt : i < (p.getLast (by intro h; simp [h] at h2)).1),
      coupNorms d p ≤
        ((4 : ℝ)⁻¹) ^ (p.getLast (by intro h; simp [h] at h2)).1 *
          d.ζ i (4 * ((p.getLast (by intro h; simp [h] at h2)).1 - i)) := by
  intro p
  induction p with
  | nil => intro h2; simp at h2
  | cons a t ih =>
    intro h2 hc hlt
    cases t with
    | nil => simp at h2
    | cons b r =>
      rw [List.isChain_cons_cons] at hc
      have hcov : @CovBy ℕ d.ord.toLT a.1 b.1 := hc.1
      cases r with
      | nil =>
        have hlast : ((a :: [b]).getLast (List.cons_ne_nil _ _)).1 = b.1 := rfl
        rw [hlast] at hlt ⊢
        simpa [coupNorms] using (CountOp.good_coup d hd a.1 b.1 hcov).2 i hlt hi
      | cons c r' =>
        have hlast : ((a :: b :: c :: r').getLast (List.cons_ne_nil _ _)).1 =
            ((b :: c :: r').getLast (List.cons_ne_nil _ _)).1 := rfl
        rw [hlast] at hlt ⊢
        have hih := ih (by simp) hc.2 hlt
        have hab1 : ‖d.coup a.1 b.1‖ ≤ 1 :=
          (CountOp.good_coup d hd a.1 b.1 hcov).1.trans (pow_le_one₀ (by positivity) (by norm_num))
        change ‖d.coup a.1 b.1‖ * coupNorms d (b :: c :: r') ≤ _
        calc ‖d.coup a.1 b.1‖ * coupNorms d (b :: c :: r')
            ≤ 1 * (((4 : ℝ)⁻¹) ^ ((b :: c :: r').getLast (List.cons_ne_nil _ _)).1 *
                d.ζ i (4 * (((b :: c :: r').getLast (List.cons_ne_nil _ _)).1 - i))) :=
              mul_le_mul hab1 hih (coupNorms_nonneg d _) zero_le_one
          _ = ((4 : ℝ)⁻¹) ^ ((b :: c :: r').getLast (List.cons_ne_nil _ _)).1 *
                d.ζ i (4 * (((b :: c :: r').getLast (List.cons_ne_nil _ _)).1 - i)) := one_mul _

/-- Pigeonhole/telescoping step: given pairs `(q, e)` in a list `p` with strictly increasing first
coordinates, all entries with `e ≥ 1` having `q > i`, and `s ≤ 2 * ∑ e`, there exists `(q, e) ∈ p`
with `e ≥ 1`, `q > i`, and `s ≤ 4 * (q - i)² * e`. -/
lemma exists_large_weighted_exp {p : List (ℕ × ℕ)} {i s : ℕ}
    (hpw : (p.map Prod.fst).Pairwise (· < ·))
    (hgt : ∀ x ∈ p, 1 ≤ x.2 → i < x.1)
    (hsum : s ≤ 2 * (p.map Prod.snd).sum) (hs : 1 ≤ s) :
    ∃ x ∈ p, 1 ≤ x.2 ∧ i < x.1 ∧ s ≤ 4 * (x.1 - i) ^ 2 * x.2 := by
  classical
  have hnd : (p.map Prod.fst).Nodup := hpw.imp ne_of_lt
  have hndp : p.Nodup := List.Nodup.of_map Prod.fst hnd
  let Q : Finset (ℕ × ℕ) := p.toFinset.filter (fun x => 1 ≤ x.2)
  have hsumQ : (p.map Prod.snd).sum = ∑ x ∈ Q, x.2 := by
    have h1 : (p.map Prod.snd).sum = ∑ x ∈ p.toFinset, x.2 :=
      (List.sum_toFinset _ hndp).symm
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hnx => ?_
    simp only [Q, Finset.mem_filter, not_and, not_le] at hnx
    have : x.2 < 1 := hnx (by assumption)
    omega
  have hQne : Q.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsumQ
    omega
  let D : ℕ := Q.sup (fun x => 4 * (x.1 - i) ^ 2 * x.2)
  obtain ⟨x₀, hx₀Q, hx₀eq⟩ := Finset.exists_mem_eq_sup Q hQne (fun x => 4 * (x.1 - i) ^ 2 * x.2)
  have hx₀p : x₀ ∈ p := List.mem_toFinset.mp (Finset.mem_filter.mp hx₀Q).1
  have hx₀e : 1 ≤ x₀.2 := (Finset.mem_filter.mp hx₀Q).2
  have hx₀i : i < x₀.1 := hgt x₀ hx₀p hx₀e
  refine ⟨x₀, hx₀p, hx₀e, hx₀i, ?_⟩
  rw [← hx₀eq]
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 - i) (Q : Set (ℕ × ℕ)) := by
    intro a ha b hb heq
    have hap : a ∈ p := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
    have hbp : b ∈ p := List.mem_toFinset.mp (Finset.mem_filter.mp hb).1
    have hai : i < a.1 := hgt a hap (Finset.mem_filter.mp ha).2
    have hbi : i < b.1 := hgt b hbp (Finset.mem_filter.mp hb).2
    have hfst : a.1 = b.1 := by
      dsimp only at heq
      omega
    by_contra hne
    obtain ⟨ia, hia, ha_eq⟩ := List.getElem_of_mem hap
    obtain ⟨ib, hib, hb_eq⟩ := List.getElem_of_mem hbp
    have hia_ne_ib : ia ≠ ib := fun h => hne (by subst h; exact ha_eq.symm.trans hb_eq)
    have hlt := List.pairwise_iff_getElem.mp hpw
    rcases lt_or_gt_of_ne hia_ne_ib with hlt' | hgt'
    · have h1 := hlt ia ib (by simp [hia]) (by simp [hib]) hlt'
      simp only [List.getElem_map, ha_eq, hb_eq] at h1
      omega
    · have h1 := hlt ib ia (by simp [hib]) (by simp [hia]) hgt'
      simp only [List.getElem_map, ha_eq, hb_eq] at h1
      omega
  have hS_pos : ∀ r ∈ Q.image (fun x => x.1 - i), 1 ≤ r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hxQ, rfl⟩
    have hxi := hgt x (List.mem_toFinset.mp (Finset.mem_filter.mp hxQ).1) (Finset.mem_filter.mp hxQ).2
    omega
  have hsum_inv : ∑ x ∈ Q, (1 : ℝ) / ((x.1 - i : ℕ) : ℝ) ^ 2 ≤ 2 := by
    rw [← Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / (r : ℝ) ^ 2) hinj]
    exact sum_inv_sq_le_two _ hS_pos
  have hreal : ((∑ x ∈ Q, x.2 : ℕ) : ℝ) ≤ (D : ℝ) / 2 := by
    rw [Nat.cast_sum]
    calc ∑ x ∈ Q, (x.2 : ℝ)
        ≤ ∑ x ∈ Q, ((D : ℝ) / 4) * ((1 : ℝ) / ((x.1 - i : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun x hxQ => ?_
          have hxi : i < x.1 := hgt x (List.mem_toFinset.mp (Finset.mem_filter.mp hxQ).1)
            (Finset.mem_filter.mp hxQ).2
          have hpos : (0 : ℝ) < ((x.1 - i : ℕ) : ℝ) ^ 2 := by
            have : 0 < x.1 - i := by omega
            positivity
          have hleD : 4 * (x.1 - i) ^ 2 * x.2 ≤ D :=
            Finset.le_sup (f := fun y : ℕ × ℕ => 4 * (y.1 - i) ^ 2 * y.2) hxQ
          have hleD_r : (4 : ℝ) * ((x.1 - i : ℕ) : ℝ) ^ 2 * (x.2 : ℝ) ≤ (D : ℝ) := by
            exact_mod_cast hleD
          rw [mul_one_div, le_div_iff₀ hpos, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
          linarith
      _ = ((D : ℝ) / 4) * ∑ x ∈ Q, (1 : ℝ) / ((x.1 - i : ℕ) : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ((D : ℝ) / 4) * 2 :=
          mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = (D : ℝ) / 2 := by ring
  have hnat : 2 * ∑ x ∈ Q, x.2 ≤ D := by
    have h2 : (2 : ℝ) * ((∑ x ∈ Q, x.2 : ℕ) : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast h2
  omega

/-- Unified single-path operator norm bound: if `p` is a valid `s`-step grouped path (`s ≥ 1`)
from `k₀ > i` with at least one cover step (`p.length ≥ 2`), starting at a block `≥ i`, and every
entry `(q, e) ∈ p` with `e ≥ 1` satisfies `i < q`, then
`‖pathOp d p‖ ≤ 4^{-k₀} * d.ζ i s`. -/
theorem norm_pathOp_le_inv_four_pow_mul_zeta (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {V : Set ℕ} {i k₀ s : ℕ} (hi : d.κ i = true) (hs : 1 ≤ s)
    {p : List (ℕ × ℕ)} (hv : ValidPath d V k₀ s p)
    (h2 : 2 ≤ p.length) (hhead : i ≤ (p.head hv.ne_nil).1)
    (hgt : ∀ x ∈ p, 1 ≤ x.2 → i < x.1) :
    ‖pathOp d p‖ ≤ ((4 : ℝ)⁻¹) ^ k₀ * d.ζ i s := by
  have hpw := validPath_pairwise_lt d V hd hv
  have hanti : Antitone (d.ζ i) := (hd.2.2.2.2.2.2.2.2.2 i hi).1
  have hζpos : 0 < d.ζ i s := (hd.2.2.2.2.2.2.2.2.2 i hi).2.1 s
  have hlast : (p.getLast (by intro h; simp [h] at h2)).1 = k₀ := hv.last_eq
  have hhd : (p.map Prod.fst).head (by simp [hv.ne_nil]) = (p.head hv.ne_nil).1 :=
    List.head_map (by simp [hv.ne_nil])
  have hgl : (p.map Prod.fst).getLast (by simp [hv.ne_nil]) = k₀ := by
    rw [List.getLast_map, hv.last_eq]
  have hk₀_gt : i < k₀ := by
    have hlen := strictMono_list_head_add_len_le
      (l := p.map Prod.fst) (by simp [hv.ne_nil]) hpw
    rw [hhd, hgl, List.length_map] at hlen
    omega
  by_cases hbigL : s < 2 * (p.length - 1)
  · have hlen := strictMono_list_head_add_len_le
      (l := p.map Prod.fst) (by simp [hv.ne_nil]) hpw
    rw [hhd, hgl, List.length_map] at hlen
    have hsle : s ≤ 4 * (k₀ - i) := by omega
    have hcoup := coupNorms_le_inv_four_pow_mul_zeta d hd hi h2 hv.chain_covBy (hlast.symm ▸ hk₀_gt)
    rw [hlast] at hcoup
    calc ‖pathOp d p‖
        ≤ diagNorms d p * coupNorms d p := norm_pathOp_le d p
      _ ≤ 1 * (((4 : ℝ)⁻¹) ^ k₀ * d.ζ i (4 * (k₀ - i))) :=
          mul_le_mul (diagNorms_le_one d hB p) hcoup (coupNorms_nonneg d p) zero_le_one
      _ = ((4 : ℝ)⁻¹) ^ k₀ * d.ζ i (4 * (k₀ - i)) := one_mul _
      _ ≤ ((4 : ℝ)⁻¹) ^ k₀ * d.ζ i s :=
          mul_le_mul_of_nonneg_left (hanti hsle) (by positivity)
  · have hsum_ge : s ≤ 2 * (p.map Prod.snd).sum := by
      have := hv.step_sum; omega
    obtain ⟨x, hxp, hxe, hxi, hD⟩ := exists_large_weighted_exp hpw hgt hsum_ge hs
    have hcoup := coupNorms_le_inv_four_pow d hd h2 hv.chain_covBy
    rw [hlast] at hcoup
    have hdiag_le : diagNorms d p ≤ d.ζ i s := by
      calc diagNorms d p
          ≤ ‖d.diag x.1 ^ x.2‖ := diagNorms_le_mem d hB hxp
        _ ≤ d.ζ i s := by
            by_cases hκ : d.κ x.1 = true
            · rw [CountData.diag, norm_diagOp_pow_of_true _ hκ]
              exact ((CountOp.good_diag_decay d hd x.1 hκ x.2 hxe).2 i hxi hi).trans (hanti hD)
            · have hκf : d.κ x.1 = false := Bool.eq_false_iff.mpr hκ
              rw [CountData.diag, diagOp_pow_of_false _ hκf _ hxe, norm_zero]
              exact hζpos.le
    calc ‖pathOp d p‖
        ≤ diagNorms d p * coupNorms d p := norm_pathOp_le d p
      _ ≤ d.ζ i s * ((4 : ℝ)⁻¹) ^ k₀ :=
          mul_le_mul hdiag_le hcoup (coupNorms_nonneg d p) hζpos.le
      _ = ((4 : ℝ)⁻¹) ^ k₀ * d.ζ i s := mul_comm _ _

end NormBounds

/-! ### Cardinality bounds for filtered sets of grouped paths -/

section PathCount

/-- Counting valid grouped paths of fixed length `L + 1` in `gpaths d V k₀ s` whose head exponent is
`0` (or unconstrained):
* when head exponent is `0` (`L ≥ 1`, `s ≥ 1`): at most `2^{k₀} * (s + 1)^s`;
* in general (`L ≥ 1`): at most `2^{k₀} * (s + 1)^{s + 1}`. -/
lemma card_gpaths_le (d : CountData) (V : Set ℕ) (hd : d.Good) (k₀ s : ℕ) (hk₀ : k₀ ∈ V)
    (P : List (ℕ × ℕ) → Prop) [DecidablePred P]
    (hHead0 : ∀ p (hp : p ∈ gpaths d V k₀ s), P p →
      (p.head (validPath_of_mem_gpaths d V k₀ hk₀ s hp).ne_nil).2 = 0) :
    ((gpaths d V k₀ s).filter P).card ≤ 2 ^ k₀ * (s + 1) ^ s := by
  classical
  let S := (gpaths d V k₀ s).filter P
  let cod : Finset (Finset ℕ × (Fin s → Fin (s + 1))) :=
    (Finset.range k₀).powerset ×ˢ Finset.univ
  let enc : List (ℕ × ℕ) → Finset ℕ × (Fin s → Fin (s + 1)) := fun p =>
    ((p.map Prod.fst).toFinset.erase k₀,
     fun r => ⟨(p.tail.getD r.val (0, 0)).2 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩)
  have hmaps : ∀ p ∈ S, enc p ∈ cod := by
    intro p hp
    have hpg : p ∈ gpaths d V k₀ s := (Finset.mem_filter.mp hp).1
    have hv := validPath_of_mem_gpaths d V k₀ hk₀ s hpg
    have hpw := validPath_pairwise_lt d V hd hv
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    rw [Finset.mem_powerset]
    intro a ha
    rw [Finset.mem_erase, List.mem_toFinset] at ha
    rcases List.mem_map.mp ha.2 with ⟨x, hxp, rfl⟩
    rw [Finset.mem_range]
    have hle : x.1 ≤ k₀ := by
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hxp
      by_cases hlast : idx = p.length - 1
      · subst hlast
        have hgl : p[p.length - 1] = p.getLast hv.ne_nil := (List.getLast_eq_getElem hv.ne_nil).symm
        rw [← hget, hgl, hv.last_eq]
      · have hlt_idx : idx < p.length - 1 := by omega
        have hlt := List.pairwise_iff_getElem.mp hpw idx (p.length - 1)
          (by simp [hidx]) (by simp; omega) hlt_idx
        simp only [List.getElem_map, hget] at hlt
        have hgl : p[p.length - 1] = p.getLast hv.ne_nil := (List.getLast_eq_getElem hv.ne_nil).symm
        rw [hgl, hv.last_eq] at hlt
        exact le_of_lt hlt
    omega
  have hinj : Set.InjOn enc (S : Set (List (ℕ × ℕ))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1g : p₁ ∈ gpaths d V k₀ s := (Finset.mem_filter.mp hp₁).1
    have h2g : p₂ ∈ gpaths d V k₀ s := (Finset.mem_filter.mp hp₂).1
    have h1P : P p₁ := (Finset.mem_filter.mp hp₁).2
    have h2P : P p₂ := (Finset.mem_filter.mp hp₂).2
    have hv₁ := validPath_of_mem_gpaths d V k₀ hk₀ s h1g
    have hv₂ := validPath_of_mem_gpaths d V k₀ hk₀ s h2g
    have hpw₁ := validPath_pairwise_lt d V hd hv₁
    have hpw₂ := validPath_pairwise_lt d V hd hv₂
    have hfst_eq : p₁.map Prod.fst = p₂.map Prod.fst := by
      have hk1 : k₀ ∈ (p₁.map Prod.fst).toFinset := by
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨p₁.getLast hv₁.ne_nil, List.getLast_mem hv₁.ne_nil, hv₁.last_eq⟩
      have hk2 : k₀ ∈ (p₂.map Prod.fst).toFinset := by
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨p₂.getLast hv₂.ne_nil, List.getLast_mem hv₂.ne_nil, hv₂.last_eq⟩
      have hset : (p₁.map Prod.fst).toFinset = (p₂.map Prod.fst).toFinset := by
        rw [← Finset.insert_erase hk1, ← Finset.insert_erase hk2]
        exact congrArg (insert k₀) (congrArg Prod.fst heq)
      exact strictMono_list_eq_of_toFinset_eq hpw₁ hpw₂ hset
    have hlen_eq : p₁.length = p₂.length := by
      have := congrArg List.length hfst_eq
      simpa using this
    refine List.ext_getElem hlen_eq fun idx h₁ h₂ => ?_
    apply Prod.ext
    · have := congrArg (fun l => l[idx]?) hfst_eq
      simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
        Option.map_some, Option.some.injEq] at this
      exact this
    · cases idx with
      | zero =>
        have hz1 : p₁[0].2 = 0 := by
          have := hHead0 p₁ h1g h1P
          rwa [List.head_eq_getElem_zero] at this
        have hz2 : p₂[0].2 = 0 := by
          have := hHead0 p₂ h2g h2P
          rwa [List.head_eq_getElem_zero] at this
        exact hz1.trans hz2.symm
      | succ r =>
        have hlt_s : r < s := by
          have := hv₁.step_sum
          omega
        have hfn := congrArg (fun z => (z.2 ⟨r, hlt_s⟩).val) heq
        dsimp only [enc] at hfn
        have hg1 : p₁.tail.getD r (0, 0) = p₁[r + 1] := by
          have hrt : r < p₁.tail.length := by simp; omega
          rw [List.getD_eq_getElem _ _ hrt, List.getElem_tail]
        have hg2 : p₂.tail.getD r (0, 0) = p₂[r + 1] := by
          have hrt : r < p₂.tail.length := by simp; omega
          rw [List.getD_eq_getElem _ _ hrt, List.getElem_tail]
        rw [hg1, hg2] at hfn
        have hle1 : p₁[r + 1].2 < s + 1 := by
          have hm : p₁[r + 1].2 ≤ (p₁.map Prod.snd).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨p₁[r + 1], List.getElem_mem h₁, rfl⟩)
          have := hv₁.step_sum
          omega
        have hle2 : p₂[r + 1].2 < s + 1 := by
          have hm : p₂[r + 1].2 ≤ (p₂.map Prod.snd).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨p₂[r + 1], List.getElem_mem h₂, rfl⟩)
          have := hv₂.step_sum
          omega
        rwa [Nat.mod_eq_of_lt hle1, Nat.mod_eq_of_lt hle2] at hfn
  calc S.card
      ≤ cod.card := Finset.card_le_card_of_injOn enc hmaps hinj
    _ = 2 ^ k₀ * (s + 1) ^ s := by
        simp [cod, Finset.card_product, Finset.card_powerset, Finset.card_range, Fintype.card_pi]

/-- Counting all valid grouped paths in `gpaths d V k₀ m` (with unconstrained head exponent):
at most `2^{k₀} * (m + 1)^{m + 1}`. -/
lemma card_gpaths_all_le (d : CountData) (V : Set ℕ) (hd : d.Good) (k₀ m : ℕ) (hk₀ : k₀ ∈ V) :
    (gpaths d V k₀ m).card ≤ 2 ^ k₀ * (m + 1) ^ (m + 1) := by
  classical
  let S := gpaths d V k₀ m
  let cod : Finset (Finset ℕ × (Fin (m + 1) → Fin (m + 1))) :=
    (Finset.range k₀).powerset ×ˢ Finset.univ
  let enc : List (ℕ × ℕ) → Finset ℕ × (Fin (m + 1) → Fin (m + 1)) := fun p =>
    ((p.map Prod.fst).toFinset.erase k₀,
     fun r => ⟨(p.getD r.val (0, 0)).2 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
  have hmaps : ∀ p ∈ S, enc p ∈ cod := by
    intro p hp
    have hv := validPath_of_mem_gpaths d V k₀ hk₀ m hp
    have hpw := validPath_pairwise_lt d V hd hv
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    rw [Finset.mem_powerset]
    intro a ha
    rw [Finset.mem_erase, List.mem_toFinset] at ha
    rcases List.mem_map.mp ha.2 with ⟨x, hxp, rfl⟩
    rw [Finset.mem_range]
    have hle : x.1 ≤ k₀ := by
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hxp
      by_cases hlast : idx = p.length - 1
      · subst hlast
        have hgl : p[p.length - 1] = p.getLast hv.ne_nil := (List.getLast_eq_getElem hv.ne_nil).symm
        rw [← hget, hgl, hv.last_eq]
      · have hlt_idx : idx < p.length - 1 := by omega
        have hlt := List.pairwise_iff_getElem.mp hpw idx (p.length - 1)
          (by simp [hidx]) (by simp; omega) hlt_idx
        simp only [List.getElem_map, hget] at hlt
        have hgl : p[p.length - 1] = p.getLast hv.ne_nil := (List.getLast_eq_getElem hv.ne_nil).symm
        rw [hgl, hv.last_eq] at hlt
        exact le_of_lt hlt
    omega
  have hinj : Set.InjOn enc (S : Set (List (ℕ × ℕ))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hv₁ := validPath_of_mem_gpaths d V k₀ hk₀ m hp₁
    have hv₂ := validPath_of_mem_gpaths d V k₀ hk₀ m hp₂
    have hpw₁ := validPath_pairwise_lt d V hd hv₁
    have hpw₂ := validPath_pairwise_lt d V hd hv₂
    have hfst_eq : p₁.map Prod.fst = p₂.map Prod.fst := by
      have hk1 : k₀ ∈ (p₁.map Prod.fst).toFinset := by
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨p₁.getLast hv₁.ne_nil, List.getLast_mem hv₁.ne_nil, hv₁.last_eq⟩
      have hk2 : k₀ ∈ (p₂.map Prod.fst).toFinset := by
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨p₂.getLast hv₂.ne_nil, List.getLast_mem hv₂.ne_nil, hv₂.last_eq⟩
      have hset : (p₁.map Prod.fst).toFinset = (p₂.map Prod.fst).toFinset := by
        rw [← Finset.insert_erase hk1, ← Finset.insert_erase hk2]
        exact congrArg (insert k₀) (congrArg Prod.fst heq)
      exact strictMono_list_eq_of_toFinset_eq hpw₁ hpw₂ hset
    have hlen_eq : p₁.length = p₂.length := by
      have := congrArg List.length hfst_eq
      simpa using this
    refine List.ext_getElem hlen_eq fun idx h₁ h₂ => ?_
    apply Prod.ext
    · have := congrArg (fun l => l[idx]?) hfst_eq
      simp only [List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
        Option.map_some, Option.some.injEq] at this
      exact this
    · have hlt_m : idx < m + 1 := by
        have := hv₁.step_sum
        omega
      have hfn := congrArg (fun z => (z.2 ⟨idx, hlt_m⟩).val) heq
      dsimp only [enc] at hfn
      rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at hfn
      have hle1 : p₁[idx].2 < m + 1 := by
        have hm : p₁[idx].2 ≤ (p₁.map Prod.snd).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨p₁[idx], List.getElem_mem h₁, rfl⟩)
        have := hv₁.step_sum
        omega
      have hle2 : p₂[idx].2 < m + 1 := by
        have hm : p₂[idx].2 ≤ (p₂.map Prod.snd).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨p₂[idx], List.getElem_mem h₂, rfl⟩)
        have := hv₂.step_sum
        omega
      rwa [Nat.mod_eq_of_lt hle1, Nat.mod_eq_of_lt hle2] at hfn
  calc S.card
      ≤ cod.card := Finset.card_le_card_of_injOn enc hmaps hinj
    _ = 2 ^ k₀ * (m + 1) ^ (m + 1) := by
        simp [cod, Finset.card_product, Finset.card_powerset, Finset.card_range, Fintype.card_pi]

end PathCount

end CountPath

end ISP
