import ISP.Spec23

/-!
# Lemma 11.8 (elementary part): masses, elementary symmetric sums, and angle bounds

For a nonempty countable linearly ordered `α` and positive targets `κ : α → ℝ`, `ρ : ℕ → ℝ`:
* recursive choice of positive summable masses `μ : ℕ → ℝ` satisfying `μ (j + 1) ≤ μ j / 2` and
  product bounds controlling `2^n μ_0^2 μ_1 ⋯ μ_{n-2} ≤ ρ' n`;
* elementary symmetric sums `elemSym f k S` over strictly increasing `k`-tuples in `S`, with the
  bound `elemSym m k Set.univ ≤ 2^k ∏_{t < k} μ t` and the exact peeling identity on `Set.Ioo γ' γ`;
* angle bounds `0 < runThetaVal m γ - runThetaVal m γ' < 1 / 4` for `γ' < γ`.
-/

namespace ISP

open Filter Topology

namespace RunBlockElemProof

/-! ### Recursive mass sequence `μ : ℕ → ℝ` -/

/-- Initial mass `μ 0`. -/
noncomputable def mass0 (κ' ρ' : ℕ → ℝ) : ℝ :=
  min (κ' 0) (min (ρ' 1 / 2) (Real.sqrt (ρ' 2) / 2))

/-- Recursive pair `(μ j, ∏_{t ≤ j} μ t)` built from positive sequences `κ', ρ' : ℕ → ℝ`. -/
noncomputable def massPair (κ' ρ' : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (mass0 κ' ρ', mass0 κ' ρ')
  | j + 1 =>
      let prev := massPair κ' ρ' j
      let a := min (κ' (j + 1))
        (min (prev.1 / 2) (ρ' (j + 3) / ((2 : ℝ) ^ (j + 3) * mass0 κ' ρ' * prev.2)))
      (a, prev.2 * a)

/-- The `j`-th mass `μ j`. -/
noncomputable def massSeq (κ' ρ' : ℕ → ℝ) (j : ℕ) : ℝ := (massPair κ' ρ' j).1

/-- The prefix product `∏_{t ≤ j} μ t`. -/
noncomputable def massProd (κ' ρ' : ℕ → ℝ) (j : ℕ) : ℝ := (massPair κ' ρ' j).2

lemma massSeq_zero (κ' ρ' : ℕ → ℝ) : massSeq κ' ρ' 0 = mass0 κ' ρ' := rfl

lemma massProd_zero (κ' ρ' : ℕ → ℝ) : massProd κ' ρ' 0 = mass0 κ' ρ' := rfl

lemma massSeq_succ (κ' ρ' : ℕ → ℝ) (j : ℕ) :
    massSeq κ' ρ' (j + 1) = min (κ' (j + 1))
      (min (massSeq κ' ρ' j / 2)
        (ρ' (j + 3) / ((2 : ℝ) ^ (j + 3) * massSeq κ' ρ' 0 * massProd κ' ρ' j))) := rfl

lemma massProd_succ (κ' ρ' : ℕ → ℝ) (j : ℕ) :
    massProd κ' ρ' (j + 1) = massProd κ' ρ' j * massSeq κ' ρ' (j + 1) := rfl

lemma massPair_pos {κ' ρ' : ℕ → ℝ} (hκ : ∀ j, 0 < κ' j) (hρ : ∀ n, 1 ≤ n → 0 < ρ' n) :
    ∀ j, 0 < massSeq κ' ρ' j ∧ 0 < massProd κ' ρ' j
  | 0 => by
      have ha : 0 < mass0 κ' ρ' :=
        lt_min (hκ 0) (lt_min (half_pos (hρ 1 le_rfl))
          (half_pos (Real.sqrt_pos.mpr (hρ 2 (by omega)))))
      exact ⟨ha, ha⟩
  | j + 1 => by
      have h0 := (massPair_pos hκ hρ 0).1
      have hprev := massPair_pos hκ hρ j
      have ha : 0 < massSeq κ' ρ' (j + 1) := by
        rw [massSeq_succ]
        exact lt_min (hκ (j + 1)) (lt_min (half_pos hprev.1)
          (div_pos (hρ (j + 3) (by omega)) (mul_pos (mul_pos (by positivity) h0) hprev.2)))
      exact ⟨ha, by rw [massProd_succ]; exact mul_pos hprev.2 ha⟩

lemma massProd_eq_prod (κ' ρ' : ℕ → ℝ) :
    ∀ j, massProd κ' ρ' j = ∏ t ∈ Finset.range (j + 1), massSeq κ' ρ' t
  | 0 => by simp [massProd_zero, massSeq_zero]
  | j + 1 => by
      rw [Finset.prod_range_succ, ← massProd_eq_prod κ' ρ' j, massProd_succ]

lemma massSeq_le_kappa (κ' ρ' : ℕ → ℝ) : ∀ j, massSeq κ' ρ' j ≤ κ' j
  | 0 => by rw [massSeq_zero]; unfold mass0; exact min_le_left _ _
  | j + 1 => by rw [massSeq_succ]; exact min_le_left _ _

lemma massSeq_succ_le_half (κ' ρ' : ℕ → ℝ) (j : ℕ) :
    massSeq κ' ρ' (j + 1) ≤ massSeq κ' ρ' j / 2 := by
  rw [massSeq_succ]
  exact (min_le_right _ _).trans (min_le_left _ _)

lemma massSeq_add_le (κ' ρ' : ℕ → ℝ) (a : ℕ) :
    ∀ d : ℕ, massSeq κ' ρ' (a + d) ≤ ((2 : ℝ)⁻¹) ^ d * massSeq κ' ρ' a
  | 0 => by simp
  | d + 1 => by
      have h1 := massSeq_succ_le_half κ' ρ' (a + d)
      have h2 := massSeq_add_le κ' ρ' a d
      calc massSeq κ' ρ' (a + (d + 1))
          = massSeq κ' ρ' (a + d + 1) := by rw [Nat.add_assoc]
        _ ≤ massSeq κ' ρ' (a + d) / 2 := h1
        _ ≤ (((2 : ℝ)⁻¹) ^ d * massSeq κ' ρ' a) / 2 :=
            div_le_div_of_nonneg_right h2 (by norm_num)
        _ = ((2 : ℝ)⁻¹) ^ (d + 1) * massSeq κ' ρ' a := by rw [pow_succ]; ring

lemma massSeq_antitone {κ' ρ' : ℕ → ℝ} (hκ : ∀ j, 0 < κ' j) (hρ : ∀ n, 1 ≤ n → 0 < ρ' n) :
    Antitone (massSeq κ' ρ') := by
  refine antitone_nat_of_succ_le fun j => ?_
  have h1 := massSeq_succ_le_half κ' ρ' j
  have hpos := (massPair_pos hκ hρ j).1
  linarith

lemma summable_massSeq {κ' ρ' : ℕ → ℝ} (hκ : ∀ j, 0 < κ' j) (hρ : ∀ n, 1 ≤ n → 0 < ρ' n) :
    Summable (massSeq κ' ρ') ∧ ∑' j : ℕ, massSeq κ' ρ' j ≤ 2 * massSeq κ' ρ' 0 := by
  have hdom : ∀ j : ℕ, massSeq κ' ρ' j ≤ ((2 : ℝ)⁻¹) ^ j * massSeq κ' ρ' 0 := fun j => by
    simpa only [zero_add] using massSeq_add_le κ' ρ' 0 j
  have hgeom : Summable fun j : ℕ => ((2 : ℝ)⁻¹) ^ j * massSeq κ' ρ' 0 :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _
  have hs : Summable (massSeq κ' ρ') :=
    Summable.of_nonneg_of_le (fun j => (massPair_pos hκ hρ j).1.le) hdom hgeom
  refine ⟨hs, ?_⟩
  calc ∑' j : ℕ, massSeq κ' ρ' j
      ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ j * massSeq κ' ρ' 0 := hs.tsum_le_tsum hdom hgeom
    _ = (∑' j : ℕ, ((2 : ℝ)⁻¹) ^ j) * massSeq κ' ρ' 0 := tsum_mul_right
    _ = 2 * massSeq κ' ρ' 0 := by
        rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num

lemma massSeq_bound_one (κ' ρ' : ℕ → ℝ) : 2 * massSeq κ' ρ' 0 ≤ ρ' 1 := by
  have h : massSeq κ' ρ' 0 ≤ ρ' 1 / 2 := by
    rw [massSeq_zero]; unfold mass0; exact (min_le_right _ _).trans (min_le_left _ _)
  linarith

lemma massSeq_bound_two {κ' ρ' : ℕ → ℝ} (hκ : ∀ j, 0 < κ' j) (hρ : ∀ n, 1 ≤ n → 0 < ρ' n) :
    4 * massSeq κ' ρ' 0 ^ 2 ≤ ρ' 2 := by
  have h : massSeq κ' ρ' 0 ≤ Real.sqrt (ρ' 2) / 2 := by
    rw [massSeq_zero]; unfold mass0; exact (min_le_right _ _).trans (min_le_right _ _)
  have hpos := (massPair_pos hκ hρ 0).1
  have h2 : 2 * massSeq κ' ρ' 0 ≤ Real.sqrt (ρ' 2) := by linarith
  have hsq : (2 * massSeq κ' ρ' 0) ^ 2 ≤ (Real.sqrt (ρ' 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h2 2
  rw [Real.sq_sqrt (hρ 2 (by omega)).le] at hsq
  linarith

lemma massSeq_bound_succ3 {κ' ρ' : ℕ → ℝ} (hκ : ∀ j, 0 < κ' j) (hρ : ∀ n, 1 ≤ n → 0 < ρ' n)
    (j : ℕ) :
    (2 : ℝ) ^ (j + 3) * massSeq κ' ρ' 0 *
      (∏ t ∈ Finset.range (j + 2), massSeq κ' ρ' t) ≤ ρ' (j + 3) := by
  have h0 := (massPair_pos hκ hρ 0).1
  have hprev := (massPair_pos hκ hρ j).2
  have hden : 0 < (2 : ℝ) ^ (j + 3) * massSeq κ' ρ' 0 * massProd κ' ρ' j :=
    mul_pos (mul_pos (by positivity) h0) hprev
  have hle : massSeq κ' ρ' (j + 1) ≤
      ρ' (j + 3) / ((2 : ℝ) ^ (j + 3) * massSeq κ' ρ' 0 * massProd κ' ρ' j) := by
    rw [massSeq_succ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  rw [Finset.prod_range_succ, ← massProd_eq_prod κ' ρ' j, ← mul_assoc]
  exact ((le_div_iff₀ hden).mp hle).trans_eq' (mul_comm _ _)

/-! ### Elementary symmetric sums `elemSym` over strictly increasing tuples -/

/-- Strictly increasing `k`-tuples in a subset `S` of a linear order `β`. -/
abbrev IncTuple (β : Type) [LinearOrder β] (k : ℕ) (S : Set β) : Type :=
  {p : Fin k → β // StrictMono p ∧ ∀ r, p r ∈ S}

/-- The `k`-th elementary symmetric sum of `f` over `S`. -/
noncomputable def elemSym {β : Type} [LinearOrder β] (f : β → ℝ) (k : ℕ) (S : Set β) : ℝ :=
  ∑' p : IncTuple β k S, ∏ r : Fin k, f (p.1 r)

lemma elemSym_zero {β : Type} [LinearOrder β] (f : β → ℝ) (S : Set β) :
    elemSym f 0 S = 1 := by
  let d0 : IncTuple β 0 S := ⟨Fin.elim0, fun a _ _ => a.elim0, fun a => a.elim0⟩
  unfold elemSym
  rw [tsum_eq_single d0]
  · simp
  · intro p hp
    exact absurd (Subtype.ext (funext fun a => a.elim0)) hp

lemma elemSym_nonneg {β : Type} [LinearOrder β] {f : β → ℝ} (hf : ∀ x, 0 ≤ f x)
    (k : ℕ) (S : Set β) : 0 ≤ elemSym f k S :=
  tsum_nonneg fun _ => Finset.prod_nonneg fun _ _ => hf _

lemma strictMono_fin_cons {β : Type} [LinearOrder β] {k : ℕ} {a : β} {q : Fin k → β}
    (hq : StrictMono q) (ha : ∀ j, a < q j) : StrictMono (Fin.cons a q) := by
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases (fun hij => absurd hij (lt_irrefl _)) (fun j' _ => ?_) j
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact ha j'
  · refine Fin.cases (fun hij => absurd hij (not_lt_of_ge (Fin.zero_le _))) (fun j' hij => ?_) j
    simp only [Fin.cons_succ]
    exact hq (Fin.succ_lt_succ_iff.mp hij)

/-- Upper bound `elemSym μ k (Set.Ici N) ≤ 2^k ∏_{t < k} μ (N + t)` when `μ (j + 1) ≤ μ j / 2`. -/
lemma summable_elemSym_nat {μ : ℕ → ℝ} (hpos : ∀ j, 0 < μ j)
    (hhalf : ∀ j, μ (j + 1) ≤ μ j / 2) :
    ∀ (k N : ℕ),
      Summable (fun p : IncTuple ℕ k (Set.Ici N) => ∏ r : Fin k, μ (p.1 r)) ∧
      elemSym μ k (Set.Ici N) ≤ (2 : ℝ) ^ k * ∏ t ∈ Finset.range k, μ (N + t) := by
  have hshift : ∀ a d : ℕ, μ (a + d) ≤ ((2 : ℝ)⁻¹) ^ d * μ a := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      calc μ (a + (d + 1)) = μ (a + d + 1) := by rw [Nat.add_assoc]
        _ ≤ μ (a + d) / 2 := hhalf (a + d)
        _ ≤ (((2 : ℝ)⁻¹) ^ d * μ a) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = ((2 : ℝ)⁻¹) ^ (d + 1) * μ a := by rw [pow_succ]; ring
  have hanti : Antitone μ := antitone_nat_of_succ_le fun j => by
    have := hhalf j; have := hpos j; linarith
  intro k
  induction k with
  | zero =>
    intro N
    have : Unique (IncTuple ℕ 0 (Set.Ici N)) :=
      { default := ⟨Fin.elim0, fun a _ _ => a.elim0, fun a => a.elim0⟩
        uniq := fun ⟨p, _, _⟩ => Subtype.ext (funext fun a => a.elim0) }
    exact ⟨Summable.of_finite, by rw [elemSym_zero]; norm_num⟩
  | succ k ih =>
    intro N
    let equiv : IncTuple ℕ (k + 1) (Set.Ici N) ≃
        Σ d : ℕ, IncTuple ℕ k (Set.Ici (N + d + 1)) :=
      { toFun := fun p =>
          ⟨p.1 0 - N, ⟨fun r => p.1 r.succ, fun r₁ r₂ h => p.2.1 (Fin.succ_lt_succ_iff.mpr h),
            fun r => by
              have h0 : N ≤ p.1 0 := p.2.2 0
              have hlt : p.1 0 < p.1 r.succ := p.2.1 (Fin.succ_pos r)
              change N + (p.1 0 - N) + 1 ≤ p.1 r.succ
              omega⟩⟩
        invFun := fun ⟨d, q⟩ =>
          ⟨Fin.cons (N + d) q.1,
            strictMono_fin_cons q.2.1 (fun j => by have hq : N + d + 1 ≤ q.1 j := q.2.2 j; omega),
            fun r => Fin.cases (by simp) (fun j => by
              simp only [Fin.cons_succ]
              have hq : N + d + 1 ≤ q.1 j := q.2.2 j
              change N ≤ q.1 j; omega) r⟩
        left_inv := fun ⟨p, hsm, hmem⟩ => by
          apply Subtype.ext
          funext r
          refine Fin.cases ?_ (fun j => by simp) r
          have h0 : N ≤ p 0 := hmem 0
          simp only [Fin.cons_zero]; omega
        right_inv := fun ⟨d, ⟨q, hsm, hmem⟩⟩ => by
          refine Sigma.ext (by simp) ?_
          exact (Subtype.heq_iff_coe_eq (fun _ => by simp)).mpr (funext fun r => by simp) }
    let F : (Σ d : ℕ, IncTuple ℕ k (Set.Ici (N + d + 1))) → ℝ :=
      fun x => μ (N + x.1) * ∏ r : Fin k, μ (x.2.1 r)
    have hF_eq : ∀ p : IncTuple ℕ (k + 1) (Set.Ici N),
        (∏ r : Fin (k + 1), μ (p.1 r)) = F (equiv p) := by
      intro p
      rw [Fin.prod_univ_succ]
      have h0 : N ≤ p.1 0 := p.2.2 0
      have heq0 : N + (p.1 0 - N) = p.1 0 := by omega
      simp only [F, equiv, Equiv.coe_fn_mk, heq0]
    have hinner : ∀ d : ℕ, Summable (fun q : IncTuple ℕ k (Set.Ici (N + d + 1)) => F ⟨d, q⟩) :=
      fun d => (ih (N + d + 1)).1.mul_left (μ (N + d))
    have houter_le : ∀ d : ℕ,
        ∑' q : IncTuple ℕ k (Set.Ici (N + d + 1)), F ⟨d, q⟩ ≤
          ((2 : ℝ)⁻¹) ^ d * ((2 : ℝ) ^ k * ∏ t ∈ Finset.range (k + 1), μ (N + t)) := by
      intro d
      change ∑' q : IncTuple ℕ k (Set.Ici (N + d + 1)), μ (N + d) * ∏ r : Fin k, μ (q.1 r) ≤ _
      rw [tsum_mul_left]
      have h1 : elemSym μ k (Set.Ici (N + d + 1)) ≤
          (2 : ℝ) ^ k * ∏ t ∈ Finset.range k, μ (N + d + 1 + t) := (ih (N + d + 1)).2
      have h2 : ∏ t ∈ Finset.range k, μ (N + d + 1 + t) ≤
          ∏ t ∈ Finset.range k, μ (N + 1 + t) := by
        clear h1 ih equiv F hF_eq hinner
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          exact mul_le_mul ihk (hanti (by omega)) (hpos _).le
            (Finset.prod_nonneg fun _ _ => (hpos _).le)
      have hprod_eq : μ N * ∏ t ∈ Finset.range k, μ (N + 1 + t) =
          ∏ t ∈ Finset.range (k + 1), μ (N + t) := by
        rw [Finset.prod_range_succ']
        have hcongr : ∏ t ∈ Finset.range k, μ (N + 1 + t) =
            ∏ t ∈ Finset.range k, μ (N + (t + 1)) :=
          Finset.prod_congr rfl fun t _ => by ring_nf
        rw [hcongr, Nat.add_zero, mul_comm]
      calc μ (N + d) * elemSym μ k (Set.Ici (N + d + 1))
          ≤ (((2 : ℝ)⁻¹) ^ d * μ N) * ((2 : ℝ) ^ k * ∏ t ∈ Finset.range k, μ (N + 1 + t)) :=
            mul_le_mul (hshift N d) (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
              (elemSym_nonneg (fun j => (hpos j).le) _ _)
              (mul_nonneg (by positivity) (hpos N).le)
        _ = ((2 : ℝ)⁻¹) ^ d * ((2 : ℝ) ^ k * (μ N * ∏ t ∈ Finset.range k, μ (N + 1 + t))) := by
            ring
        _ = ((2 : ℝ)⁻¹) ^ d * ((2 : ℝ) ^ k * ∏ t ∈ Finset.range (k + 1), μ (N + t)) := by
            rw [hprod_eq]
    have houter_dom : Summable fun d : ℕ =>
        ((2 : ℝ)⁻¹) ^ d * ((2 : ℝ) ^ k * ∏ t ∈ Finset.range (k + 1), μ (N + t)) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _
    have houter : Summable fun d : ℕ => ∑' q : IncTuple ℕ k (Set.Ici (N + d + 1)), F ⟨d, q⟩ :=
      Summable.of_nonneg_of_le (fun d => tsum_nonneg fun q => mul_nonneg (hpos _).le
        (Finset.prod_nonneg fun _ _ => (hpos _).le)) houter_le houter_dom
    have hF_sum : Summable F :=
      (summable_sigma_of_nonneg (fun x => mul_nonneg (hpos _).le
        (Finset.prod_nonneg fun _ _ => (hpos _).le))).mpr ⟨hinner, houter⟩
    have hs : Summable (fun p : IncTuple ℕ (k + 1) (Set.Ici N) => ∏ r : Fin (k + 1), μ (p.1 r)) :=
      ((equiv.summable_iff (f := F)).mpr hF_sum).congr fun p => (hF_eq p).symm
    refine ⟨hs, ?_⟩
    calc elemSym μ (k + 1) (Set.Ici N)
        = ∑' p : IncTuple ℕ (k + 1) (Set.Ici N), F (equiv p) := tsum_congr hF_eq
      _ = ∑' x : (Σ d : ℕ, IncTuple ℕ k (Set.Ici (N + d + 1))), F x := Equiv.tsum_eq equiv F
      _ = ∑' d : ℕ, ∑' q : IncTuple ℕ k (Set.Ici (N + d + 1)), F ⟨d, q⟩ := hF_sum.tsum_sigma' hinner
      _ ≤ ∑' d : ℕ, ((2 : ℝ)⁻¹) ^ d * ((2 : ℝ) ^ k * ∏ t ∈ Finset.range (k + 1), μ (N + t)) :=
          houter.tsum_le_tsum houter_le houter_dom
      _ = (∑' d : ℕ, ((2 : ℝ)⁻¹) ^ d) * ((2 : ℝ) ^ k * ∏ t ∈ Finset.range (k + 1), μ (N + t)) :=
          tsum_mul_right
      _ = (2 : ℝ) ^ (k + 1) * ∏ t ∈ Finset.range (k + 1), μ (N + t) := by
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num), pow_succ']
          ring

/-- Comparison of `elemSym m k Set.univ` on `α` with `elemSym μ k (Set.Ici 0)` on `ℕ` via an
injective enumeration `e : α → ℕ` with `m = μ ∘ e`. -/
lemma summable_elemSym_alpha {α : Type} [LinearOrder α] {μ : ℕ → ℝ} {e : α → ℕ}
    (he : Function.Injective e) (hpos : ∀ j, 0 < μ j) (hhalf : ∀ j, μ (j + 1) ≤ μ j / 2)
    (k : ℕ) :
    Summable (fun p : IncTuple α k Set.univ => ∏ r : Fin k, μ (e (p.1 r))) ∧
    elemSym (μ ∘ e) k Set.univ ≤ (2 : ℝ) ^ k * ∏ t ∈ Finset.range k, μ t := by
  classical
  have hnat := summable_elemSym_nat hpos hhalf k 0
  have hcard : ∀ p : IncTuple α k Set.univ, (Finset.univ.image (e ∘ p.1)).card = k := fun p => by
    rw [Finset.card_image_of_injective _ (he.comp p.2.1.injective), Finset.card_univ, Fintype.card_fin]
  let Φ : IncTuple α k Set.univ → IncTuple ℕ k (Set.Ici 0) := fun p =>
    ⟨((Finset.univ.image (e ∘ p.1)).orderEmbOfFin (hcard p)),
      ((Finset.univ.image (e ∘ p.1)).orderEmbOfFin (hcard p)).strictMono,
      fun _ => Nat.zero_le _⟩
  have hΦ_inj : Function.Injective Φ := by
    intro p₁ p₂ hΦ
    have hemb : ((Finset.univ.image (e ∘ p₁.1)).orderEmbOfFin (hcard p₁) : Fin k → ℕ) =
        ((Finset.univ.image (e ∘ p₂.1)).orderEmbOfFin (hcard p₂) : Fin k → ℕ) :=
      congrArg Subtype.val hΦ
    have himg : Finset.univ.image (e ∘ p₁.1) = Finset.univ.image (e ∘ p₂.1) := by
      have h1 : Set.range ((Finset.univ.image (e ∘ p₁.1)).orderEmbOfFin (hcard p₁)) =
          (Finset.univ.image (e ∘ p₁.1) : Set ℕ) := Finset.range_orderEmbOfFin _ _
      have h2 : Set.range ((Finset.univ.image (e ∘ p₂.1)).orderEmbOfFin (hcard p₂)) =
          (Finset.univ.image (e ∘ p₂.1) : Set ℕ) := Finset.range_orderEmbOfFin _ _
      have hset : (Finset.univ.image (e ∘ p₁.1) : Set ℕ) = (Finset.univ.image (e ∘ p₂.1) : Set ℕ) := by
        rw [← h1, ← h2, hemb]
      exact Finset.coe_injective hset
    have himgα : Finset.univ.image p₁.1 = Finset.univ.image p₂.1 := by
      ext γ
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hiff : e γ ∈ Finset.univ.image (e ∘ p₁.1) ↔ e γ ∈ Finset.univ.image (e ∘ p₂.1) := by
        rw [himg]
      simp only [Finset.mem_image, Finset.mem_univ, Function.comp_apply, true_and] at hiff
      constructor
      · rintro ⟨r, rfl⟩; obtain ⟨r', hr'⟩ := hiff.mp ⟨r, rfl⟩; exact ⟨r', he hr'⟩
      · rintro ⟨r, rfl⟩; obtain ⟨r', hr'⟩ := hiff.mpr ⟨r, rfl⟩; exact ⟨r', he hr'⟩
    have hc1 : (Finset.univ.image p₁.1).card = k := by
      rw [Finset.card_image_of_injective _ p₁.2.1.injective, Finset.card_univ, Fintype.card_fin]
    have hc2 : (Finset.univ.image p₂.1).card = k := by
      rw [Finset.card_image_of_injective _ p₂.2.1.injective, Finset.card_univ, Fintype.card_fin]
    have hord1 : ((Finset.univ.image p₁.1).orderEmbOfFin hc1 : Fin k → α) = p₁.1 :=
      (Finset.orderEmbOfFin_unique hc1 (fun r => Finset.mem_image_of_mem _ (Finset.mem_univ r))
        p₁.2.1).symm
    have hord2 : ((Finset.univ.image p₁.1).orderEmbOfFin hc1 : Fin k → α) = p₂.1 :=
      (Finset.orderEmbOfFin_unique hc1 (fun r => by
        rw [himgα]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)) p₂.2.1).symm
    exact Subtype.ext (hord1.symm.trans hord2)
  have hΦ_prod : ∀ p : IncTuple α k Set.univ,
      (∏ r : Fin k, μ (e (p.1 r))) = ∏ r : Fin k, μ ((Φ p).1 r) := by
    intro p
    have h1 : ∏ j ∈ Finset.univ.image (e ∘ p.1), μ j = ∏ r : Fin k, μ (e (p.1 r)) :=
      Finset.prod_image fun r₁ _ r₂ _ h => (he.comp p.2.1.injective) h
    have himgΦ : Finset.univ.image (Φ p).1 = Finset.univ.image (e ∘ p.1) := by
      apply Finset.coe_injective
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      exact Finset.range_orderEmbOfFin _ _
    have h2 : ∏ j ∈ Finset.univ.image (Φ p).1, μ j = ∏ r : Fin k, μ ((Φ p).1 r) :=
      Finset.prod_image fun r₁ _ r₂ _ h => (Φ p).2.1.injective h
    rw [← h1, ← himgΦ, h2]
  have hsum : Summable (fun p : IncTuple α k Set.univ => ∏ r : Fin k, μ (e (p.1 r))) :=
    (hnat.1.comp_injective hΦ_inj).congr fun p => (hΦ_prod p).symm
  refine ⟨hsum, ?_⟩
  have hle : elemSym (μ ∘ e) k Set.univ ≤ elemSym μ k (Set.Ici 0) := by
    unfold elemSym
    change (∑' p : IncTuple α k Set.univ, ∏ r : Fin k, μ (e (p.1 r))) ≤ _
    have h1 : (∑' p : IncTuple α k Set.univ, ∏ r : Fin k, μ (e (p.1 r))) =
        ∑' p : IncTuple α k Set.univ, ∏ r : Fin k, μ ((Φ p).1 r) := tsum_congr hΦ_prod
    rw [h1]
    exact (hsum.congr hΦ_prod).tsum_le_tsum_of_inj Φ hΦ_inj
      (fun _ _ => Finset.prod_nonneg fun _ _ => (hpos _).le)
      (fun _ => le_rfl) hnat.1
  exact hle.trans (by simpa only [zero_add] using hnat.2)

lemma elemSym_mono_set {α : Type} [LinearOrder α] {m : α → ℝ} (hm : ∀ γ, 0 ≤ m γ)
    {k : ℕ} (hsum : Summable fun p : IncTuple α k Set.univ => ∏ r : Fin k, m (p.1 r))
    (S : Set α) :
    Summable (fun p : IncTuple α k S => ∏ r : Fin k, m (p.1 r)) ∧
    elemSym m k S ≤ elemSym m k Set.univ := by
  classical
  let ι : IncTuple α k S → IncTuple α k Set.univ := fun p => ⟨p.1, p.2.1, fun _ => Set.mem_univ _⟩
  have hι : Function.Injective ι := fun p₁ p₂ h =>
    Subtype.ext (congrArg (fun x : IncTuple α k Set.univ => x.1) h)
  let g : IncTuple α k Set.univ → ℝ := fun q => if ∀ r, q.1 r ∈ S then ∏ r : Fin k, m (q.1 r) else 0
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le
      (fun q => by
        dsimp only [g]; split_ifs <;> [exact Finset.prod_nonneg fun _ _ => hm _; exact le_rfl])
      (fun q => by
        dsimp only [g]; split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun _ _ => hm _])
      hsum
  have hg_supp : ∀ q : IncTuple α k Set.univ, q ∉ Set.range ι → g q = 0 := by
    intro q hq
    have hnot : ¬ ∀ r, q.1 r ∈ S := fun hall => hq ⟨⟨q.1, q.2.1, hall⟩, rfl⟩
    dsimp only [g]; exact ite_eq_right hnot
  have hg_supp' : Function.support g ⊆ Set.range ι := fun q hq => by
    by_contra hnot
    exact hq (hg_supp q hnot)
  have htsum_eq : ∑' p : IncTuple α k S, g (ι p) = ∑' q : IncTuple α k Set.univ, g q :=
    hι.tsum_eq hg_supp'
  have hgi : ∀ p : IncTuple α k S, g (ι p) = ∏ r : Fin k, m (p.1 r) := fun p => by
    dsimp only [g, ι]; exact ite_eq_left p.2.2
  have hs : Summable (fun p : IncTuple α k S => ∏ r : Fin k, m (p.1 r)) :=
    ((hι.summable_iff hg_supp).mpr hg_sum).congr hgi
  refine ⟨hs, ?_⟩
  unfold elemSym
  rw [← tsum_congr hgi, htsum_eq]
  exact hg_sum.tsum_le_tsum (fun q => by
    dsimp only [g]; split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun _ _ => hm _]) hsum

/-- Exact peeling identity for `elemSym` on open intervals `Set.Ioo γ' γ`. -/
lemma tsum_mul_elemSym_Ioo {α : Type} [LinearOrder α] {m : α → ℝ} (hm : ∀ γ, 0 ≤ m γ)
    {k : ℕ} (hsum : Summable fun p : IncTuple α (k + 1) Set.univ => ∏ r : Fin (k + 1), m (p.1 r))
    (γ' γ : α) :
    Summable (fun γ'' : α => if γ' < γ'' ∧ γ'' < γ then m γ'' * elemSym m k (Set.Ioo γ'' γ) else 0) ∧
    ∑' γ'' : α, (if γ' < γ'' ∧ γ'' < γ then m γ'' * elemSym m k (Set.Ioo γ'' γ) else 0) =
      elemSym m (k + 1) (Set.Ioo γ' γ) := by
  let equiv : IncTuple α (k + 1) (Set.Ioo γ' γ) ≃
      Σ x : Set.Ioo γ' γ, IncTuple α k (Set.Ioo x.1 γ) :=
    { toFun := fun p =>
        ⟨⟨p.1 0, p.2.2 0⟩, ⟨fun r => p.1 r.succ, fun r₁ r₂ h => p.2.1 (Fin.succ_lt_succ_iff.mpr h),
          fun r => ⟨p.2.1 (Fin.succ_pos r), (p.2.2 r.succ).2⟩⟩⟩
      invFun := fun ⟨x, q⟩ =>
        ⟨Fin.cons x.1 q.1,
          strictMono_fin_cons q.2.1 (fun j => (q.2.2 j).1),
          fun r => Fin.cases x.2 (fun j => ⟨lt_trans x.2.1 (q.2.2 j).1, (q.2.2 j).2⟩) r⟩
      left_inv := fun ⟨p, _, _⟩ => Subtype.ext (funext fun r => Fin.cases rfl (fun _ => rfl) r)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun _ => rfl))) }
  let F : (Σ x : Set.Ioo γ' γ, IncTuple α k (Set.Ioo x.1 γ)) → ℝ :=
    fun s => m s.1.1 * ∏ r : Fin k, m (s.2.1 r)
  have hF_eq : ∀ p : IncTuple α (k + 1) (Set.Ioo γ' γ),
      (∏ r : Fin (k + 1), m (p.1 r)) = F (equiv p) := fun p => by
    rw [Fin.prod_univ_succ]; rfl
  have hIoo_sum : Summable (fun p : IncTuple α (k + 1) (Set.Ioo γ' γ) => ∏ r : Fin (k + 1), m (p.1 r)) :=
    (elemSym_mono_set hm hsum (Set.Ioo γ' γ)).1
  have hF_sum : Summable F :=
    (equiv.summable_iff (f := F)).mp (hIoo_sum.congr hF_eq)
  have hsig := (summable_sigma_of_nonneg (fun s => mul_nonneg (hm _)
    (Finset.prod_nonneg fun _ _ => hm _))).mp hF_sum
  have hsub_sum : Summable (fun x : Set.Ioo γ' γ => m x.1 * elemSym m k (Set.Ioo x.1 γ)) :=
    hsig.2.congr fun x => by dsimp only [F]; exact tsum_mul_left
  have hsub_tsum : ∑' x : Set.Ioo γ' γ, m x.1 * elemSym m k (Set.Ioo x.1 γ) =
      elemSym m (k + 1) (Set.Ioo γ' γ) := by
    calc ∑' x : Set.Ioo γ' γ, m x.1 * elemSym m k (Set.Ioo x.1 γ)
        = ∑' x : Set.Ioo γ' γ, ∑' q : IncTuple α k (Set.Ioo x.1 γ), F ⟨x, q⟩ :=
          tsum_congr fun x => tsum_mul_left.symm
      _ = ∑' s : (Σ x : Set.Ioo γ' γ, IncTuple α k (Set.Ioo x.1 γ)), F s :=
          (hF_sum.tsum_sigma' hsig.1).symm
      _ = ∑' p : IncTuple α (k + 1) (Set.Ioo γ' γ), F (equiv p) := (Equiv.tsum_eq equiv F).symm
      _ = elemSym m (k + 1) (Set.Ioo γ' γ) := tsum_congr fun p => (hF_eq p).symm
  have hlift_sum : Summable (fun γ'' : α =>
      if γ' < γ'' ∧ γ'' < γ then m γ'' * elemSym m k (Set.Ioo γ'' γ) else 0) := by
    classical
    exact ((summable_subtype_iff_indicator (s := Set.Ioo γ' γ)
      (f := fun γ'' => m γ'' * elemSym m k (Set.Ioo γ'' γ))).mp hsub_sum).congr fun γ'' => by
      simp [Set.indicator]
  refine ⟨hlift_sum, ?_⟩
  classical
  have h1 : (∑' γ'' : α, if γ' < γ'' ∧ γ'' < γ then m γ'' * elemSym m k (Set.Ioo γ'' γ) else 0) =
      ∑' x : Set.Ioo γ' γ, m x.1 * elemSym m k (Set.Ioo x.1 γ) := by
    simpa only [Set.indicator, Set.mem_Ioo] using
      (tsum_subtype (Set.Ioo γ' γ) (fun γ'' => m γ'' * elemSym m k (Set.Ioo γ'' γ))).symm
  rw [h1, hsub_tsum]

/-! ### Angle bounds `(W1)` for `runThetaVal` -/

lemma cumMass_eq_tsum_ite {α : Type} [LinearOrder α] (m : α → ℝ) (γ : α) :
    cumMass m γ = ∑' a : α, if a < γ then m a else 0 := by
  classical
  change ∑' a : Set.Iio γ, m a.1 = _
  rw [tsum_subtype (Set.Iio γ) m]
  simp only [Set.indicator, Set.mem_Iio]

lemma cumMass_add_le_cumMass {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm_pos : ∀ a, 0 < m a) (hm_sum : Summable m) {γ' γ : α} (hlt : γ' < γ) :
    cumMass m γ' + m γ' ≤ cumMass m γ := by
  classical
  rw [cumMass_eq_tsum_ite, cumMass_eq_tsum_ite]
  have hs1 : Summable fun a : α => if a < γ' then m a else 0 :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact (hm_pos a).le; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact (hm_pos a).le]) hm_sum
  have hs2 : Summable fun a : α => if a < γ then m a else 0 :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact (hm_pos a).le; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact (hm_pos a).le]) hm_sum
  have hdiff : Summable fun a : α => (if a < γ then m a else 0) - (if a < γ' then m a else 0) :=
    hs2.sub hs1
  have hnn : ∀ a : α, 0 ≤ (if a < γ then m a else 0) - (if a < γ' then m a else 0) := fun a => by
    by_cases h1 : a < γ'
    · rw [ite_eq_left h1, ite_eq_left (lt_trans h1 hlt), sub_self]
    · rw [ite_eq_right h1, sub_zero]
      split_ifs <;> [exact (hm_pos a).le; exact le_rfl]
  have hle : m γ' ≤ ∑' a : α, ((if a < γ then m a else 0) - (if a < γ' then m a else 0)) := by
    have hval : (if γ' < γ then m γ' else 0) - (if γ' < γ' then m γ' else 0) = m γ' := by
      rw [ite_eq_left hlt, ite_eq_right (lt_irrefl γ'), sub_zero]
    rw [← hval]
    exact hdiff.le_tsum γ' (fun a _ => hnn a)
  rw [hs2.tsum_sub hs1] at hle
  linarith

lemma cumMass_add_le_tsum {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm_pos : ∀ a, 0 < m a) (hm_sum : Summable m) (γ : α) :
    cumMass m γ + m γ ≤ ∑' a : α, m a := by
  classical
  rw [cumMass_eq_tsum_ite]
  have hs1 : Summable fun a : α => if a < γ then m a else 0 :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact (hm_pos a).le; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact (hm_pos a).le]) hm_sum
  have hdiff : Summable fun a : α => m a - (if a < γ then m a else 0) := hm_sum.sub hs1
  have hnn : ∀ a : α, 0 ≤ m a - (if a < γ then m a else 0) := fun a => by
    split_ifs <;> linarith [hm_pos a]
  have hle : m γ ≤ ∑' a : α, (m a - (if a < γ then m a else 0)) := by
    have hval : m γ - (if γ < γ then m γ else 0) = m γ := by
      rw [ite_eq_right (lt_irrefl γ), sub_zero]
    rw [← hval]
    exact hdiff.le_tsum γ (fun a _ => hnn a)
  rw [hm_sum.tsum_sub hs1] at hle
  linarith

/-- Angle bounds `(W1)`: `0 < runThetaVal m γ - runThetaVal m γ' < 1 / 4` whenever `γ' < γ`. -/
lemma runThetaVal_sub_bounds {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm_pos : ∀ a, 0 < m a) (hm_sum : Summable m) {γ' γ : α} (hlt : γ' < γ) :
    0 < runThetaVal m γ - runThetaVal m γ' ∧ runThetaVal m γ - runThetaVal m γ' < (4 : ℝ)⁻¹ := by
  have hL0 : 0 ≤ ∑' a : α, m a := tsum_nonneg fun a => (hm_pos a).le
  have hden : 0 < 4 * ((∑' a : α, m a) + 1) := by linarith
  have hc1 := cumMass_add_le_cumMass hm_pos hm_sum hlt
  have hc2 := cumMass_add_le_tsum hm_pos hm_sum γ
  have hc0 : 0 ≤ cumMass m γ' := tsum_nonneg fun a => (hm_pos a.1).le
  unfold runThetaVal
  rw [← sub_div]
  constructor
  · exact div_pos (by linarith [hm_pos γ', hm_pos γ]) hden
  · rw [div_lt_iff₀ hden]
    linarith [hm_pos γ', hm_pos γ]

end RunBlockElemProof

end ISP
