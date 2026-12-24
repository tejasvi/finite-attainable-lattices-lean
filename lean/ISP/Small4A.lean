import ISP.SpecSmall4
import ISP.A5Use
import ISP.ThmHetero
import ISP.AllCTv
import ISP.NonQnB
import ISP.FunctorIIIB

/-!
# Short sentences of Sections 7, 8 and 9.2 of version 4

The statements are in `ISP/SpecSmall4.lean`.

* `decay_exists`, `hetero_exists`: Lemma 7.1 (first sentence) and Theorem 7.7 as existence statements, from
  `tv_dual_supply_all` and `thm_hetero_gen`. For the operator `A`, the bounds for the powers of `B` are positive
  numbers, because only finitely many exponents `m_n` are at most `i + 2`.
* `ex_nonqn_square`, `ex_nonqn_V`: the example after Proposition 8.5.
* `doub_cover`, `gap_cover`: a cover of a twisted doubling, or of `L(M; k, κ)`, that is not one of the new (vertical)
  covers lies over a cover of `M`. If `m < m'' < m'`, then `(m, i) ∨ (m'', 0)` lies strictly between `(m, i)` and
  `(m', j)`.
-/

namespace ISP

open Filter Topology DistG57
open scoped InnerProductSpace

/-! ### Section 7 -/

/-- **Lemma 7.1**, first sentence. -/
theorem decay_exists : stmt_decay_exists := by
  intro ρ hρ
  obtain ⟨B, _, _, β, ⟨hB, -⟩, hβ0, -, h⟩ := tv_dual_supply_all (fun i => if i = 0 then 1 else ρ i) fun i => by
    split_ifs with hi
    · exact one_pos
    · exact hρ i (Nat.one_le_iff_ne_zero.2 hi)
  refine ⟨(β : ℂ) • B, isTransitive_smul hB (Complex.ofReal_ne_zero.2 hβ0.ne'), fun i hi => ?_⟩
  have h1 := h i hi
  rwa [ite_eq_right (by omega)] at h1

/-- **Theorem 7.7** as an existence statement. -/
theorem hetero_exists : stmt_hetero_exists := by
  classical
  obtain ⟨A, u, _, _, ⟨hA, hA1, hA0, -, m, ψ, _, htv, -⟩, -⟩ := tv_dual_supply_all (fun _ => 1) fun _ => one_pos
  have hC : ∀ s, 0 ≤ ratioConst A m s := fun s => by
    have h1 := AllC.ratio_nonneg hA1 htv one_pos s
    rwa [Complex.ofReal_one, one_smul] at h1
  -- a bound for the norms of the first test vectors with small exponents
  have hμ : ∀ i : ℕ, ∃ μ : ℝ, 0 ≤ μ ∧ ∀ n, m n ≤ i + 2 → ‖ψ n 1‖ ≤ μ := fun i => by
    obtain ⟨L, hL⟩ := (htv.1.eventually_ge_atTop (i + 3)).exists_forall_of_atTop
    refine ⟨∑ n ∈ Finset.range L, ‖ψ n 1‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun n hn => ?_⟩
    refine Finset.single_le_sum (f := fun n => ‖ψ n 1‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.2 ?_)
    by_contra h
    have := hL n (not_lt.1 h)
    omega
  choose μ hμ0 hμ using hμ
  let θ : ℕ → ℝ := fun i => if ∃ n, m n = i then ‖A ^ i‖ else 1
  have hθ : ∀ i, 0 < θ i := fun i => by
    dsimp only [θ]
    split_ifs with h
    · obtain ⟨n, rfl⟩ := h
      have h1 := AllC.norm_pow_pos htv one_pos n
      rwa [Complex.ofReal_one, one_smul] at h1
    · exact one_pos
  let K : ℕ → ℝ := fun i => 2 ^ i * (1 + ratioConst A m (i + 1) * (1 + μ i))
  have hK : ∀ i, 0 < K i := fun i => by
    have h1 := hC (i + 1)
    have h2 := hμ0 i
    dsimp only [K]
    positivity
  obtain ⟨B, hB, hBρ⟩ := decay_exists (fun i => min 1 (θ i) / K i) fun i _ =>
    div_pos (lt_min one_pos (hθ i)) (hK i)
  have hmain : ∀ i, 1 ≤ i → ‖B ^ i‖ * K i ≤ min 1 (θ i) := fun i hi => (le_div_iff₀ (hK i)).1 (hBρ i hi)
  have hbd : ∀ i, 1 ≤ i → ∀ x : ℝ, 0 ≤ x → x ≤ 1 + μ i → ‖B ^ i‖ * 2 ^ i * (1 + ratioConst A m (i + 1) * x) ≤ 1 :=
    fun i hi x _ hx => by
      refine le_trans ?_ ((hmain i hi).trans (min_le_left _ _))
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (norm_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hx (hC (i + 1))]
  have hbounds : ∀ i, 1 ≤ i →
      ‖B ^ i‖ * 2 ^ i * (1 + ratioConst A m (i + 1)) ≤ 1 ∧
      (∀ n, m n = i → ‖B ^ i‖ * 2 ^ i ≤ ‖A ^ i‖) ∧
      ∀ n, 2 ≤ n → m n ≤ i + 2 → ‖B ^ i‖ * 2 ^ i * (1 + ratioConst A m (i + 1) * ‖ψ n 1‖) ≤ 1 := fun i hi => by
    refine ⟨?_, fun n hn => ?_, fun n _ hn => ?_⟩
    · have h1 := hbd i hi 1 zero_le_one (by linarith [hμ0 i])
      rwa [mul_one] at h1
    · have h1 : θ i = ‖A ^ i‖ := ite_eq_left ⟨n, hn⟩
      rw [← h1]
      refine le_trans ?_ ((hmain i hi).trans (min_le_right _ _))
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) ?_) (norm_nonneg _)
      have h2 := mul_nonneg (hC (i + 1)) (by linarith [hμ0 i] : 0 ≤ 1 + μ i)
      linarith
    · exact hbd i hi _ (norm_nonneg _) (by linarith [hμ i n hn])
  have : TopologicalSpace.SeparableSpace ell2 := FunctorIII.ell2_separable
  exact ⟨A, u, m, ψ, B, hA, hA1, hA0, htv, hB, hbounds, fun v hv =>
    thm_hetero_gen ell2 A u m ψ B v ell2_not_finiteDimensional hA hA1 htv hB hv hbounds⟩

/-! ### Section 8 -/

theorem sqDelta_of_ne {x : Fin 2 → Bool} (h : x ≠ ⊤) : sqDelta x = 1 := ite_eq_right h

/-- **The example after Proposition 8.5**, first half. -/
theorem ex_nonqn_square : stmt_ex_nonqn_square := by
  have hcov : ∀ a : Fin 2 → Bool, a ≠ ⊥ → (∀ c, c ≤ a → c = ⊥ ∨ c = a) → ⊥ ⋖ a := fun a ha h =>
    ⟨bot_lt_iff_ne_bot.2 ha, fun c h1 h2 => (h c h2.le).elim h1.ne' h2.ne⟩
  have h1 : Relation.EqvGen (OneCovAdj sqDelta) sqAtom0 sqAtom1 := by
    have h0 : OneCovAdj sqDelta ⊥ sqAtom0 :=
      ⟨sqDelta_of_ne (by decide), sqDelta_of_ne (by decide), Or.inl (hcov _ (by decide) (by decide))⟩
    have h2 : OneCovAdj sqDelta ⊥ sqAtom1 :=
      ⟨sqDelta_of_ne (by decide), sqDelta_of_ne (by decide), Or.inl (hcov _ (by decide) (by decide))⟩
    exact ((Relation.EqvGen.rel _ _ h0).symm).trans _ _ _ (Relation.EqvGen.rel _ _ h2)
  have h2 : ¬ (sqAtom0 ≤ sqAtom1 ∨ sqAtom1 ≤ sqAtom0) := by decide
  refine ⟨h1, h2, fun h => h2 ((prop_nonqn_nec (Fin 2 → Bool) sqDelta (fun p => ?_) h).2 _ _ h1)⟩
  by_cases hp : p = ⊤
  · exact Or.inr (ite_eq_left hp)
  · exact Or.inl (sqDelta_of_ne hp)

/-- **The example after Proposition 8.5**, second half. -/
theorem ex_nonqn_V : stmt_ex_nonqn_V := by
  have hle : ∀ x y : Vee, x ≤ y ↔ Vee.le' x y = true := fun _ _ => Iff.rfl
  have hnlt : ∀ x y : Vee, x ≠ Vee.a → ¬ x < y := fun x y hx h => by
    have h1 := (hle x y).1 h.le
    have h2 : ¬ Vee.le' y x = true := fun h3 => h.not_ge ((hle y x).2 h3)
    cases x <;> cases y <;> first | exact hx rfl | exact absurd h1 (by decide) | exact h2 (by decide)
  have hne : ∀ x, veeDelta x = 1 → x ≠ Vee.a := by
    rintro x h rfl
    exact ENat.top_ne_one h
  refine ⟨⟨⟨Vee.a, rfl⟩, fun x y h => ?_⟩, fun h => ?_⟩
  · have h1 : x = y := by
      induction h with
      | rel x y h => 
        exact absurd h.2.2 (not_or.2 ⟨fun h1 => hnlt _ _ (hne x h.1) h1.lt, fun h1 => hnlt _ _ (hne y h.2.1) h1.lt⟩)
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    exact Or.inl h1.le
  · have h1 : Relation.EqvGen (fun x y : Vee => x ≤ y) Vee.p Vee.q :=
      ((Relation.EqvGen.rel Vee.a Vee.p ((hle _ _).2 rfl)).symm).trans _ _ _
        (Relation.EqvGen.rel Vee.a Vee.q ((hle _ _).2 rfl))
    rcases h Vee.p Vee.q rfl rfl h1 with h2 | h2
    · exact absurd ((hle _ _).1 h2) (by decide)
    · exact absurd ((hle _ _).1 h2) (by decide)

/-! ### Subsection 9.2 -/

/-- A cover of a twisted doubling that is not a new cover lies over a cover of `M`. -/
theorem doub_cover : stmt_doub_cover := by
  intro M _ _ C R instL instB h u v huv hne
  have hle := (h.1 u v).1 huv.le
  refine ⟨lt_of_le_of_ne hle.1 hne, fun c h1 h2 => ?_⟩
  let z : DoubCarrier M C := ⟨(c, false), Or.inr rfl⟩
  have hw : doubProj (instL.sup u z) = c := (h.2.1 u z).trans (sup_eq_right.2 h1.le)
  have huw : u ≤ u ⊔ z := le_sup_left
  have hzv : z ≤ v := (h.1 z v).2 ⟨h2.le, fun h3 => absurd h3 Bool.false_ne_true⟩
  rcases huv.eq_or_eq huw (sup_le huv.le hzv) with h3 | h3
  · exact h1.ne' (hw.symm.trans (congrArg doubProj h3))
  · exact h2.ne (hw.symm.trans (congrArg doubProj h3))

/-- A cover of `L(M; k, κ)` that is not vertical lies over a cover of `M`. -/
theorem gap_cover : stmt_gap_cover := by
  intro D hD instL hL u v huv hne
  have hle := (hL u v).1 huv.le
  refine ⟨lt_of_le_of_ne hle.1 hne, fun c h1 h2 => ?_⟩
  obtain ⟨-, h0, hk, -⟩ := hD
  let z : GapLat D := ⟨(c, 0), Nat.zero_le _⟩
  -- an upper bound of `u` and `z` over `c`
  let b : GapLat D := ⟨(c, u.val.2 - D.κ u.val.1 c), by
    have h3 := (hk _ _ h1).1
    have h4 := u.prop
    change u.val.2 - D.κ u.val.1 c ≤ D.k c
    omega⟩
  have hub : u ≤ b := (hL u b).2 ⟨h1.le, by
    change u.val.2 ≤ D.κ u.val.1 c + (u.val.2 - D.κ u.val.1 c)
    omega⟩
  have hzb : z ≤ b := (hL z b).2 ⟨le_rfl, Nat.zero_le _⟩
  have hw : (u ⊔ z).val.1 = c :=
    le_antisymm ((hL _ _).1 (sup_le hub hzb)).1 ((hL _ _).1 (le_sup_right : z ≤ u ⊔ z)).1
  have hzv : z ≤ v := (hL z v).2 ⟨h2.le, Nat.zero_le _⟩
  rcases huv.eq_or_eq (le_sup_left : u ≤ u ⊔ z) (sup_le huv.le hzv) with h3 | h3
  · exact h1.ne' (hw.symm.trans (congrArg (fun x : GapLat D => x.val.1) h3))
  · exact h2.ne (hw.symm.trans (congrArg (fun x : GapLat D => x.val.1) h3))

end ISP
