import ISP.Spec22
import ISP.DistOp

/-!
# Theorem 11.1 (full) and Corollary 11.2: ordinal order-type classification and well-order extension

Provides:
* `runMin`: running minimum preserving positivity and yielding an antitone sequence;
* `spectralRadius_adjoint_eq_zero`: quasinilpotence passes to the Hilbert-space adjoint;
* `wellOrderOfWF`: every well-founded partial order on `ℕ` extends to a well-order
  `wo : LinearOrder ℕ` (via `WellFounded.rank` with natural-number tie-breaking);
* `chainTypeLt_omega_mul_two`: every chain `S ⊆ P` in a well-founded poset with
  `ChainTypeLt P S (Ordinal.omega0 * 2)` is either finite or decomposes as `range r ∪ range f`
  for strictly increasing `r : ℕ → P` and `f : Fin k → P` with `r j < f a`;
* `chainTypeLt_withTop_nat`: every subset of `WithTop ℕ` satisfies
  `ChainTypeLt (WithTop ℕ) S (Ordinal.omega0 * 2)`.
-/

namespace ISP

open scoped InnerProductSpace

namespace WFOmegaProof

/-! ### Running minimum and adjoint quasinilpotence -/

section Helpers

/-- Running minimum `n ↦ min_{0 ≤ i ≤ n} f i`. -/
def runMin (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | n + 1 => min (runMin f n) (f (n + 1))

theorem runMin_le (f : ℕ → ℝ) : ∀ n, runMin f n ≤ f n
  | 0 => le_rfl
  | _ + 1 => min_le_right _ _

theorem runMin_antitone (f : ℕ → ℝ) : Antitone (runMin f) :=
  antitone_nat_of_succ_le fun _ => min_le_left _ _

theorem runMin_pos {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) : ∀ n, 0 < runMin f n
  | 0 => hf 0
  | n + 1 => lt_min (runMin_pos hf n) (hf (n + 1))

/-- If `T` is quasinilpotent on a Hilbert space, so is `T^*`. -/
theorem spectralRadius_adjoint_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : spectralRadius ℂ T = 0) :
    spectralRadius ℂ (ContinuousLinearMap.adjoint T) = 0 := by
  refine DistG2.spectralRadius_eq_zero_of_spectrum fun z hz => ?_
  by_contra hz0
  have hsz : star z ≠ 0 := by simpa using hz0
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) (star z) - T) := by
    have hnot : star z ∉ spectrum ℂ T := fun h => hsz (DistG2.eq_zero_of_mem_spectrum hT h)
    rwa [spectrum.mem_iff, not_not] at hnot
  have hu' : IsUnit (star (algebraMap ℂ (H →L[ℂ] H) (star z) - T)) := hu.star
  have heq : star (algebraMap ℂ (H →L[ℂ] H) (star z) - T) =
      algebraMap ℂ (H →L[ℂ] H) z - ContinuousLinearMap.adjoint T := by
    rw [star_sub, ContinuousLinearMap.star_eq_adjoint]
    congr 1
    refine ContinuousLinearMap.ext fun x => ?_
    rw [← ContinuousLinearMap.star_eq_adjoint]
    change ContinuousLinearMap.adjoint (algebraMap ℂ (H →L[ℂ] H) (star z)) x =
      algebraMap ℂ (H →L[ℂ] H) z x
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smulₛₗ,
      ContinuousLinearMap.adjoint_one, starRingEnd_apply, star_star]
  rw [heq] at hu'
  exact spectrum.mem_iff.1 hz hu'

end Helpers

/-! ### Extending a well-founded partial order on `ℕ` to a well-order -/

section WellOrderExt

/-- Well-order on `ℕ` extending a well-founded partial order `ord`, pulled back from the
lexicographic order on `Ordinal × ℕ` via `a ↦ (WellFounded.rank ord.lt a, a)`. -/
@[instance_reducible]
noncomputable def wellOrderOfWF (ord : PartialOrder ℕ) (hwf : WellFounded ord.lt) :
    LinearOrder ℕ := by
  classical
  exact LinearOrder.lift' (fun a : ℕ => toLex (@WellFounded.rank ℕ ord.lt hwf a, a))
    fun _ _ h => (Prod.mk.inj (ofLex.injective h)).2

theorem wellOrderOfWF_wf (ord : PartialOrder ℕ) (hwf : WellFounded ord.lt) :
    WellFounded (wellOrderOfWF ord hwf).lt := by
  have hlex : WellFounded (Prod.Lex (α := Ordinal.{0}) (β := ℕ) (· < ·) (· < ·)) :=
    WellFounded.prod_lex Ordinal.lt_wf Nat.lt_wfRel.wf
  have hinv : WellFounded
      (InvImage (Prod.Lex (· < ·) (· < ·)) fun a : ℕ => (@WellFounded.rank ℕ ord.lt hwf a, a)) :=
    InvImage.wf _ hlex
  refine Subrelation.wf
    (r := InvImage (Prod.Lex (· < ·) (· < ·)) fun a : ℕ => (@WellFounded.rank ℕ ord.lt hwf a, a))
    ?_ hinv
  intro a b hab
  change toLex (@WellFounded.rank ℕ ord.lt hwf a, a) <
      toLex (@WellFounded.rank ℕ ord.lt hwf b, b) at hab
  rw [Prod.Lex.lt_iff] at hab
  rcases hab with h1 | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h1
  · change @WellFounded.rank ℕ ord.lt hwf a = @WellFounded.rank ℕ ord.lt hwf b at h1
    change Prod.Lex (· < ·) (· < ·)
      (@WellFounded.rank ℕ ord.lt hwf a, a) (@WellFounded.rank ℕ ord.lt hwf b, b)
    rw [h1]
    exact Prod.Lex.right _ h2

theorem wellOrderOfWF_extends (ord : PartialOrder ℕ) (hwf : WellFounded ord.lt) {q p : ℕ}
    (hqp : ord.lt q p) : (wellOrderOfWF ord hwf).lt q p := by
  change toLex (@WellFounded.rank ℕ ord.lt hwf q, q) <
    toLex (@WellFounded.rank ℕ ord.lt hwf p, p)
  rw [Prod.Lex.lt_iff]
  exact Or.inl (hwf.rank_lt_of_rel hqp)

end WellOrderExt

/-! ### Chains of order type `< ω · 2` and `WithTop ℕ` -/

section OrdinalType

theorem omega0_mul_two_eq : Ordinal.omega0 * 2 = Ordinal.omega0 + Ordinal.omega0 := by
  rw [show (2 : Ordinal) = 1 + 1 by norm_num, mul_add, mul_one]

/-- Every chain `S` in a well-founded poset with `ChainTypeLt P S (Ordinal.omega0 * 2)` is either
finite or of order type `ω + k` (`S = range r ∪ range f`). -/
theorem chainTypeLt_omega_mul_two {P : Type} [PartialOrder P]
    (hwf : WellFounded ((· < ·) : P → P → Prop)) {S : Set P}
    (hct : ChainTypeLt P S (Ordinal.omega0 * 2)) :
    S.Finite ∨ ∃ (k : ℕ) (r : ℕ → P) (f : Fin k → P),
      StrictMono r ∧ StrictMono f ∧ (∀ j a, r j < f a) ∧ S = Set.range r ∪ Set.range f := by
  classical
  let _ : LinearOrder S :=
    { (inferInstance : PartialOrder S) with
      le_total := fun a b => hct.1 a.1 a.2 b.1 b.2
      toDecidableLE := Classical.decRel _ }
  have _ : WellFounded ((· < ·) : S → S → Prop) := InvImage.wf Subtype.val hwf
  have _ : IsWellOrder S (fun a b : S => (a : P) < (b : P)) :=
    inferInstanceAs (IsWellOrder S (· < ·))
  have ho_lt : Ordinal.type (fun a b : S => (a : P) < (b : P)) < Ordinal.omega0 * 2 := hct.2
  by_cases hfin : Ordinal.type (fun a b : S => (a : P) < (b : P)) < Ordinal.omega0
  · left
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hfin
    have hlt_n : ∀ x : S, ∃ m : ℕ, m < n ∧
        Ordinal.typein (fun a b : S => (a : P) < (b : P)) x = (m : Ordinal) := fun x => by
      have h1 : Ordinal.typein (fun a b : S => (a : P) < (b : P)) x < (n : Ordinal) :=
        hn ▸ Ordinal.typein_lt_type _ x
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 (h1.trans (Ordinal.natCast_lt_omega0 n))
      exact ⟨m, Nat.cast_lt.1 (hm ▸ h1), hm⟩
    choose g hgn hg using hlt_n
    let φ : S → Fin n := fun x => ⟨g x, hgn x⟩
    have hφ_inj : Function.Injective φ := fun x y hxy => by
      have hgxy : g x = g y := congrArg Fin.val hxy
      have ht : Ordinal.typein (fun a b : S => (a : P) < (b : P)) x =
          Ordinal.typein (fun a b : S => (a : P) < (b : P)) y := by rw [hg x, hg y, hgxy]
      exact (Ordinal.typein_inj _).1 ht
    have _ : Finite S := Finite.of_injective φ hφ_inj
    exact Set.toFinite S
  · right
    have hle : Ordinal.omega0 ≤ Ordinal.type (fun a b : S => (a : P) < (b : P)) := not_lt.1 hfin
    have hsub_lt : Ordinal.type (fun a b : S => (a : P) < (b : P)) - Ordinal.omega0 <
        Ordinal.omega0 := by
      have hadd : Ordinal.omega0 +
          (Ordinal.type (fun a b : S => (a : P) < (b : P)) - Ordinal.omega0) <
          Ordinal.omega0 + Ordinal.omega0 := by
        rw [Ordinal.add_sub_cancel_of_le hle, ← omega0_mul_two_eq]
        exact ho_lt
      exact (add_lt_add_iff_left Ordinal.omega0).1 hadd
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hsub_lt
    have ho_eq : Ordinal.type (fun a b : S => (a : P) < (b : P)) =
        Ordinal.omega0 + (k : Ordinal) := by
      rw [← hk, Ordinal.add_sub_cancel_of_le hle]
    let r : ℕ → P := fun j =>
      (Ordinal.enum (fun a b : S => (a : P) < (b : P)) ⟨(j : Ordinal),
        lt_of_lt_of_le (Ordinal.natCast_lt_omega0 j) hle⟩ : S).1
    let f : Fin k → P := fun a =>
      (Ordinal.enum (fun a b : S => (a : P) < (b : P)) ⟨Ordinal.omega0 + (a.1 : Ordinal), by
        rw [ho_eq]
        exact (add_lt_add_iff_left Ordinal.omega0).2 (Nat.cast_lt.2 a.2)⟩ : S).1
    refine ⟨k, r, f, ?_, ?_, ?_, ?_⟩
    · intro j₁ j₂ h
      exact (Ordinal.enum (fun a b : S => (a : P) < (b : P))).map_rel_iff.2
        (Subtype.mk_lt_mk.2 (Nat.cast_lt.2 h))
    · intro a₁ a₂ h
      exact (Ordinal.enum (fun a b : S => (a : P) < (b : P))).map_rel_iff.2
        (Subtype.mk_lt_mk.2 ((add_lt_add_iff_left Ordinal.omega0).2 (Nat.cast_lt.2 h)))
    · intro j a
      exact (Ordinal.enum (fun a b : S => (a : P) < (b : P))).map_rel_iff.2
        (Subtype.mk_lt_mk.2 (lt_of_lt_of_le (Ordinal.natCast_lt_omega0 j) le_self_add))
    · ext p
      constructor
      · intro hp
        set α : Ordinal := Ordinal.typein (fun a b : S => (a : P) < (b : P)) ⟨p, hp⟩
        have hα_lt : α < Ordinal.type (fun a b : S => (a : P) < (b : P)) :=
          Ordinal.typein_lt_type (fun a b : S => (a : P) < (b : P)) ⟨p, hp⟩
        have henum : (Ordinal.enum (fun a b : S => (a : P) < (b : P)) ⟨α, hα_lt⟩ : S).1 = p :=
          congrArg Subtype.val
            (Ordinal.enum_typein (fun a b : S => (a : P) < (b : P)) ⟨p, hp⟩)
        by_cases hα : α < Ordinal.omega0
        · obtain ⟨j, hj⟩ := Ordinal.lt_omega0.1 hα
          left
          refine ⟨j, ?_⟩
          dsimp only [r]
          have hsub_eq : (⟨(j : Ordinal), lt_of_lt_of_le (Ordinal.natCast_lt_omega0 j) hle⟩ :
              Set.Iio (Ordinal.type (fun a b : S => (a : P) < (b : P)))) = ⟨α, hα_lt⟩ :=
            Subtype.ext hj.symm
          rw [hsub_eq, henum]
        · have hωα : Ordinal.omega0 ≤ α := not_lt.1 hα
          have hdiff_lt : α - Ordinal.omega0 < (k : Ordinal) := by
            have h1 : Ordinal.omega0 + (α - Ordinal.omega0) < Ordinal.omega0 + (k : Ordinal) := by
              rw [Ordinal.add_sub_cancel_of_le hωα, ← ho_eq]; exact hα_lt
            exact (add_lt_add_iff_left Ordinal.omega0).1 h1
          obtain ⟨a, ha⟩ := Ordinal.lt_omega0.1 (hdiff_lt.trans (Ordinal.natCast_lt_omega0 k))
          have hak : a < k := Nat.cast_lt.1 (ha ▸ hdiff_lt)
          have hα_eq : Ordinal.omega0 + (a : Ordinal) = α := by
            rw [← ha, Ordinal.add_sub_cancel_of_le hωα]
          right
          refine ⟨⟨a, hak⟩, ?_⟩
          dsimp only [f]
          have hsub_eq : (⟨Ordinal.omega0 + (a : Ordinal), by
              rw [ho_eq]; exact Set.mem_Iio.2 ((add_lt_add_iff_left _).2 (Nat.cast_lt.2 hak))⟩ :
              Set.Iio (Ordinal.type (fun a b : S => (a : P) < (b : P)))) = ⟨α, hα_lt⟩ :=
            Subtype.ext hα_eq
          rw [hsub_eq, henum]
      · rintro (⟨j, rfl⟩ | ⟨a, rfl⟩)
        · exact (Ordinal.enum (fun a b : S => (a : P) < (b : P)) _).2
        · exact (Ordinal.enum (fun a b : S => (a : P) < (b : P)) _).2

/-- Every subset of `WithTop ℕ` is a chain of order type `< ω · 2`. -/
theorem chainTypeLt_withTop_nat (S : Set (WithTop ℕ)) :
    ChainTypeLt (WithTop ℕ) S (Ordinal.omega0 * 2) := by
  refine ⟨fun p _ q _ => le_total p q, fun {hwo} => ?_⟩
  let r1 : ℕ ⊕ Fin 1 → ℕ ⊕ Fin 1 → Prop := Sum.Lex (· < ·) (· < ·)
  let g : WithTop ℕ → ℕ ⊕ Fin 1
    | (n : ℕ) => Sum.inl n
    | ⊤ => Sum.inr ⟨0, Nat.zero_lt_one⟩
  have hg_mono : ∀ {x y : WithTop ℕ}, x < y → r1 (g x) (g y) := by
    intro x y hxy
    cases x with
    | top => exact absurd hxy not_top_lt
    | coe m =>
      cases y with
      | top => exact Sum.Lex.sep m (⟨0, Nat.zero_lt_one⟩ : Fin 1)
      | coe n => exact Sum.Lex.inl (WithTop.coe_lt_coe.1 hxy)
  have hg_irrefl : ∀ x : WithTop ℕ, ¬ r1 (g x) (g x) := fun x h => by
    cases x with
    | top => cases h with | inr h => exact lt_irrefl _ h
    | coe n => cases h with | inl h => exact lt_irrefl _ h
  have hg_asym : ∀ {x y : WithTop ℕ}, x < y → ¬ r1 (g y) (g x) := fun {x y} hxy hyx => by
    cases x with
    | top => exact absurd hxy not_top_lt
    | coe m =>
      cases y with
      | top => cases hyx
      | coe n =>
        cases hyx with
        | inl h => exact lt_asymm (WithTop.coe_lt_coe.1 hxy) h
  let emb : RelEmbedding (fun a b : S => (a : WithTop ℕ) < (b : WithTop ℕ)) r1 :=
    { toFun := fun x => g x.1
      inj' := fun x y hxy => by
        change g x.1 = g y.1 at hxy
        rcases lt_trichotomy x.1 y.1 with h | h | h
        · have hm := hg_mono h
          rw [hxy] at hm
          exact absurd hm (hg_irrefl y.1)
        · exact Subtype.ext h
        · have hm := hg_mono h
          rw [← hxy] at hm
          exact absurd hm (hg_irrefl x.1)
      map_rel_iff' := fun {x y} => by
        change r1 (g x.1) (g y.1) ↔ x.1 < y.1
        constructor
        · intro h
          rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
          · exact hlt
          · rw [heq] at h; exact absurd h (hg_irrefl y.1)
          · exact absurd h (hg_asym hgt)
        · exact hg_mono }
  have h1 : Ordinal.type (fun a b : S => (a : WithTop ℕ) < (b : WithTop ℕ)) ≤ Ordinal.type r1 :=
    emb.ordinal_type_le
  have hfin1 : Ordinal.type ((· < ·) : Fin 1 → Fin 1 → Prop) ≤ 1 := by
    by_contra hgt
    have h1lt : (1 : Ordinal) < Ordinal.type ((· < ·) : Fin 1 → Fin 1 → Prop) := not_le.1 hgt
    have h0lt : (0 : Ordinal) < Ordinal.type ((· < ·) : Fin 1 → Fin 1 → Prop) :=
      lt_trans zero_lt_one h1lt
    let a0 : Set.Iio (Ordinal.type ((· < ·) : Fin 1 → Fin 1 → Prop)) := ⟨0, h0lt⟩
    let a1 : Set.Iio (Ordinal.type ((· < ·) : Fin 1 → Fin 1 → Prop)) := ⟨1, h1lt⟩
    have hrel : Ordinal.enum ((· < ·) : Fin 1 → Fin 1 → Prop) a0 <
        Ordinal.enum ((· < ·) : Fin 1 → Fin 1 → Prop) a1 :=
      (Ordinal.enum ((· < ·) : Fin 1 → Fin 1 → Prop)).map_rel_iff.2 (Subtype.mk_lt_mk.2 zero_lt_one)
    exact lt_irrefl _ (Subsingleton.elim
      (Ordinal.enum ((· < ·) : Fin 1 → Fin 1 → Prop) a0)
      (Ordinal.enum ((· < ·) : Fin 1 → Fin 1 → Prop) a1) ▸ hrel)
  have h2 : Ordinal.type r1 ≤ Ordinal.omega0 + 1 := by
    change Ordinal.type (Sum.Lex ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : Fin 1 → Fin 1 → Prop)) ≤ _
    rw [Ordinal.type_sum_lex, Ordinal.type_nat_lt]
    exact add_le_add_right hfin1 Ordinal.omega0
  have h3 : Ordinal.omega0 + 1 < Ordinal.omega0 * 2 := by
    rw [omega0_mul_two_eq]
    exact (add_lt_add_iff_left Ordinal.omega0).2 (by simp)
  exact lt_of_le_of_lt (h1.trans h2) h3

end OrdinalType

end WFOmegaProof

end ISP
