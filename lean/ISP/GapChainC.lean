import ISP.GapChainB

/-!
# Down-set lattices with a chain of one-dimensional gaps: the isomorphism `𝒪(P) ≅ L(𝒪(P ∖ Ξ); k, κ)`

* `gapIso_of_maps_cov`: an isomorphism `(L, δ) ≅ L(M; k, κ)` from inverse maps `f : L → M × ℕ`, `g : M → ℕ → L` that
  carry the order of `L` to `gapLE`, with `δ` compared to `gapAssign` on covers only.
* `lowerSet_covBy`: a cover `S ⋖ T` of down-sets of a finite poset adds one point (a minimal point of `T ∖ S`).
* `fOf lab S = (S ∖ Ξ, |S ∩ Ξ| − α(S ∖ Ξ))` and `gOf lab hc m i = m ∪ Ξ_{min(α(m) + i, bnum(m))}` (equal to
  `m ∪ Ξ_{α(m) + i}` for `i ≤ k(m)`) are inverse (`gOf_fOf`, `fOf_gOf`); `S ≤ T` iff `S ∖ Ξ ≤ T ∖ Ξ` and
  `|S ∩ Ξ| ≤ |T ∩ Ξ|`, which is `gapLE` (`le_iff`); on a cover adding `p`, the label of `p` is `1` iff `S ∖ Ξ = T ∖ Ξ`
  (`label_cov`).
* `gap_chain : stmt_gap_chain`.
-/

namespace ISP
namespace GapChain

/-- An isomorphism `(L, δ) ≅ L(M; k, κ)` from inverse maps compatible with the orders, with `δ` checked on covers. -/
theorem gapIso_of_maps_cov {D : GapDatum} (instL : Lattice (GapLat D)) (hL : IsGapLat D instL) {L : Type}
    [Lattice L] (δ : L → L → Bool) (f : L → D.M × ℕ) (hf : ∀ x, (f x).2 ≤ D.k (f x).1)
    (g : D.M → ℕ → L) (hgf : ∀ x, g (f x).1 (f x).2 = x) (hfg : ∀ m i, i ≤ D.k m → f (g m i) = (m, i))
    (hle : ∀ x y, ((f x).1 ≤ (f y).1 ∧ (f x).2 ≤ D.κ (f x).1 (f y).1 + (f y).2) ↔ x ≤ y)
    (hδ : ∀ x y, x ⋖ y → (δ x y = true ↔ (f x).1 = (f y).1)) : IsGapIso L δ D instL := by
  let F : L → GapLat D := fun x => ⟨f x, hf x⟩
  let G : GapLat D → L := fun w => g w.val.1 w.val.2
  let e : @OrderIso L (GapLat D) _ instL.toLE :=
    { toFun := F
      invFun := G
      left_inv := fun x => hgf x
      right_inv := fun w => Subtype.ext (by
        show f (g w.val.1 w.val.2) = w.val
        exact hfg w.val.1 w.val.2 w.prop)
      map_rel_iff' := fun {x y} => (hL (F x) (F y)).trans (hle x y) }
  refine ⟨e, fun a b hab => ?_⟩
  rw [Bool.eq_iff_iff, hδ a b hab]
  unfold gapAssign
  simp only [decide_eq_true_eq]
  exact Iff.rfl

variable {P : Type} [PartialOrder P] [Fintype P] {lab : P → Bool}

/-- A cover of down-sets of a finite poset adds a single point. -/
lemma lowerSet_covBy {S T : LowerSet P} (h : S ⋖ T) : ∃ p, p ∉ S ∧ ∀ x, x ∈ T ↔ x = p ∨ x ∈ S := by
  have hlt := h.lt
  have hex : ∃ y, y ∈ T ∧ y ∉ S := by
    by_contra hne
    push Not at hne
    exact hlt.ne (le_antisymm hlt.le (show (T : Set P) ⊆ S from fun y hy => hne y hy))
  obtain ⟨p, ⟨hpT, hpS⟩, hmin⟩ := wellFounded_lt.has_min {y | y ∈ T ∧ y ∉ S} hex
  obtain ⟨W, hWc⟩ : ∃ W : LowerSet P, (W : Set P) = insert p (S : Set P) :=
    ⟨⟨insert p (S : Set P), fun a b hba ha => by
      rcases ha with rfl | ha
      · by_cases hb : b ∈ S
        · exact Or.inr hb
        · refine Or.inl ?_
          by_contra hne
          exact hmin b ⟨T.lower hba hpT, hb⟩ (lt_of_le_of_ne hba hne)
      · exact Or.inr (S.lower hba ha)⟩, rfl⟩
  have hSW : S ≤ W := by
    show (S : Set P) ⊆ W
    rw [hWc]
    exact Set.subset_insert _ _
  have hWT : W ≤ T := by
    show (W : Set P) ⊆ T
    rw [hWc]
    exact Set.insert_subset hpT hlt.le
  rcases h.eq_or_eq hSW hWT with hW | hW
  · have hpW : p ∈ (W : Set P) := by
      rw [hWc]
      exact Set.mem_insert p _
    rw [hW] at hpW
    exact absurd hpW hpS
  · refine ⟨p, hpS, fun x => ?_⟩
    show x ∈ (T : Set P) ↔ _
    rw [← hW, hWc, Set.mem_insert_iff]
    exact Iff.rfl

/-- `S ↦ (S ∖ Ξ, |S ∩ Ξ| − α(S ∖ Ξ))`. -/
noncomputable def fOf (lab : P → Bool) (S : LowerSet P) : LowerSet (Qt lab) × ℕ :=
  (sQ lab S, (setX lab S).card - chainAlpha lab (sQ lab S))

/-- `(m, i) ↦ m ∪ Ξ_j`, `j = min(α(m) + i, bnum lab m)`. -/
noncomputable def gOf (hc : IsChain (· ≤ ·) {p | lab p = true}) (m : LowerSet (Qt lab)) (i : ℕ) : LowerSet P :=
  downOf hc m (min (chainAlpha lab m + i) (bnum lab m)) (le_min (Nat.le_add_right _ _) (alpha_le_bnum m))
    (min_le_right _ _)

lemma mem_gOf {hc : IsChain (· ≤ ·) {p | lab p = true}} {m : LowerSet (Qt lab)} {i : ℕ} {p : P} :
    p ∈ gOf hc m i ↔ (∃ h : lab p = false, (⟨p, h⟩ : Qt lab) ∈ m) ∨
      (lab p = true ∧ rank lab p < min (chainAlpha lab m + i) (bnum lab m)) :=
  Iff.rfl

lemma gOf_fOf (hc : IsChain (· ≤ ·) {p | lab p = true}) (S : LowerSet P) :
    gOf hc (fOf lab S).1 (fOf lab S).2 = S := by
  have h1 := alpha_le_cardX (lab := lab) S
  have h2 := cardX_le_bnum (lab := lab) S
  have hj : min (chainAlpha lab (fOf lab S).1 + (fOf lab S).2) (bnum lab (fOf lab S).1) = (setX lab S).card := by
    show min (chainAlpha lab (sQ lab S) + ((setX lab S).card - chainAlpha lab (sQ lab S)))
      (bnum lab (sQ lab S)) = (setX lab S).card
    omega
  refine SetLike.ext fun p => ?_
  rw [mem_gOf, hj]
  exact (Set.ext_iff.mp (coe_eq_carrier hc S) p).symm

lemma fOf_gOf (hc : IsChain (· ≤ ·) {p | lab p = true}) (m : LowerSet (Qt lab)) (i : ℕ) (hi : i ≤ kf lab m) :
    fOf lab (gOf hc m i) = (m, i) := by
  have hs : sQ lab (gOf hc m i) = m := sQ_downOf hc m _ _ _
  have hb := alpha_add_kf m
  have hj : min (chainAlpha lab m + i) (bnum lab m) = chainAlpha lab m + i := by omega
  have hx : (setX lab (gOf hc m i)).card = chainAlpha lab m + i := by
    show (setX lab (downOf hc m _ _ _)).card = _
    rw [setX_downOf, card_initF hc (le_trans (min_le_right _ _) (bnum_le_card m)), hj]
  show (sQ lab (gOf hc m i), (setX lab (gOf hc m i)).card - chainAlpha lab (sQ lab (gOf hc m i))) = (m, i)
  rw [hs, hx, Nat.add_sub_cancel_left]

lemma le_iff_setX (S T : LowerSet P) : S ≤ T ↔ sQ lab S ≤ sQ lab T ∧ setX lab S ⊆ setX lab T := by
  constructor
  · intro hST
    refine ⟨show ((sQ lab S : LowerSet (Qt lab)) : Set (Qt lab)) ⊆ sQ lab T from
      fun q hq => (show (S : Set P) ⊆ T from hST) hq, fun ξ hξ => ?_⟩
    obtain ⟨h1, h2⟩ := mem_setX.mp hξ
    exact mem_setX.mpr ⟨h1, (show (S : Set P) ⊆ T from hST) h2⟩
  · rintro ⟨hm, hX⟩
    show (S : Set P) ⊆ T
    intro p hp
    rcases Bool.eq_false_or_eq_true (lab p) with hl | hl
    · exact (mem_setX.mp (hX (mem_setX.mpr ⟨hl, hp⟩))).2
    · exact (show ((sQ lab S : LowerSet (Qt lab)) : Set (Qt lab)) ⊆ sQ lab T from hm)
        (show (⟨p, hl⟩ : Qt lab) ∈ sQ lab S from hp)

lemma le_iff (hc : IsChain (· ≤ ·) {p | lab p = true}) (S T : LowerSet P) :
    ((fOf lab S).1 ≤ (fOf lab T).1 ∧ (fOf lab S).2 ≤
      min (kf lab (fOf lab S).1) (chainAlpha lab (fOf lab T).1 - chainAlpha lab (fOf lab S).1) + (fOf lab T).2) ↔
      S ≤ T := by
  show (sQ lab S ≤ sQ lab T ∧ (setX lab S).card - chainAlpha lab (sQ lab S) ≤
      min (kf lab (sQ lab S)) (chainAlpha lab (sQ lab T) - chainAlpha lab (sQ lab S)) +
        ((setX lab T).card - chainAlpha lab (sQ lab T))) ↔ S ≤ T
  rw [le_iff_setX (lab := lab) S T, seg_subset_iff hc (isSeg_setX S) (isSeg_setX T)]
  have h1 := alpha_le_cardX (lab := lab) S
  have h2 := cardX_le_bnum (lab := lab) S
  have h3 := alpha_le_cardX (lab := lab) T
  have h4 := alpha_le_bnum (sQ lab S)
  unfold kf
  constructor
  · rintro ⟨hm, harith⟩
    have h5 := alpha_mono hm
    exact ⟨hm, by omega⟩
  · rintro ⟨hm, hc'⟩
    have h5 := alpha_mono hm
    exact ⟨hm, by omega⟩

lemma label_cov {S T : LowerSet P} (h : S ⋖ T) : labelAssign lab S T = true ↔ sQ lab S = sQ lab T := by
  obtain ⟨p, hpS, hT⟩ := lowerSet_covBy h
  have hpT : p ∈ T := (hT p).mpr (Or.inl rfl)
  have hL : labelAssign lab S T = true ↔ lab p = true := by
    unfold labelAssign
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨p', hp'T, hp'S, hl⟩
      rcases (hT p').mp hp'T with rfl | h'
      · exact hl
      · exact absurd h' hp'S
    · intro hl
      exact ⟨p, hpT, hpS, hl⟩
  rw [hL]
  constructor
  · intro hl
    refine SetLike.ext fun q => ?_
    show (q : P) ∈ S ↔ (q : P) ∈ T
    rw [hT]
    constructor
    · exact Or.inr
    · rintro (hq | hq)
      · rw [← hq] at hl
        exact absurd (q.2.symm.trans hl) Bool.false_ne_true
      · exact hq
  · intro heq
    rcases Bool.eq_false_or_eq_true (lab p) with hl | hl
    · exact hl
    · exfalso
      have h1 : (⟨p, hl⟩ : Qt lab) ∈ sQ lab T := hpT
      rw [← heq] at h1
      exact hpS h1

/-- **The isomorphism** `𝒪(P) ≅ L(𝒪(P ∖ Ξ); k, κ)`, carrying the labels to the assignment of the gap datum. -/
theorem iso (hc : IsChain (· ≤ ·) {p | lab p = true}) (inst : Fintype (LowerSet (Qt lab)))
    (instL : Lattice (GapLat (@GapDatum.mk (LowerSet (Qt lab)) _ _ inst (kf lab)
      (fun m m' => min (kf lab m) (chainAlpha lab m' - chainAlpha lab m)))))
    (hL : IsGapLat _ instL) : IsGapIso (LowerSet P) (labelAssign lab) _ instL := by
  refine gapIso_of_maps_cov instL hL (labelAssign lab) (fOf lab) ?_ (gOf hc) (gOf_fOf hc) (fOf_gOf hc)
    (le_iff hc) (fun S T h => label_cov h)
  intro S
  show (setX lab S).card - chainAlpha lab (sQ lab S) ≤ kf lab (sQ lab S)
  have := cardX_le_bnum (lab := lab) S
  unfold kf
  omega

/-- **The paragraph after the proof of (iii) ⇒ (i) of `thm:gappatterns`.** -/
theorem gap_chain : stmt_gap_chain := by
  intro P _ _ lab hc hne
  exact ⟨kf lab, fun m S => desc hc m S, datum hne _, fun instL hL => iso hc _ instL hL⟩

end GapChain

theorem gap_chain : stmt_gap_chain := GapChain.gap_chain

end ISP
