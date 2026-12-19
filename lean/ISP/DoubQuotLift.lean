import ISP.DoubQuot

/-!
# Cover lifts and descended cover assignment on `QuotLat δ e`

For an admissible bad-pair-free assignment `(L, δ)` and a `1`-cover `e`:
* every `θ`-class `K` has bottom and top lifts `botLift δ e K ≤ topLift δ e K`;
* covers of `M = L / θ` with both endpoints in `C` have only `∞`-cover lifts, and covers with not
  both endpoints in `C` have a unique lift;
* `δ` descends to `quotAssign δ e` on `M` whose doubling assignment `doubAssign (quotAssign δ e)`
  matches `δ` under `L ≃o M[C]`.
-/

namespace ISP

namespace DoubThm

section CoverAndRung

/-- A surjective lattice homomorphism maps covers to equalities or covers. -/
lemma surj_covBy_or_eq {L M : Type*} [Lattice L] [Lattice M]
    (φ : LatticeHom L M) (hφ : Function.Surjective φ) {a b : L} (hab : a ⋖ b) :
    φ a = φ b ∨ φ a ⋖ φ b := by
  rcases eq_or_lt_of_le (OrderHomClass.mono φ hab.le) with heq | hlt
  · exact Or.inl heq
  · refine Or.inr ⟨hlt, fun m ham hmb => ?_⟩
    obtain ⟨z, rfl⟩ := hφ m
    let w := (a ⊔ z) ⊓ b
    have haw : a ≤ w := le_inf le_sup_left hab.le
    have hwb : w ≤ b := inf_le_right
    have hφw : φ w = φ z := by
      change φ ((a ⊔ z) ⊓ b) = φ z
      rw [map_inf, map_sup, sup_eq_right.mpr ham.le, inf_eq_left.mpr hmb.le]
    rcases hab.eq_or_eq haw hwb with h1 | h2
    · exact ham.ne (hφw ▸ congrArg φ h1.symm)
    · exact hmb.ne (hφw.symm.trans (congrArg φ h2))

/-- In `(A3)` for `x ⋖ x'` and `y ≥ x`, `¬ x' ≤ y`, every `1`-cover in `[x, x' ⊔ y]` is an
up-translate of `(x, x')`, hence belongs to `SameClass L δ (x, x')`. -/
lemma oneCov_in_A3_sameClass {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool}
    (hAdm : IsAdmissible L δ) {x x' y : L}
    (hxx' : IsOneCov δ x x') (hxy : x ≤ y) (hnx'y : ¬ x' ≤ y)
    {u v : L} (hxu : x ≤ u) (hvy : v ≤ x' ⊔ y) (huv : IsOneCov δ u v) :
    SameClass L δ (x, x') (u, v) := by
  have hA3 := hAdm.2.2.1 x x' y hxx' hxy hnx'y
  rcases hA3.2.1 with ⟨iso, hF, hT⟩
  have huIcc : u ∈ Set.Icc x (x' ⊔ y) := ⟨hxu, le_trans huv.1.le hvy⟩
  have hvIcc : v ∈ Set.Icc x (x' ⊔ y) := ⟨le_trans hxu huv.1.le, hvy⟩
  rcases h1 : iso.symm ⟨u, huIcc⟩ with ⟨w₁, f₁⟩
  rcases h2 : iso.symm ⟨v, hvIcc⟩ with ⟨w₂, f₂⟩
  have hu_eq : (iso (w₁, f₁)).val = u := by
    have := congrArg Subtype.val (iso.apply_symm_apply ⟨u, huIcc⟩)
    rwa [h1] at this
  have hv_eq : (iso (w₂, f₂)).val = v := by
    have := congrArg Subtype.val (iso.apply_symm_apply ⟨v, hvIcc⟩)
    rwa [h2] at this
  have hlt : (w₁, f₁) < (w₂, f₂) := by
    rw [← h1, ← h2]
    exact iso.symm.strictMono huv.1.lt
  have hle_w : w₁ ≤ w₂ := (le_of_lt hlt).1
  have hle_f : f₁ ≤ f₂ := (le_of_lt hlt).2
  cases f₁ with
  | true =>
    cases f₂ with
    | false => exact absurd hle_f (by decide)
    | true =>
      rw [hT] at hu_eq
      have hinf := upper_copy_infCov hAdm hxx' hxy hnx'y (hu_eq ▸ le_sup_right) hvy huv.1
      rw [huv.2] at hinf
      exact Bool.noConfusion hinf
  | false =>
    cases f₂ with
    | false =>
      rw [hF] at hu_eq hv_eq
      have hinf := hA3.1 u v hxu (hv_eq ▸ w₂.2.2) huv.1
      rw [huv.2] at hinf
      exact Bool.noConfusion hinf
    | true =>
      have hw_eq : w₁ = w₂ := by
        rcases eq_or_lt_of_le hle_w with heq | hltw
        · exact heq
        · exfalso
          have hm1 : (w₁, false) < (w₁, true) :=
            Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Bool.false_lt_true⟩)
          have hm2 : (w₁, true) < (w₂, true) :=
            Prod.lt_iff.mpr (Or.inl ⟨hltw, le_rfl⟩)
          have hlt1 : (iso (w₁, false)).val < (iso (w₁, true)).val := iso.strictMono hm1
          have hlt2 : (iso (w₁, true)).val < (iso (w₂, true)).val := iso.strictMono hm2
          rw [hu_eq] at hlt1
          rw [hv_eq] at hlt2
          exact huv.1.2 hlt1 hlt2
      rw [hF] at hu_eq
      rw [hT] at hv_eq
      subst hw_eq
      have hnx'u : ¬ x' ≤ u := fun hle => hnx'y (le_trans hle (hu_eq ▸ w₁.2.2))
      have hup : IsUpTrans (x, x') (u, v) :=
        ⟨hxx'.1, huv.1, hxu, hnx'u, by rw [← hv_eq, hu_eq]⟩
      exact Relation.EqvGen.rel _ _ ⟨hxx', huv, Or.inl hup⟩

/-- Dual of `oneCov_in_A3_sameClass`: every `1`-cover in `[z ⊓ x, x']` belongs to `SameClass (x, x')`. -/
lemma oneCov_in_A4_sameClass {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool}
    (hAdm : IsAdmissible L δ) {x x' z : L}
    (hxx' : IsOneCov δ x x') (hzx' : z ≤ x') (hnzx : ¬ z ≤ x)
    {u v : L} (hzu : z ⊓ x ≤ u) (hvx' : v ≤ x') (huv : IsOneCov δ u v) :
    SameClass L δ (x, x') (u, v) := by
  have h := oneCov_in_A3_sameClass (isAdmissible_dual hAdm)
    (isOneCov_dual_iff.mpr hxx')
    (OrderDual.toDual_le_toDual.mpr hzx')
    (fun hle => hnzx (OrderDual.toDual_le_toDual.mp hle))
    (u := OrderDual.toDual v) (v := OrderDual.toDual u)
    (OrderDual.toDual_le_toDual.mpr hvx')
    (by
      change OrderDual.ofDual (OrderDual.toDual x ⊔ OrderDual.toDual z) ≤ u
      simpa [inf_comm] using hzu)
    (isOneCov_dual_iff.mpr huv)
  exact sameClass_dual_iff.mp h

end CoverAndRung

section QuotLifts

variable {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool}

/-- Minimum element of a `θ`-class `K : QuotLat δ e`. -/
noncomputable def botLift (δ : L → L → Bool) (e : L × L) (K : QuotLat δ e) : L := by
  classical
  exact if h : K ∈ twoElemClasses δ e then h.choose else (Quotient.exists_rep K).choose

/-- Maximum element of a `θ`-class `K : QuotLat δ e`. -/
noncomputable def topLift (δ : L → L → Bool) (e : L × L) (K : QuotLat δ e) : L := by
  classical
  exact if h : K ∈ twoElemClasses δ e then h.choose_spec.choose else (Quotient.exists_rep K).choose

omit [BoundedOrder L] in
lemma botLift_step {e : L × L} {K : QuotLat δ e} (hK : K ∈ twoElemClasses δ e) :
    classStep δ e (botLift δ e K) (topLift δ e K) := by
  classical
  unfold botLift topLift
  simp only [hK, ↓reduceDIte]
  exact hK.choose_spec.choose_spec.1

omit [BoundedOrder L] in
lemma quotMk_botLift {e : L × L} (K : QuotLat δ e) :
    quotMk δ e (botLift δ e K) = K := by
  classical
  unfold botLift
  split_ifs with hK
  · exact hK.choose_spec.choose_spec.2
  · exact (Quotient.exists_rep K).choose_spec

omit [BoundedOrder L] in
lemma quotMk_topLift {e : L × L} (K : QuotLat δ e) :
    quotMk δ e (topLift δ e K) = K := by
  classical
  unfold topLift
  split_ifs with hK
  · have h1 := hK.choose_spec.choose_spec.1
    have h2 := hK.choose_spec.choose_spec.2
    exact (Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h1))).trans h2
  · exact (Quotient.exists_rep K).choose_spec

omit [BoundedOrder L] in
lemma botLift_eq_topLift_of_not_mem {e : L × L} {K : QuotLat δ e}
    (hK : K ∉ twoElemClasses δ e) : botLift δ e K = topLift δ e K := by
  classical simp [botLift, topLift, hK]

omit [BoundedOrder L] in
lemma botLift_le_topLift {e : L × L} (K : QuotLat δ e) :
    botLift δ e K ≤ topLift δ e K := by
  by_cases hK : K ∈ twoElemClasses δ e
  · exact (botLift_step hK).1.1.le
  · rw [botLift_eq_topLift_of_not_mem hK]

omit [BoundedOrder L] in
lemma not_isClassTop_botLift (hBP : BadPairFree L δ) {e : L × L} (K : QuotLat δ e) :
    ¬ isClassTop δ e (botLift δ e K) := by
  intro ht
  by_cases hK : K ∈ twoElemClasses δ e
  · rcases ht with ⟨u₀, hu₀⟩
    have hst := botLift_step hK
    exact hBP ⟨(u₀, botLift δ e K), (botLift δ e K, topLift δ e K), hu₀.1, hst.1,
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hu₀.2) hst.2, le_rfl⟩
  · have hm : quotMk δ e (botLift δ e K) ∈ twoElemClasses δ e :=
      mem_twoElemClasses_of_isClassTop ht
    rw [quotMk_botLift] at hm
    exact hK hm

omit [BoundedOrder L] in
lemma isClassTop_topLift_iff {e : L × L} (K : QuotLat δ e) :
    isClassTop δ e (topLift δ e K) ↔ K ∈ twoElemClasses δ e := by
  constructor
  · intro ht
    have hm := mem_twoElemClasses_of_isClassTop ht
    rwa [quotMk_topLift] at hm
  · intro hK
    exact ⟨botLift δ e K, botLift_step hK⟩

lemma mem_class_eq_bot_or_top (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ)
    {e : L × L} {K : QuotLat δ e} {u : L} (hu : quotMk δ e u = K) :
    u = botLift δ e K ∨ u = topLift δ e K := by
  have hcong : classCong δ e (botLift δ e K) u := quotMk_eq_iff.mp ((quotMk_botLift K).trans hu.symm)
  rcases (classCong_iff_of_badPairFree hAdm hBP).mp hcong with rfl | h1 | h2
  · exact Or.inl rfl
  · by_cases hK : K ∈ twoElemClasses δ e
    · exact Or.inr (unique_upper_oneCov hAdm h1.1 (botLift_step hK).1)
    · exfalso
      have hm : K ∈ twoElemClasses δ e := ⟨botLift δ e K, u, h1, quotMk_botLift K⟩
      exact hK hm
  · exact (not_isClassTop_botLift hBP K ⟨u, h2⟩).elim

lemma botLift_le_of_quotMk_eq (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ)
    {e : L × L} {K : QuotLat δ e} {u : L} (hu : quotMk δ e u = K) :
    botLift δ e K ≤ u := by
  rcases mem_class_eq_bot_or_top hAdm hBP hu with rfl | rfl
  · exact le_rfl
  · exact botLift_le_topLift K

lemma le_topLift_of_quotMk_eq (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ)
    {e : L × L} {K : QuotLat δ e} {u : L} (hu : quotMk δ e u = K) :
    u ≤ topLift δ e K := by
  rcases mem_class_eq_bot_or_top hAdm hBP hu with rfl | rfl
  · exact botLift_le_topLift K
  · exact le_rfl

lemma botLift_bot (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) (e : L × L) :
    botLift δ e (quotMk δ e ⊥) = ⊥ :=
  le_antisymm (botLift_le_of_quotMk_eq hAdm hBP rfl) bot_le

lemma topLift_top (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) (e : L × L) :
    topLift δ e (quotMk δ e ⊤) = ⊤ :=
  le_antisymm le_top (le_topLift_of_quotMk_eq hAdm hBP rfl)

lemma botLift_mono (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) {e : L × L}
    {K₁ K₂ : QuotLat δ e}
    (hle : @LE.le (QuotLat δ e) (quotLattice hAdm e).toLE K₁ K₂) :
    botLift δ e K₁ ≤ botLift δ e K₂ := by
  refine le_of_quotMk_le hAdm hBP (e := e) ?_ ?_
  · rwa [quotMk_botLift, quotMk_botLift]
  · intro h; exact not_isClassTop_botLift hBP K₁ h.1

lemma topLift_mono (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) {e : L × L}
    {K₁ K₂ : QuotLat δ e}
    (hle : @LE.le (QuotLat δ e) (quotLattice hAdm e).toLE K₁ K₂) :
    topLift δ e K₁ ≤ topLift δ e K₂ := by
  refine le_of_quotMk_le hAdm hBP (e := e) ?_ ?_
  · rwa [quotMk_topLift, quotMk_topLift]
  · rintro ⟨_, hC, hnt⟩
    rw [quotMk_topLift] at hC
    exact hnt ((isClassTop_topLift_iff K₂).mpr hC)

lemma topLift_le_botLift (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) {e : L × L}
    {K₁ K₂ : QuotLat δ e}
    (hle : @LE.le (QuotLat δ e) (quotLattice hAdm e).toLE K₁ K₂)
    (hnot : ¬ (K₁ ∈ twoElemClasses δ e ∧ K₂ ∈ twoElemClasses δ e)) :
    topLift δ e K₁ ≤ botLift δ e K₂ := by
  refine le_of_quotMk_le hAdm hBP (e := e) ?_ ?_
  · rwa [quotMk_topLift, quotMk_botLift]
  · rintro ⟨hT, hC, _⟩
    rw [quotMk_botLift] at hC
    exact hnot ⟨(isClassTop_topLift_iff K₁).mp hT, hC⟩

lemma quotMk_mono (hAdm : IsAdmissible L δ) {e : L × L} {u v : L} (huv : u ≤ v) :
    @LE.le (QuotLat δ e) (quotLattice hAdm e).toLE (quotMk δ e u) (quotMk δ e v) := by
  let _ : Lattice (QuotLat δ e) := quotLattice hAdm e
  exact OrderHomClass.mono (quotHom hAdm e) huv

/-! ### Cover lifts and descended cover assignment `quotAssign` -/

lemma botLift_covBy_botLift (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) {e : L × L}
    {K₁ K₂ : QuotLat δ e}
    (hcov : @CovBy (QuotLat δ e) (quotLattice hAdm e).toLT K₁ K₂)
    (hcase : K₁ ∉ twoElemClasses δ e ∨ K₂ ∈ twoElemClasses δ e) :
    botLift δ e K₁ ⋖ botLift δ e K₂ := by
  let _ : Lattice (QuotLat δ e) := quotLattice hAdm e
  have hle : botLift δ e K₁ ≤ botLift δ e K₂ := botLift_mono hAdm hBP hcov.le
  have hlt : botLift δ e K₁ < botLift δ e K₂ :=
    lt_of_le_of_ne hle fun heq => hcov.lt.ne
      ((quotMk_botLift K₁).symm.trans ((congrArg (quotMk δ e) heq).trans (quotMk_botLift K₂)))
  refine ⟨hlt, fun x h1 h2 => ?_⟩
  have hm1 : K₁ ≤ quotMk δ e x := by
    rw [← quotMk_botLift K₁]; exact quotMk_mono hAdm h1.le
  have hm2 : quotMk δ e x ≤ K₂ := by
    rw [← quotMk_botLift K₂]; exact quotMk_mono hAdm h2.le
  rcases hcov.eq_or_eq hm1 hm2 with hxK1 | hxK2
  · rcases mem_class_eq_bot_or_top hAdm hBP hxK1 with rfl | rfl
    · exact lt_irrefl _ h1
    · rcases hcase with h1not | h2in
      · rw [← botLift_eq_topLift_of_not_mem h1not] at h1
        exact lt_irrefl _ h1
      · have hK1in : K₁ ∈ twoElemClasses δ e := by
          by_contra hnot
          rw [← botLift_eq_topLift_of_not_mem hnot] at h1
          exact lt_irrefl _ h1
        exact not_le_of_top_to_bot hAdm hBP ((isClassTop_topLift_iff K₁).mpr hK1in)
          (by rwa [quotMk_botLift]) (not_isClassTop_botLift hBP K₂) h2.le
  · exact not_le_of_gt h2 (botLift_le_of_quotMk_eq hAdm hBP hxK2)

lemma topLift_covBy_botLift (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) {e : L × L}
    {K₁ K₂ : QuotLat δ e}
    (hcov : @CovBy (QuotLat δ e) (quotLattice hAdm e).toLT K₁ K₂)
    (hnot : ¬ (K₁ ∈ twoElemClasses δ e ∧ K₂ ∈ twoElemClasses δ e)) :
    topLift δ e K₁ ⋖ botLift δ e K₂ := by
  let _ : Lattice (QuotLat δ e) := quotLattice hAdm e
  have hle : topLift δ e K₁ ≤ botLift δ e K₂ := topLift_le_botLift hAdm hBP hcov.le hnot
  have hlt : topLift δ e K₁ < botLift δ e K₂ :=
    lt_of_le_of_ne hle fun heq => hcov.lt.ne
      ((quotMk_topLift K₁).symm.trans ((congrArg (quotMk δ e) heq).trans (quotMk_botLift K₂)))
  refine ⟨hlt, fun x h1 h2 => ?_⟩
  have hm1 : K₁ ≤ quotMk δ e x := by
    rw [← quotMk_topLift K₁]; exact quotMk_mono hAdm h1.le
  have hm2 : quotMk δ e x ≤ K₂ := by
    rw [← quotMk_botLift K₂]; exact quotMk_mono hAdm h2.le
  rcases hcov.eq_or_eq hm1 hm2 with hxK1 | hxK2
  · exact not_le_of_gt h1 (le_topLift_of_quotMk_eq hAdm hBP hxK1)
  · exact not_le_of_gt h2 (botLift_le_of_quotMk_eq hAdm hBP hxK2)

/-- Every cover of `M = L / θ` with both endpoints in `C` has only `∞`-cover lifts. -/
lemma covBy_both_in_C_inf (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) {e : L × L}
    {K₁ K₂ : QuotLat δ e}
    (hcov : @CovBy (QuotLat δ e) (quotLattice hAdm e).toLT K₁ K₂)
    (hK1 : K₁ ∈ twoElemClasses δ e) (hK2 : K₂ ∈ twoElemClasses δ e)
    {u v : L} (hu : quotMk δ e u = K₁) (hv : quotMk δ e v = K₂) (huv : u ⋖ v) :
    δ u v = false := by
  let _ : Lattice (QuotLat δ e) := quotLattice hAdm e
  have hst1 := botLift_step hK1
  have hle_b : botLift δ e K₁ ≤ botLift δ e K₂ := botLift_mono hAdm hBP hcov.le
  have hnot_tb : ¬ topLift δ e K₁ ≤ botLift δ e K₂ :=
    not_le_of_top_to_bot hAdm hBP ((isClassTop_topLift_iff K₁).mpr hK1)
      (by rwa [quotMk_botLift]) (not_isClassTop_botLift hBP K₂)
  have hsup_eq : topLift δ e K₁ ⊔ botLift δ e K₂ = topLift δ e K₂ := by
    have hmk : quotMk δ e (topLift δ e K₁ ⊔ botLift δ e K₂) = K₂ := by
      rw [← quotMk_sup hAdm, quotMk_topLift, quotMk_botLift]
      exact sup_eq_right.mpr hcov.le
    rcases mem_class_eq_bot_or_top hAdm hBP hmk with heq | heq
    · exfalso; exact hnot_tb (le_sup_left.trans heq.le)
    · exact heq
  rcases mem_class_eq_bot_or_top hAdm hBP hu with rfl | rfl <;>
  rcases mem_class_eq_bot_or_top hAdm hBP hv with rfl | rfl
  · exact (hAdm.2.2.1 _ _ _ hst1.1 hle_b hnot_tb).1 _ _ le_rfl le_rfl huv
  · exfalso
    have h1 : botLift δ e K₁ < topLift δ e K₁ := hst1.1.1.lt
    have h2 : topLift δ e K₁ < topLift δ e K₂ :=
      lt_of_le_of_ne (topLift_mono hAdm hBP hcov.le) fun heq => hcov.lt.ne
        ((quotMk_topLift K₁).symm.trans ((congrArg (quotMk δ e) heq).trans (quotMk_topLift K₂)))
    exact huv.2 h1 h2
  · exact (hnot_tb huv.le).elim
  · exact upper_copy_infCov hAdm hst1.1 hle_b hnot_tb le_rfl hsup_eq.symm.le huv

/-- Every cover of `M = L / θ` with not both endpoints in `C` has a unique lift
`topLift K₁ ⋖ botLift K₂`. -/
lemma covBy_unique_lift (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) {e : L × L}
    {K₁ K₂ : QuotLat δ e}
    (hcov : @CovBy (QuotLat δ e) (quotLattice hAdm e).toLT K₁ K₂)
    (hnot : ¬ (K₁ ∈ twoElemClasses δ e ∧ K₂ ∈ twoElemClasses δ e))
    {u v : L} (hu : quotMk δ e u = K₁) (hv : quotMk δ e v = K₂) (huv : u ⋖ v) :
    u = topLift δ e K₁ ∧ v = botLift δ e K₂ := by
  have htb : topLift δ e K₁ ⋖ botLift δ e K₂ := topLift_covBy_botLift hAdm hBP hcov hnot
  constructor
  · rcases mem_class_eq_bot_or_top hAdm hBP hu with rfl | rfl
    · by_cases hK1 : K₁ ∈ twoElemClasses δ e
      · exfalso
        have h1 : botLift δ e K₁ < topLift δ e K₁ := (botLift_step hK1).1.1.lt
        have h2 : topLift δ e K₁ < v := lt_of_lt_of_le htb.lt (botLift_le_of_quotMk_eq hAdm hBP hv)
        exact huv.2 h1 h2
      · exact botLift_eq_topLift_of_not_mem hK1
    · rfl
  · rcases mem_class_eq_bot_or_top hAdm hBP hv with rfl | rfl
    · rfl
    · by_cases hK2 : K₂ ∈ twoElemClasses δ e
      · exfalso
        have h1 : u < botLift δ e K₂ := lt_of_le_of_lt (le_topLift_of_quotMk_eq hAdm hBP hu) htb.lt
        have h2 : botLift δ e K₂ < topLift δ e K₂ := (botLift_step hK2).1.1.lt
        exact huv.2 h1 h2
      · exact (botLift_eq_topLift_of_not_mem hK2).symm

/-- Descended cover assignment on `QuotLat δ e`. -/
noncomputable def quotAssign (δ : L → L → Bool) (e : L × L) (K₁ K₂ : QuotLat δ e) : Bool := by
  classical exact decide (∃ u v : L, quotMk δ e u = K₁ ∧ quotMk δ e v = K₂ ∧ IsOneCov δ u v)

lemma quotAssign_eq_of_lift (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) {e : L × L}
    {K₁ K₂ : QuotLat δ e}
    (hcov : @CovBy (QuotLat δ e) (quotLattice hAdm e).toLT K₁ K₂)
    {u v : L} (hu : quotMk δ e u = K₁) (hv : quotMk δ e v = K₂) (huv : u ⋖ v) :
    quotAssign δ e K₁ K₂ = δ u v := by
  classical
  unfold quotAssign
  cases hδ : δ u v with
  | true =>
    exact decide_eq_true ⟨u, v, hu, hv, huv, hδ⟩
  | false =>
    refine decide_eq_false ?_
    rintro ⟨u', v', hu', hv', h1'⟩
    by_cases hboth : K₁ ∈ twoElemClasses δ e ∧ K₂ ∈ twoElemClasses δ e
    · have hf := covBy_both_in_C_inf hAdm hBP hcov hboth.1 hboth.2 hu' hv' h1'.1
      rw [h1'.2] at hf
      exact Bool.noConfusion hf
    · obtain ⟨rfl, rfl⟩ := covBy_unique_lift hAdm hBP hcov hboth hu hv huv
      obtain ⟨rfl, rfl⟩ := covBy_unique_lift hAdm hBP hcov hboth hu' hv' h1'.1
      rw [h1'.2] at hδ
      exact Bool.noConfusion hδ

/-- The induced assignment `doubAssign (quotAssign δ e)` matches `δ` on covers of `L`. -/
lemma doubAssign_quotAssign_eq (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) {e : L × L}
    {u v : L} (huv : u ⋖ v) :
    doubAssign (quotAssign δ e) (toDoub δ e u) (toDoub δ e v) = δ u v := by
  classical
  let _ : Lattice (QuotLat δ e) := quotLattice hAdm e
  unfold doubAssign
  change (if quotMk δ e u = quotMk δ e v then true
    else quotAssign δ e (quotMk δ e u) (quotMk δ e v)) = δ u v
  by_cases heq : quotMk δ e u = quotMk δ e v
  · simp only [heq, ↓reduceIte]
    have hcong : classCong δ e u v := quotMk_eq_iff.mp heq
    rcases (classCong_iff_of_badPairFree hAdm hBP).mp hcong with rfl | h1 | h2
    · exact (lt_irrefl _ huv.lt).elim
    · exact h1.1.2.symm
    · exact (not_lt_of_gt huv.lt h2.1.1.lt).elim
  · simp only [heq, ↓reduceIte]
    have hcov : @CovBy (QuotLat δ e) (quotLattice hAdm e).toLT (quotMk δ e u) (quotMk δ e v) :=
      (surj_covBy_or_eq (quotHom hAdm e) (quotHom_surjective hAdm e) huv).resolve_left heq
    exact quotAssign_eq_of_lift hAdm hBP hcov rfl rfl huv

end QuotLifts

end DoubThm

end ISP
