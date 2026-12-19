import ISP.DoubQuotLift

/-!
# Admissibility of the descended assignment on `QuotLat δ e`

Lifting maximal chains and verifying conditions `(A1)`–`(A4)` for `(QuotLat δ e, quotAssign δ e)`.
-/

namespace ISP

namespace DoubThm

section QuotAdm

variable {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool}

/-- Lifting a maximal chain of `[a, b]` in `QuotLat δ e` to a maximal chain of
`[botLift a, botLift b]` in `L` whose steps are either `Π(e)`-covers or lifts of steps of the
original chain, hitting every step. -/
lemma lift_maxChain_bot (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) {e : L × L} :
    ∀ (n : ℕ) (a b : QuotLat δ e) (c : ℕ → QuotLat δ e),
      @IsMaxChain (QuotLat δ e) (quotLattice hAdm e).toPartialOrder a b n c →
      ∃ m d, IsMaxChain (botLift δ e a) (botLift δ e b) m d ∧
        (∀ j < m, classStep δ e (d j) (d (j + 1)) ∨
          ∃ i < n, quotMk δ e (d j) = c i ∧ quotMk δ e (d (j + 1)) = c (i + 1)) ∧
        (∀ i < n, ∃ j < m, quotMk δ e (d j) = c i ∧ quotMk δ e (d (j + 1)) = c (i + 1)) := by
  let _ : Lattice (QuotLat δ e) := quotLattice hAdm e
  intro n
  induction n with
  | zero =>
    intro a b c hc
    have hab : a = b := hc.1.symm.trans hc.2.1
    subst hab
    exact ⟨0, fun _ => botLift δ e a, ⟨rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩,
      fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro a b c hc
    have hcov : a ⋖ c 1 := hc.1 ▸ hc.2.2 0 (Nat.zero_lt_succ k)
    have htail : IsMaxChain (c 1) b k (fun i => c (i + 1)) := isMaxChain_tail hc
    obtain ⟨m, d, hd, hsteps, hhit⟩ := ih (c 1) b (fun i => c (i + 1)) htail
    by_cases hcase : a ∉ twoElemClasses δ e ∨ c 1 ∈ twoElemClasses δ e
    · have h1 : botLift δ e a ⋖ botLift δ e (c 1) := botLift_covBy_botLift hAdm hBP hcov hcase
      refine ⟨m + 1, chainCons (botLift δ e a) d, isMaxChain_cons h1 hd, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          refine Or.inr ⟨0, Nat.zero_lt_succ k, ?_, ?_⟩
          · change quotMk δ e (botLift δ e a) = c 0
            rw [quotMk_botLift, hc.1]
          · change quotMk δ e (d 0) = c 1
            rw [hd.1, quotMk_botLift]
        | succ j' =>
          rcases hsteps j' (Nat.lt_of_succ_lt_succ hj) with hst | ⟨i, hi, h1', h2'⟩
          · exact Or.inl hst
          · exact Or.inr ⟨i + 1, Nat.succ_lt_succ hi, h1', h2'⟩
      · intro i hi
        cases i with
        | zero =>
          refine ⟨0, Nat.zero_lt_succ m, ?_, ?_⟩
          · change quotMk δ e (botLift δ e a) = c 0
            rw [quotMk_botLift, hc.1]
          · change quotMk δ e (d 0) = c 1
            rw [hd.1, quotMk_botLift]
        | succ i' =>
          obtain ⟨j, hj, h1', h2'⟩ := hhit i' (Nat.lt_of_succ_lt_succ hi)
          exact ⟨j + 1, Nat.succ_lt_succ hj, h1', h2'⟩
    · have haC : a ∈ twoElemClasses δ e := by
        by_contra h; exact hcase (Or.inl h)
      have hc1not : c 1 ∉ twoElemClasses δ e := fun h => hcase (Or.inr h)
      have h1 : botLift δ e a ⋖ topLift δ e a := (botLift_step haC).1.1
      have h2 : topLift δ e a ⋖ botLift δ e (c 1) :=
        topLift_covBy_botLift hAdm hBP hcov (fun h => hc1not h.2)
      let d' := chainCons (botLift δ e a) (chainCons (topLift δ e a) d)
      refine ⟨m + 2, d', isMaxChain_cons h1 (isMaxChain_cons h2 hd), ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          exact Or.inl (botLift_step haC)
        | succ j1 =>
          cases j1 with
          | zero =>
            refine Or.inr ⟨0, Nat.zero_lt_succ k, ?_, ?_⟩
            · change quotMk δ e (topLift δ e a) = c 0
              rw [quotMk_topLift, hc.1]
            · change quotMk δ e (d 0) = c 1
              rw [hd.1, quotMk_botLift]
          | succ j2 =>
            rcases hsteps j2 (by omega) with hst | ⟨i, hi, h1', h2'⟩
            · exact Or.inl hst
            · exact Or.inr ⟨i + 1, Nat.succ_lt_succ hi, h1', h2'⟩
      · intro i hi
        cases i with
        | zero =>
          refine ⟨1, by omega, ?_, ?_⟩
          · change quotMk δ e (topLift δ e a) = c 0
            rw [quotMk_topLift, hc.1]
          · change quotMk δ e (d 0) = c 1
            rw [hd.1, quotMk_botLift]
        | succ i' =>
          obtain ⟨j, hj, h1', h2'⟩ := hhit i' (Nat.lt_of_succ_lt_succ hi)
          exact ⟨j + 2, by omega, h1', h2'⟩

/-- Lifting a maximal chain of `[a, b]` in `QuotLat δ e` to `[botLift a, topLift b]` in `L`. -/
lemma lift_maxChain (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) {e : L × L}
    {a b : QuotLat δ e} {n : ℕ} {c : ℕ → QuotLat δ e}
    (hc : @IsMaxChain (QuotLat δ e) (quotLattice hAdm e).toPartialOrder a b n c) :
    ∃ m d, IsMaxChain (botLift δ e a) (topLift δ e b) m d ∧
      (∀ j < m, classStep δ e (d j) (d (j + 1)) ∨
        ∃ i < n, quotMk δ e (d j) = c i ∧ quotMk δ e (d (j + 1)) = c (i + 1)) ∧
      (∀ i < n, ∃ j < m, quotMk δ e (d j) = c i ∧ quotMk δ e (d (j + 1)) = c (i + 1)) := by
  obtain ⟨m, d, hd, hsteps, hhit⟩ := lift_maxChain_bot hAdm hBP n a b c hc
  by_cases hbC : b ∈ twoElemClasses δ e
  · let step : ℕ → L := fun i => if i = 0 then botLift δ e b else topLift δ e b
    have hstep : IsMaxChain (botLift δ e b) (topLift δ e b) 1 step := by
      refine ⟨rfl, rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0; exact (botLift_step hbC).1.1
    refine ⟨m + 1, chainConcat m d step, isMaxChain_concat hd hstep, ?_, ?_⟩
    · intro j hj
      by_cases hjm : j < m
      · have hle1 : j ≤ m := le_of_lt hjm
        have hle2 : j + 1 ≤ m := hjm
        simpa [chainConcat, hle1, hle2] using hsteps j hjm
      · have hjeq : j = m := by omega
        rw [hjeq]
        have hnot : ¬ m + 1 ≤ m := by omega
        have h1 : chainConcat m d step m = botLift δ e b := by simp [chainConcat, hd.2.1]
        have h2 : chainConcat m d step (m + 1) = topLift δ e b := by simp [chainConcat, hnot, step]
        rw [h1, h2]
        exact Or.inl (botLift_step hbC)
    · intro i hi
      obtain ⟨j, hj, h1, h2⟩ := hhit i hi
      refine ⟨j, by omega, ?_, ?_⟩
      · have hle : j ≤ m := le_of_lt hj
        simpa [chainConcat, hle] using h1
      · have hle : j + 1 ≤ m := hj
        simpa [chainConcat, hle] using h2
  · rw [← botLift_eq_topLift_of_not_mem hbC]
    exact ⟨m, d, hd, hsteps, hhit⟩

/-- Order isomorphism `Set.Icc u v ≃o Set.Icc a b` whenever `quotMk u = a`, `quotMk v = b`,
and `quotMk` is injective on `Set.Icc u v`. -/
noncomputable def quotIccIso (hAdm : IsAdmissible L δ) {e : L × L} {u v : L}
    {a b : QuotLat δ e} (ha : quotMk δ e u = a) (hb : quotMk δ e v = b) (huv : u ≤ v)
    (hinj : ∀ x y : L, x ∈ Set.Icc u v → y ∈ Set.Icc u v → quotMk δ e x = quotMk δ e y → x = y) :
    @OrderIso (Set.Icc u v) (@Set.Icc (QuotLat δ e) (quotLattice hAdm e).toPreorder a b) _
      (@Subtype.partialOrder (QuotLat δ e) (quotLattice hAdm e).toPartialOrder _).toLE :=
  letI : Lattice (QuotLat δ e) := quotLattice hAdm e
  let f : Set.Icc u v → Set.Icc a b :=
    fun x => ⟨quotMk δ e x.val, ha ▸ quotMk_mono hAdm x.2.1, hb ▸ quotMk_mono hAdm x.2.2⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hinj x.val y.val x.2 y.2 (congrArg Subtype.val hxy))
    · rintro ⟨K, hKu, hKv⟩
      obtain ⟨w, rfl⟩ := Quotient.exists_rep K
      change a ≤ quotMk δ e w at hKu
      change quotMk δ e w ≤ b at hKv
      let x := (u ⊔ w) ⊓ v
      have hx : x ∈ Set.Icc u v := ⟨le_inf le_sup_left huv, inf_le_right⟩
      refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
      change quotMk δ e ((u ⊔ w) ⊓ v) = quotMk δ e w
      rw [← quotMk_inf hAdm, ← quotMk_sup hAdm, ha, hb, sup_eq_right.mpr hKu, inf_eq_left.mpr hKv]
  { toEquiv := Equiv.ofBijective f hf_bij
    map_rel_iff' := by
      intro x y
      change quotMk δ e x.val ≤ quotMk δ e y.val ↔ x.val ≤ y.val
      constructor
      · intro hle
        have hxyIcc : x.val ⊔ y.val ∈ Set.Icc u v :=
          ⟨le_trans x.2.1 le_sup_left, sup_le x.2.2 y.2.2⟩
        have heq : quotMk δ e (x.val ⊔ y.val) = quotMk δ e y.val := by
          rw [← quotMk_sup hAdm]
          exact sup_eq_right.mpr hle
        have hsup : x.val ⊔ y.val = y.val := hinj _ _ hxyIcc y.2 heq
        exact le_sup_left.trans hsup.le
      · intro hle
        exact quotMk_mono hAdm hle }

lemma quotIccIso_val (hAdm : IsAdmissible L δ) {e : L × L} {u v : L}
    {a b : QuotLat δ e} (ha : quotMk δ e u = a) (hb : quotMk δ e v = b) (huv : u ≤ v)
    (hinj : ∀ x y : L, x ∈ Set.Icc u v → y ∈ Set.Icc u v → quotMk δ e x = quotMk δ e y → x = y)
    (x : Set.Icc u v) :
    (quotIccIso hAdm ha hb huv hinj x).val = quotMk δ e x.val := rfl

/-- Covers in a closed interval `Set.Icc a b` coincide with covers in the ambient poset. -/
lemma covBy_Icc_iff {P : Type*} [PartialOrder P] {a b : P} {x y : Set.Icc a b} :
    x ⋖ y ↔ x.val ⋖ y.val := by
  constructor
  · intro h
    refine ⟨h.lt, fun z hxz hzy => ?_⟩
    have hz : z ∈ Set.Icc a b := ⟨le_trans x.2.1 hxz.le, le_trans hzy.le y.2.2⟩
    exact h.2 (c := ⟨z, hz⟩) hxz hzy
  · intro h
    exact ⟨h.lt, fun z hxz hzy => h.2 hxz hzy⟩

/-- An order isomorphism preserves covering relations. -/
lemma orderIso_covBy {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q)
    {x y : P} (h : x ⋖ y) : f x ⋖ f y :=
  ⟨f.strictMono h.lt, fun z h1 h2 => by
    have h1' : x < f.symm z := by
      have := f.symm.strictMono h1; rwa [f.symm_apply_apply] at this
    have h2' : f.symm z < y := by
      have := f.symm.strictMono h2; rwa [f.symm_apply_apply] at this
    exact h.2 h1' h2'⟩

/-- Product of an order isomorphism with `id : Bool → Bool`. -/
def prodIsoBool {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q) :
    P × Bool ≃o Q × Bool where
  toEquiv := Equiv.prodCongr f.toEquiv (Equiv.refl Bool)
  map_rel_iff' := by
    intro ⟨a, b⟩ ⟨c, d⟩
    simp [Prod.le_def, f.le_iff_le]

/-- `(QuotLat δ e, quotAssign δ e)` is admissible. -/
theorem isAdmissible_quotAssign (hAdm : IsAdmissible L δ) (hBP : BadPairFree L δ) (e : L × L) :
    @IsAdmissible (QuotLat δ e) (quotLattice hAdm e) (quotBoundedOrder hAdm e)
      (quotAssign δ e) := by
  let _ : Lattice (QuotLat δ e) := quotLattice hAdm e
  let _ : BoundedOrder (QuotLat δ e) := quotBoundedOrder hAdm e
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (A1)
    intro n c hc
    obtain ⟨m, d, hd, hsteps, _⟩ := lift_maxChain hAdm hBP hc
    have hd' : IsMaxChain (⊥ : L) ⊤ m d := by
      change IsMaxChain (botLift δ e (quotMk δ e ⊥)) (topLift δ e (quotMk δ e ⊤)) m d at hd
      rwa [botLift_bot hAdm hBP, topLift_top hAdm hBP] at hd
    obtain ⟨j, hj, hinf⟩ := hAdm.1 m d hd'
    rcases hsteps j hj with hst | ⟨i, hi, h1, h2⟩
    · have hf := hinf.2
      rw [hst.1.2] at hf
      exact Bool.noConfusion hf
    · refine ⟨i, hi, hc.2.2 i hi, ?_⟩
      rw [quotAssign_eq_of_lift hAdm hBP (hc.2.2 i hi) h1 h2 hinf.1]
      exact hinf.2
  · -- (A2)
    intro a b ⟨n₁, c₁, hc₁, h1⟩ n₂ c₂ hc₂ i hi
    obtain ⟨m₁, d₁, hd₁, hsteps₁, _⟩ := lift_maxChain hAdm hBP hc₁
    obtain ⟨m₂, d₂, hd₂, _, hhit₂⟩ := lift_maxChain hAdm hBP hc₂
    have hall₁ : ∀ j < m₁, IsOneCov δ (d₁ j) (d₁ (j + 1)) := by
      intro j hj
      rcases hsteps₁ j hj with hst | ⟨k, hk, h1', h2'⟩
      · exact hst.1
      · refine ⟨hd₁.2.2 j hj, ?_⟩
        rw [← quotAssign_eq_of_lift hAdm hBP (hc₁.2.2 k hk) h1' h2' (hd₁.2.2 j hj)]
        exact (h1 k hk).2
    have hall₂ := hAdm.2.1 _ _ ⟨m₁, d₁, hd₁, hall₁⟩ m₂ d₂ hd₂
    obtain ⟨j, hj, hj1, hj2⟩ := hhit₂ i hi
    refine ⟨hc₂.2.2 i hi, ?_⟩
    rw [quotAssign_eq_of_lift hAdm hBP (hc₂.2.2 i hi) hj1 hj2 (hd₂.2.2 j hj)]
    exact (hall₂ j hj).2
  · -- (A3)
    intro p q y hpq hpy hnqy
    have hnotBoth : ¬ (p ∈ twoElemClasses δ e ∧ q ∈ twoElemClasses δ e) := by
      rintro ⟨hpC, hqC⟩
      have hcov : botLift δ e p ⋖ botLift δ e q :=
        botLift_covBy_botLift hAdm hBP hpq.1 (Or.inr hqC)
      have hinf := covBy_both_in_C_inf hAdm hBP hpq.1 hpC hqC
        (quotMk_botLift p) (quotMk_botLift q) hcov
      have heq := quotAssign_eq_of_lift hAdm hBP hpq.1 (quotMk_botLift p) (quotMk_botLift q) hcov
      rw [hpq.2, hinf] at heq
      exact Bool.noConfusion heq
    let χ := topLift δ e p
    let χ' := botLift δ e q
    let υ := topLift δ e y
    have hχcov : χ ⋖ χ' := topLift_covBy_botLift hAdm hBP hpq.1 hnotBoth
    have hχone : IsOneCov δ χ χ' := by
      refine ⟨hχcov, ?_⟩
      rw [← quotAssign_eq_of_lift hAdm hBP hpq.1 (quotMk_topLift p) (quotMk_botLift q) hχcov]
      exact hpq.2
    have hχυ : χ ≤ υ := topLift_mono hAdm hBP hpy
    have hnχ'υ : ¬ χ' ≤ υ := fun hle => hnqy (by
      have hm := quotMk_mono hAdm (e := e) hle
      rwa [quotMk_botLift, quotMk_topLift] at hm)
    have hA3L := hAdm.2.2.1 χ χ' υ hχone hχυ hnχ'υ
    have hinj : ∀ u v : L, u ∈ Set.Icc χ (χ' ⊔ υ) → v ∈ Set.Icc χ (χ' ⊔ υ) →
        quotMk δ e u = quotMk δ e v → u = v := by
      intro u v hu hv heq
      rcases (classCong_iff_of_badPairFree hAdm hBP).mp (quotMk_eq_iff.mp heq) with rfl | h1 | h2
      · rfl
      · exfalso
        have hsc := oneCov_in_A3_sameClass hAdm hχone hχυ hnχ'υ hu.1 hv.2 h1.1
        have hχstep : classStep δ e χ χ' :=
          ⟨hχone, Relation.EqvGen.trans _ _ _ h1.2 (Relation.EqvGen.symm _ _ hsc)⟩
        have hpeq : p = q := by
          rw [← quotMk_topLift p, ← quotMk_botLift q]
          exact Quotient.sound (Relation.EqvGen.rel _ _ hχstep)
        exact hpq.1.lt.ne hpeq
      · exfalso
        have hsc := oneCov_in_A3_sameClass hAdm hχone hχυ hnχ'υ hv.1 hu.2 h2.1
        have hχstep : classStep δ e χ χ' :=
          ⟨hχone, Relation.EqvGen.trans _ _ _ h2.2 (Relation.EqvGen.symm _ _ hsc)⟩
        have hpeq : p = q := by
          rw [← quotMk_topLift p, ← quotMk_botLift q]
          exact Quotient.sound (Relation.EqvGen.rel _ _ hχstep)
        exact hpq.1.lt.ne hpeq
    have hmkχ : quotMk δ e χ = p := quotMk_topLift p
    have hmkχ' : quotMk δ e χ' = q := quotMk_botLift q
    have hmkυ : quotMk δ e υ = y := quotMk_topLift y
    have hmkTop : quotMk δ e (χ' ⊔ υ) = q ⊔ y := by
      rw [← quotMk_sup hAdm, hmkχ', hmkυ]
    let ψ : Set.Icc χ (χ' ⊔ υ) ≃o Set.Icc p (q ⊔ y) :=
      quotIccIso hAdm hmkχ hmkTop (le_trans hχυ le_sup_right) hinj
    let ψ₀ : Set.Icc χ υ ≃o Set.Icc p y :=
      quotIccIso hAdm hmkχ hmkυ hχυ fun u v hu hv =>
        hinj u v ⟨hu.1, le_trans hu.2 le_sup_right⟩ ⟨hv.1, le_trans hv.2 le_sup_right⟩
    have hψ_val : ∀ x : Set.Icc χ (χ' ⊔ υ), (ψ x).val = quotMk δ e x.val := fun _ => rfl
    have hψ₀_val : ∀ x : Set.Icc χ υ, (ψ₀ x).val = quotMk δ e x.val := fun _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · intro a b hpa hby hab
      let a' := ψ₀.symm ⟨a, hpa, le_trans hab.le hby⟩
      let b' := ψ₀.symm ⟨b, le_trans hpa hab.le, hby⟩
      have ha'mk : quotMk δ e a'.val = a := by
        rw [← hψ₀_val]; exact congrArg Subtype.val (ψ₀.apply_symm_apply _)
      have hb'mk : quotMk δ e b'.val = b := by
        rw [← hψ₀_val]; exact congrArg Subtype.val (ψ₀.apply_symm_apply _)
      have hab' : a'.val ⋖ b'.val := by
        rw [← covBy_Icc_iff]
        exact orderIso_covBy ψ₀.symm
          ((covBy_Icc_iff (a := p) (b := y) (x := ⟨a, hpa, le_trans hab.le hby⟩)
            (y := ⟨b, le_trans hpa hab.le, hby⟩)).mpr hab)
      rw [quotAssign_eq_of_lift hAdm hBP hab ha'mk hb'mk hab']
      exact hA3L.1 a'.val b'.val a'.2.1 b'.2.2 hab'
    · rcases hA3L.2.1 with ⟨eL, heF, heT⟩
      refine ⟨(prodIsoBool ψ₀.symm).trans (eL.trans ψ), ?_, ?_⟩
      · intro w
        change (ψ (eL (ψ₀.symm w, false))).val = w.val
        rw [hψ_val, heF, ← hψ₀_val]
        exact congrArg Subtype.val (ψ₀.apply_symm_apply w)
      · intro w
        change (ψ (eL (ψ₀.symm w, true))).val = w.val ⊔ q
        rw [hψ_val, heT, ← quotMk_sup hAdm, hmkχ', ← hψ₀_val]
        exact congrArg (· ⊔ q) (congrArg Subtype.val (ψ₀.apply_symm_apply w))
    · intro w hpw hwy
      let w' := ψ₀.symm ⟨w, hpw, hwy⟩
      have hw'mk : quotMk δ e w'.val = w := by
        rw [← hψ₀_val]; exact congrArg Subtype.val (ψ₀.apply_symm_apply _)
      have hw1 : IsOneCov δ w'.val (w'.val ⊔ χ') := hA3L.2.2 w'.val w'.2.1 w'.2.2
      have hmk2 : quotMk δ e (w'.val ⊔ χ') = w ⊔ q := by
        rw [← quotMk_sup hAdm, hw'mk, hmkχ']
      have hcovM : w ⋖ w ⊔ q := by
        have h1 : (⟨w'.val, w'.2.1, le_trans w'.2.2 le_sup_right⟩ : Set.Icc χ (χ' ⊔ υ)) ⋖
            ⟨w'.val ⊔ χ', le_trans w'.2.1 le_sup_left,
              sup_le (le_trans w'.2.2 le_sup_right) le_sup_left⟩ := covBy_Icc_iff.mpr hw1.1
        have h2 := covBy_Icc_iff.mp (orderIso_covBy ψ h1)
        rwa [hψ_val, hψ_val, hw'mk, hmk2] at h2
      refine ⟨hcovM, ?_⟩
      rw [quotAssign_eq_of_lift hAdm hBP hcovM hw'mk hmk2 hw1.1]
      exact hw1.2
  · -- (A4)
    intro p q z hpq hzq hnzp
    have hnotBoth : ¬ (p ∈ twoElemClasses δ e ∧ q ∈ twoElemClasses δ e) := by
      rintro ⟨hpC, hqC⟩
      have hcov : botLift δ e p ⋖ botLift δ e q :=
        botLift_covBy_botLift hAdm hBP hpq.1 (Or.inr hqC)
      have hinf := covBy_both_in_C_inf hAdm hBP hpq.1 hpC hqC
        (quotMk_botLift p) (quotMk_botLift q) hcov
      have heq := quotAssign_eq_of_lift hAdm hBP hpq.1 (quotMk_botLift p) (quotMk_botLift q) hcov
      rw [hpq.2, hinf] at heq
      exact Bool.noConfusion heq
    let χ := topLift δ e p
    let χ' := botLift δ e q
    let ζ := botLift δ e z
    have hχcov : χ ⋖ χ' := topLift_covBy_botLift hAdm hBP hpq.1 hnotBoth
    have hχone : IsOneCov δ χ χ' := by
      refine ⟨hχcov, ?_⟩
      rw [← quotAssign_eq_of_lift hAdm hBP hpq.1 (quotMk_topLift p) (quotMk_botLift q) hχcov]
      exact hpq.2
    have hζχ' : ζ ≤ χ' := botLift_mono hAdm hBP hzq
    have hnζχ : ¬ ζ ≤ χ := fun hle => hnzp (by
      have hm := quotMk_mono hAdm (e := e) hle
      rwa [quotMk_botLift, quotMk_topLift] at hm)
    have hA4L := hAdm.2.2.2 χ χ' ζ hχone hζχ' hnζχ
    have hinj : ∀ u v : L, u ∈ Set.Icc (ζ ⊓ χ) χ' → v ∈ Set.Icc (ζ ⊓ χ) χ' →
        quotMk δ e u = quotMk δ e v → u = v := by
      intro u v hu hv heq
      rcases (classCong_iff_of_badPairFree hAdm hBP).mp (quotMk_eq_iff.mp heq) with rfl | h1 | h2
      · rfl
      · exfalso
        have hsc := oneCov_in_A4_sameClass hAdm hχone hζχ' hnζχ hu.1 hv.2 h1.1
        have hχstep : classStep δ e χ χ' :=
          ⟨hχone, Relation.EqvGen.trans _ _ _ h1.2 (Relation.EqvGen.symm _ _ hsc)⟩
        have hpeq : p = q := by
          rw [← quotMk_topLift p, ← quotMk_botLift q]
          exact Quotient.sound (Relation.EqvGen.rel _ _ hχstep)
        exact hpq.1.lt.ne hpeq
      · exfalso
        have hsc := oneCov_in_A4_sameClass hAdm hχone hζχ' hnζχ hv.1 hu.2 h2.1
        have hχstep : classStep δ e χ χ' :=
          ⟨hχone, Relation.EqvGen.trans _ _ _ h2.2 (Relation.EqvGen.symm _ _ hsc)⟩
        have hpeq : p = q := by
          rw [← quotMk_topLift p, ← quotMk_botLift q]
          exact Quotient.sound (Relation.EqvGen.rel _ _ hχstep)
        exact hpq.1.lt.ne hpeq
    have hmkχ : quotMk δ e χ = p := quotMk_topLift p
    have hmkχ' : quotMk δ e χ' = q := quotMk_botLift q
    have hmkζ : quotMk δ e ζ = z := quotMk_botLift z
    have hmkBot : quotMk δ e (ζ ⊓ χ) = z ⊓ p := by
      rw [← quotMk_inf hAdm, hmkζ, hmkχ]
    let ψ : Set.Icc (ζ ⊓ χ) χ' ≃o Set.Icc (z ⊓ p) q :=
      quotIccIso hAdm hmkBot hmkχ' (le_trans inf_le_left hζχ') hinj
    let ψ₀ : Set.Icc ζ χ' ≃o Set.Icc z q :=
      quotIccIso hAdm hmkζ hmkχ' hζχ' fun u v hu hv =>
        hinj u v ⟨le_trans inf_le_left hu.1, hu.2⟩ ⟨le_trans inf_le_left hv.1, hv.2⟩
    have hψ_val : ∀ x : Set.Icc (ζ ⊓ χ) χ', (ψ x).val = quotMk δ e x.val := fun _ => rfl
    have hψ₀_val : ∀ x : Set.Icc ζ χ', (ψ₀ x).val = quotMk δ e x.val := fun _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · intro a b hza hbq hab
      let a' := ψ₀.symm ⟨a, hza, le_trans hab.le hbq⟩
      let b' := ψ₀.symm ⟨b, le_trans hza hab.le, hbq⟩
      have ha'mk : quotMk δ e a'.val = a := by
        rw [← hψ₀_val]; exact congrArg Subtype.val (ψ₀.apply_symm_apply _)
      have hb'mk : quotMk δ e b'.val = b := by
        rw [← hψ₀_val]; exact congrArg Subtype.val (ψ₀.apply_symm_apply _)
      have hab' : a'.val ⋖ b'.val := by
        rw [← covBy_Icc_iff]
        exact orderIso_covBy ψ₀.symm
          ((covBy_Icc_iff (a := z) (b := q) (x := ⟨a, hza, le_trans hab.le hbq⟩)
            (y := ⟨b, le_trans hza hab.le, hbq⟩)).mpr hab)
      rw [quotAssign_eq_of_lift hAdm hBP hab ha'mk hb'mk hab']
      exact hA4L.1 a'.val b'.val a'.2.1 b'.2.2 hab'
    · rcases hA4L.2.1 with ⟨eL, heF, heT⟩
      refine ⟨(prodIsoBool ψ₀.symm).trans (eL.trans ψ), ?_, ?_⟩
      · intro w
        change (ψ (eL (ψ₀.symm w, false))).val = w.val ⊓ p
        rw [hψ_val, heF, ← quotMk_inf hAdm, hmkχ, ← hψ₀_val]
        exact congrArg (· ⊓ p) (congrArg Subtype.val (ψ₀.apply_symm_apply w))
      · intro w
        change (ψ (eL (ψ₀.symm w, true))).val = w.val
        rw [hψ_val, heT, ← hψ₀_val]
        exact congrArg Subtype.val (ψ₀.apply_symm_apply w)
    · intro w hzw hwq
      let w' := ψ₀.symm ⟨w, hzw, hwq⟩
      have hw'mk : quotMk δ e w'.val = w := by
        rw [← hψ₀_val]; exact congrArg Subtype.val (ψ₀.apply_symm_apply _)
      have hw1 : IsOneCov δ (w'.val ⊓ χ) w'.val := hA4L.2.2 w'.val w'.2.1 w'.2.2
      have hmk1 : quotMk δ e (w'.val ⊓ χ) = w ⊓ p := by
        rw [← quotMk_inf hAdm, hw'mk, hmkχ]
      have hcovM : w ⊓ p ⋖ w := by
        have h1 : (⟨w'.val ⊓ χ, le_inf (le_trans inf_le_left w'.2.1) inf_le_right,
            le_trans inf_le_left w'.2.2⟩ : Set.Icc (ζ ⊓ χ) χ') ⋖
            ⟨w'.val, le_trans inf_le_left w'.2.1, w'.2.2⟩ := covBy_Icc_iff.mpr hw1.1
        have h2 := covBy_Icc_iff.mp (orderIso_covBy ψ h1)
        rwa [hψ_val, hψ_val, hmk1, hw'mk] at h2
      refine ⟨hcovM, ?_⟩
      rw [quotAssign_eq_of_lift hAdm hBP hcovM hmk1 hw'mk hw1.1]
      exact hw1.2

end QuotAdm

end DoubThm

end ISP
