import ISP.DoubF3

/-!
# Proposition 9.5 and Example 9.6 (twisted doubling and the 14-element lattice `H₂`)

This file proves:
- `ISP.prop_twisted` (Proposition 9.5): under `(R1)`–`(R3)`, `M[C; R]` is a bounded lattice with
  `π` a lattice homomorphism; when `|M| ≥ 2`, `twistedAssign` is admissible, the translation
  classes of its `1`-covers correspond to connected components of `G(C, R)`, `f_c⁺ ≤ f_d⁻ ↔ R c d`,
  and if a component of `G(C, R)` contains a pair in `R`, then `twistedAssign` is not
  doubling-generated.
- `ISP.ex_H2` (Example 9.6): `H₂ = 2³[h2C; h2R]` is a `14`-element twisted doubling whose
  assignment `twistedAssign` is admissible and not doubling-generated.
-/

namespace ISP
namespace DoubCore

/-! ### 1. Proposition 9.5: Admissibility and translation classes of `M[C; R]` -/

section TwistedDoubling

variable {M : Type*} [Lattice M] [BoundedOrder M] {C : Set M} {R : M → M → Prop}

lemma twisted_le_iff_R (hR : TwistCond C R)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat R instL instB) {c d : M} (hc : c ∈ C) (hd : d ∈ C) :
    doubTop c hc ≤ doubBot d hd ↔ R c d := by
  rw [le_iff_twistLE hT]
  exact ⟨fun h => h.2 rfl hd rfl, fun h => ⟨(hR.1 c d h).2.2.le, fun _ _ _ => h⟩⟩

private lemma twisted_A1 [Fintype M] (hcard : 2 ≤ Fintype.card M)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat R instL instB) :
    ∀ n c, IsMaxChain (⊥ : DoubCarrier M C) ⊤ n c →
      ∃ i < n, IsInfCov twistedAssign (c i) (c (i + 1)) := by
  have hnt : (⊥ : M) ≠ ⊤ := by
    intro heq
    rcases Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card M) with ⟨a, b, hab⟩
    have ha : a = ⊥ := le_bot_iff.mp (heq ▸ le_top)
    have hb : b = ⊥ := le_bot_iff.mp (heq ▸ le_top)
    exact hab (ha.trans hb.symm)
  intro n c hc
  by_contra h
  have hall : ∀ i < n, doubProj (c i) = doubProj (c (i + 1)) := by
    intro i hi
    by_contra hne
    exact h ⟨i, hi, hc.2.2 i hi, twistedAssign_eq_false_iff.mpr hne⟩
  have hconst : ∀ k ≤ n, doubProj (c k) = doubProj (c 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [← hall j hk, ih (Nat.le_of_succ_le hk)]
  have hbt : doubProj (c n) = doubProj (c 0) := hconst n le_rfl
  rw [hc.1, hc.2.1, doubProj_bot hT, doubProj_top hT] at hbt
  exact hnt hbt.symm

private lemma twisted_A2
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat R instL instB) :
    ∀ a b : DoubCarrier M C,
      (∃ n c, IsMaxChain a b n c ∧ ∀ i < n, IsOneCov twistedAssign (c i) (c (i + 1))) →
      ∀ k d, IsMaxChain a b k d → ∀ i < k, IsOneCov twistedAssign (d i) (d (i + 1)) := by
  intro a b ⟨n, c, hc, h1⟩ k d hd i hi
  have hconst : ∀ j ≤ n, doubProj (c j) = doubProj (c 0) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ m ih =>
      have hstep : doubProj (c m) = doubProj (c (m + 1)) :=
        twistedAssign_eq_true_iff.mp (h1 m hj).2
      rw [← hstep, ih (Nat.le_of_succ_le hj)]
  have hab : doubProj a = doubProj b := by
    have := hconst n le_rfl; rw [hc.1, hc.2.1] at this; exact this.symm
  have hle1 : doubProj a ≤ doubProj (d i) := by
    rw [← hd.1]; exact ((le_iff_twistLE hT _ _).mp (isMaxChain_le_of_le hd (Nat.zero_le _) hi.le)).1
  have hle2 : doubProj (d i) ≤ doubProj (d (i + 1)) :=
    ((le_iff_twistLE hT _ _).mp (hd.2.2 i hi).le).1
  have hle3 : doubProj (d (i + 1)) ≤ doubProj b := by
    rw [← hd.2.1]; exact ((le_iff_twistLE hT _ _).mp (isMaxChain_le_of_le hd hi le_rfl)).1
  have heq : doubProj (d i) = doubProj (d (i + 1)) :=
    le_antisymm hle2 (le_trans hle3 (hab ▸ hle1))
  exact ⟨hd.2.2 i hi, twistedAssign_eq_true_iff.mpr heq⟩

private lemma twisted_A3 (hR : TwistCond C R)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat R instL instB) :
    ∀ x x' y : DoubCarrier M C, IsOneCov twistedAssign x x' → x ≤ y → ¬ x' ≤ y →
      (∀ a b, x ≤ a → b ≤ y → a ⋖ b → twistedAssign a b = false) ∧
      (∃ e : Set.Icc x y × Bool ≃o Set.Icc x (x' ⊔ y),
        (∀ w : Set.Icc x y, (e (w, false)).val = w.val) ∧
        (∀ w : Set.Icc x y, (e (w, true)).val = w.val ⊔ x')) ∧
      ∀ w : DoubCarrier M C, x ≤ w → w ≤ y → IsOneCov twistedAssign w (w ⊔ x') := by
  intro x x' y h1 hxy hn
  have hpeq : doubProj x = doubProj x' := twistedAssign_eq_true_iff.mp h1.2
  set c := doubProj x
  rcases eq_doubBot_doubTop_of_covBy_proj_eq hR hT h1.1 hpeq with ⟨hc, hx_eq, hx'_eq⟩
  change x = doubBot c hc at hx_eq
  change x' = doubTop c hc at hx'_eq
  rw [hx_eq] at hxy ⊢
  rw [hx'_eq] at hn ⊢
  have hcd : c ≤ doubProj y := ((le_iff_twistLE hT _ _).mp hxy).1
  have hyC : doubProj y ∈ C := by
    by_contra hnc; exact hn ((le_iff_twistLE hT _ _).mpr ⟨hcd, fun _ hc' _ => absurd hc' hnc⟩)
  have hy2 : y.val.2 = false := by
    cases h : y.val.2
    · rfl
    · exfalso; exact hn ((le_iff_twistLE hT _ _).mpr ⟨hcd, fun _ _ h' => Bool.noConfusion (h.symm.trans h')⟩)
  have hnR : ¬ R c (doubProj y) := fun hr =>
    hn ((le_iff_twistLE hT _ _).mpr ⟨hcd, fun _ _ _ => hr⟩)
  have hIcc_C : ∀ w : M, c ≤ w → w ≤ doubProj y → w ∈ C := by
    intro w hcw hwy
    by_contra hnc
    have hlt1 : c < w := lt_of_le_of_ne hcw (fun h => hnc (h ▸ hc))
    have hlt2 : w < doubProj y := lt_of_le_of_ne hwy (fun h => hnc (h.symm ▸ hyC))
    exact hnR (hR.2.2.1 c w (doubProj y) hc hyC hlt1 hlt2 hnc)
  have hIcc_nR : ∀ u v : M, c ≤ u → v ≤ doubProj y → ¬ R u v := fun u v hcu hvy hruv =>
    hnR (hR.2.1 u v c (doubProj y) hruv hc hyC hcu hvy)
  have hw_mem : ∀ w : DoubCarrier M C, doubBot c hc ≤ w → w ≤ y →
      doubProj w ∈ C ∧ w.val.2 = false := by
    intro w h1w h2w
    have hcw : c ≤ doubProj w := ((le_iff_twistLE hT _ _).mp h1w).1
    have hwy : doubProj w ≤ doubProj y := ((le_iff_twistLE hT _ _).mp h2w).1
    refine ⟨hIcc_C _ hcw hwy, ?_⟩
    cases h : w.val.2
    · rfl
    · exact False.elim (hIcc_nR _ _ hcw le_rfl (((le_iff_twistLE hT _ _).mp h2w).2 h hyC hy2))
  have hw_sup : ∀ (w : DoubCarrier M C) (h1w : doubBot c hc ≤ w) (h2w : w ≤ y),
      w ⊔ doubTop c hc = doubTop (doubProj w) (hw_mem w h1w h2w).1 := by
    intro w h1w h2w
    have hproj : doubProj (w ⊔ doubTop c hc) = doubProj w := by
      rw [doubProj_sup hT]; exact sup_eq_left.mpr ((le_iff_twistLE hT _ _).mp h1w).1
    have hmem : doubProj (w ⊔ doubTop c hc) ∈ C := by rw [hproj]; exact (hw_mem w h1w h2w).1
    have hsnd : (w ⊔ doubTop c hc).val.2 = true := by
      cases h : (w ⊔ doubTop c hc).val.2
      · exfalso
        have hr : R c (doubProj (w ⊔ doubTop c hc)) :=
          ((le_iff_twistLE hT _ _).mp (le_sup_right : doubTop c hc ≤ w ⊔ doubTop c hc)).2
            rfl hmem h
        rw [hproj] at hr
        exact hIcc_nR c (doubProj w) le_rfl ((le_iff_twistLE hT _ _).mp h2w).1 hr
      · rfl
    exact Subtype.ext (Prod.ext hproj hsnd)
  have htop_proj : doubProj (doubTop c hc ⊔ y) = doubProj y := by
    rw [doubProj_sup hT]; exact sup_eq_right.mpr hcd
  have hzle : ∀ z : Set.Icc (doubBot c hc) (doubTop c hc ⊔ y), doubProj z.val ≤ doubProj y := by
    intro z
    have h : doubProj z.val ≤ doubProj (doubTop c hc ⊔ y) := ((le_iff_twistLE hT _ _).mp z.prop.2).1
    rwa [htop_proj] at h
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb hab
    have ha2 := (hw_mem a ha (le_trans hab.le hb)).2
    have hb2 := (hw_mem b (le_trans ha hab.le) hb).2
    have hne : doubProj a ≠ doubProj b := fun heq =>
      hab.ne (Subtype.ext (Prod.ext heq (ha2.trans hb2.symm)))
    exact twistedAssign_eq_false_iff.mpr hne
  · have hzC : ∀ z : Set.Icc (doubBot c hc) (doubTop c hc ⊔ y), doubProj z.val ∈ C := fun z =>
      hIcc_C _ ((le_iff_twistLE hT _ _).mp z.prop.1).1 (hzle z)
    let toF : Set.Icc (doubBot c hc) y × Bool → Set.Icc (doubBot c hc) (doubTop c hc ⊔ y) :=
      fun p => match p.2 with
        | false => ⟨p.1.val, p.1.prop.1, le_trans p.1.prop.2 le_sup_right⟩
        | true => ⟨p.1.val ⊔ doubTop c hc, le_trans p.1.prop.1 le_sup_left,
            sup_le (le_trans p.1.prop.2 le_sup_right) le_sup_left⟩
    let invF : Set.Icc (doubBot c hc) (doubTop c hc ⊔ y) → Set.Icc (doubBot c hc) y × Bool :=
      fun z => (⟨doubBot (doubProj z.val) (hzC z),
        (le_iff_twistLE hT _ _).mpr ⟨((le_iff_twistLE hT _ _).mp z.prop.1).1,
          fun h _ _ => Bool.noConfusion h⟩,
        (le_iff_twistLE hT _ _).mpr ⟨hzle z, fun h _ _ => Bool.noConfusion h⟩⟩, z.val.val.2)
    refine ⟨{ toFun := toF, invFun := invF, left_inv := ?_, right_inv := ?_, map_rel_iff' := ?_ },
      fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨w, b⟩
      rcases hw_mem w.val w.prop.1 w.prop.2 with ⟨_, hw2⟩
      cases b
      · exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext rfl hw2.symm))) hw2
      · have h := hw_sup w.val w.prop.1 w.prop.2
        have hp : doubProj (w.val ⊔ doubTop c hc) = doubProj w.val := by rw [h]; rfl
        have hs : (w.val ⊔ doubTop c hc).val.2 = true := by rw [h]; rfl
        exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext hp hw2.symm))) hs
    · intro z
      apply Subtype.ext
      dsimp only [toF, invF]
      have hbz : z.val.val.2 = false ∨ z.val.val.2 = true := by cases z.val.val.2 <;> simp
      rcases hbz with hz2 | hz2
      · simp only [hz2]; exact Subtype.ext (Prod.ext rfl hz2.symm)
      · simp only [hz2]
        have h1z : doubBot c hc ≤ doubBot (doubProj z.val) (hzC z) :=
          (le_iff_twistLE hT _ _).mpr ⟨((le_iff_twistLE hT _ _).mp z.prop.1).1,
            fun h _ _ => Bool.noConfusion h⟩
        have h2z : doubBot (doubProj z.val) (hzC z) ≤ y :=
          (le_iff_twistLE hT _ _).mpr ⟨hzle z, fun h _ _ => Bool.noConfusion h⟩
        rw [hw_sup _ h1z h2z]
        exact Subtype.ext (Prod.ext rfl hz2.symm)
    · rintro ⟨w₁, b₁⟩ ⟨w₂, b₂⟩
      rcases hw_mem w₁.val w₁.prop.1 w₁.prop.2 with ⟨_, hw12⟩
      rcases hw_mem w₂.val w₂.prop.1 w₂.prop.2 with ⟨hw2C, hw22⟩
      have hle_w : w₁ ≤ w₂ ↔ doubProj w₁.val ≤ doubProj w₂.val := by
        change w₁.val ≤ w₂.val ↔ _; rw [le_iff_twistLE hT]
        exact ⟨fun h => h.1, fun h => ⟨h, fun ht _ _ => Bool.noConfusion (hw12.symm.trans ht)⟩⟩
      change (toF (w₁, b₁)).val ≤ (toF (w₂, b₂)).val ↔ w₁ ≤ w₂ ∧ b₁ ≤ b₂
      rw [hle_w]
      cases b₁ <;> cases b₂
      · simp only [toF, le_iff_twistLE hT, twistLE, le_refl, and_true]
        exact ⟨fun h => h.1, fun h => ⟨h, fun ht _ _ => Bool.noConfusion (hw12.symm.trans ht)⟩⟩
      · simp only [toF, hw_sup w₂.val w₂.prop.1 w₂.prop.2, le_iff_twistLE hT, twistLE]
        exact ⟨fun h => ⟨h.1, by decide⟩, fun h => ⟨h.1, fun _ _ hf => Bool.noConfusion hf⟩⟩
      · simp only [toF, hw_sup w₁.val w₁.prop.1 w₁.prop.2, le_iff_twistLE hT, twistLE]
        refine ⟨fun h => False.elim ?_, fun h => absurd h.2 (by decide)⟩
        exact hIcc_nR _ _ ((le_iff_twistLE hT _ _).mp w₁.prop.1).1
          ((le_iff_twistLE hT _ _).mp w₂.prop.2).1 (h.2 rfl hw2C hw22)
      · simp only [toF, hw_sup w₁.val w₁.prop.1 w₁.prop.2, hw_sup w₂.val w₂.prop.1 w₂.prop.2,
          le_iff_twistLE hT, twistLE, le_refl, and_true]
        exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ hf => Bool.noConfusion hf⟩⟩
  · intro w h1w h2w
    rcases hw_mem w h1w h2w with ⟨hwC, hw2⟩
    have hw_eq : w = doubBot (doubProj w) hwC := Subtype.ext (Prod.ext rfl hw2)
    have hsup : w ⊔ doubTop c hc = doubTop (doubProj w) hwC := hw_sup w h1w h2w
    have hcov : w ⋖ doubTop (doubProj w) hwC := by
      have h := covBy_doubBot_doubTop hT hwC; rwa [← hw_eq] at h
    rw [hsup]
    exact ⟨hcov, twistedAssign_eq_true_iff.mpr rfl⟩

/-- When `|M| ≥ 2`, `twistedAssign` on `M[C; R]` is admissible. -/
theorem isAdmissible_twisted [Fintype M] (hR : TwistCond C R) (hcard : 2 ≤ Fintype.card M)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat R instL instB) :
    IsAdmissible (DoubCarrier M C) twistedAssign := by
  refine ⟨twisted_A1 hcard hT, twisted_A2 hT, twisted_A3 hR hT, ?_⟩
  let hRd := twistCond_dual hR
  let _ : Lattice (DoubCarrier Mᵒᵈ (dualSet C)) := twistedLattice hRd
  let _ : BoundedOrder (DoubCarrier Mᵒᵈ (dualSet C)) := twistedBoundedOrder hRd
  have hT' : IsTwistedLat (dualRel R) _ _ := isTwistedLat_twisted hRd
  exact adm_A3_dual_iff_A4.mp
    (isAdmissible_A3_of_orderIso (doubFlip hT hT').symm
      (fun u v _ => by
        have := doubFlip_twistedAssign hT hT'
          ((doubFlip hT hT').symm u) ((doubFlip hT hT').symm v)
        simpa using this.symm)
      (twisted_A3 hRd hT'))

lemma twisted_isUpTrans_iff (hR : TwistCond C R)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat R instL instB) {c d : M} (hc : c ∈ C) (hd : d ∈ C) :
    IsUpTrans (doubBot c hc, doubTop c hc) (doubBot d hd, doubTop d hd) ↔ c ≤ d ∧ ¬ R c d := by
  constructor
  · intro hup
    exact ⟨((le_iff_twistLE hT _ _).mp hup.2.2.1).1,
      fun hr => hup.2.2.2.1 ((twisted_le_iff_R hR hT hc hd).mpr hr)⟩
  · rintro ⟨hcd, hnr⟩
    refine ⟨covBy_doubBot_doubTop hT hc, covBy_doubBot_doubTop hT hd,
      (le_iff_twistLE hT _ _).mpr ⟨hcd, fun h _ _ => Bool.noConfusion h⟩,
      fun hle => hnr ((twisted_le_iff_R hR hT hc hd).mp hle), ?_⟩
    have hproj : doubProj (doubBot d hd ⊔ doubTop c hc) = d := by
      rw [doubProj_sup hT]; exact sup_eq_left.mpr hcd
    have hsnd : (doubBot d hd ⊔ doubTop c hc).val.2 = true := by
      cases h : (doubBot d hd ⊔ doubTop c hc).val.2
      · exfalso
        have hmem : doubProj (doubBot d hd ⊔ doubTop c hc) ∈ C := by rw [hproj]; exact hd
        have hr : R c (doubProj (doubBot d hd ⊔ doubTop c hc)) :=
          ((le_iff_twistLE hT _ _).mp
            (le_sup_right : doubTop c hc ≤ doubBot d hd ⊔ doubTop c hc)).2 rfl hmem h
        rw [hproj] at hr; exact hnr hr
      · rfl
    exact (Subtype.ext (Prod.ext hproj hsnd)).symm

lemma twisted_isDownTrans_iff (hR : TwistCond C R)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat R instL instB) {c d : M} (hc : c ∈ C) (hd : d ∈ C) :
    IsDownTrans (doubBot c hc, doubTop c hc) (doubBot d hd, doubTop d hd) ↔ d ≤ c ∧ ¬ R d c := by
  constructor
  · intro hdn
    exact ⟨((le_iff_twistLE hT _ _).mp hdn.2.2.1).1,
      fun hr => hdn.2.2.2.1 ((twisted_le_iff_R hR hT hd hc).mpr hr)⟩
  · rintro ⟨hdc, hnr⟩
    refine ⟨covBy_doubBot_doubTop hT hc, covBy_doubBot_doubTop hT hd,
      (le_iff_twistLE hT _ _).mpr ⟨hdc, fun _ _ h => Bool.noConfusion h⟩,
      fun hle => hnr ((twisted_le_iff_R hR hT hd hc).mp hle), ?_⟩
    have hproj : doubProj (doubTop d hd ⊓ doubBot c hc) = d := by
      rw [doubProj_inf hT]; exact inf_eq_left.mpr hdc
    have hsnd : (doubTop d hd ⊓ doubBot c hc).val.2 = false := by
      cases h : (doubTop d hd ⊓ doubBot c hc).val.2
      · rfl
      · exfalso
        have hr := ((le_iff_twistLE hT _ _).mp
          (inf_le_right : doubTop d hd ⊓ doubBot c hc ≤ doubBot c hc)).2 h hc rfl
        have hproj' : (doubTop d hd ⊓ doubBot c hc).val.1 = d := hproj
        rw [hproj'] at hr; exact hnr hr
    exact (Subtype.ext (Prod.ext hproj hsnd)).symm

/-- Translation classes of `1`-covers in `M[C; R]` correspond to connected components of `G(C, R)`. -/
theorem twisted_sameClass_iff (hR : TwistCond C R)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat R instL instB) {c d : M} (hc : c ∈ C) (hd : d ∈ C) :
    SameClass (DoubCarrier M C) twistedAssign
      (doubBot c hc, doubTop c hc) (doubBot d hd, doubTop d hd) ↔
    Relation.ReflTransGen (TwistAdj C R) c d := by
  have hsymm_adj : ∀ {a b : M}, TwistAdj C R a b → TwistAdj C R b a := fun ⟨ha, hb, h⟩ =>
    ⟨hb, ha, h.symm⟩
  have hsymm_rtg : ∀ {a b : M}, Relation.ReflTransGen (TwistAdj C R) a b →
      Relation.ReflTransGen (TwistAdj C R) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hsymm_adj hbc)) ih
  constructor
  · intro hsame
    have hgen : ∀ e₁ e₂ : DoubCarrier M C × DoubCarrier M C,
        SameClass (DoubCarrier M C) twistedAssign e₁ e₂ →
        Relation.ReflTransGen (TwistAdj C R) (doubProj e₁.1) (doubProj e₂.1) := by
      intro e₁ e₂ he
      induction he with
      | rel a b hab =>
        rcases hab with ⟨ha, hb, htr⟩
        rcases eq_doubBot_doubTop_of_covBy_proj_eq hR hT ha.1 (twistedAssign_eq_true_iff.mp ha.2) with
          ⟨hca, ha1, ha2⟩
        rcases eq_doubBot_doubTop_of_covBy_proj_eq hR hT hb.1 (twistedAssign_eq_true_iff.mp hb.2) with
          ⟨hcb, hb1, hb2⟩
        have ha_eq : a = (doubBot (doubProj a.1) hca, doubTop (doubProj a.1) hca) := Prod.ext ha1 ha2
        have hb_eq : b = (doubBot (doubProj b.1) hcb, doubTop (doubProj b.1) hcb) := Prod.ext hb1 hb2
        rw [ha_eq, hb_eq] at htr
        rcases htr with hup | hdn
        · rcases (twisted_isUpTrans_iff hR hT hca hcb).mp hup with ⟨hle, hnr⟩
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq]
          · exact Relation.ReflTransGen.single ⟨hca, hcb, Or.inl ⟨hlt, hnr⟩⟩
        · rcases (twisted_isDownTrans_iff hR hT hca hcb).mp hdn with ⟨hle, hnr⟩
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq]
          · exact Relation.ReflTransGen.single ⟨hca, hcb, Or.inr ⟨hlt, hnr⟩⟩
      | refl _ => exact Relation.ReflTransGen.refl
      | symm _ _ _ ih => exact hsymm_rtg ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.ReflTransGen.trans ih1 ih2
    exact hgen _ _ hsame
  · intro hrtg
    suffices ∀ a b : M, Relation.ReflTransGen (TwistAdj C R) a b →
        ∀ (ha : a ∈ C) (hb : b ∈ C), SameClass (DoubCarrier M C) twistedAssign
          (doubBot a ha, doubTop a ha) (doubBot b hb, doubTop b hb) from
      this c d hrtg hc hd
    intro a b hab
    induction hab with
    | refl => intro ha _; exact Relation.EqvGen.refl _
    | @tail x y _ hxy ih =>
      intro ha hy
      rcases hxy with ⟨hx, _, hdir⟩
      have h1x : IsOneCov twistedAssign (doubBot x hx) (doubTop x hx) :=
        ⟨covBy_doubBot_doubTop hT hx, twistedAssign_eq_true_iff.mpr rfl⟩
      have h1y : IsOneCov twistedAssign (doubBot y hy) (doubTop y hy) :=
        ⟨covBy_doubBot_doubTop hT hy, twistedAssign_eq_true_iff.mpr rfl⟩
      have hstep : SameClass (DoubCarrier M C) twistedAssign
          (doubBot x hx, doubTop x hx) (doubBot y hy, doubTop y hy) := by
        refine Relation.EqvGen.rel _ _ ⟨h1x, h1y, ?_⟩
        rcases hdir with ⟨hlt, hnr⟩ | ⟨hlt, hnr⟩
        · exact Or.inl ((twisted_isUpTrans_iff hR hT hx hy).mpr ⟨hlt.le, hnr⟩)
        · exact Or.inr ((twisted_isDownTrans_iff hR hT hx hy).mpr ⟨hlt.le, hnr⟩)
      exact Relation.EqvGen.trans _ _ _ (ih ha hx) hstep

end TwistedDoubling

/-! ### 2. Example 9.6: Verification of `H₂ = 2³[h2C; h2R]` -/

private def h2_a0 : Fin 3 → Bool := fun i => decide (i = 0)
private def h2_a1 : Fin 3 → Bool := fun i => decide (i = 1)
private def h2_a2 : Fin 3 → Bool := fun i => decide (i = 2)
private def h2_b0 : Fin 3 → Bool := fun i => decide (i ≠ 0)
private def h2_b1 : Fin 3 → Bool := fun i => decide (i ≠ 1)
private def h2_b2 : Fin 3 → Bool := fun i => decide (i ≠ 2)

private lemma h2_a0_mem : h2_a0 ∈ h2C :=
  ⟨fun h => Bool.noConfusion (congrFun h 0), fun h => Bool.noConfusion (congrFun h 1)⟩

private lemma h2_a1_mem : h2_a1 ∈ h2C :=
  ⟨fun h => Bool.noConfusion (congrFun h 1), fun h => Bool.noConfusion (congrFun h 0)⟩

private lemma h2_a2_mem : h2_a2 ∈ h2C :=
  ⟨fun h => Bool.noConfusion (congrFun h 2), fun h => Bool.noConfusion (congrFun h 0)⟩

private lemma h2_b0_mem : h2_b0 ∈ h2C :=
  ⟨fun h => Bool.noConfusion (congrFun h 1), fun h => Bool.noConfusion (congrFun h 0)⟩

private lemma h2_b1_mem : h2_b1 ∈ h2C :=
  ⟨fun h => Bool.noConfusion (congrFun h 0), fun h => Bool.noConfusion (congrFun h 1)⟩

private lemma h2_b2_mem : h2_b2 ∈ h2C :=
  ⟨fun h => Bool.noConfusion (congrFun h 0), fun h => Bool.noConfusion (congrFun h 2)⟩

/-- Verification of `(R1)`–`(R3)` for `(h2C, h2R)` on `2³ = Fin 3 → Bool`. -/
lemma h2_twistCond : TwistCond h2C h2R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro c d ⟨rfl, rfl⟩
    refine ⟨h2_a0_mem, h2_b2_mem, lt_of_le_of_ne ?_ ?_⟩
    · intro i; fin_cases i <;> decide
    · intro h; exact Bool.noConfusion (congrFun h 1)
  · rintro c d c' d' ⟨rfl, rfl⟩ hc' hd' hcc' hdd'
    refine ⟨?_, ?_⟩
    · have h1 : c' 1 = false := by
        have hle : c' 1 ≤ false := hcc' 1
        cases h : c' 1
        · rfl
        · rw [h] at hle; exact absurd hle (by decide)
      have h2 : c' 2 = false := by
        have hle : c' 2 ≤ false := hcc' 2
        cases h : c' 2
        · rfl
        · rw [h] at hle; exact absurd hle (by decide)
      have h0 : c' 0 = true := by
        cases h : c' 0
        · exfalso; apply hc'.1; funext i; fin_cases i <;> assumption
        · rfl
      funext i; fin_cases i <;> simp [h0, h1, h2]
    · have h0 : d' 0 = true := by
        have hle : true ≤ d' 0 := hdd' 0
        cases h : d' 0
        · rw [h] at hle; exact absurd hle (by decide)
        · rfl
      have h1 : d' 1 = true := by
        have hle : true ≤ d' 1 := hdd' 1
        cases h : d' 1
        · rw [h] at hle; exact absurd hle (by decide)
        · rfl
      have h2 : d' 2 = false := by
        cases h : d' 2
        · rfl
        · exfalso; apply hd'.2; funext i; fin_cases i <;> assumption
      funext i; fin_cases i <;> simp [h0, h1, h2]
  · intro c u d _ _ hcu hud hu
    exfalso
    by_cases h1 : u = ⊥
    · exact not_lt_bot (h1 ▸ hcu)
    · by_cases h2 : u = ⊤
      · exact not_top_lt (h2 ▸ hud)
      · exact hu ⟨h1, h2⟩
  · rintro c m d ⟨rfl, rfl⟩ _ hcm hmd
    exfalso
    have h0 : m 0 = true := by
      have hle : true ≤ m 0 := hcm.le 0
      cases h : m 0
      · rw [h] at hle; exact absurd hle (by decide)
      · rfl
    have h2 : m 2 = false := by
      have hle : m 2 ≤ false := hmd.le 2
      cases h : m 2
      · rfl
      · rw [h] at hle; exact absurd hle (by decide)
    cases h1 : m 1
    · apply hcm.ne'; funext i; fin_cases i <;> simp [h0, h1, h2]
    · apply hmd.ne; funext i; fin_cases i <;> simp [h0, h1, h2]

/-- Cardinality of `H₂ = 2³[h2C; h2R]` is `14`. -/
lemma h2_card (instF : Fintype (DoubCarrier (Fin 3 → Bool) h2C)) :
    @Fintype.card (DoubCarrier (Fin 3 → Bool) h2C) instF = 14 := by
  classical
  have hsub : Fintype.card {x : Fin 3 → Bool // x ∈ h2C} = 6 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun x : Fin 3 → Bool => x ∈ h2C) =
        Finset.univ \ ({⊥, ⊤} : Finset (Fin 3 → Bool)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => h, fun h => h⟩
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ]
    have hne : (⊥ : Fin 3 → Bool) ≠ ⊤ := fun h => Bool.noConfusion (congrFun h 0)
    have hpair : ({⊥, ⊤} : Finset (Fin 3 → Bool)).card = 2 := Finset.card_pair hne
    have huniv : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by simp
    omega
  have h14 := @card_doubCarrier (Fin 3 → Bool) _ h2C instF _
  have h8 : Fintype.card (Fin 3 → Bool) = 8 := by simp
  omega

/-- Path in `G(h2C, h2R)` connecting `a0 = {0}` to `b2 = {0, 1}` in `5` steps. -/
lemma h2_path : Relation.ReflTransGen (TwistAdj h2C h2R) h2_a0 h2_b2 := by
  have e1 : TwistAdj h2C h2R h2_a0 h2_b1 :=
    ⟨h2_a0_mem, h2_b1_mem, Or.inl ⟨lt_of_le_of_ne (fun i => by fin_cases i <;> decide)
      (fun h => Bool.noConfusion (congrFun h 2)), fun hr => Bool.noConfusion (congrFun hr.2 1)⟩⟩
  have e2 : TwistAdj h2C h2R h2_b1 h2_a2 :=
    ⟨h2_b1_mem, h2_a2_mem, Or.inr ⟨lt_of_le_of_ne (fun i => by fin_cases i <;> decide)
      (fun h => Bool.noConfusion (congrFun h 0)), fun hr => Bool.noConfusion (congrFun hr.1 0)⟩⟩
  have e3 : TwistAdj h2C h2R h2_a2 h2_b0 :=
    ⟨h2_a2_mem, h2_b0_mem, Or.inl ⟨lt_of_le_of_ne (fun i => by fin_cases i <;> decide)
      (fun h => Bool.noConfusion (congrFun h 1)), fun hr => Bool.noConfusion (congrFun hr.1 0)⟩⟩
  have e4 : TwistAdj h2C h2R h2_b0 h2_a1 :=
    ⟨h2_b0_mem, h2_a1_mem, Or.inr ⟨lt_of_le_of_ne (fun i => by fin_cases i <;> decide)
      (fun h => Bool.noConfusion (congrFun h 2)), fun hr => Bool.noConfusion (congrFun hr.1 0)⟩⟩
  have e5 : TwistAdj h2C h2R h2_a1 h2_b2 :=
    ⟨h2_a1_mem, h2_b2_mem, Or.inl ⟨lt_of_le_of_ne (fun i => by fin_cases i <;> decide)
      (fun h => Bool.noConfusion (congrFun h 0)), fun hr => Bool.noConfusion (congrFun hr.1 0)⟩⟩
  exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single e1)
    (Relation.ReflTransGen.trans (Relation.ReflTransGen.single e2)
      (Relation.ReflTransGen.trans (Relation.ReflTransGen.single e3)
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single e4)
          (Relation.ReflTransGen.single e5))))

end DoubCore

/-! ### Main theorems (Proposition 9.5 and Example 9.6) -/

/-- **Proposition 9.5** (`prop:twisted`): under `(R1)`–`(R3)`, `M[C; R]` is a bounded lattice with
`π` a lattice homomorphism; if `|M| ≥ 2`, then `twistedAssign` is admissible, its translation
classes of `1`-covers correspond to connected components of `G(C, R)`, `f_c⁺ ≤ f_d⁻ ↔ R c d`, and
any pair in `R` lying in a single component of `G(C, R)` obstructs doubling generation. -/
theorem prop_twisted : stmt_prop_twisted := by
  classical
  intro M _ _ _ C R hR
  let instL : Lattice (DoubCarrier M C) := DoubCore.twistedLattice hR
  let instB : @BoundedOrder (DoubCarrier M C) instL.toLE := DoubCore.twistedBoundedOrder hR
  let instF : Fintype (DoubCarrier M C) := Subtype.fintype _
  have hT : IsTwistedLat R instL instB := DoubCore.isTwistedLat_twisted hR
  refine ⟨instL, instB, instF, hT, fun hcard => ?_⟩
  refine ⟨DoubCore.isAdmissible_twisted hR hcard hT,
    fun c d hc hd => DoubCore.twisted_sameClass_iff hR hT hc hd,
    fun c d hc hd => DoubCore.twisted_le_iff_R hR hT hc hd, ?_⟩
  rintro ⟨c, d, hrcd, hrtg⟩ hgen
  have hbad : BadPairFree (DoubCarrier M C) twistedAssign := lem_badpairinv _ hgen
  rcases hR.1 c d hrcd with ⟨hc, hd, _⟩
  exact hbad ⟨(doubBot c hc, doubTop c hc), (doubBot d hd, doubTop d hd),
    ⟨DoubCore.covBy_doubBot_doubTop hT hc, DoubCore.twistedAssign_eq_true_iff.mpr rfl⟩,
    ⟨DoubCore.covBy_doubBot_doubTop hT hd, DoubCore.twistedAssign_eq_true_iff.mpr rfl⟩,
    (DoubCore.twisted_sameClass_iff hR hT hc hd).mpr hrtg,
    (DoubCore.twisted_le_iff_R hR hT hc hd).mpr hrcd⟩

/-- **Example 9.6** (`ex:H2`): `(h2C, h2R)` on `2³` satisfies `(R1)`–`(R3)` and yields a
`14`-element twisted doubling whose assignment `twistedAssign` is admissible and not
doubling-generated. -/
theorem ex_H2 : stmt_ex_H2 := by
  refine ⟨DoubCore.h2_twistCond, ?_⟩
  rcases prop_twisted (Fin 3 → Bool) h2C h2R DoubCore.h2_twistCond with
    ⟨instL, instB, instF, hT, hrest⟩
  have hcardM : 2 ≤ Fintype.card (Fin 3 → Bool) := by simp
  rcases hrest hcardM with ⟨hAdm, _, _, hnotgen⟩
  refine ⟨instL, instB, instF, hT, DoubCore.h2_card instF, hAdm, ?_⟩
  exact hnotgen ⟨DoubCore.h2_a0, DoubCore.h2_b2, ⟨rfl, rfl⟩, DoubCore.h2_path⟩

end ISP
