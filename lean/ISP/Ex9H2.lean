import ISP.SpecEx9
import ISP.DoubTwisted

/-!
# Example 9.6: `H₂` is not congruence normal

* `allCov_badPairFree_step`: for the assignment `1` on all covers, Day's doubling of any convex set preserves
  bad-pair-freeness. This is the computation in the proof of Lemma 9.2 (`DoubCore.day_badPairFree_step`); there,
  `(D1)`–`(D3)` are not needed: an up- or down-translate of a cover with two lifts is again a lift.
* `badPairFree_of_isDoubFromOne`: lattices obtained from the one-element lattice by doubling convex sets have no two
  covers `f, g` in one translation class with `f⁺ ≤ g⁻`.
* `cong_of_path`: a lattice congruence that collapses `f_c` collapses `f_d` for every `d` in the component of `c` in
  `G(C, R)` (by the up- and down-translations of Proposition 9.5).
* `ex9_H2_day`, `ex9_H2_not_doubling`: the statements of `ISP/SpecEx9.lean`. In `H₂` the covers `f_1` and `f_13` lie
  in one class (the path `1 – 12 – 2 – 23 – 3 – 13` of `G(C, R)`), and `f_1⁺ ≤ f_13⁻`.
-/

namespace ISP
namespace Ex9

open DoubCore

section AllCovers

variable {M : Type*} [Lattice M] [BoundedOrder M] {C : Set M}

private lemma up_step (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB)
    {e₁ e₂ : DoubCarrier M C × DoubCarrier M C}
    (h1 : e₁.1 ⋖ e₁.2) (h2 : e₂.1 ⋖ e₂.2) (hup : IsUpTrans e₁ e₂) :
    (doubProj e₁.1 = doubProj e₁.2 ↔ doubProj e₂.1 = doubProj e₂.2) ∧
    (doubProj e₁.1 ≠ doubProj e₁.2 →
      IsUpTrans (doubProj e₁.1, doubProj e₁.2) (doubProj e₂.1, doubProj e₂.2)) := by
  by_cases heq1 : doubProj e₁.1 = doubProj e₁.2
  · have hle : doubProj e₁.1 ≤ doubProj e₂.1 := ((le_iff_twistLE hT _ _).mp hup.2.2.1).1
    have heq2 : doubProj e₂.1 = doubProj e₂.2 := by
      rw [hup.2.2.2.2, doubProj_sup hT, ← heq1]; exact (sup_eq_left.mpr hle).symm
    exact ⟨⟨fun _ => heq2, fun _ => heq1⟩, fun h => absurd heq1 h⟩
  · have hcov1 := proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h1 heq1
    have hc := (day_covBy_iff_of_ne hC hT heq1).mp h1
    have hnotle : ¬ doubProj e₁.2 ≤ doubProj e₂.1 := fun hle =>
      hup.2.2.2.1 ((le_iff_twistLE hT _ _).mpr ⟨hle, fun hb2 ha'C ha'2 =>
        ((le_iff_twistLE hT _ _).mp hup.2.2.1).2
          (hc.2.2.2 hb2 (doubCarrier_mem_of_snd_true hb2)).2 ha'C ha'2⟩)
    have hproj2 : doubProj e₂.2 = doubProj e₂.1 ⊔ doubProj e₁.2 := by
      rw [hup.2.2.2.2, doubProj_sup hT]
    have hne2 : doubProj e₂.1 ≠ doubProj e₂.2 := fun heq =>
      hnotle (by rw [hproj2] at heq; exact le_sup_right.trans heq.symm.le)
    refine ⟨⟨fun h => absurd h heq1, fun h => absurd h hne2⟩, fun _ =>
      ⟨hcov1, proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h2 hne2,
        ((le_iff_twistLE hT _ _).mp hup.2.2.1).1, hnotle, hproj2⟩⟩

private lemma down_step (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB)
    {e₁ e₂ : DoubCarrier M C × DoubCarrier M C}
    (h1 : e₁.1 ⋖ e₁.2) (h2 : e₂.1 ⋖ e₂.2) (hdn : IsDownTrans e₁ e₂) :
    (doubProj e₁.1 = doubProj e₁.2 ↔ doubProj e₂.1 = doubProj e₂.2) ∧
    (doubProj e₁.1 ≠ doubProj e₁.2 →
      IsDownTrans (doubProj e₁.1, doubProj e₁.2) (doubProj e₂.1, doubProj e₂.2)) := by
  by_cases heq1 : doubProj e₁.1 = doubProj e₁.2
  · have hle : doubProj e₂.2 ≤ doubProj e₁.1 := by
      rw [heq1]; exact ((le_iff_twistLE hT _ _).mp hdn.2.2.1).1
    have heq2 : doubProj e₂.1 = doubProj e₂.2 := by
      rw [hdn.2.2.2.2, doubProj_inf hT]; exact inf_eq_left.mpr hle
    exact ⟨⟨fun _ => heq2, fun _ => heq1⟩, fun h => absurd heq1 h⟩
  · have hcov1 := proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h1 heq1
    have hc := (day_covBy_iff_of_ne hC hT heq1).mp h1
    have hnotle : ¬ doubProj e₂.2 ≤ doubProj e₁.1 := fun hle =>
      hdn.2.2.2.1 ((le_iff_twistLE hT _ _).mpr ⟨hle, fun hb'2 haC ha2 =>
        ((le_iff_twistLE hT _ _).mp hdn.2.2.1).2 hb'2 (hc.2.2.1 ha2 haC).1 (hc.2.2.1 ha2 haC).2⟩)
    have hproj1 : doubProj e₂.1 = doubProj e₂.2 ⊓ doubProj e₁.1 := by
      rw [hdn.2.2.2.2, doubProj_inf hT]
    have hne2 : doubProj e₂.1 ≠ doubProj e₂.2 := fun heq =>
      hnotle (by rw [hproj1] at heq; exact heq.symm.le.trans inf_le_right)
    refine ⟨⟨fun h => absurd h heq1, fun h => absurd h hne2⟩, fun _ =>
      ⟨hcov1, proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT h2 hne2,
        ((le_iff_twistLE hT _ _).mp hdn.2.2.1).1, hnotle, hproj1⟩⟩

/-- Day's doubling of any convex set preserves bad-pair-freeness for the assignment `1` on all covers. -/
theorem allCov_badPairFree_step (hC : IsConvex C)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat (fun _ _ => False) instL instB)
    (hBPF : BadPairFree M (fun _ _ => true)) : BadPairFree (DoubCarrier M C) (fun _ _ => true) := by
  have hproj1 : ∀ {e : DoubCarrier M C × DoubCarrier M C},
      IsOneCov (fun _ _ => true) e.1 e.2 → doubProj e.1 ≠ doubProj e.2 →
      IsOneCov (fun _ _ => true) (doubProj e.1) (doubProj e.2) := fun he hne =>
    ⟨proj_covBy_of_covBy_ne (twistCond_of_isConvex hC) hT he.1 hne, rfl⟩
  have hclass : ∀ f g : DoubCarrier M C × DoubCarrier M C,
      SameClass (DoubCarrier M C) (fun _ _ => true) f g →
      (doubProj f.1 = doubProj f.2 ↔ doubProj g.1 = doubProj g.2) ∧
      (doubProj f.1 ≠ doubProj f.2 →
        SameClass M (fun _ _ => true) (doubProj f.1, doubProj f.2) (doubProj g.1, doubProj g.2)) := by
    intro f g hfg
    induction hfg with
    | rel a b hab =>
      rcases hab with ⟨ha, hb, hup | hdn⟩
      · rcases up_step hC hT ha.1 hb.1 hup with ⟨hiff, htr⟩
        exact ⟨hiff, fun hne => Relation.EqvGen.rel _ _
          ⟨hproj1 ha hne, hproj1 hb (fun h => hne (hiff.mpr h)), Or.inl (htr hne)⟩⟩
      · rcases down_step hC hT ha.1 hb.1 hdn with ⟨hiff, htr⟩
        exact ⟨hiff, fun hne => Relation.EqvGen.rel _ _
          ⟨hproj1 ha hne, hproj1 hb (fun h => hne (hiff.mpr h)), Or.inr (htr hne)⟩⟩
    | refl _ => exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
    | symm _ _ _ ih =>
      exact ⟨ih.1.symm, fun hne => Relation.EqvGen.symm _ _ (ih.2 fun h => hne (ih.1.mp h))⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun hne =>
        Relation.EqvGen.trans _ _ _ (ih1.2 hne) (ih2.2 fun h => hne (ih1.1.mpr h))⟩
  rintro ⟨f, g, hf, hg, hfg, hle⟩
  rcases hclass f g hfg with ⟨hiff, hsame⟩
  by_cases hfeq : doubProj f.1 = doubProj f.2
  · rcases eq_doubBot_doubTop_of_covBy_proj_eq (twistCond_of_isConvex hC) hT hf.1 hfeq with
      ⟨_, _, hf2⟩
    rcases eq_doubBot_doubTop_of_covBy_proj_eq (twistCond_of_isConvex hC) hT hg.1 (hiff.mp hfeq) with
      ⟨hc2, hg1, _⟩
    rw [hf2, hg1] at hle
    exact ((le_iff_twistLE hT _ _).mp hle).2 rfl hc2 rfl
  · exact hBPF ⟨(doubProj f.1, doubProj f.2), (doubProj g.1, doubProj g.2),
      hproj1 hf hfeq, hproj1 hg (fun h => hfeq (hiff.mpr h)), hsame hfeq,
      ((le_iff_twistLE hT _ _).mp hle).1⟩

end AllCovers

/-- Lattices obtained from the one-element lattice by doubling convex sets are bad-pair-free for the assignment `1`
on all covers. -/
theorem badPairFree_of_isDoubFromOne {A : FinLat} (h : IsDoubFromOne A) :
    BadPairFree A.L (fun _ _ => true) := by
  induction h with
  | base A hcard =>
    rintro ⟨f, _, hf, _, _, _⟩
    have : Subsingleton A.L := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact hf.1.lt.ne (Subsingleton.elim _ _)
  | step M A C instL instB instF _ hC hT hIso ih =>
    let _ : Lattice (DoubCarrier M.L C) := instL
    let _ : BoundedOrder (DoubCarrier M.L C) := instB
    obtain ⟨e⟩ := hIso
    exact badPairFree_of_orderIso e (fun _ _ _ => rfl) (allCov_badPairFree_step hC hT ih)

section Path

variable {M : Type*} [Lattice M] [BoundedOrder M] {C : Set M} {R : M → M → Prop}

/-- A lattice congruence collapsing `f_c` collapses `f_d` for every neighbour `d` of `c` in `G(C, R)`. -/
lemma cong_of_adj (hR : TwistCond C R)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat R instL instB) {θ : DoubCarrier M C → DoubCarrier M C → Prop} (hθ : IsLatCong θ)
    {c d : M} (hc : c ∈ C) (hd : d ∈ C) (hcd : TwistAdj C R c d)
    (h : θ (doubBot c hc) (doubTop c hc)) : θ (doubBot d hd) (doubTop d hd) := by
  rcases hcd.2.2 with ⟨hlt, hnr⟩ | ⟨hlt, hnr⟩
  · have hup := (twisted_isUpTrans_iff hR hT hc hd).mpr ⟨hlt.le, hnr⟩
    have hj := (hθ.2 _ _ (doubBot d hd) h).1
    have e1 : doubBot c hc ⊔ doubBot d hd = doubBot d hd := sup_eq_right.mpr hup.2.2.1
    have e2 : doubTop c hc ⊔ doubBot d hd = doubTop d hd := by
      rw [sup_comm]; exact hup.2.2.2.2.symm
    rwa [e1, e2] at hj
  · have hdn := (twisted_isDownTrans_iff hR hT hc hd).mpr ⟨hlt.le, hnr⟩
    have hm := (hθ.2 _ _ (doubTop d hd) h).2
    have e1 : doubBot c hc ⊓ doubTop d hd = doubBot d hd := by
      rw [inf_comm]; exact hdn.2.2.2.2.symm
    have e2 : doubTop c hc ⊓ doubTop d hd = doubTop d hd := inf_eq_right.mpr hdn.2.2.1
    rwa [e1, e2] at hm

/-- A lattice congruence collapsing `f_c` collapses `f_d` for every `d` in the component of `c` in `G(C, R)`. -/
lemma cong_of_path (hR : TwistCond C R)
    [instL : Lattice (DoubCarrier M C)] [instB : BoundedOrder (DoubCarrier M C)]
    (hT : IsTwistedLat R instL instB) {θ : DoubCarrier M C → DoubCarrier M C → Prop} (hθ : IsLatCong θ)
    {c d : M} (hpath : Relation.ReflTransGen (TwistAdj C R) c d) :
    ∀ (hc : c ∈ C) (hd : d ∈ C), θ (doubBot c hc) (doubTop c hc) → θ (doubBot d hd) (doubTop d hd) := by
  induction hpath with
  | refl => exact fun _ _ h => h
  | tail _ hbd ih => exact fun hc hd h => cong_of_adj hR hT hθ hbd.1 hd hbd (ih hc hbd.1 h)

end Path

lemma h2Atom_mem : h2Atom ∈ h2C :=
  ⟨fun h => Bool.noConfusion (congrFun h 0), fun h => Bool.noConfusion (congrFun h 1)⟩

lemma h2Coatom_mem : h2Coatom ∈ h2C :=
  ⟨fun h => Bool.noConfusion (congrFun h 0), fun h => Bool.noConfusion (congrFun h 2)⟩

lemma h2_path' : Relation.ReflTransGen (TwistAdj h2C h2R) h2Atom h2Coatom := DoubCore.h2_path

lemma h2_path_symm : Relation.ReflTransGen (TwistAdj h2C h2R) h2Coatom h2Atom := by
  have hsymm : ∀ {x y : Fin 3 → Bool}, TwistAdj h2C h2R x y → TwistAdj h2C h2R y x :=
    fun ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩
  have key : ∀ {x y : Fin 3 → Bool}, Relation.ReflTransGen (TwistAdj h2C h2R) x y →
      Relation.ReflTransGen (TwistAdj h2C h2R) y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm hbc) ih
  exact key h2_path'

lemma le_h2Atom_eq (x : Fin 3 → Bool) (hx : ∀ i, x i ≤ h2Atom i) (hne : x ≠ ⊥) : x = h2Atom := by
  have h1 : x 1 = false := by
    have hle : x 1 ≤ false := hx 1
    cases h : x 1
    · rfl
    · rw [h] at hle; exact absurd hle (by decide)
  have h2 : x 2 = false := by
    have hle : x 2 ≤ false := hx 2
    cases h : x 2
    · rfl
    · rw [h] at hle; exact absurd hle (by decide)
  have h0 : x 0 = true := by
    cases h : x 0
    · exfalso; apply hne; funext i; fin_cases i <;> assumption
    · rfl
  funext i; fin_cases i <;> simp [h0, h1, h2, h2Atom]

lemma h2Coatom_le_eq (x : Fin 3 → Bool) (hx : ∀ i, h2Coatom i ≤ x i) (hne : x ≠ ⊤) : x = h2Coatom := by
  have h0 : x 0 = true := by
    have hle : true ≤ x 0 := hx 0
    cases h : x 0
    · rw [h] at hle; exact absurd hle (by decide)
    · rfl
  have h1 : x 1 = true := by
    have hle : true ≤ x 1 := hx 1
    cases h : x 1
    · rw [h] at hle; exact absurd hle (by decide)
    · rfl
  have h2 : x 2 = false := by
    cases h : x 2
    · rfl
    · exfalso; apply hne; funext i; fin_cases i <;> assumption
  funext i; fin_cases i <;> simp [h0, h1, h2, h2Coatom]

end Ex9

open Ex9 DoubCore

/-- **Example 9.6**, `H₂` is not congruence normal: `j = (1, 1)` is join-irreducible, `m = (13, 0)` is
meet-irreducible, the covers `j_* ⋖ j` and `m ⋖ m^*` generate the same congruence, and `j ≤ m`. -/
theorem ex9_H2_day : stmt_ex9_H2_day := by
  intro instL instB hT h1 h13
  have hR := h2_twistCond
  have hj : doubBot h2Atom h1 ⋖ doubTop h2Atom h1 := covBy_doubBot_doubTop hT h1
  have hm : doubBot h2Coatom h13 ⋖ doubTop h2Coatom h13 := covBy_doubBot_doubTop hT h13
  refine ⟨⟨fun hmin => hmin.not_lt hj.lt, fun x y hxy => ?_⟩,
    ⟨fun hmax => hmax.not_lt hm.lt, fun x y hxy => ?_⟩, hj, hm,
    (twisted_le_iff_R hR hT h1 h13).mpr ⟨rfl, rfl⟩, fun θ hθ =>
      ⟨cong_of_path hR hT hθ h2_path' h1 h13, cong_of_path hR hT hθ h2_path_symm h13 h1⟩⟩
  · -- below `j = (1, 1)`, every element other than `j` lies below `j_* = (1, 0)`
    have hbelow : ∀ w, w ≤ doubTop h2Atom h1 → w ≠ doubTop h2Atom h1 → w ≤ doubBot h2Atom h1 := by
      intro w hw hne
      have hw' := (le_iff_twistLE hT _ _).mp hw
      refine (le_iff_twistLE hT _ _).mpr ⟨hw'.1, fun hw2 _ _ => ?_⟩
      exfalso
      apply hne
      have hwC := doubCarrier_mem_of_snd_true hw2
      have heq : w.val.1 = h2Atom := le_h2Atom_eq _ (fun i => hw'.1 i) hwC.1
      exact Subtype.ext (Prod.ext heq hw2)
    by_contra hcon
    rw [not_or] at hcon
    have hx := hbelow x (hxy ▸ le_sup_left) hcon.1
    have hy := hbelow y (hxy ▸ le_sup_right) hcon.2
    have := sup_le hx hy
    rw [hxy] at this
    exact lt_irrefl _ (lt_of_lt_of_le hj.lt this)
  · -- above `m = (13, 0)`, every element other than `m` lies above `m^* = (13, 1)`
    have habove : ∀ w, doubBot h2Coatom h13 ≤ w → w ≠ doubBot h2Coatom h13 → doubTop h2Coatom h13 ≤ w := by
      intro w hw hne
      have hw' := (le_iff_twistLE hT _ _).mp hw
      refine (le_iff_twistLE hT _ _).mpr ⟨hw'.1, fun _ hwC hw2 => ?_⟩
      exfalso
      apply hne
      have heq : w.val.1 = h2Coatom := h2Coatom_le_eq _ (fun i => hw'.1 i) hwC.2
      exact Subtype.ext (Prod.ext heq hw2)
    by_contra hcon
    rw [not_or] at hcon
    have hx := habove x (hxy ▸ inf_le_left) hcon.1
    have hy := habove y (hxy ▸ inf_le_right) hcon.2
    have := le_inf hx hy
    rw [hxy] at this
    exact lt_irrefl _ (lt_of_lt_of_le hm.lt this)

/-- **Example 9.6**, `H₂` is not obtained from the one-element lattice by doubling convex sets. -/
theorem ex9_H2_not_doubling : stmt_ex9_H2_not_doubling := by
  intro instL instB instF hT hD
  have hR := h2_twistCond
  apply badPairFree_of_isDoubFromOne hD
  have hsame := (twisted_sameClass_iff hR hT h2Atom_mem h2Coatom_mem).mpr h2_path'
  refine ⟨(doubBot h2Atom h2Atom_mem, doubTop h2Atom h2Atom_mem),
    (doubBot h2Coatom h2Coatom_mem, doubTop h2Coatom h2Coatom_mem),
    ⟨covBy_doubBot_doubTop hT h2Atom_mem, rfl⟩, ⟨covBy_doubBot_doubTop hT h2Coatom_mem, rfl⟩, ?_,
    (twisted_le_iff_R hR hT h2Atom_mem h2Coatom_mem).mpr ⟨rfl, rfl⟩⟩
  have mono : ∀ f g, SameClass (DoubCarrier (Fin 3 → Bool) h2C) twistedAssign f g →
      SameClass (DoubCarrier (Fin 3 → Bool) h2C) (fun _ _ => true) f g := by
    intro f g h
    induction h with
    | rel a b hab => exact Relation.EqvGen.rel _ _ ⟨⟨hab.1.1, rfl⟩, ⟨hab.2.1.1, rfl⟩, hab.2.2⟩
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  exact mono _ _ hsame

end ISP
