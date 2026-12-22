import ISP.GapClass

/-!
# The order of `L` in terms of classes and heights (proof of (ii) ⇒ (iii) of `thm:gappatterns`)

For an admissible `δ`, `θ = oneCovRel δ`, and `x, y` with `[x] ≤ [y]` (`θ (x ⊔ y) y`), let `b` be the least element of
the class of `y` and `S(x, y)` the set of elements of the class of `x` below `b`, `κ = |S(x, y)| − 1`.
* `le_bt_iff`: an element `z` of the class of `x` lies below `b` iff `ht z ≤ κ`.
* `rho`: `ht (z ⊔ b) = ht z − κ` for `z` in the class of `x`. Once the heights of `zᵢ ⊔ b` start to increase they keep
  increasing: if `z₁ ⊔ b = z ⊔ b` for consecutive `z₀ ⋖ z₁ ⋖ z`, the isomorphism of `(A3)` of `IsAdmissible` ((A2) of
  version 4) for `z₀ ⋖ z₁` and `z₀ ⊔ b` writes `z = w ⊔ z₁` with `z₀ ≤ w ≤ z₀ ⊔ b`, which forces `w = z₀` and `z = z₁`.
* `le_iff_gap`: `x ≤ y ↔ [x] ≤ [y] ∧ ht x ≤ κ(x, y) + ht y`.
-/

namespace ISP
namespace Gap

variable {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L] {δ : L → L → Bool}

open Classical in
/-- The elements of the class of `z` below `z`. -/
noncomputable def htSet (δ : L → L → Bool) (z : L) : Finset L := (cls δ z).filter (fun w => w < z)

omit [BoundedOrder L] in
lemma ht_eq_card (z : L) : ht δ z = (htSet δ z).card := rfl

omit [BoundedOrder L] in
lemma mem_htSet {z w : L} : w ∈ htSet δ z ↔ oneCovRel δ z w ∧ w < z := by
  unfold htSet
  simp [mem_cls]

open Classical in
/-- `S(x, y)`: the elements of the class of `x` below the least element of the class of `y`. -/
noncomputable def sB (hAdm : IsAdmissible L δ) (x y : L) : Finset L := (cls δ x).filter (fun z => z ≤ bt hAdm y)

lemma mem_sB (hAdm : IsAdmissible L δ) {x y z : L} : z ∈ sB hAdm x y ↔ oneCovRel δ x z ∧ z ≤ bt hAdm y := by
  unfold sB
  simp [mem_cls]

lemma le_bt_iff (hAdm : IsAdmissible L δ) {x y z : L} (hz : oneCovRel δ x z) :
    z ≤ bt hAdm y ↔ ht δ z < (sB hAdm x y).card := by
  classical
  have hθ := oneCovRel_isLatCong (adm3_of_adm hAdm)
  constructor
  · intro hzb
    have hsub : insert z (htSet δ z) ⊆ sB hAdm x y := by
      intro w hw
      rw [Finset.mem_insert] at hw
      rw [mem_sB]
      rcases hw with rfl | hw
      · exact ⟨hz, hzb⟩
      · rw [mem_htSet] at hw
        exact ⟨hθ.1.trans hz hw.1, hw.2.le.trans hzb⟩
    have hc := Finset.card_le_card hsub
    have hnot : z ∉ htSet δ z := fun h => lt_irrefl _ (mem_htSet.mp h).2
    rw [Finset.card_insert_of_notMem hnot] at hc
    rw [ht_eq_card]
    omega
  · intro hlt
    by_contra hnz
    have hsub : sB hAdm x y ⊆ htSet δ z := by
      intro w hw
      rw [mem_sB] at hw
      rw [mem_htSet]
      have hzw : oneCovRel δ z w := hθ.1.trans (hθ.1.symm hz) hw.1
      refine ⟨hzw, ?_⟩
      rcases rel_chain hAdm hzw with h | h
      · exact absurd (h.trans hw.2) hnz
      · exact lt_of_le_of_ne h (fun e => hnz (e ▸ hw.2))
    have := Finset.card_le_card hsub
    rw [← ht_eq_card] at this
    omega

lemma bt_le_bt (hAdm : IsAdmissible L δ) {x y : L} (hxy : oneCovRel δ (x ⊔ y) y) : bt hAdm x ≤ bt hAdm y := by
  have hθ := oneCovRel_isLatCong (adm3_of_adm hAdm)
  have h1 : oneCovRel δ (x ⊓ y) x := by
    have := (hθ.2 (x ⊔ y) y x hxy).2
    rw [inf_comm (x ⊔ y) x, inf_sup_self, inf_comm y x] at this
    exact hθ.1.symm this
  have h2 : oneCovRel δ (bt hAdm x ⊓ bt hAdm y) x :=
    hθ.1.trans (latCong_inf hθ (hθ.1.symm (bt_rel hAdm x)) (hθ.1.symm (bt_rel hAdm y))) h1
  exact (bt_le hAdm (hθ.1.symm h2)).trans inf_le_right

lemma sup_bt_rel (hAdm : IsAdmissible L δ) {x y z : L} (hxy : oneCovRel δ (x ⊔ y) y) (hz : oneCovRel δ x z) :
    oneCovRel δ y (z ⊔ bt hAdm y) := by
  have hθ := oneCovRel_isLatCong (adm3_of_adm hAdm)
  exact hθ.1.symm (hθ.1.trans (latCong_sup hθ (hθ.1.symm hz) (hθ.1.symm (bt_rel hAdm y))) hxy)

lemma one_le_card_sB (hAdm : IsAdmissible L δ) {x y : L} (hxy : oneCovRel δ (x ⊔ y) y) :
    1 ≤ (sB hAdm x y).card :=
  Finset.card_pos.mpr ⟨bt hAdm x, (mem_sB hAdm).mpr ⟨bt_rel hAdm x, bt_le_bt hAdm hxy⟩⟩

/-- `ht (z ⊔ b) = ht z − κ` for `z` in the class of `x`. -/
theorem rho (hAdm : IsAdmissible L δ) {x y : L} (hxy : oneCovRel δ (x ⊔ y) y) :
    ∀ n z, oneCovRel δ x z → ht δ z = n → ht δ (z ⊔ bt hAdm y) = n - ((sB hAdm x y).card - 1) := by
  have h3 := adm3_of_adm hAdm
  have hθ := oneCovRel_isLatCong h3
  have hS := one_le_card_sB hAdm hxy
  have hcy : ∀ z, oneCovRel δ x z → oneCovRel δ y (z ⊔ bt hAdm y) := fun z hz => sup_bt_rel hAdm hxy hz
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hz hzn
  have hzc : ht δ z < (cls δ x).card := by
    have := ht_lt_card hθ z
    rw [← cls_eq hθ hz] at this
    omega
  by_cases hn : n < (sB hAdm x y).card
  · have hzb : z ≤ bt hAdm y := (le_bt_iff hAdm hz).mpr (by omega)
    rw [sup_eq_right.mpr hzb, ht_bt]
    omega
  · by_cases hn1 : n = (sB hAdm x y).card
    · obtain ⟨z0, hz0, hz0n⟩ := exists_ht hAdm x (i := n - 1) (by omega)
      have hz0z : oneCovRel δ z0 z := hθ.1.trans (hθ.1.symm hz0) hz
      have hone := oneCov_of_ht hAdm hz0z (by omega)
      have hz0b : z0 ≤ bt hAdm y := (le_bt_iff hAdm hz0).mpr (by omega)
      rcases oneCov_sup h3 hone (bt hAdm y) with he | hc
      · exfalso
        rw [sup_eq_right.mpr hz0b] at he
        have hzb : z ≤ bt hAdm y := le_sup_left.trans he.symm.le
        have := (le_bt_iff hAdm hz).mp hzb
        omega
      · rw [sup_eq_right.mpr hz0b] at hc
        have := ht_covBy hAdm (Relation.EqvGen.rel _ _ hc) hc.1
        rw [ht_bt] at this
        omega
    · obtain ⟨z1, hz1, hz1n⟩ := exists_ht hAdm x (i := n - 1) (by omega)
      obtain ⟨z0, hz0, hz0n⟩ := exists_ht hAdm x (i := n - 2) (by omega)
      have hz1z : oneCovRel δ z1 z := hθ.1.trans (hθ.1.symm hz1) hz
      have hz0z1 : oneCovRel δ z0 z1 := hθ.1.trans (hθ.1.symm hz0) hz1
      have hone1 := oneCov_of_ht hAdm hz1z (by omega)
      have hone0 := oneCov_of_ht hAdm hz0z1 (by omega)
      have ih1 := ih (n - 1) (by omega) z1 hz1 hz1n
      have ih0 := ih (n - 2) (by omega) z0 hz0 hz0n
      rcases oneCov_sup h3 hone1 (bt hAdm y) with he | hc
      · exfalso
        have hy' : oneCovRel δ y (z0 ⊔ bt hAdm y) := hcy z0 hz0
        have hy1 : oneCovRel δ y (z1 ⊔ bt hAdm y) := hcy z1 hz1
        have hnle : ¬ z1 ≤ z0 ⊔ bt hAdm y := by
          intro h
          have h' : z1 ⊔ bt hAdm y ≤ z0 ⊔ bt hAdm y := sup_le h le_sup_right
          have := (le_iff_ht hAdm (hθ.1.trans (hθ.1.symm hy1) hy')).mp h'
          omega
        obtain ⟨-, ⟨e, he0, he1⟩, -⟩ := hAdm.2.2.1 z0 z1 (z0 ⊔ bt hAdm y) hone0 le_sup_left hnle
        have hzz : z0 ≤ z := (le_iff_ht hAdm (hθ.1.trans (hθ.1.symm hz0) hz)).mpr (by omega)
        have h4 : z ⊔ bt hAdm y ≤ z1 ⊔ (z0 ⊔ bt hAdm y) := by
          rw [← he]
          exact sup_le le_sup_left (le_sup_right.trans le_sup_right)
        obtain ⟨⟨w, bb⟩, hp⟩ := e.surjective ⟨z, hzz, le_sup_left.trans h4⟩
        have hval : (e (w, bb)).val = z := congrArg Subtype.val hp
        cases bb
        · rw [he0 w] at hval
          have hzb : z ≤ z0 ⊔ bt hAdm y := hval ▸ w.prop.2
          have h' : z ⊔ bt hAdm y ≤ z0 ⊔ bt hAdm y := sup_le hzb le_sup_right
          have hyz : oneCovRel δ y (z ⊔ bt hAdm y) := hcy z hz
          have := (le_iff_ht hAdm (hθ.1.trans (hθ.1.symm hyz) hy')).mp h'
          rw [← he] at this
          omega
        · rw [he1 w] at hval
          have hwz : w.val ≤ z := hval ▸ (le_sup_left : w.val ≤ w.val ⊔ z1)
          have hw0 : z0 ≤ w.val := w.prop.1
          have hwcls : oneCovRel δ z0 w.val := rel_convex hθ (hθ.1.trans (hθ.1.symm hz0) hz) hw0 hwz
          have hnz1 : ¬ z1 ≤ w.val := fun h => hnle (h.trans w.prop.2)
          have hz1w : oneCovRel δ z1 w.val := hθ.1.trans (hθ.1.symm hz0z1) hwcls
          have hlt : ht δ w.val < ht δ z1 := by
            by_contra hc
            push Not at hc
            exact hnz1 ((le_iff_ht hAdm hz1w).mpr hc)
          have hge : ht δ z0 ≤ ht δ w.val := (le_iff_ht hAdm hwcls).mp hw0
          have hweq : w.val = z0 := ht_inj hAdm (hθ.1.symm hwcls) (by omega)
          rw [hweq, sup_eq_right.mpr hone0.1.le] at hval
          rw [← hval] at hzn
          omega
      · have := ht_covBy hAdm (Relation.EqvGen.rel _ _ hc) hc.1
        omega

/-- **The order of `L`**: `x ≤ y ↔ [x] ≤ [y] ∧ ht x ≤ κ(x, y) + ht y`. -/
theorem le_iff_gap (hAdm : IsAdmissible L δ) (x y : L) :
    x ≤ y ↔ oneCovRel δ (x ⊔ y) y ∧ ht δ x ≤ ((sB hAdm x y).card - 1) + ht δ y := by
  have hθ := oneCovRel_isLatCong (adm3_of_adm hAdm)
  constructor
  · intro hle
    have hxy : oneCovRel δ (x ⊔ y) y := by
      rw [sup_eq_right.mpr hle]
      exact hθ.1.refl y
    refine ⟨hxy, ?_⟩
    have hr := rho hAdm hxy _ x (hθ.1.refl x) rfl
    have hc := sup_bt_rel hAdm hxy (hθ.1.refl x)
    have h1 : x ⊔ bt hAdm y ≤ y := sup_le hle (bt_le hAdm (hθ.1.refl y))
    have := (le_iff_ht hAdm (hθ.1.symm hc)).mp h1
    omega
  · rintro ⟨hxy, hle⟩
    have hr := rho hAdm hxy _ x (hθ.1.refl x) rfl
    have hc := sup_bt_rel hAdm hxy (hθ.1.refl x)
    have h1 : x ⊔ bt hAdm y ≤ y := (le_iff_ht hAdm (hθ.1.symm hc)).mpr (by omega)
    exact le_sup_left.trans h1

end Gap
end ISP
