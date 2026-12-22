import ISP.GapRho
import ISP.GapThm

/-!
# Theorem `thm:gappatterns`, (ii) ⇒ (iii), and the headline (ii) ⇔ (iii)

For an admissible `δ` on a finite lattice `L` with `θ = oneCovRel δ`:
* `admDatum hAdm`: `M = L / θ` (`QLat`), `k([x]) = |class of x| − 1`, `κ([x], [y]) = |S(x, y)| − 1` (the number of
  elements of the class of `x` below the least element of the class of `y`, minus one);
* `admDatum_isGapDatum`: `|M| ≥ 2` by (A1); the first condition of `eq:gapdatum` from `rho` applied to the top of the
  class of `x`; the second because `z ≤ b(m'')` iff `ht z ≤ κ(m, m') + κ(m', m'')` for `z` in the class of `m`;
* `admE`: `x ↦ ([x], ht x)`, an order isomorphism `L ≃o L(M; k, κ)` by `le_iff_gap`;
* `gap_ii_iii : stmt_gap_ii_iii`, `thm_gap_ii_iff_iii : stmt_thm_gap_ii_iff_iii`,
  `thm_gap_ii_iff_iii3 : stmt_thm_gap_ii_iff_iii3`.
-/

namespace ISP
namespace Gap

variable {L : Type} [Lattice L] [BoundedOrder L] [Fintype L] {δ : L → L → Bool}

omit [Fintype L] in
lemma admCong (hAdm : IsAdmissible L δ) : IsLatCong (oneCovRel δ) := oneCovRel_isLatCong (adm3_of_adm hAdm)

/-- The gap datum of an admissible assignment. -/
noncomputable def admDatum (hAdm : IsAdmissible L δ) : GapDatum where
  M := QLat (admCong hAdm)
  instLat := qLattice (admCong hAdm)
  instBO := qBoundedOrder (admCong hAdm)
  instFin := qFintype (admCong hAdm)
  k := Quotient.lift (fun x => (cls δ x).card - 1) (fun _ _ h => by rw [cls_eq (admCong hAdm) h])
  κ := Quotient.lift₂ (fun x y => (sB hAdm x y).card - 1) (fun _ _ _ _ h1 h2 => by
    unfold sB
    rw [cls_eq (admCong hAdm) h1, bt_congr hAdm h2])

lemma admDatum_k (hAdm : IsAdmissible L δ) (x : L) :
    (admDatum hAdm).k (qmk (admCong hAdm) x) = (cls δ x).card - 1 := rfl

lemma admDatum_kappa (hAdm : IsAdmissible L δ) (x y : L) :
    (admDatum hAdm).κ (qmk (admCong hAdm) x) (qmk (admCong hAdm) y) = (sB hAdm x y).card - 1 := rfl

lemma qmk_surj (hAdm : IsAdmissible L δ) (m : (admDatum hAdm).M) : ∃ x, qmk (admCong hAdm) x = m :=
  Quotient.exists_rep (s := latSetoid (admCong hAdm)) m

lemma adm_le_iff (hAdm : IsAdmissible L δ) (x y : L) :
    @LE.le (admDatum hAdm).M _ (qmk (admCong hAdm) x) (qmk (admCong hAdm) y) ↔ oneCovRel δ (x ⊔ y) y :=
  qmk_le_iff (admCong hAdm)

lemma card_sB_le (hAdm : IsAdmissible L δ) (x y : L) : (sB hAdm x y).card ≤ (cls δ x).card := by
  classical
  unfold sB
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- For `z` in the class of `x` and `[x] ≤ [y] ≤ [w]`: `z ≤ b(w) ↔ ht z ≤ κ(x, y) + κ(y, w)`. -/
lemma le_bt_comp (hAdm : IsAdmissible L δ) {x y w : L} (hxy : oneCovRel δ (x ⊔ y) y)
    (hyw : oneCovRel δ (y ⊔ w) w) {z : L} (hz : oneCovRel δ x z) :
    z ≤ bt hAdm w ↔ ht δ z ≤ ((sB hAdm x y).card - 1) + ((sB hAdm y w).card - 1) := by
  have hr := rho hAdm hxy (ht δ z) z hz rfl
  have hc := sup_bt_rel hAdm hxy hz
  have hS1 := one_le_card_sB hAdm hxy
  have hS2 := one_le_card_sB hAdm hyw
  have hb := bt_le_bt hAdm hyw
  constructor
  · intro h
    have h' : z ⊔ bt hAdm y ≤ bt hAdm w := sup_le h hb
    have := (le_bt_iff hAdm hc).mp h'
    omega
  · intro h
    have h' : z ⊔ bt hAdm y ≤ bt hAdm w := (le_bt_iff hAdm hc).mpr (by omega)
    exact le_sup_left.trans h'

lemma admDatum_isGapDatum (hAdm : IsAdmissible L δ) : IsGapDatum (admDatum hAdm) := by
  have h3 := adm3_of_adm hAdm
  have hθ := admCong hAdm
  refine ⟨?_, fun m => ?_, fun m m' hlt => ?_, fun m m' m'' h1 h2 => ?_⟩
  · -- `|M| ≥ 2`
    have hne : qmk hθ (⊥ : L) ≠ qmk hθ ⊤ := by
      intro h
      have hbt : oneCovRel δ ⊥ ⊤ := (qmk_eq_iff hθ).mp h
      obtain ⟨n, c, hc⟩ := DoubCore.exists_isMaxChain (bot_le : (⊥ : L) ≤ ⊤)
      obtain ⟨i, hi, hinf⟩ := hAdm.1 n c hc
      have ha : oneCovRel δ ⊥ (c i) := rel_convex hθ hbt bot_le le_top
      have hb : oneCovRel δ ⊥ (c (i + 1)) := rel_convex hθ hbt bot_le le_top
      have hone := oneCov_of_rel_covBy h3 (hθ.1.trans (hθ.1.symm ha) hb) hinf.1
      have h2 := hone.2
      rw [hinf.2] at h2
      exact Bool.noConfusion h2
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
  · obtain ⟨x, rfl⟩ := qmk_surj hAdm m
    rw [admDatum_kappa]
    have : (sB hAdm x x).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
      rw [mem_sB] at ha hb
      exact (le_antisymm ha.2 (bt_le hAdm ha.1)).trans (le_antisymm hb.2 (bt_le hAdm hb.1)).symm
    omega
  · obtain ⟨x, rfl⟩ := qmk_surj hAdm m
    obtain ⟨y, rfl⟩ := qmk_surj hAdm m'
    rw [admDatum_k, admDatum_k, admDatum_kappa]
    have hxy : oneCovRel δ (x ⊔ y) y := (adm_le_iff hAdm x y).mp hlt.le
    have hsub : (sB hAdm x y).card ≤ (cls δ x).card := card_sB_le hAdm x y
    have hcx := ht_lt_card hθ x
    obtain ⟨t, ht1, ht2⟩ := exists_ht hAdm x (i := (cls δ x).card - 1) (by omega)
    have hr := rho hAdm hxy _ t ht1 ht2
    have hc := sup_bt_rel hAdm hxy ht1
    have hcy := ht_lt_card hθ (t ⊔ bt hAdm y)
    rw [← cls_eq hθ hc] at hcy
    constructor <;> omega
  · obtain ⟨x, rfl⟩ := qmk_surj hAdm m
    obtain ⟨y, rfl⟩ := qmk_surj hAdm m'
    obtain ⟨w, rfl⟩ := qmk_surj hAdm m''
    rw [admDatum_k, admDatum_kappa, admDatum_kappa, admDatum_kappa]
    have hxy : oneCovRel δ (x ⊔ y) y := (adm_le_iff hAdm x y).mp h1.le
    have hyw : oneCovRel δ (y ⊔ w) w := (adm_le_iff hAdm y w).mp h2.le
    have hxw : oneCovRel δ (x ⊔ w) w := (adm_le_iff hAdm x w).mp (h1.le.trans h2.le)
    have hsub : (sB hAdm x w).card ≤ (cls δ x).card := card_sB_le hAdm x w
    have hS := one_le_card_sB hAdm hxw
    set K := ((sB hAdm x y).card - 1) + ((sB hAdm y w).card - 1) with hK
    have hcx := ht_lt_card hθ x
    -- `|S(x, w)| − 1 ≥ min(k, K)`
    have hge : min ((cls δ x).card - 1) K ≤ (sB hAdm x w).card - 1 := by
      obtain ⟨z, hz1, hz2⟩ := exists_ht hAdm x (i := min ((cls δ x).card - 1) K) (by omega)
      have h4 : z ≤ bt hAdm w := (le_bt_comp hAdm hxy hyw hz1).mpr (by omega)
      have := (le_bt_iff hAdm hz1).mp h4
      omega
    -- `|S(x, w)| − 1 ≤ K`
    have hle : (sB hAdm x w).card - 1 ≤ K := by
      by_contra hcon
      obtain ⟨z, hz1, hz2⟩ := exists_ht hAdm x (i := K + 1) (by omega)
      have h4 : z ≤ bt hAdm w := (le_bt_iff hAdm hz1).mpr (by omega)
      have := (le_bt_comp hAdm hxy hyw hz1).mp h4
      omega
    omega

/-- `x ↦ ([x], ht x)`. -/
noncomputable def admE (hAdm : IsAdmissible L δ) (x : L) : GapLat (admDatum hAdm) :=
  ⟨(qmk (admCong hAdm) x, ht δ x), by
    have := ht_lt_card (admCong hAdm) x
    show ht δ x ≤ (cls δ x).card - 1
    omega⟩

end Gap

open Gap

/-- **Theorem `thm:gappatterns`, (ii) ⇒ (iii)**. -/
theorem gap_ii_iii : stmt_gap_ii_iii := by
  intro L _ _ _ δ hAdm
  have h3 := adm3_of_adm hAdm
  have hθ := admCong hAdm
  have hD := admDatum_isGapDatum hAdm
  refine ⟨hθ, admDatum hAdm, hD, fun instL hL => ?_⟩
  let E : L → GapLat (admDatum hAdm) := admE hAdm
  have hle : ∀ x y, E x ≤ E y ↔ x ≤ y := fun x y =>
    (hL _ _).trans ((and_congr (adm_le_iff hAdm x y) Iff.rfl).trans (le_iff_gap hAdm x y).symm)
  have hsurj : Function.Surjective E := by
    intro w
    obtain ⟨x, hx⟩ := qmk_surj hAdm w.val.1
    have hw : w.val.2 ≤ (admDatum hAdm).k w.val.1 := w.prop
    rw [← hx, admDatum_k] at hw
    have hcx := ht_lt_card hθ x
    obtain ⟨z, hz1, hz2⟩ := exists_ht hAdm x (i := w.val.2) (by omega)
    refine ⟨z, Subtype.ext (Prod.ext ?_ hz2)⟩
    show qmk hθ z = w.val.1
    rw [← hx]
    exact ((qmk_eq_iff hθ).mpr hz1).symm
  let e := RelIso.ofSurjective (OrderEmbedding.ofMapLEIff E hle) hsurj
  refine ⟨e, fun a b hab => ?_, fun x y => (qmk_eq_iff hθ).symm, fun x => ?_, fun m m' hlt => ?_⟩
  · -- the assignments
    have hiff : δ a b = true ↔ oneCovRel δ a b :=
      ⟨fun h => Relation.EqvGen.rel _ _ ⟨hab, h⟩, fun h => (oneCov_of_rel_covBy h3 h hab).2⟩
    have hiff2 : gapAssign (E a) (E b) = true ↔ oneCovRel δ a b :=
      (gapAssign_true_iff _ _).trans (qmk_eq_iff hθ)
    exact Bool.eq_iff_iff.mpr (hiff.trans hiff2.symm)
  · -- the class of `x` has `k([x]) + 1` elements
    have e1 : {y // oneCovRel δ x y} ≃ {y // y ∈ cls δ x} := Equiv.subtypeEquivRight fun y => mem_cls.symm
    have hcx := ht_lt_card hθ x
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_coe]
    show (cls δ x).card = (cls δ x).card - 1 + 1
    omega
  · -- `κ(m, m')` is the largest `i` with `(m, i) ≤ (m', 0)`
    have hk := (hD.2.2.1 m m' hlt).2
    refine ⟨⟨hk, e.symm.map_rel_iff.mpr ((hL _ _).mpr ⟨hlt.le, Nat.le_add_right _ _⟩)⟩, ?_⟩
    rintro i ⟨hi, hle'⟩
    have := ((hL _ _).mp (e.symm.map_rel_iff.mp hle')).2
    simpa using this

/-- **Theorem `thm:gappatterns`, (ii) ⇔ (iii)**. -/
theorem thm_gap_ii_iff_iii : stmt_thm_gap_ii_iff_iii := thm_gap_ii_iff_iii_of gap_ii_iii

/-- **Theorem `thm:gappatterns`, (ii) ⇔ (iii)**, with the three-condition admissibility of version 4. -/
theorem thm_gap_ii_iff_iii3 : stmt_thm_gap_ii_iff_iii3 := fun L _ _ _ δ =>
  (adm_iff_three L δ).symm.trans (thm_gap_ii_iff_iii L δ)

end ISP
