import ISP.GapEx2
import ISP.GapAdm

/-!
# Theorem `thm:gappatterns`, (iii) ⇒ (ii): the assignment of `L(M; k, κ)` is admissible

* `gap_A1`: a maximal chain from `(⊥, 0)` to `(⊤, k(⊤))` changes its first coordinate, so it has a non-vertical
  (`∞`-) cover.
* `gap_A3`: the splitting condition (A2) of version 4 (`(A3)` of `IsAdmissible`): for a vertical cover
  `x = (m, i) ⋖ x' = (m, i + 1)` and `y = (m', j) ≥ x` with `x' ≰ y`, `j = i − κ(m, m')` and
  `[x, y] = {(u, i − κ(m, u)) : m ≤ u ≤ m'}`, which has no vertical cover; `[x, x' ⊔ y]` consists of these elements and
  the `(u, i + 1 − κ(m, u)) = (u, i − κ(m, u)) ⊔ x'`; two elements of `[x, y]` compare as their first coordinates.
* The splitting condition (A3) of version 4 (`(A4)` of `IsAdmissible`) is `gap_A4` in `ISP/GapA4.lean`, proved there
  directly as the mirror image of `gap_A3`; `ISP/GapA4.lean` also assembles `gap_iii_ii : stmt_gap_iii_ii`.
-/

namespace ISP
namespace Gap

open DoubCore

variable {D : GapDatum}

section A

variable [instL : Lattice (GapLat D)]

lemma bot_proj [instB : BoundedOrder (GapLat D)] (hL : IsGapLat D instL) : (⊥ : GapLat D).val.1 = ⊥ :=
  le_bot_iff.mp ((hL _ _).mp (bot_le : (⊥ : GapLat D) ≤ gapBot)).1

lemma top_proj [instB : BoundedOrder (GapLat D)] (hL : IsGapLat D instL) : (⊤ : GapLat D).val.1 = ⊤ :=
  top_le_iff.mp ((hL _ _).mp (le_top : gapTop ≤ (⊤ : GapLat D))).1

/-- (A1): every maximal chain has a non-vertical cover. -/
lemma gap_A1 [instB : BoundedOrder (GapLat D)] (hD : IsGapDatum D) (hL : IsGapLat D instL) :
    ∀ n c, IsMaxChain (⊥ : GapLat D) ⊤ n c → ∃ i < n, IsInfCov gapAssign (c i) (c (i + 1)) := by
  intro n c hc
  by_contra hcon
  push Not at hcon
  have hsame : ∀ i ≤ n, (c i).val.1 = (c 0).val.1 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ j ih =>
      have hcov := hc.2.2 j hi
      have htrue : gapAssign (c j) (c (j + 1)) = true := by
        by_contra hf
        exact hcon j hi ⟨hcov, by simpa using hf⟩
      rw [← ih (Nat.le_of_succ_le hi)]
      exact ((gapAssign_true_iff _ _).mp htrue).symm
  have h := hsame n le_rfl
  rw [hc.2.1, hc.1, top_proj hL, bot_proj hL] at h
  have hcard : Fintype.card D.M ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by
    have ha : a = ⊥ := le_bot_iff.mp (h ▸ (le_top : a ≤ ⊤))
    have hb : b = ⊥ := le_bot_iff.mp (h ▸ (le_top : b ≤ ⊤))
    rw [ha, hb]
  have := hD.1
  omega

/-- (A3) of `IsAdmissible` (the splitting condition (A2) of version 4). -/
theorem gap_A3 (hD : IsGapDatum D) (hL : IsGapLat D instL) :
    ∀ x x' y : GapLat D, IsOneCov gapAssign x x' → x ≤ y → ¬ x' ≤ y →
      (∀ a b, x ≤ a → b ≤ y → a ⋖ b → gapAssign a b = false) ∧
      (∃ e : Set.Icc x y × Bool ≃o Set.Icc x (x' ⊔ y),
        (∀ w : Set.Icc x y, (e (w, false)).val = w.val) ∧
        (∀ w : Set.Icc x y, (e (w, true)).val = w.val ⊔ x')) ∧
      ∀ w : GapLat D, x ≤ w → w ≤ y → IsOneCov gapAssign w (w ⊔ x') := by
  intro x x' y hxx' hxy hx'y
  have hm1 : x.val.1 = x'.val.1 := (gapAssign_true_iff x x').mp hxx'.2
  have hi1 : x'.val.2 = x.val.2 + 1 := vert_of_covBy hD hL hxx'.1 hm1
  have hx'k : x.val.2 + 1 ≤ D.k x.val.1 := by
    have h' : x'.val.2 ≤ D.k x'.val.1 := x'.prop
    rw [← hm1, hi1] at h'
    exact h'
  have gxy : x.val.1 ≤ y.val.1 ∧ x.val.2 ≤ D.κ x.val.1 y.val.1 + y.val.2 := (hL _ _).mp hxy
  have gx'y : ¬ (x'.val.1 ≤ y.val.1 ∧ x'.val.2 ≤ D.κ x'.val.1 y.val.1 + y.val.2) :=
    fun h => hx'y ((hL _ _).mpr h)
  rw [← hm1, hi1] at gx'y
  have hj : D.κ x.val.1 y.val.1 + y.val.2 = x.val.2 := by
    by_contra hne
    exact gx'y ⟨gxy.1, by omega⟩
  have hsplit : ∀ u : D.M, x.val.1 ≤ u → u ≤ y.val.1 →
      D.κ x.val.1 y.val.1 = D.κ x.val.1 u + D.κ u y.val.1 := by
    intro u h1 h2
    have := kappa_trans hD h1 h2
    omega
  have hIcc : ∀ w : GapLat D, x ≤ w → w ≤ y →
      x.val.1 ≤ w.val.1 ∧ w.val.1 ≤ y.val.1 ∧ w.val.2 + D.κ x.val.1 w.val.1 = x.val.2 := by
    intro w h1 h2
    have g1 : x.val.1 ≤ w.val.1 ∧ x.val.2 ≤ D.κ x.val.1 w.val.1 + w.val.2 := (hL _ _).mp h1
    have g2 : w.val.1 ≤ y.val.1 ∧ w.val.2 ≤ D.κ w.val.1 y.val.1 + y.val.2 := (hL _ _).mp h2
    have := hsplit w.val.1 g1.1 g2.1
    exact ⟨g1.1, g2.1, by omega⟩
  have hK : ∀ w w' : GapLat D, x ≤ w → w ≤ y → x ≤ w' → w' ≤ y → w.val.1 ≤ w'.val.1 → w ≤ w' := by
    intro w w' h1 h2 h3 h4 h5
    obtain ⟨a1, -, a3⟩ := hIcc w h1 h2
    obtain ⟨b1, b2, b3⟩ := hIcc w' h3 h4
    have ht := kappa_trans hD a1 h5
    have hs := hsplit w'.val.1 b1 b2
    refine (hL _ _).mpr ⟨h5, ?_⟩
    omega
  have hwx' : ∀ w : GapLat D, x ≤ w → w ≤ y →
      ∃ h : w.val.2 + 1 ≤ D.k w.val.1, w ⊔ x' = gpt w.val.1 (w.val.2 + 1) h := by
    intro w h1 h2
    obtain ⟨a1, -, a3⟩ := hIcc w h1 h2
    have hks := k_sub_le hD a1
    have hk : w.val.2 + 1 ≤ D.k w.val.1 := by omega
    refine ⟨hk, ?_⟩
    rw [sup_eq hD hL]
    apply Subtype.ext
    show (w.val.1 ⊔ x'.val.1, max (w.val.2 - D.κ w.val.1 (w.val.1 ⊔ x'.val.1))
      (x'.val.2 - D.κ x'.val.1 (w.val.1 ⊔ x'.val.1))) = (w.val.1, w.val.2 + 1)
    rw [← hm1, sup_eq_left.mpr a1, kappa_self hD, hi1]
    congr 1
    omega
  have hproj : ∀ w : GapLat D, x ≤ w → w ≤ y → (w ⊔ x').val.1 = w.val.1 := by
    intro w h1 h2
    obtain ⟨_, he⟩ := hwx' w h1 h2
    rw [he]
    rfl
  have hsy : (x' ⊔ y).val.1 = y.val.1 ∧ (x' ⊔ y).val.2 = y.val.2 + 1 := by
    rw [sup_eq hD hL]
    show x'.val.1 ⊔ y.val.1 = y.val.1 ∧ max (x'.val.2 - D.κ x'.val.1 (x'.val.1 ⊔ y.val.1))
      (y.val.2 - D.κ y.val.1 (x'.val.1 ⊔ y.val.1)) = y.val.2 + 1
    rw [← hm1, sup_eq_right.mpr gxy.1, kappa_self hD, hi1]
    exact ⟨rfl, by omega⟩
  -- the upper half of `[x, x' ⊔ y]`
  have hup : ∀ z : GapLat D, x ≤ z → z ≤ x' ⊔ y → ¬ z ≤ y → ∃ w : GapLat D, x ≤ w ∧ w ≤ y ∧ w ⊔ x' = z := by
    intro z h1 h2 hzy
    have g1 : x.val.1 ≤ z.val.1 ∧ x.val.2 ≤ D.κ x.val.1 z.val.1 + z.val.2 := (hL _ _).mp h1
    have g2 : z.val.1 ≤ (x' ⊔ y).val.1 ∧ z.val.2 ≤ D.κ z.val.1 (x' ⊔ y).val.1 + (x' ⊔ y).val.2 :=
      (hL _ _).mp h2
    rw [hsy.1, hsy.2] at g2
    have hsp := hsplit z.val.1 g1.1 g2.1
    have hz2 : z.val.2 + D.κ x.val.1 z.val.1 = x.val.2 + 1 := by
      by_contra hne
      exact hzy ((hL _ _).mpr ⟨g2.1, by omega⟩)
    have hzk : z.val.2 ≤ D.k z.val.1 := z.prop
    let w : GapLat D := gpt z.val.1 (z.val.2 - 1) (by omega)
    have hxw : x ≤ w := (hL _ _).mpr ⟨g1.1, show x.val.2 ≤ D.κ x.val.1 z.val.1 + (z.val.2 - 1) by omega⟩
    have hwy : w ≤ y := (hL _ _).mpr ⟨g2.1, show z.val.2 - 1 ≤ D.κ z.val.1 y.val.1 + y.val.2 by omega⟩
    refine ⟨w, hxw, hwy, ?_⟩
    obtain ⟨_, he⟩ := hwx' w hxw hwy
    rw [he]
    apply Subtype.ext
    show (z.val.1, z.val.2 - 1 + 1) = z.val
    exact Prod.ext rfl (show z.val.2 - 1 + 1 = z.val.2 by omega)
  refine ⟨fun a b h1 h2 hab => ?_, ?_, fun w h1 h2 => ?_⟩
  · -- no vertical cover in `[x, y]`
    by_contra hne
    have heq : a.val.1 = b.val.1 := (gapAssign_true_iff a b).mp (by simpa using hne)
    have ha := hIcc a h1 (hab.le.trans h2)
    have hb := hIcc b (h1.trans hab.le) h2
    rw [← heq] at hb
    exact hab.lt.ne (Subtype.ext (Prod.ext heq (by omega)))
  · -- the isomorphism `[x, y] × 2 ≃o [x, x' ⊔ y]`
    let f : Set.Icc x y × Bool → Set.Icc x (x' ⊔ y) := fun p =>
      cond p.2 ⟨p.1.val ⊔ x', p.1.prop.1.trans le_sup_left, sup_le (p.1.prop.2.trans le_sup_right) le_sup_left⟩
        ⟨p.1.val, p.1.prop.1, p.1.prop.2.trans le_sup_right⟩
    have hf : ∀ p q, f p ≤ f q ↔ p ≤ q := by
      rintro ⟨w, b⟩ ⟨w', b'⟩
      have hw1 := w.prop.1
      have hw2 := w.prop.2
      have hw1' := w'.prop.1
      have hw2' := w'.prop.2
      cases b <;> cases b'
      · exact ⟨fun h => ⟨h, le_rfl⟩, fun h => h.1⟩
      · refine ⟨fun h => ⟨?_, show false ≤ true by decide⟩, fun h => le_sup_of_le_left (show w.val ≤ w'.val from h.1)⟩
        have h' : w.val.val.1 ≤ (w'.val ⊔ x').val.1 := ((hL _ _).mp h).1
        rw [hproj w'.val hw1' hw2'] at h'
        exact hK w.val w'.val hw1 hw2 hw1' hw2' h'
      · refine ⟨fun h => absurd ((le_sup_right.trans h).trans hw2') hx'y,
          fun h => absurd h.2 (show ¬ (true ≤ false) by decide)⟩
      · refine ⟨fun h => ⟨?_, le_rfl⟩, fun h => sup_le_sup_right (show w.val ≤ w'.val from h.1) x'⟩
        have h' : (w.val ⊔ x').val.1 ≤ (w'.val ⊔ x').val.1 := ((hL _ _).mp h).1
        rw [hproj w.val hw1 hw2, hproj w'.val hw1' hw2'] at h'
        exact hK w.val w'.val hw1 hw2 hw1' hw2' h'
    have hsurj : Function.Surjective f := by
      intro z
      by_cases hzy : z.val ≤ y
      · exact ⟨(⟨z.val, z.prop.1, hzy⟩, false), rfl⟩
      · obtain ⟨w, hxw, hwy, hwz⟩ := hup z.val z.prop.1 z.prop.2 hzy
        exact ⟨(⟨w, hxw, hwy⟩, true), Subtype.ext hwz⟩
    exact ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hsurj, fun _ => rfl, fun _ => rfl⟩
  · -- `w ⋖ w ⊔ x'` is a vertical cover
    obtain ⟨hk, he⟩ := hwx' w h1 h2
    rw [he]
    exact ⟨vert_covBy hD hL w.val.1 w.val.2 hk, (gapAssign_true_iff _ _).mpr rfl⟩

end A

end Gap
end ISP
