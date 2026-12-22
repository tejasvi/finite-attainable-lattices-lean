import ISP.GapIII

/-!
# (A3) of version 4 for `L(M; k, κ)`; (iii) ⇒ (ii) of `thm:gappatterns`

* `gap_A4`: the splitting condition (A3) of version 4 (`(A4)` of `IsAdmissible`): for a vertical cover
  `x = (m, i) ⋖ x' = (m, i + 1)` and `z = (m', l) ≤ x'` with `z ≰ x`, `l = κ(m', m) + i + 1` and
  `[z, x'] = {(u, κ(u, m) + i + 1) : m' ≤ u ≤ m}`, which has no vertical cover; `[z ⊓ x, x']` consists of these elements
  and the `(u, κ(u, m) + i) = (u, κ(u, m) + i + 1) ⊓ x`; two elements of `[z, x']` compare as their first coordinates.
  (This is the dual of `gap_A3`; the paper obtains it from the opposite datum.)
* `gap_iii_ii : stmt_gap_iii_ii`.
-/

namespace ISP
namespace Gap

open DoubCore

variable {D : GapDatum} [instL : Lattice (GapLat D)]

/-- (A4) of `IsAdmissible` (the splitting condition (A3) of version 4). -/
theorem gap_A4 (hD : IsGapDatum D) (hL : IsGapLat D instL) :
    ∀ x x' z : GapLat D, IsOneCov gapAssign x x' → z ≤ x' → ¬ z ≤ x →
      (∀ a b, z ≤ a → b ≤ x' → a ⋖ b → gapAssign a b = false) ∧
      (∃ e : Set.Icc z x' × Bool ≃o Set.Icc (z ⊓ x) x',
        (∀ w : Set.Icc z x', (e (w, false)).val = w.val ⊓ x) ∧
        (∀ w : Set.Icc z x', (e (w, true)).val = w.val)) ∧
      ∀ w : GapLat D, z ≤ w → w ≤ x' → IsOneCov gapAssign (w ⊓ x) w := by
  intro x x' z hxx' hzx' hzx
  have hm1 : x.val.1 = x'.val.1 := (gapAssign_true_iff x x').mp hxx'.2
  have hi1 : x'.val.2 = x.val.2 + 1 := vert_of_covBy hD hL hxx'.1 hm1
  have gzx' : z.val.1 ≤ x'.val.1 ∧ z.val.2 ≤ D.κ z.val.1 x'.val.1 + x'.val.2 := (hL _ _).mp hzx'
  rw [← hm1, hi1] at gzx'
  have gzx : ¬ (z.val.1 ≤ x.val.1 ∧ z.val.2 ≤ D.κ z.val.1 x.val.1 + x.val.2) := fun h => hzx ((hL _ _).mpr h)
  have hl : z.val.2 = D.κ z.val.1 x.val.1 + x.val.2 + 1 := by
    by_contra hne
    exact gzx ⟨gzx'.1, by omega⟩
  have hzk : z.val.2 ≤ D.k z.val.1 := z.prop
  have hsplit : ∀ u : D.M, z.val.1 ≤ u → u ≤ x.val.1 →
      D.κ z.val.1 x.val.1 = D.κ z.val.1 u + D.κ u x.val.1 := by
    intro u h1 h2
    have := kappa_trans hD h1 h2
    omega
  -- description of `[z, x']`
  have hIcc : ∀ w : GapLat D, z ≤ w → w ≤ x' →
      z.val.1 ≤ w.val.1 ∧ w.val.1 ≤ x.val.1 ∧ w.val.2 = D.κ w.val.1 x.val.1 + x.val.2 + 1 := by
    intro w h1 h2
    have g1 : z.val.1 ≤ w.val.1 ∧ z.val.2 ≤ D.κ z.val.1 w.val.1 + w.val.2 := (hL _ _).mp h1
    have g2 : w.val.1 ≤ x'.val.1 ∧ w.val.2 ≤ D.κ w.val.1 x'.val.1 + x'.val.2 := (hL _ _).mp h2
    rw [← hm1, hi1] at g2
    have := hsplit w.val.1 g1.1 g2.1
    exact ⟨g1.1, g2.1, by omega⟩
  have hK : ∀ w w' : GapLat D, z ≤ w → w ≤ x' → z ≤ w' → w' ≤ x' → w.val.1 ≤ w'.val.1 → w ≤ w' := by
    intro w w' h1 h2 h3 h4 h5
    obtain ⟨a1, a2, a3⟩ := hIcc w h1 h2
    obtain ⟨b1, b2, b3⟩ := hIcc w' h3 h4
    have hwk : w.val.2 ≤ D.k w.val.1 := w.prop
    have ht := kappa_trans hD h5 b2
    refine (hL _ _).mpr ⟨h5, ?_⟩
    omega
  -- `w ⊓ x` for `w ∈ [z, x']`
  have hwx : ∀ w : GapLat D, z ≤ w → w ≤ x' →
      ∃ h : w.val.2 - 1 ≤ D.k w.val.1, w ⊓ x = gpt w.val.1 (w.val.2 - 1) h := by
    intro w h1 h2
    obtain ⟨a1, a2, a3⟩ := hIcc w h1 h2
    have hwk : w.val.2 ≤ D.k w.val.1 := w.prop
    refine ⟨by omega, ?_⟩
    rw [inf_eq hD hL]
    apply Subtype.ext
    show (w.val.1 ⊓ x.val.1, min (D.k (w.val.1 ⊓ x.val.1)) (min (D.κ (w.val.1 ⊓ x.val.1) w.val.1 + w.val.2)
      (D.κ (w.val.1 ⊓ x.val.1) x.val.1 + x.val.2))) = (w.val.1, w.val.2 - 1)
    rw [inf_eq_left.mpr a2, kappa_self hD]
    congr 1
    omega
  have hproj : ∀ w : GapLat D, z ≤ w → w ≤ x' → (w ⊓ x).val.1 = w.val.1 := by
    intro w h1 h2
    obtain ⟨_, he⟩ := hwx w h1 h2
    rw [he]
    rfl
  -- `z ⊓ x`
  have hzx_eq : (z ⊓ x).val.1 = z.val.1 ∧ (z ⊓ x).val.2 = z.val.2 - 1 := by
    obtain ⟨_, he⟩ := hwx z le_rfl hzx'
    rw [he]
    exact ⟨rfl, rfl⟩
  -- the lower half of `[z ⊓ x, x']`
  have hlow : ∀ y : GapLat D, z ⊓ x ≤ y → y ≤ x' → ¬ z ≤ y → ∃ w : GapLat D, z ≤ w ∧ w ≤ x' ∧ w ⊓ x = y := by
    intro y h1 h2 hzy
    have g1 : (z ⊓ x).val.1 ≤ y.val.1 ∧ (z ⊓ x).val.2 ≤ D.κ (z ⊓ x).val.1 y.val.1 + y.val.2 := (hL _ _).mp h1
    rw [hzx_eq.1, hzx_eq.2] at g1
    have g2 : y.val.1 ≤ x'.val.1 ∧ y.val.2 ≤ D.κ y.val.1 x'.val.1 + x'.val.2 := (hL _ _).mp h2
    rw [← hm1, hi1] at g2
    have hsp := hsplit y.val.1 g1.1 g2.1
    have hy2 : y.val.2 = D.κ y.val.1 x.val.1 + x.val.2 := by
      by_contra hne
      exact hzy ((hL _ _).mpr ⟨g1.1, by omega⟩)
    have hyk : y.val.2 ≤ D.k y.val.1 := y.prop
    have hwk : y.val.2 + 1 ≤ D.k y.val.1 := by
      have := k_sub_le hD g1.1
      have := kappa_le hD g1.1
      omega
    let w : GapLat D := gpt y.val.1 (y.val.2 + 1) hwk
    have hzw : z ≤ w := (hL _ _).mpr ⟨g1.1, show z.val.2 ≤ D.κ z.val.1 y.val.1 + (y.val.2 + 1) by omega⟩
    have hwx' : w ≤ x' := (hL _ _).mpr ⟨show y.val.1 ≤ x'.val.1 by rw [← hm1]; exact g2.1,
      show y.val.2 + 1 ≤ D.κ y.val.1 x'.val.1 + x'.val.2 by rw [← hm1, hi1]; omega⟩
    refine ⟨w, hzw, hwx', ?_⟩
    obtain ⟨_, he⟩ := hwx w hzw hwx'
    rw [he]
    apply Subtype.ext
    show (y.val.1, y.val.2 + 1 - 1) = y.val
    exact Prod.ext rfl (show y.val.2 + 1 - 1 = y.val.2 by omega)
  refine ⟨fun a b h1 h2 hab => ?_, ?_, fun w h1 h2 => ?_⟩
  · -- no vertical cover in `[z, x']`
    by_contra hne
    have heq : a.val.1 = b.val.1 := (gapAssign_true_iff a b).mp (by simpa using hne)
    have ha := hIcc a h1 (hab.le.trans h2)
    have hb := hIcc b (h1.trans hab.le) h2
    rw [← heq] at hb
    exact hab.lt.ne (Subtype.ext (Prod.ext heq (by omega)))
  · -- the isomorphism `[z, x'] × 2 ≃o [z ⊓ x, x']`
    let f : Set.Icc z x' × Bool → Set.Icc (z ⊓ x) x' := fun p =>
      cond p.2 ⟨p.1.val, inf_le_left.trans p.1.prop.1, p.1.prop.2⟩
        ⟨p.1.val ⊓ x, inf_le_inf_right x p.1.prop.1, inf_le_left.trans p.1.prop.2⟩
    have hf : ∀ p q, f p ≤ f q ↔ p ≤ q := by
      rintro ⟨w, b⟩ ⟨w', b'⟩
      have hw1 := w.prop.1
      have hw2 := w.prop.2
      have hw1' := w'.prop.1
      have hw2' := w'.prop.2
      cases b <;> cases b'
      · refine ⟨fun h => ⟨?_, le_rfl⟩, fun h => inf_le_inf_right x (show w.val ≤ w'.val from h.1)⟩
        have h' : (w.val ⊓ x).val.1 ≤ (w'.val ⊓ x).val.1 := ((hL _ _).mp h).1
        rw [hproj w.val hw1 hw2, hproj w'.val hw1' hw2'] at h'
        exact hK w.val w'.val hw1 hw2 hw1' hw2' h'
      · refine ⟨fun h => ⟨?_, show false ≤ true by decide⟩,
          fun h => inf_le_left.trans (show w.val ≤ w'.val from h.1)⟩
        have h' : (w.val ⊓ x).val.1 ≤ w'.val.val.1 := ((hL _ _).mp h).1
        rw [hproj w.val hw1 hw2] at h'
        exact hK w.val w'.val hw1 hw2 hw1' hw2' h'
      · refine ⟨fun h => absurd (hw1.trans ((show w.val ≤ w'.val ⊓ x from h).trans inf_le_right)) hzx,
          fun h => absurd h.2 (show ¬ (true ≤ false) by decide)⟩
      · exact ⟨fun h => ⟨h, le_rfl⟩, fun h => h.1⟩
    have hsurj : Function.Surjective f := by
      intro y
      by_cases hzy : z ≤ y.val
      · exact ⟨(⟨y.val, hzy, y.prop.2⟩, true), rfl⟩
      · obtain ⟨w, hzw, hwx', hwy⟩ := hlow y.val y.prop.1 y.prop.2 hzy
        exact ⟨(⟨w, hzw, hwx'⟩, false), Subtype.ext hwy⟩
    exact ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hsurj, fun _ => rfl, fun _ => rfl⟩
  · -- `w ⊓ x ⋖ w` is a vertical cover
    obtain ⟨hk, he⟩ := hwx w h1 h2
    obtain ⟨a1, a2, a3⟩ := hIcc w h1 h2
    rw [he]
    have hwk : w.val.2 ≤ D.k w.val.1 := w.prop
    have hk' : w.val.2 - 1 + 1 ≤ D.k w.val.1 := by omega
    have hc := vert_covBy hD hL w.val.1 (w.val.2 - 1) hk'
    have hw : gpt w.val.1 (w.val.2 - 1 + 1) hk' = w :=
      Subtype.ext (Prod.ext rfl (show w.val.2 - 1 + 1 = w.val.2 by omega))
    rw [hw] at hc
    exact ⟨hc, (gapAssign_true_iff _ _).mpr rfl⟩

end Gap

open Gap

/-- **Theorem `thm:gappatterns`, (iii) ⇒ (ii)**. -/
theorem gap_iii_ii : stmt_gap_iii_ii := by
  intro D hD instL instB hL
  have h3 : IsAdmissible3 (GapLat D) gapAssign := ⟨gap_A1 hD hL, gap_A3 hD hL, gap_A4 hD hL⟩
  refine ⟨h3.1, ?_, h3.2.1, h3.2.2⟩
  rintro a b ⟨n, c, hc, h1⟩ m d hd i hi
  have hle1 : a ≤ d i := hd.1 ▸ DoubCore.isMaxChain_le_of_le hd (Nat.zero_le i) hi.le
  have hle2 : d (i + 1) ≤ b := hd.2.1 ▸ DoubCore.isMaxChain_le_of_le hd hi le_rfl
  exact oneCov_of_chain h3 hc h1 hle1 hle2 (hd.2.2 i hi)

end ISP
