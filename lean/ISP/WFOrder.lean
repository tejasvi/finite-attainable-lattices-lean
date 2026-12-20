import ISP.Spec22

/-!
# Well-order extensions and generating sets for well-founded posets on `ℕ`

This file provides two order-theoretic ingredients for the finite-`Ξ` construction of
Theorem 11.1 (`ISP/Spec22.lean`):
1. `exists_wf_linearOrder_ext`: any well-founded partial order `ord` on `ℕ` extends to a
   well-order `wo : LinearOrder ℕ` (`WellFounded wo.lt`), ordered by `(hwf.rank p, p)`
   lexicographically.
2. `exists_genSets`: when `Ξ = {q | κ q = false}` is a finite chain under `ord`, there exist
   generating sets `G : ℕ → Set ℕ` with `G p ⊆ {q | ord.lt q p}`, every `q < p` dominated by
   some `g ∈ G p`, and condition `(†)`: any `q` belongs to `G p` for at most one `p ∈ Ξ`.
-/

namespace ISP
namespace WFDataProof

/-- Every well-founded partial order on `ℕ` extends to a well-order on `ℕ`. -/
theorem exists_wf_linearOrder_ext (ord : PartialOrder ℕ) (hwf : WellFounded ord.lt) :
    ∃ wo : LinearOrder ℕ, WellFounded wo.lt ∧ ∀ q p, ord.lt q p → wo.lt q p := by
  classical
  let r : ℕ → Ordinal.{0} := hwf.rank
  let lt' : ℕ → ℕ → Prop := fun a b => r a < r b ∨ (r a = r b ∧ a < b)
  let le' : ℕ → ℕ → Prop := fun a b => lt' a b ∨ a = b
  have hlt_irrefl : ∀ a, ¬ lt' a a := fun a h => by
    rcases h with h | ⟨_, h⟩
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  have hlt_trans : ∀ {a b c}, lt' a b → lt' b c → lt' a c := by
    intro a b c h1 h2
    rcases h1 with h1 | ⟨he1, h1⟩ <;> rcases h2 with h2 | ⟨he2, h2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, lt_trans h1 h2⟩
  have hlt_asymm : ∀ {a b}, lt' a b → ¬ lt' b a := fun h1 h2 => hlt_irrefl _ (hlt_trans h1 h2)
  have hlt_tri : ∀ a b, lt' a b ∨ a = b ∨ lt' b a := by
    intro a b
    rcases lt_trichotomy (r a) (r b) with h | he | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy a b with h' | rfl | h'
      · exact Or.inl (Or.inr ⟨he, h'⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨he.symm, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  let decLE : DecidableRel le' := Classical.decRel le'
  let decLT : DecidableRel lt' := Classical.decRel lt'
  let wo : LinearOrder ℕ :=
    { le := le'
      lt := lt'
      le_refl := fun _ => Or.inr rfl
      le_trans := fun _ _ _ h1 h2 => by
        rcases h1 with h1 | rfl
        · rcases h2 with h2 | rfl
          · exact Or.inl (hlt_trans h1 h2)
          · exact Or.inl h1
        · exact h2
      le_antisymm := fun _ _ h1 h2 => by
        rcases h1 with h1 | rfl
        · rcases h2 with h2 | rfl
          · exact absurd h2 (hlt_asymm h1)
          · rfl
        · rfl
      lt_iff_le_not_ge := fun _ _ => by
        constructor
        · intro h
          refine ⟨Or.inl h, fun h2 => ?_⟩
          rcases h2 with h2 | rfl
          · exact hlt_asymm h h2
          · exact hlt_irrefl _ h
        · rintro ⟨h1 | rfl, h2⟩
          · exact h1
          · exact absurd (Or.inr rfl) h2
      le_total := fun a b => by
        rcases hlt_tri a b with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl h)
      toDecidableLE := decLE
      toDecidableEq := inferInstance
      toDecidableLT := decLT
      min := fun a b => @ite _ (le' a b) (decLE a b) a b
      max := fun a b => @ite _ (le' a b) (decLE a b) b a
      min_def := fun _ _ => rfl
      max_def := fun _ _ => rfl
      compare := fun a b => @compareOfLessAndEq ℕ a b ⟨lt'⟩ (decLT a b) inferInstance
      compare_eq_compareOfLessAndEq := fun _ _ => rfl }
  have hwf_prod : WellFounded (Prod.Lex (· < ·) (· < ·) : Ordinal.{0} × ℕ → Ordinal.{0} × ℕ → Prop) :=
    WellFounded.prod_lex wellFounded_lt wellFounded_lt
  have hwf_lt' : WellFounded wo.lt := by
    have hinv : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) (fun a : ℕ => (r a, a))) :=
      InvImage.wf (fun a : ℕ => (r a, a)) hwf_prod
    have heq : wo.lt = InvImage (Prod.Lex (· < ·) (· < ·)) (fun a : ℕ => (r a, a)) := by
      funext a b
      exact propext (@Prod.lex_def _ _ (· < ·) (· < ·) (r a, a) (r b, b)).symm
    rw [heq]
    exact hinv
  refine ⟨wo, hwf_lt', fun q p hqp => ?_⟩
  exact Or.inl (hwf.rank_lt_of_rel hqp)

/-- Generating sets `G p ⊆ {q | ord.lt q p}` for a finite chain `Ξ = {q | κ q = false}`,
satisfying condition `(†)` (each `q` lies in `G p` for at most one `p ∈ Ξ`). -/
theorem exists_genSets (ord : PartialOrder ℕ) (κ : ℕ → Bool)
    (hfin : Set.Finite {q : ℕ | κ q = false})
    (hchain : ∀ a b, κ a = false → κ b = false → ord.le a b ∨ ord.le b a) :
    ∃ G : ℕ → Set ℕ,
      (∀ p q, q ∈ G p → ord.lt q p) ∧
      (∀ p q, ord.lt q p → ∃ g ∈ G p, ord.le q g) ∧
      ∀ q p₁ p₂, κ p₁ = false → κ p₂ = false → q ∈ G p₁ → q ∈ G p₂ → p₁ = p₂ := by
  classical
  let Ξf : Finset ℕ := hfin.toFinset
  have hmemΞ : ∀ x, x ∈ Ξf ↔ κ x = false := fun x => by simp [Ξf]
  let below : ℕ → Finset ℕ := fun p => Ξf.filter (fun x => ord.lt x p)
  have hmemBelow : ∀ p x, x ∈ below p ↔ κ x = false ∧ ord.lt x p := fun p x => by
    simp [below, hmemΞ]
  have hexMax : ∀ p, (below p).Nonempty →
      ∃ m ∈ below p, ∀ x ∈ below p, ord.le x m := by
    intro p hne
    have hstep : ∀ s : Finset ℕ, s.Nonempty → (∀ a ∈ s, ∀ b ∈ s, ord.le a b ∨ ord.le b a) →
        ∃ m ∈ s, ∀ x ∈ s, ord.le x m := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a s ha ih =>
        intro _ hch
        by_cases hs : s.Nonempty
        · obtain ⟨m, hm, hmax⟩ := ih hs fun x hx y hy =>
            hch x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
          rcases hch a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm) with hle | hle
          · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact hle
            · exact hmax x hxs
          · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact ord.le_refl _
            · exact ord.le_trans _ _ _ (hmax x hxs) hle
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          exact ⟨a, Finset.mem_singleton_self a, fun x hx => by
            rw [Finset.mem_singleton.mp hx]; exact ord.le_refl _⟩
    exact hstep (below p) hne fun a ha b hb =>
      hchain a b ((hmemBelow p a).mp ha).1 ((hmemBelow p b).mp hb).1
  let G : ℕ → Set ℕ := fun p =>
    if h : κ p = false ∧ (below p).Nonempty then
      let m := Classical.choose (hexMax p h.2)
      {q : ℕ | q = m ∨ (ord.lt q p ∧ ¬ ord.le q m)}
    else
      {q : ℕ | ord.lt q p}
  refine ⟨G, ?_, ?_, ?_⟩
  · intro p q hq
    simp only [G] at hq
    split_ifs at hq with h
    · rcases hq with rfl | ⟨hlt, _⟩
      · exact ((hmemBelow p _).mp (Classical.choose_spec (hexMax p h.2)).1).2
      · exact hlt
    · exact hq
  · intro p q hqp
    by_cases h : κ p = false ∧ (below p).Nonempty
    · let m := Classical.choose (hexMax p h.2)
      by_cases hqm : ord.le q m
      · refine ⟨m, ?_, hqm⟩
        simp only [G, h]
        exact Or.inl rfl
      · refine ⟨q, ?_, ord.le_refl q⟩
        simp only [G, h]
        exact Or.inr ⟨hqp, hqm⟩
    · refine ⟨q, ?_, ord.le_refl q⟩
      simp only [G, h, ↓reduceDIte]
      exact hqp
  · intro q p₁ p₂ hκ₁ hκ₂ hq₁ hq₂
    have hlt_imp : ∀ a b, κ a = false → κ b = false → ord.lt a b →
        q ∈ G a → q ∈ G b → False := by
      intro a b hκa hκb hab hqa hqb
      have hqa_lt : ord.lt q a := by
        simp only [G] at hqa
        split_ifs at hqa with h
        · rcases hqa with rfl | ⟨hlt, _⟩
          · exact ((hmemBelow a _).mp (Classical.choose_spec (hexMax a h.2)).1).2
          · exact hlt
        · exact hqa
      have ha_below : a ∈ below b := (hmemBelow b a).mpr ⟨hκa, hab⟩
      have hb_cond : κ b = false ∧ (below b).Nonempty := ⟨hκb, ⟨a, ha_below⟩⟩
      simp only [G, hb_cond] at hqb
      set m := Classical.choose (hexMax b hb_cond.2)
      have hm_max : ∀ x ∈ below b, ord.le x m := (Classical.choose_spec (hexMax b hb_cond.2)).2
      have ham : ord.le a m := hm_max a ha_below
      have hqm_lt : ord.lt q m := @lt_of_lt_of_le ℕ ord.toPreorder _ _ _ hqa_lt ham
      rcases hqb with rfl | ⟨_, hnle⟩
      · exact @lt_irrefl ℕ ord.toPreorder _ hqm_lt
      · exact hnle (@le_of_lt ℕ ord.toPreorder _ _ hqm_lt)
    by_contra hne
    rcases hchain p₁ p₂ hκ₁ hκ₂ with hle | hle
    · exact hlt_imp p₁ p₂ hκ₁ hκ₂ (@lt_of_le_of_ne ℕ ord _ _ hle hne) hq₁ hq₂
    · exact hlt_imp p₂ p₁ hκ₂ hκ₁ (@lt_of_le_of_ne ℕ ord _ _ hle (Ne.symm hne)) hq₂ hq₁

end WFDataProof
end ISP
