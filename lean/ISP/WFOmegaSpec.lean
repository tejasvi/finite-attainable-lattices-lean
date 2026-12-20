import ISP.WFOmegaOrd
import ISP.WFFinAux

/-!
# Theorem 11.1 (`ω + k` case): context, generating sets `G_p`, and `GoodOmega` interface

Packages the combinatorial context `WFOmegaCtx` of a countably infinite well-founded poset on `ℕ`
whose 1-dimensional chain `Ξ = R ⊔ F` has order type `ω + k` (`R = range r`, `F = range f`),
together with:
* the set `𝒰` of upper bounds of `R`, its minimal elements `min𝒰`, and the case split `(C1)` vs
  `(C2)` (`f 0 ∈ min𝒰`);
* the generating sets `G p ⊆ ↓° p` of (ii) (`main.tex` l.2021–2030), together with their
  generating and source-uniqueness properties;
* the bundled data predicate `WFOmegaCtx.GoodOmega d` carrying `d.GoodBase`, dual test vectors
  `(v, φ)`, `ζ`-decay with `barRatioConst (2*s + 2*k + 3)`, exact coupling formulas, and the
  positive antitone weights `w_j` and `χ_j` of (iii).
-/

namespace ISP

open scoped InnerProductSpace
open Filter

namespace WFOmegaProof

open CountOp DistG57 WFFinProof

/-! ### Combinatorial context `WFOmegaCtx` for `δ⁻¹(1)` of type `ω + k` -/

/-- Combinatorial context on `ℕ` for a well-founded poset with `δ⁻¹(1) = R ⊔ F` of type `ω + k`. -/
structure WFOmegaCtx where
  ord : PartialOrder ℕ
  hwf : WellFounded ord.lt
  κ : ℕ → Bool
  k : ℕ
  r : ℕ → ℕ
  f : Fin k → ℕ
  hr : ∀ j₁ j₂, j₁ < j₂ → ord.lt (r j₁) (r j₂)
  hf : ∀ a₁ a₂ : Fin k, a₁ < a₂ → ord.lt (f a₁) (f a₂)
  hrf : ∀ j (a : Fin k), ord.lt (r j) (f a)
  hκ : {q : ℕ | κ q = false} = Set.range r ∪ Set.range f

namespace WFOmegaCtx

variable (ctx : WFOmegaCtx)

/-- The `ω`-part `R = range r` of `Ξ`. -/
def R : Set ℕ := Set.range ctx.r

/-- The finite top part `F = range f` of `Ξ`. -/
def F : Set ℕ := Set.range ctx.f

/-- The set `𝒰` of upper bounds of `R`. -/
def UB : Set ℕ := {p : ℕ | ∀ j : ℕ, ctx.ord.le (ctx.r j) p}

/-- The minimal elements `min 𝒰` of `𝒰`. -/
def minUB : Set ℕ := {p : ℕ | p ∈ ctx.UB ∧ ∀ q ∈ ctx.UB, ¬ ctx.ord.lt q p}

/-- Case `(C2)`: `k > 0` and `f 0 ∈ min 𝒰`. -/
def IsC2 : Prop := ∃ hk : 0 < ctx.k, ctx.f ⟨0, hk⟩ ∈ ctx.minUB

/-- Whether `q` lies below some element of `R`. -/
def BelowR (q : ℕ) : Prop := ∃ j : ℕ, ctx.ord.le q (ctx.r j)

/-- The well-order on `ℕ` extending `ctx.ord`. -/
@[instance_reducible]
noncomputable def wo : LinearOrder ℕ := wellOrderOfWF ctx.ord ctx.hwf

theorem wo_wf : WellFounded ctx.wo.lt := wellOrderOfWF_wf ctx.ord ctx.hwf

theorem wo_extends {q p : ℕ} (h : ctx.ord.lt q p) : ctx.wo.lt q p :=
  wellOrderOfWF_extends ctx.ord ctx.hwf h

theorem r_injective : Function.Injective ctx.r := fun j₁ j₂ h => by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd h (@ne_of_lt ℕ ctx.ord.toPreorder _ _ (ctx.hr j₁ j₂ hlt))
  · rfl
  · exact absurd h (@ne_of_gt ℕ ctx.ord.toPreorder _ _ (ctx.hr j₂ j₁ hgt))

theorem f_injective : Function.Injective ctx.f := fun a₁ a₂ h => by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact absurd h (@ne_of_lt ℕ ctx.ord.toPreorder _ _ (ctx.hf a₁ a₂ hlt))
  · rfl
  · exact absurd h (@ne_of_gt ℕ ctx.ord.toPreorder _ _ (ctx.hf a₂ a₁ hgt))

theorem hr_le {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : ctx.ord.le (ctx.r j₁) (ctx.r j₂) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact ctx.ord.le_refl _
  · exact @le_of_lt ℕ ctx.ord.toPreorder _ _ (ctx.hr j₁ j₂ hlt)

theorem hf_le {a₁ a₂ : Fin ctx.k} (h : a₁ ≤ a₂) : ctx.ord.le (ctx.f a₁) (ctx.f a₂) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact ctx.ord.le_refl _
  · exact @le_of_lt ℕ ctx.ord.toPreorder _ _ (ctx.hf a₁ a₂ hlt)

theorem disjoint_R_F : Disjoint ctx.R ctx.F := by
  rw [Set.disjoint_left]
  rintro _ ⟨j, rfl⟩ ⟨a, ha⟩
  exact @lt_irrefl ℕ ctx.ord.toPreorder (ctx.r j) (ha ▸ ctx.hrf j a)

theorem finite_F : ctx.F.Finite := Set.finite_range ctx.f

theorem ncard_F_le : ctx.F.ncard ≤ ctx.k := by
  rw [F, Set.ncard_range_of_injective ctx.f_injective, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem κ_r (j : ℕ) : ctx.κ (ctx.r j) = false := by
  have h : ctx.r j ∈ {q : ℕ | ctx.κ q = false} := by rw [ctx.hκ]; exact Or.inl ⟨j, rfl⟩
  exact h

theorem κ_f (a : Fin ctx.k) : ctx.κ (ctx.f a) = false := by
  have h : ctx.f a ∈ {q : ℕ | ctx.κ q = false} := by rw [ctx.hκ]; exact Or.inr ⟨a, rfl⟩
  exact h

theorem mem_R_or_F_of_false {q : ℕ} (hq : ctx.κ q = false) : q ∈ ctx.R ∨ q ∈ ctx.F := by
  have h : q ∈ {p : ℕ | ctx.κ p = false} := hq
  rwa [ctx.hκ] at h

theorem F_subset_UB : ctx.F ⊆ ctx.UB := by
  rintro _ ⟨a, rfl⟩ j
  exact @le_of_lt ℕ ctx.ord.toPreorder _ _ (ctx.hrf j a)

theorem chain_false : ∀ a b, ctx.κ a = false → ctx.κ b = false →
    ctx.ord.le a b ∨ ctx.ord.le b a := by
  intro a b ha hb
  rcases ctx.mem_R_or_F_of_false ha with ⟨j₁, rfl⟩ | ⟨a₁, rfl⟩ <;>
    rcases ctx.mem_R_or_F_of_false hb with ⟨j₂, rfl⟩ | ⟨a₂, rfl⟩
  · rcases le_total j₁ j₂ with h | h
    · exact Or.inl (ctx.hr_le h)
    · exact Or.inr (ctx.hr_le h)
  · exact Or.inl (@le_of_lt ℕ ctx.ord.toPreorder _ _ (ctx.hrf j₁ a₂))
  · exact Or.inr (@le_of_lt ℕ ctx.ord.toPreorder _ _ (ctx.hrf j₂ a₁))
  · rcases le_total a₁ a₂ with h | h
    · exact Or.inl (ctx.hf_le h)
    · exact Or.inr (ctx.hf_le h)

theorem not_belowR_of_mem_UB {p : ℕ} (hp : p ∈ ctx.UB) : ¬ ctx.BelowR p := by
  rintro ⟨j, hj⟩
  have h1 : ctx.ord.le (ctx.r (j + 1)) p := hp (j + 1)
  have h2 : ctx.ord.le (ctx.r (j + 1)) (ctx.r j) := ctx.ord.le_trans _ _ _ h1 hj
  exact @not_le_of_gt ℕ ctx.ord.toPreorder _ _ (ctx.hr j (j + 1) (Nat.lt_succ_self j)) h2

theorem not_mem_UB_of_mem_R {q : ℕ} (hq : q ∈ ctx.R) : q ∉ ctx.UB := by
  obtain ⟨j, rfl⟩ := hq
  intro h
  exact ctx.not_belowR_of_mem_UB h ⟨j, ctx.ord.le_refl _⟩

theorem exists_minUB_le {p : ℕ} (hp : p ∈ ctx.UB) : ∃ a ∈ ctx.minUB, ctx.ord.le a p := by
  let S : Set ℕ := {q : ℕ | q ∈ ctx.UB ∧ ctx.ord.le q p}
  have hne : S.Nonempty := ⟨p, hp, ctx.ord.le_refl p⟩
  let a := ctx.hwf.min S hne
  have ha : a ∈ S := ctx.hwf.min_mem S hne
  refine ⟨a, ⟨ha.1, fun q hq => ?_⟩, ha.2⟩
  intro hqa
  exact ctx.hwf.not_lt_min S
    ⟨hq, ctx.ord.le_trans _ _ _ (@le_of_lt ℕ ctx.ord.toPreorder _ _ hqa) ha.2⟩ hqa

theorem not_ord_lt_f_of_mem_minUB {p : ℕ} (hp : p ∈ ctx.minUB) (a : Fin ctx.k) :
    ¬ ctx.ord.lt (ctx.f a) p :=
  hp.2 (ctx.f a) (ctx.F_subset_UB ⟨a, rfl⟩)

theorem not_isC2_exists_inf_minUB (hnot : ¬ ctx.IsC2) (hk : 0 < ctx.k) :
    ∃ a ∈ ctx.minUB, ctx.κ a = true ∧ ctx.ord.lt a (ctx.f ⟨0, hk⟩) := by
  obtain ⟨a, ha, hale⟩ := ctx.exists_minUB_le (ctx.F_subset_UB ⟨⟨0, hk⟩, rfl⟩)
  have hne : a ≠ ctx.f ⟨0, hk⟩ := fun h => hnot ⟨hk, h ▸ ha⟩
  have halt : ctx.ord.lt a (ctx.f ⟨0, hk⟩) := @lt_of_le_of_ne ℕ ctx.ord _ _ hale hne
  have haκ : ctx.κ a = true := by
    cases h : ctx.κ a with
    | true => rfl
    | false =>
      rcases ctx.mem_R_or_F_of_false h with haR | ⟨b, rfl⟩
      · exact absurd ha.1 (ctx.not_mem_UB_of_mem_R haR)
      · exact absurd halt (@not_lt_of_ge ℕ ctx.ord.toPreorder _ _
          (ctx.hf_le (show (⟨0, hk⟩ : Fin ctx.k) ≤ b from Nat.zero_le b.1)))
  exact ⟨a, ha, haκ, halt⟩

/-- Maximum element of `F ∩ ↓° p`, when it exists. -/
noncomputable def maxFBelow (p : ℕ) (h : ∃ a : Fin ctx.k, ctx.ord.lt (ctx.f a) p) : Fin ctx.k := by
  classical
  exact (Finset.univ.filter fun a : Fin ctx.k => ctx.ord.lt (ctx.f a) p).max'
    (by obtain ⟨a, ha⟩ := h; exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩)

theorem maxFBelow_lt {p : ℕ} (h : ∃ a : Fin ctx.k, ctx.ord.lt (ctx.f a) p) :
    ctx.ord.lt (ctx.f (ctx.maxFBelow p h)) p := by
  classical
  unfold maxFBelow
  exact (Finset.mem_filter.1
    (Finset.max'_mem (Finset.univ.filter fun a : Fin ctx.k => ctx.ord.lt (ctx.f a) p) _)).2

theorem le_maxFBelow {p : ℕ} (h : ∃ a : Fin ctx.k, ctx.ord.lt (ctx.f a) p)
    {a : Fin ctx.k} (ha : ctx.ord.lt (ctx.f a) p) : a ≤ ctx.maxFBelow p h := by
  classical
  unfold maxFBelow
  exact Finset.le_max' (Finset.univ.filter fun b : Fin ctx.k => ctx.ord.lt (ctx.f b) p) a
    (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)

/-! ### Generating sets `G p` (`main.tex` l.2021–2030) -/

/-- The generating set `G_p ⊆ ↓° p` of (ii) (`main.tex` l.2021–2030). -/
def G (p : ℕ) : Set ℕ := by
  classical
  exact
    if hR : ∃ j, p = ctx.r j then
      match Classical.choose hR with
      | 0 => {q | ctx.ord.lt q p}
      | j + 1 => {ctx.r j} ∪ {q | ctx.ord.lt q p ∧ ¬ ctx.ord.le q (ctx.r j)}
    else if hF : ∃ a : Fin ctx.k, p = ctx.f a then
      match (Classical.choose hF).1 with
      | 0 =>
        if ctx.IsC2 then {q | ctx.ord.lt q p ∧ ¬ ctx.BelowR q} ∪ ctx.R
        else {q | ctx.ord.lt q p ∧ ¬ ctx.BelowR q}
      | a + 1 =>
        if ha : a < ctx.k then
          {ctx.f ⟨a, ha⟩} ∪ {q | ctx.ord.lt q p ∧ ¬ ctx.ord.le q (ctx.f ⟨a, ha⟩)}
        else ∅
    else if p ∈ ctx.minUB then {q | ctx.ord.lt q p}
    else if p ∈ ctx.UB then
      if hFb : ∃ a : Fin ctx.k, ctx.ord.lt (ctx.f a) p then
        {ctx.f (ctx.maxFBelow p hFb)} ∪
          {q | ctx.ord.lt q p ∧ ctx.κ q = true ∧ ¬ ctx.ord.le q (ctx.f (ctx.maxFBelow p hFb))}
      else {q | ctx.ord.lt q p ∧ ctx.κ q = true}
    else {q | ctx.ord.lt q p}

theorem G_r_zero : ctx.G (ctx.r 0) = {q | ctx.ord.lt q (ctx.r 0)} := by
  classical
  unfold G
  have hR : ∃ j, ctx.r 0 = ctx.r j := ⟨0, rfl⟩
  rw [dite_eq_left hR]
  have hc : Classical.choose hR = 0 := (ctx.r_injective (Classical.choose_spec hR)).symm
  rw [hc]

theorem G_r_succ (j : ℕ) :
    ctx.G (ctx.r (j + 1)) = {ctx.r j} ∪ {q | ctx.ord.lt q (ctx.r (j + 1)) ∧ ¬ ctx.ord.le q (ctx.r j)} := by
  classical
  unfold G
  have hR : ∃ l, ctx.r (j + 1) = ctx.r l := ⟨j + 1, rfl⟩
  rw [dite_eq_left hR]
  have hc : Classical.choose hR = j + 1 := (ctx.r_injective (Classical.choose_spec hR)).symm
  rw [hc]

open Classical in
theorem G_f_zero (hk : 0 < ctx.k) :
    ctx.G (ctx.f ⟨0, hk⟩) =
      if ctx.IsC2 then {q | ctx.ord.lt q (ctx.f ⟨0, hk⟩) ∧ ¬ ctx.BelowR q} ∪ ctx.R
      else {q | ctx.ord.lt q (ctx.f ⟨0, hk⟩) ∧ ¬ ctx.BelowR q} := by
  unfold G
  have hR : ¬ ∃ j, ctx.f ⟨0, hk⟩ = ctx.r j := fun ⟨j, hj⟩ =>
    Set.disjoint_left.1 ctx.disjoint_R_F ⟨j, hj.symm⟩ ⟨⟨0, hk⟩, rfl⟩
  have hF : ∃ a : Fin ctx.k, ctx.f ⟨0, hk⟩ = ctx.f a := ⟨⟨0, hk⟩, rfl⟩
  rw [dite_eq_right hR, dite_eq_left hF]
  have hc : Classical.choose hF = ⟨0, hk⟩ := (ctx.f_injective (Classical.choose_spec hF)).symm
  rw [hc]

theorem G_f_succ (a : ℕ) (ha : a + 1 < ctx.k) :
    ctx.G (ctx.f ⟨a + 1, ha⟩) =
      {ctx.f ⟨a, Nat.lt_of_succ_lt ha⟩} ∪
        {q | ctx.ord.lt q (ctx.f ⟨a + 1, ha⟩) ∧ ¬ ctx.ord.le q (ctx.f ⟨a, Nat.lt_of_succ_lt ha⟩)} := by
  classical
  unfold G
  have hR : ¬ ∃ j, ctx.f ⟨a + 1, ha⟩ = ctx.r j := fun ⟨j, hj⟩ =>
    Set.disjoint_left.1 ctx.disjoint_R_F ⟨j, hj.symm⟩ ⟨⟨a + 1, ha⟩, rfl⟩
  have hF : ∃ b : Fin ctx.k, ctx.f ⟨a + 1, ha⟩ = ctx.f b := ⟨⟨a + 1, ha⟩, rfl⟩
  rw [dite_eq_right hR, dite_eq_left hF]
  have hc : Classical.choose hF = ⟨a + 1, ha⟩ := (ctx.f_injective (Classical.choose_spec hF)).symm
  rw [hc]
  simp only [dite_eq_left (Nat.lt_of_succ_lt ha)]

theorem G_inf_minUB {p : ℕ} (hp : ctx.κ p = true) (hmin : p ∈ ctx.minUB) :
    ctx.G p = {q | ctx.ord.lt q p} := by
  classical
  unfold G
  have hR : ¬ ∃ j, p = ctx.r j := fun ⟨j, hj⟩ => by
    have := ctx.κ_r j; rw [← hj, hp] at this; exact Bool.noConfusion this
  have hF : ¬ ∃ a : Fin ctx.k, p = ctx.f a := fun ⟨a, ha⟩ => by
    have := ctx.κ_f a; rw [← ha, hp] at this; exact Bool.noConfusion this
  rw [dite_eq_right hR, dite_eq_right hF, ite_eq_left hmin]

open Classical in
theorem G_inf_UB_not_min {p : ℕ} (hp : ctx.κ p = true) (hUB : p ∈ ctx.UB)
    (hnmin : p ∉ ctx.minUB) :
    ctx.G p =
      if hFb : ∃ a : Fin ctx.k, ctx.ord.lt (ctx.f a) p then
        {ctx.f (ctx.maxFBelow p hFb)} ∪
          {q | ctx.ord.lt q p ∧ ctx.κ q = true ∧ ¬ ctx.ord.le q (ctx.f (ctx.maxFBelow p hFb))}
      else {q | ctx.ord.lt q p ∧ ctx.κ q = true} := by
  unfold G
  have hR : ¬ ∃ j, p = ctx.r j := fun ⟨j, hj⟩ => by
    have := ctx.κ_r j; rw [← hj, hp] at this; exact Bool.noConfusion this
  have hF : ¬ ∃ a : Fin ctx.k, p = ctx.f a := fun ⟨a, ha⟩ => by
    have := ctx.κ_f a; rw [← ha, hp] at this; exact Bool.noConfusion this
  rw [dite_eq_right hR, dite_eq_right hF, ite_eq_right hnmin, ite_eq_left hUB]

theorem G_inf_not_UB {p : ℕ} (hp : ctx.κ p = true) (hnUB : p ∉ ctx.UB) :
    ctx.G p = {q | ctx.ord.lt q p} := by
  classical
  unfold G
  have hR : ¬ ∃ j, p = ctx.r j := fun ⟨j, hj⟩ => by
    have := ctx.κ_r j; rw [← hj, hp] at this; exact Bool.noConfusion this
  have hF : ¬ ∃ a : Fin ctx.k, p = ctx.f a := fun ⟨a, ha⟩ => by
    have := ctx.κ_f a; rw [← ha, hp] at this; exact Bool.noConfusion this
  have hnmin : p ∉ ctx.minUB := fun h => hnUB h.1
  rw [dite_eq_right hR, dite_eq_right hF, ite_eq_right hnmin, ite_eq_right hnUB]

theorem ord_lt_of_mem_G {p q : ℕ} (hq : q ∈ ctx.G p) : ctx.ord.lt q p := by
  cases hp : ctx.κ p with
  | false =>
    rcases ctx.mem_R_or_F_of_false hp with ⟨j, rfl⟩ | ⟨⟨a, ha⟩, rfl⟩
    · rcases j with _ | j
      · rw [ctx.G_r_zero] at hq; exact hq
      · rw [ctx.G_r_succ] at hq
        rcases hq with rfl | hq'
        · exact ctx.hr j (j + 1) (Nat.lt_succ_self j)
        · exact hq'.1
    · rcases a with _ | a
      · rw [ctx.G_f_zero ha] at hq
        split_ifs at hq
        · rcases hq with hq' | ⟨j, rfl⟩
          · exact hq'.1
          · exact ctx.hrf j ⟨0, ha⟩
        · exact hq.1
      · rw [ctx.G_f_succ a ha] at hq
        rcases hq with rfl | hq'
        · exact ctx.hf ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a + 1, ha⟩ (Nat.lt_succ_self a)
        · exact hq'.1
  | true =>
    by_cases hmin : p ∈ ctx.minUB
    · rw [ctx.G_inf_minUB hp hmin] at hq; exact hq
    · by_cases hUB : p ∈ ctx.UB
      · rw [ctx.G_inf_UB_not_min hp hUB hmin] at hq
        split_ifs at hq with hFb
        · rcases hq with rfl | hq'
          · exact ctx.maxFBelow_lt hFb
          · exact hq'.1
        · exact hq.1
      · rw [ctx.G_inf_not_UB hp hUB] at hq; exact hq

/-- Every `G p` generates `↓° p`. -/
theorem G_generates {p q : ℕ} (hqp : ctx.ord.lt q p) : ∃ g ∈ ctx.G p, ctx.ord.le q g := by
  cases hp : ctx.κ p with
  | false =>
    rcases ctx.mem_R_or_F_of_false hp with ⟨j, rfl⟩ | ⟨⟨a, ha⟩, rfl⟩
    · rcases j with _ | j
      · exact ⟨q, by rw [ctx.G_r_zero]; exact hqp, ctx.ord.le_refl q⟩
      · by_cases hle : ctx.ord.le q (ctx.r j)
        · exact ⟨ctx.r j, by rw [ctx.G_r_succ]; exact Or.inl rfl, hle⟩
        · exact ⟨q, by rw [ctx.G_r_succ]; exact Or.inr ⟨hqp, hle⟩, ctx.ord.le_refl q⟩
    · rcases a with _ | a
      · by_cases hbr : ctx.BelowR q
        · obtain ⟨j, hj⟩ := hbr
          by_cases hc2 : ctx.IsC2
          · exact ⟨ctx.r j, by rw [ctx.G_f_zero ha, ite_eq_left hc2]; exact Or.inr ⟨j, rfl⟩, hj⟩
          · obtain ⟨b, hb, -, hblt⟩ := ctx.not_isC2_exists_inf_minUB hc2 ha
            refine ⟨b, ?_, ctx.ord.le_trans _ _ _ hj (hb.1 j)⟩
            rw [ctx.G_f_zero ha, ite_eq_right hc2]
            exact ⟨hblt, ctx.not_belowR_of_mem_UB hb.1⟩
        · refine ⟨q, ?_, ctx.ord.le_refl q⟩
          rw [ctx.G_f_zero ha]
          split_ifs
          · exact Or.inl ⟨hqp, hbr⟩
          · exact ⟨hqp, hbr⟩
      · by_cases hle : ctx.ord.le q (ctx.f ⟨a, Nat.lt_of_succ_lt ha⟩)
        · exact ⟨ctx.f ⟨a, Nat.lt_of_succ_lt ha⟩, by rw [ctx.G_f_succ a ha]; exact Or.inl rfl, hle⟩
        · exact ⟨q, by rw [ctx.G_f_succ a ha]; exact Or.inr ⟨hqp, hle⟩, ctx.ord.le_refl q⟩
  | true =>
    by_cases hmin : p ∈ ctx.minUB
    · exact ⟨q, by rw [ctx.G_inf_minUB hp hmin]; exact hqp, ctx.ord.le_refl q⟩
    · by_cases hUB : p ∈ ctx.UB
      · rw [ctx.G_inf_UB_not_min hp hUB hmin]
        split_ifs with hFb
        · by_cases hle : ctx.ord.le q (ctx.f (ctx.maxFBelow p hFb))
          · exact ⟨ctx.f (ctx.maxFBelow p hFb), Or.inl rfl, hle⟩
          · have hqtrue : ctx.κ q = true := by
              cases hq : ctx.κ q with
              | true => rfl
              | false =>
                rcases ctx.mem_R_or_F_of_false hq with ⟨j, rfl⟩ | ⟨b, rfl⟩
                · exact absurd (@le_of_lt ℕ ctx.ord.toPreorder _ _ (ctx.hrf j _)) hle
                · exact absurd (ctx.hf_le (ctx.le_maxFBelow hFb hqp)) hle
            exact ⟨q, Or.inr ⟨hqp, hqtrue, hle⟩, ctx.ord.le_refl q⟩
        · cases hq : ctx.κ q with
          | true => exact ⟨q, ⟨hqp, hq⟩, ctx.ord.le_refl q⟩
          | false =>
            rcases ctx.mem_R_or_F_of_false hq with ⟨j, rfl⟩ | ⟨b, rfl⟩
            · obtain ⟨a, hamin, hap⟩ := ctx.exists_minUB_le hUB
              have hne : a ≠ p := fun h => hmin (h ▸ hamin)
              have halt : ctx.ord.lt a p := @lt_of_le_of_ne ℕ ctx.ord _ _ hap hne
              have hatrue : ctx.κ a = true := by
                cases h : ctx.κ a with
                | true => rfl
                | false =>
                  rcases ctx.mem_R_or_F_of_false h with haR | ⟨b, rfl⟩
                  · exact absurd hamin.1 (ctx.not_mem_UB_of_mem_R haR)
                  · exact absurd ⟨b, halt⟩ hFb
              exact ⟨a, ⟨halt, hatrue⟩, hamin.1 j⟩
            · exact absurd ⟨b, hqp⟩ hFb
      · exact ⟨q, by rw [ctx.G_inf_not_UB hp hUB]; exact hqp, ctx.ord.le_refl q⟩

/-- Every infinite block `q` lies in `G p` for at most one 1-dimensional `p`. -/
theorem unique_oneDim_source_of_inf {q p₁ p₂ : ℕ} (hq : ctx.κ q = true)
    (hp₁ : ctx.κ p₁ = false) (hp₂ : ctx.κ p₂ = false)
    (h1 : q ∈ ctx.G p₁) (h2 : q ∈ ctx.G p₂) : p₁ = p₂ := by
  by_contra hne
  have haux : ∀ a b, ctx.κ a = false → ctx.κ b = false → ctx.ord.lt a b →
      q ∈ ctx.G a → q ∈ ctx.G b → False := by
    intro a b ha hb hab hqa hqb
    have hqlt : ctx.ord.lt q a := ctx.ord_lt_of_mem_G hqa
    rcases ctx.mem_R_or_F_of_false hb with ⟨j, rfl⟩ | ⟨⟨m, hm⟩, rfl⟩
    · rcases j with _ | j
      · rcases ctx.mem_R_or_F_of_false ha with ⟨l, rfl⟩ | ⟨c, rfl⟩
        · exact @not_lt_of_ge ℕ ctx.ord.toPreorder _ _ (ctx.hr_le (Nat.zero_le l)) hab
        · exact @lt_irrefl ℕ ctx.ord.toPreorder _ (@lt_trans ℕ ctx.ord.toPreorder _ _ _ hab
            (ctx.hrf 0 c))
      · rw [ctx.G_r_succ] at hqb
        rcases hqb with rfl | ⟨_, hnot⟩
        · have := ctx.κ_r j; rw [hq] at this; exact Bool.noConfusion this
        · rcases ctx.mem_R_or_F_of_false ha with ⟨l, rfl⟩ | ⟨c, rfl⟩
          · have hlj : l ≤ j := by
              by_contra h
              have h1 := ctx.hr_le (j₁ := j + 1) (j₂ := l) (Nat.succ_le_of_lt (not_le.1 h))
              exact @not_lt_of_ge ℕ ctx.ord.toPreorder _ _ h1 hab
            exact hnot (ctx.ord.le_trans _ _ _ (@le_of_lt ℕ ctx.ord.toPreorder _ _ hqlt)
              (ctx.hr_le hlj))
          · exact @lt_irrefl ℕ ctx.ord.toPreorder _ (@lt_trans ℕ ctx.ord.toPreorder _ _ _ hab
              (ctx.hrf (j + 1) c))
    · rcases m with _ | m
      · rw [ctx.G_f_zero hm] at hqb
        have hnot : ¬ ctx.BelowR q := by
          split_ifs at hqb
          · rcases hqb with ⟨_, hbr⟩ | ⟨j, rfl⟩
            · exact hbr
            · have := ctx.κ_r j; rw [hq] at this; exact Bool.noConfusion this
          · exact hqb.2
        rcases ctx.mem_R_or_F_of_false ha with ⟨j, rfl⟩ | ⟨c, rfl⟩
        · exact hnot ⟨j, @le_of_lt ℕ ctx.ord.toPreorder _ _ hqlt⟩
        · exact @not_lt_of_ge ℕ ctx.ord.toPreorder _ _
            (ctx.hf_le (show (⟨0, hm⟩ : Fin ctx.k) ≤ c from Nat.zero_le c.1)) hab
      · rw [ctx.G_f_succ m hm] at hqb
        rcases hqb with rfl | ⟨_, hnot⟩
        · have := ctx.κ_f ⟨m, Nat.lt_of_succ_lt hm⟩; rw [hq] at this; exact Bool.noConfusion this
        · rcases ctx.mem_R_or_F_of_false ha with ⟨j, rfl⟩ | ⟨c, rfl⟩
          · exact hnot (ctx.ord.le_trans _ _ _ (@le_of_lt ℕ ctx.ord.toPreorder _ _ hqlt)
              (@le_of_lt ℕ ctx.ord.toPreorder _ _ (ctx.hrf j _)))
          · have hcm : c ≤ ⟨m, Nat.lt_of_succ_lt hm⟩ := by
              by_contra h
              have h1 := ctx.hf_le (a₁ := ⟨m + 1, hm⟩) (a₂ := c)
                (Nat.succ_le_of_lt (not_le.1 h))
              exact @not_lt_of_ge ℕ ctx.ord.toPreorder _ _ h1 hab
            exact hnot (ctx.ord.le_trans _ _ _ (@le_of_lt ℕ ctx.ord.toPreorder _ _ hqlt)
              (ctx.hf_le hcm))
  rcases ctx.chain_false p₁ p₂ hp₁ hp₂ with h12 | h21
  · exact haux p₁ p₂ hp₁ hp₂ (@lt_of_le_of_ne ℕ ctx.ord _ _ h12 hne) h1 h2
  · exact haux p₂ p₁ hp₂ hp₁ (@lt_of_le_of_ne ℕ ctx.ord _ _ h21 (Ne.symm hne)) h2 h1

/-- Every `q ∈ F` lies in `G p` for a 1-dimensional `p` iff `p` is its immediate successor in `F`. -/
theorem mem_G_of_mem_F_oneDim {a : Fin ctx.k} {p : ℕ} (hp : ctx.κ p = false) :
    ctx.f a ∈ ctx.G p ↔ ∃ ha : a.1 + 1 < ctx.k, p = ctx.f ⟨a.1 + 1, ha⟩ := by
  constructor
  · intro h
    rcases ctx.mem_R_or_F_of_false hp with ⟨j, rfl⟩ | ⟨⟨m, hm⟩, rfl⟩
    · exact absurd (ctx.ord_lt_of_mem_G h)
        (@not_lt_of_ge ℕ ctx.ord.toPreorder _ _ (@le_of_lt ℕ ctx.ord.toPreorder _ _ (ctx.hrf j a)))
    · rcases m with _ | m
      · exact absurd (ctx.ord_lt_of_mem_G h)
          (@not_lt_of_ge ℕ ctx.ord.toPreorder _ _
            (ctx.hf_le (show (⟨0, hm⟩ : Fin ctx.k) ≤ a from Nat.zero_le a.1)))
      · rw [ctx.G_f_succ m hm] at h
        rcases h with heq | ⟨hlt, hnot⟩
        · have ham : a.1 = m := congrArg Fin.val (ctx.f_injective heq)
          exact ⟨ham ▸ hm, congrArg ctx.f (Fin.ext (by change m + 1 = a.1 + 1; omega))⟩
        · have ham : a ≤ ⟨m, Nat.lt_of_succ_lt hm⟩ := by
            by_contra hlt'
            have h1 := ctx.hf_le (a₁ := ⟨m + 1, hm⟩) (a₂ := a)
              (Nat.succ_le_of_lt (not_le.1 hlt'))
            exact @not_lt_of_ge ℕ ctx.ord.toPreorder _ _ h1 hlt
          exact absurd (ctx.hf_le ham) hnot
  · rintro ⟨ha, rfl⟩
    rw [ctx.G_f_succ a.1 ha]
    exact Or.inl rfl

/-- Every `r j ∈ R` lies in `G p` for a 1-dimensional `p` iff `p = r (j + 1)` or (`IsC2` and
`p = f 0`). -/
theorem mem_G_of_mem_R_oneDim {j p : ℕ} (hp : ctx.κ p = false) :
    ctx.r j ∈ ctx.G p ↔ p = ctx.r (j + 1) ∨ (ctx.IsC2 ∧ ∃ hk : 0 < ctx.k, p = ctx.f ⟨0, hk⟩) := by
  constructor
  · intro h
    rcases ctx.mem_R_or_F_of_false hp with ⟨l, rfl⟩ | ⟨⟨m, hm⟩, rfl⟩
    · rcases l with _ | l
      · exact absurd (ctx.ord_lt_of_mem_G h)
          (@not_lt_of_ge ℕ ctx.ord.toPreorder _ _ (ctx.hr_le (Nat.zero_le j)))
      · rw [ctx.G_r_succ] at h
        rcases h with heq | ⟨hlt, hnot⟩
        · left; rw [ctx.r_injective heq]
        · have hjl : j ≤ l := by
            by_contra hlt'
            have h1 := ctx.hr_le (j₁ := l + 1) (j₂ := j) (by omega)
            exact @not_lt_of_ge ℕ ctx.ord.toPreorder _ _ h1 hlt
          exact absurd (ctx.hr_le hjl) hnot
    · rcases m with _ | m
      · rw [ctx.G_f_zero hm] at h
        by_cases hc2 : ctx.IsC2
        · exact Or.inr ⟨hc2, hm, rfl⟩
        · rw [ite_eq_right hc2] at h
          exact absurd ⟨j, ctx.ord.le_refl _⟩ h.2
      · rw [ctx.G_f_succ m hm] at h
        rcases h with heq | ⟨_, hnot⟩
        · exact absurd (Set.disjoint_left.1 ctx.disjoint_R_F ⟨j, rfl⟩ ⟨⟨m, _⟩, heq.symm⟩) id
        · exact absurd (@le_of_lt ℕ ctx.ord.toPreorder _ _ (ctx.hrf j _)) hnot
  · rintro (rfl | ⟨hc2, hk, rfl⟩)
    · rw [ctx.G_r_succ]; exact Or.inl rfl
    · rw [ctx.G_f_zero hk, ite_eq_left hc2]; exact Or.inr ⟨j, rfl⟩

/-! ### Bundled construction predicate `GoodOmega` -/

/-- The bundled properties of the `ω + k` operator `d : WFBaseData` used by the transfinite
induction proof of Theorem 11.1 (`main.tex` l.2011–2165). -/
structure GoodOmega (d : WFBaseData) where
  ord_eq : d.ord = ctx.ord
  wo_eq : d.wo = ctx.wo
  κ_eq : d.κ = ctx.κ
  base : d.GoodBase
  v : ℕ → ell2
  φ : ℕ → ℕ → ℕ → ell2
  dualTV : ∀ p, d.κ p = true → DualTVProps (d.B p) (v p) (d.m p) (φ p)
  zeta_bd : ∀ i, d.κ i = true → ∀ s,
    d.ζ i s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((d.β i : ℂ) • d.B i) ^ s‖ ∧
    ∀ M : ℝ, (M = 0 ∨ ∃ n, 2 ≤ n ∧ d.m i n ≤ s + 2 ∧ M = ‖d.ψ i n 1‖) →
      d.ζ i s * barRatioConst ((d.β i : ℂ) • d.B i) (d.m i) (2 * s + 2 * ctx.k + 3) *
        (1 + M) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1
  coup_zero_of_notMem : ∀ q p, q ∉ ctx.G p → d.coup q p = 0
  coup_ne_zero_of_mem : ∀ q p, q ∈ ctx.G p → d.coup q p ≠ 0
  coup_false_true : ∀ q p, q ∈ ctx.G p → d.κ q = false → d.κ p = true →
    ∃ c_qp : ℝ, 0 < c_qp ∧ ∀ x : BlockSp (d.κ p),
      blockAsC (d.κ q) (d.coup q p x) = (c_qp : ℂ) * ⟪v p, blockAsEll2 (d.κ p) x⟫_ℂ
  w : ℕ → ℝ
  w_pos : ∀ j, 0 < w j
  w_anti : Antitone w
  w_le_one : ∀ j, w j ≤ 1
  w_sq : Summable fun j => w j ^ 2
  coup_R_step : ∀ j (x : BlockSp (d.κ (ctx.r (j + 1)))),
    blockAsC (d.κ (ctx.r j)) (d.coup (ctx.r j) (ctx.r (j + 1)) x) =
      (w j : ℂ) * blockAsC (d.κ (ctx.r (j + 1))) x
  χ : ℕ → ℝ
  χ_pos : ∀ j, 0 < χ j
  coup_f0_R : ctx.IsC2 → ∀ (hk : 0 < ctx.k) (j : ℕ) (x : BlockSp (d.κ (ctx.f ⟨0, hk⟩))),
    blockAsC (d.κ (ctx.r j)) (d.coup (ctx.r j) (ctx.f ⟨0, hk⟩) x) =
      (χ j : ℂ) * blockAsC (d.κ (ctx.f ⟨0, hk⟩)) x
  w_le_χ : ctx.IsC2 → ∀ j, w j ≤ χ j / ((j : ℝ) + 1)
  w_pow_A : ∀ q, d.κ q = true → ∀ b, q + 1 ≤ b →
    w (b - 1) ≤ ((2 : ℝ)⁻¹) ^ b * ‖((d.β q : ℂ) • d.B q) ^ b‖
  w_pow_ratio : ∀ q, d.κ q = true → ∀ b, q + 1 ≤ b →
    w (b - 1) * barRatioConst ((d.β q : ℂ) • d.B q) (d.m q) (2 * b + ctx.k + 2) ≤ ((2 : ℝ)⁻¹) ^ b ∧
    ∀ n, 2 ≤ n → d.m q n ≤ b + ctx.k + 3 →
      w (b - 1) * barRatioConst ((d.β q : ℂ) • d.B q) (d.m q) (2 * b + ctx.k + 2) *
        ‖φ q n 1‖ ≤ ((2 : ℝ)⁻¹) ^ b
  SR_pow_le : ∀ (hB : ∀ p, ‖d.diag p‖ ≤ 1) (b : ℕ), 1 ≤ b →
    ‖(lpProjOn d.κ ctx.R ∘L d.op hB ∘L lpProjOn d.κ ctx.R) ^ b‖ ≤ w (b - 1)

end WFOmegaCtx

end WFOmegaProof

end ISP
