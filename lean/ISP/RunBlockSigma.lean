import Mathlib.Analysis.InnerProductSpace.l2Space
import ISP.Spec23

/-!
# Lemma 11.8: singular-interval order properties and the closed set `Σ'`

For a nonempty countable well-ordered `(α, <)` and positive summable masses `m : α → ℝ` with
`L = ∑' γ, m γ`, proves the elementary order and closure properties of `cumMass m`,
`singInterval m`, `subsetMass m`, and `runSigma m = [0, L + 1] \ ⋃ γ, singInterval m γ`:
* monotonicity and upper bounds for `cumMass m` and `subsetMass m`;
* `isClosed_runSigma` and membership of `0`, `L`, `L + 1`, `cumMass m γ`, `cumMass m γ + m γ`,
  and `subsetMass m I` for every lower set `I ⊆ α`;
* `gap_eq_singInterval`: every open gap `(a, b)` of `runSigma m` equals `singInterval m γ` for
  some `γ : α`;
* `runTheta_eq_of_mem_singInterval`: `runTheta m` equals `runThetaVal m γ` on `singInterval m γ`.
-/

namespace ISP

open scoped InnerProductSpace MeasureTheory
open Filter Topology MeasureTheory

namespace RunBlockLatProof

/-- Closed complement `Σ' = [0, L + 1] \ ⋃ γ, I_γ` of the open singular intervals. -/
def runSigma {α : Type} [LinearOrder α] (m : α → ℝ) : Set ℝ :=
  {s ∈ Set.Icc (0 : ℝ) ((∑' γ, m γ) + 1) | ∀ γ : α, s ∉ singInterval m γ}

/-- Total mass `s_I = ∑_{a ∈ I} m_a` of a subset `I ⊆ α`. -/
noncomputable def subsetMass {α : Type} (m : α → ℝ) (I : Set α) : ℝ :=
  ∑' a : α, I.indicator m a

theorem totalMass_pos {α : Type} [Nonempty α] {m : α → ℝ} (hm : ∀ γ, 0 < m γ) (hsum : Summable m) :
    0 < ∑' γ, m γ := by
  let γ₀ : α := Classical.arbitrary α
  exact lt_of_lt_of_le (hm γ₀) (hsum.le_tsum γ₀ fun a _ => (hm a).le)

theorem cumMass_eq_subsetMass {α : Type} [LinearOrder α] (m : α → ℝ) (γ : α) :
    cumMass m γ = subsetMass m {a : α | a < γ} := by
  unfold cumMass subsetMass
  exact tsum_subtype {a : α | a < γ} m

theorem summable_indicator {α : Type} {m : α → ℝ} (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (I : Set α) : Summable (I.indicator m) :=
  Summable.of_nonneg_of_le (fun a => Set.indicator_nonneg (fun _ _ => (hm _).le) a)
    (fun a => Set.indicator_le_self' (fun _ _ => (hm _).le) a) hsum

theorem subsetMass_nonneg {α : Type} {m : α → ℝ} (hm : ∀ γ, 0 < m γ) (I : Set α) :
    0 ≤ subsetMass m I :=
  tsum_nonneg fun a => Set.indicator_nonneg (fun _ _ => (hm _).le) a

theorem subsetMass_mono {α : Type} {m : α → ℝ} (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    {I J : Set α} (hIJ : I ⊆ J) : subsetMass m I ≤ subsetMass m J :=
  (summable_indicator hm hsum I).tsum_le_tsum
    (fun a => Set.indicator_le_indicator_of_subset hIJ (fun _ => (hm _).le) a)
    (summable_indicator hm hsum J)

theorem subsetMass_le_total {α : Type} {m : α → ℝ} (hm : ∀ γ, 0 < m γ) (hsum : Summable m)
    (I : Set α) : subsetMass m I ≤ ∑' γ, m γ :=
  (summable_indicator hm hsum I).tsum_le_tsum
    (fun a => Set.indicator_le_self' (fun _ _ => (hm _).le) a) hsum

theorem cumMass_nonneg {α : Type} [LinearOrder α] {m : α → ℝ} (hm : ∀ γ, 0 < m γ) (γ : α) :
    0 ≤ cumMass m γ := by
  rw [cumMass_eq_subsetMass]; exact subsetMass_nonneg hm _

theorem cumMass_add_eq_subsetMass {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m) (γ : α) :
    cumMass m γ + m γ = subsetMass m {a : α | a ≤ γ} := by
  rw [cumMass_eq_subsetMass]
  unfold subsetMass
  have hsingle : (∑' a : α, ({γ} : Set α).indicator m a) = m γ := by
    rw [tsum_eq_single γ]
    · simp
    · intro a ha; exact Set.indicator_of_notMem (Set.notMem_singleton_iff.2 ha) m
  rw [← hsingle, ← (summable_indicator hm hsum _).tsum_add (summable_indicator hm hsum _)]
  refine tsum_congr fun a => ?_
  by_cases hlt : a < γ
  · have hne : a ∉ ({γ} : Set α) := Set.notMem_singleton_iff.2 (ne_of_lt hlt)
    rw [Set.indicator_of_mem (show a ∈ {x | x < γ} from hlt), Set.indicator_of_notMem hne,
      Set.indicator_of_mem (show a ∈ {x | x ≤ γ} from hlt.le), add_zero]
  · by_cases heq : a = γ
    · subst heq
      rw [Set.indicator_of_notMem (show a ∉ {x | x < a} from lt_irrefl a),
        Set.indicator_of_mem (Set.mem_singleton a),
        Set.indicator_of_mem (show a ∈ {x | x ≤ a} from le_rfl), zero_add]
    · have hgt : a ∉ {x | x ≤ γ} := fun h => hlt (lt_of_le_of_ne h heq)
      rw [Set.indicator_of_notMem (show a ∉ {x | x < γ} from hlt),
        Set.indicator_of_notMem (Set.notMem_singleton_iff.2 heq),
        Set.indicator_of_notMem hgt, add_zero]

theorem cumMass_add_le_of_lt {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m) {γ₁ γ₂ : α} (h : γ₁ < γ₂) :
    cumMass m γ₁ + m γ₁ ≤ cumMass m γ₂ := by
  rw [cumMass_add_eq_subsetMass hm hsum, cumMass_eq_subsetMass]
  exact subsetMass_mono hm hsum fun _ ha => lt_of_le_of_lt ha h

theorem cumMass_add_le_total {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m) (γ : α) :
    cumMass m γ + m γ ≤ ∑' a, m a := by
  rw [cumMass_add_eq_subsetMass hm hsum]
  exact subsetMass_le_total hm hsum _

theorem isClosed_runSigma {α : Type} [LinearOrder α] (m : α → ℝ) : IsClosed (runSigma m) := by
  have heq : runSigma m = Set.Icc (0 : ℝ) ((∑' γ, m γ) + 1) ∩ (⋃ γ : α, singInterval m γ)ᶜ := by
    ext s
    simp only [runSigma, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
      not_exists]
  rw [heq]
  exact isClosed_Icc.inter (isOpen_iUnion fun _ => isOpen_Ioo).isClosed_compl

theorem zero_mem_runSigma {α : Type} [LinearOrder α] {m : α → ℝ} (hm : ∀ γ, 0 < m γ) :
    (0 : ℝ) ∈ runSigma m := by
  have hL0 : 0 ≤ ∑' γ, m γ := tsum_nonneg fun γ => (hm γ).le
  refine ⟨⟨le_rfl, by linarith⟩, fun γ h => ?_⟩
  exact not_lt_of_ge (cumMass_nonneg hm γ) h.1

theorem total_add_one_mem_runSigma {α : Type} [LinearOrder α] {m : α → ℝ} (hm : ∀ γ, 0 < m γ)
    (hsum : Summable m) : (∑' γ, m γ) + 1 ∈ runSigma m := by
  have hL0 : 0 ≤ ∑' γ, m γ := tsum_nonneg fun γ => (hm γ).le
  refine ⟨⟨by linarith, le_rfl⟩, fun γ h => ?_⟩
  linarith [cumMass_add_le_total hm hsum γ, h.2]

theorem total_mem_runSigma {α : Type} [LinearOrder α] {m : α → ℝ} (hm : ∀ γ, 0 < m γ)
    (hsum : Summable m) : (∑' γ, m γ) ∈ runSigma m := by
  refine ⟨⟨tsum_nonneg fun γ => (hm γ).le, by linarith⟩, fun γ h => ?_⟩
  linarith [cumMass_add_le_total hm hsum γ, h.2]

theorem cumMass_mem_runSigma {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m) (γ : α) : cumMass m γ ∈ runSigma m := by
  refine ⟨⟨cumMass_nonneg hm γ, by linarith [cumMass_add_le_total hm hsum γ, hm γ]⟩, fun γ' h => ?_⟩
  rcases lt_trichotomy γ' γ with hlt | rfl | hgt
  · linarith [cumMass_add_le_of_lt hm hsum hlt, h.2]
  · exact lt_irrefl _ h.1
  · linarith [cumMass_add_le_of_lt hm hsum hgt, hm γ, h.1]

theorem cumMass_add_mem_runSigma {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m) (γ : α) : cumMass m γ + m γ ∈ runSigma m := by
  refine ⟨⟨by linarith [cumMass_nonneg hm γ, hm γ],
    by linarith [cumMass_add_le_total hm hsum γ]⟩, fun γ' h => ?_⟩
  rcases lt_trichotomy γ' γ with hlt | rfl | hgt
  · linarith [cumMass_add_le_of_lt hm hsum hlt, hm γ, h.2]
  · exact lt_irrefl _ h.2
  · linarith [cumMass_add_le_of_lt hm hsum hgt, h.1]

theorem subsetMass_lower_dichotomy {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m) {I : Set α} (hI : ∀ a b, b ∈ I → a < b → a ∈ I) :
    subsetMass m I ∈ runSigma m ∧
    subsetMass m I ≤ ∑' γ, m γ ∧
    ∀ γ : α, γ ∈ I ↔ cumMass m γ + m γ ≤ subsetMass m I := by
  have hleL : subsetMass m I ≤ ∑' γ, m γ := subsetMass_le_total hm hsum I
  have hmem_le : ∀ γ ∈ I, cumMass m γ + m γ ≤ subsetMass m I := fun γ hγ => by
    rw [cumMass_add_eq_subsetMass hm hsum]
    refine subsetMass_mono hm hsum fun a ha => ?_
    rcases eq_or_lt_of_le ha with rfl | hlt
    · exact hγ
    · exact hI a γ hγ hlt
  have hnot_le : ∀ γ ∉ I, subsetMass m I ≤ cumMass m γ := fun γ hγ => by
    rw [cumMass_eq_subsetMass]
    refine subsetMass_mono hm hsum fun a ha => ?_
    by_contra h
    rcases eq_or_lt_of_le (not_lt.1 h) with rfl | hlt
    · exact hγ ha
    · exact hγ (hI γ a ha hlt)
  refine ⟨⟨⟨subsetMass_nonneg hm I, by linarith⟩, fun γ h => ?_⟩, hleL, fun γ => ?_⟩
  · by_cases hγ : γ ∈ I
    · linarith [hmem_le γ hγ, h.2]
    · linarith [hnot_le γ hγ, h.1]
  · refine ⟨hmem_le γ, fun hle => ?_⟩
    by_contra hγ
    linarith [hnot_le γ hγ, hm γ]

/-- Every gap `(a, b)` of `runSigma m` equals a singular interval `singInterval m γ`. -/
theorem gap_eq_singInterval {α : Type} [LinearOrder α] {m : α → ℝ}
    (hm : ∀ γ, 0 < m γ) (hsum : Summable m) {a b : ℝ}
    (ha : a ∈ runSigma m) (hb : b ∈ runSigma m) (hab : a < b)
    (hgap : ∀ s ∈ runSigma m, ¬ (a < s ∧ s < b)) :
    ∃ γ : α, a = cumMass m γ ∧ b = cumMass m γ + m γ := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀_a : a < t₀ := by dsimp only [t₀]; linarith
  have ht₀_b : t₀ < b := by dsimp only [t₀]; linarith
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) ((∑' γ, m γ) + 1) :=
    ⟨by linarith [ha.1.1], by linarith [hb.1.2]⟩
  have ht₀_not : t₀ ∉ runSigma m := fun h => hgap t₀ h ⟨ht₀_a, ht₀_b⟩
  have hex : ∃ γ : α, t₀ ∈ singInterval m γ := by
    by_contra h
    push Not at h
    exact ht₀_not ⟨ht₀_Icc, h⟩
  obtain ⟨γ, hγ⟩ := hex
  have hc_le : cumMass m γ ≤ a := by
    by_contra h
    exact hgap (cumMass m γ) (cumMass_mem_runSigma hm hsum γ) ⟨not_le.1 h, lt_trans hγ.1 ht₀_b⟩
  have hb_le : b ≤ cumMass m γ + m γ := by
    by_contra h
    exact hgap (cumMass m γ + m γ) (cumMass_add_mem_runSigma hm hsum γ)
      ⟨lt_trans ht₀_a hγ.2, not_le.1 h⟩
  have ha_eq : a = cumMass m γ := by
    rcases eq_or_lt_of_le hc_le with h | h
    · exact h.symm
    · exact absurd ⟨h, lt_of_lt_of_le hab hb_le⟩ (ha.2 γ)
  have hb_eq : b = cumMass m γ + m γ := by
    rcases eq_or_lt_of_le hb_le with h | h
    · exact h
    · exact absurd ⟨lt_of_le_of_lt hc_le hab, h⟩ (hb.2 γ)
  exact ⟨γ, ha_eq, hb_eq⟩

theorem runTheta_eq_of_mem_singInterval {α : Type} [LinearOrder α] {m : α → ℝ}
    (hdisj : Pairwise fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂))
    {γ : α} {t : ℝ} (ht : t ∈ singInterval m γ) :
    runTheta m t = runThetaVal m γ := by
  classical
  unfold runTheta runThetaVal runH
  have hex : ∃ γ' : α, t ∈ singInterval m γ' := ⟨γ, ht⟩
  rw [dite_eq_left hex]
  have heq : hex.choose = γ := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) hex.choose_spec ht
  rw [heq]

theorem runMeas_singleton_zero (L x : ℝ) : runMeas L {x} = 0 :=
  le_antisymm ((Measure.restrict_le_self {x}).trans_eq Real.volume_singleton) bot_le

end RunBlockLatProof

end ISP
