import ISP.GapChainA

/-!
# Down-set lattices with a chain of one-dimensional gaps: the down-sets and the gap datum

Let `Ξ = {lab = true}` be a chain and `Q = P ∖ Ξ` (`Qt lab`). For `m ∈ 𝒪(Q)`:
* `setA lab m` (the `ξ ∈ Ξ` below some element of `m`, of cardinality `α(m) = chainAlpha lab m`) and `setB lab m`
  (the `ξ ∈ Ξ` all of whose lower bounds in `Q` lie in `m`, of cardinality `bnum lab m`) are down-closed in `Ξ`, with
  `setA ⊆ setB`; both are monotone in `m`. Put `k(m) = bnum lab m − α(m)` (`kf`).
* For a down-set `S` of `P`, `sQ lab S = S ∖ Ξ ∈ 𝒪(Q)` and `setX lab S = S ∩ Ξ`, which lies between `setA` and `setB`
  of `sQ lab S`; `S` is determined by `sQ lab S` and the cardinality of `setX lab S` (`coe_eq_carrier`).
* For `α(m) ≤ j ≤ bnum lab m`, `m ∪ Ξ_j` is a down-set (`downOf`) with `sQ = m` and `S ∩ Ξ = Ξ_j`.
* `desc`: the down-sets `S` with `S ∖ Ξ = m` are the `m ∪ Ξ_j`, `α(m) ≤ j ≤ α(m) + k(m)`; `datum`: `(𝒪(Q); k, κ)` with
  `κ(m, m') = min(k(m), α(m') − α(m))` is a gap datum.
-/

namespace ISP
namespace GapChain

variable {P : Type} [PartialOrder P] [Fintype P]

/-- `Q = P ∖ Ξ`. -/
abbrev Qt (lab : P → Bool) := {p : P // lab p = false}

/-- The `ξ ∈ Ξ` below some element of `m`. -/
noncomputable def setA (lab : P → Bool) (m : LowerSet (Qt lab)) : Finset P := by
  classical exact Finset.univ.filter (fun ξ : P => lab ξ = true ∧ ∃ q ∈ m, ξ ≤ (q : P))

/-- The `ξ ∈ Ξ` all of whose lower bounds in `Q` lie in `m`. -/
noncomputable def setB (lab : P → Bool) (m : LowerSet (Qt lab)) : Finset P := by
  classical exact Finset.univ.filter (fun ξ : P => lab ξ = true ∧ ∀ q : Qt lab, (q : P) ≤ ξ → q ∈ m)

/-- `|setB lab m|`, the largest `j` with `m ∪ Ξ_j` a down-set. -/
noncomputable def bnum (lab : P → Bool) (m : LowerSet (Qt lab)) : ℕ := (setB lab m).card

/-- `k(m) = bnum lab m − α(m)`. -/
noncomputable def kf (lab : P → Bool) (m : LowerSet (Qt lab)) : ℕ := bnum lab m - chainAlpha lab m

/-- `S ∖ Ξ`, as a down-set of `Q`. -/
def sQ (lab : P → Bool) (S : LowerSet P) : LowerSet (Qt lab) :=
  ⟨{q | (q : P) ∈ S}, fun _ _ hba ha => S.lower hba ha⟩

/-- `S ∩ Ξ`. -/
noncomputable def setX (lab : P → Bool) (S : LowerSet P) : Finset P := by
  classical exact Finset.univ.filter (fun ξ : P => lab ξ = true ∧ ξ ∈ S)

/-- `m ∪ Ξ_j`. -/
def carrierSet (lab : P → Bool) (m : LowerSet (Qt lab)) (j : ℕ) : Set P :=
  {p | (∃ h : lab p = false, (⟨p, h⟩ : Qt lab) ∈ m) ∨ (lab p = true ∧ rank lab p < j)}

variable {lab : P → Bool}

lemma mem_setA {m : LowerSet (Qt lab)} {ξ : P} : ξ ∈ setA lab m ↔ lab ξ = true ∧ ∃ q ∈ m, ξ ≤ (q : P) := by
  unfold setA
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_setB {m : LowerSet (Qt lab)} {ξ : P} :
    ξ ∈ setB lab m ↔ lab ξ = true ∧ ∀ q : Qt lab, (q : P) ≤ ξ → q ∈ m := by
  unfold setB
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_setX {S : LowerSet P} {ξ : P} : ξ ∈ setX lab S ↔ lab ξ = true ∧ ξ ∈ S := by
  unfold setX
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma chainAlpha_eq (m : LowerSet (Qt lab)) : chainAlpha lab m = (setA lab m).card := by
  unfold chainAlpha setA
  congr

lemma isSeg_setA (m : LowerSet (Qt lab)) : IsSeg lab (setA lab m) :=
  ⟨fun _ hx => (mem_setA.mp hx).1, fun _ hx y hy hyx => by
    obtain ⟨_, q, hq, hxq⟩ := mem_setA.mp hx
    exact mem_setA.mpr ⟨hy, q, hq, le_trans hyx hxq⟩⟩

lemma isSeg_setB (m : LowerSet (Qt lab)) : IsSeg lab (setB lab m) :=
  ⟨fun _ hx => (mem_setB.mp hx).1, fun _ hx _ hy hyx =>
    mem_setB.mpr ⟨hy, fun q hq => (mem_setB.mp hx).2 q (le_trans hq hyx)⟩⟩

lemma isSeg_setX (S : LowerSet P) : IsSeg lab (setX lab S) :=
  ⟨fun _ hx => (mem_setX.mp hx).1, fun _ hx _ hy hyx => mem_setX.mpr ⟨hy, S.lower hyx (mem_setX.mp hx).2⟩⟩

lemma setA_subset_setB (m : LowerSet (Qt lab)) : setA lab m ⊆ setB lab m := by
  intro ξ hξ
  obtain ⟨h1, q0, hq0, hξq0⟩ := mem_setA.mp hξ
  exact mem_setB.mpr ⟨h1, fun q hq => m.lower (Subtype.coe_le_coe.mp (le_trans hq hξq0)) hq0⟩

lemma setA_mono {m m' : LowerSet (Qt lab)} (h : m ≤ m') : setA lab m ⊆ setA lab m' := by
  intro ξ hξ
  obtain ⟨h1, q, hq, hξq⟩ := mem_setA.mp hξ
  exact mem_setA.mpr ⟨h1, q, (show (m : Set (Qt lab)) ⊆ m' from h) hq, hξq⟩

lemma setB_mono {m m' : LowerSet (Qt lab)} (h : m ≤ m') : setB lab m ⊆ setB lab m' := by
  intro ξ hξ
  obtain ⟨h1, hB⟩ := mem_setB.mp hξ
  exact mem_setB.mpr ⟨h1, fun q hq => (show (m : Set (Qt lab)) ⊆ m' from h) (hB q hq)⟩

lemma alpha_le_bnum (m : LowerSet (Qt lab)) : chainAlpha lab m ≤ bnum lab m := by
  rw [chainAlpha_eq]
  exact Finset.card_le_card (setA_subset_setB m)

lemma alpha_add_kf (m : LowerSet (Qt lab)) : chainAlpha lab m + kf lab m = bnum lab m := by
  have := alpha_le_bnum m
  unfold kf
  omega

lemma alpha_mono {m m' : LowerSet (Qt lab)} (h : m ≤ m') : chainAlpha lab m ≤ chainAlpha lab m' := by
  rw [chainAlpha_eq, chainAlpha_eq]
  exact Finset.card_le_card (setA_mono h)

lemma bnum_mono {m m' : LowerSet (Qt lab)} (h : m ≤ m') : bnum lab m ≤ bnum lab m' :=
  Finset.card_le_card (setB_mono h)

lemma bnum_le_card (m : LowerSet (Qt lab)) : bnum lab m ≤ (xi lab).card :=
  seg_card_le (isSeg_setB m)

lemma setA_subset_setX (S : LowerSet P) : setA lab (sQ lab S) ⊆ setX lab S := by
  intro ξ hξ
  obtain ⟨h1, q, hq, hξq⟩ := mem_setA.mp hξ
  exact mem_setX.mpr ⟨h1, S.lower hξq hq⟩

lemma setX_subset_setB (S : LowerSet P) : setX lab S ⊆ setB lab (sQ lab S) := by
  intro ξ hξ
  obtain ⟨h1, hS⟩ := mem_setX.mp hξ
  exact mem_setB.mpr ⟨h1, fun _ hq => S.lower hq hS⟩

lemma alpha_le_cardX (S : LowerSet P) : chainAlpha lab (sQ lab S) ≤ (setX lab S).card := by
  rw [chainAlpha_eq]
  exact Finset.card_le_card (setA_subset_setX S)

lemma cardX_le_bnum (S : LowerSet P) : (setX lab S).card ≤ bnum lab (sQ lab S) :=
  Finset.card_le_card (setX_subset_setB S)

lemma mem_iff_of_lab_true (hc : IsChain (· ≤ ·) {p | lab p = true}) {S : LowerSet P} {p : P}
    (hp : lab p = true) : p ∈ S ↔ rank lab p < (setX lab S).card := by
  rw [← mem_seg_iff hc (isSeg_setX S) hp, mem_setX]
  exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

lemma carrierSet_eq (m : LowerSet (Qt lab)) (j : ℕ) :
    carrierSet lab m j = Subtype.val '' (m : Set (Qt lab)) ∪ chainInit lab j := by
  ext p
  rw [Set.mem_union, Set.mem_image, mem_chainInit]
  show (∃ h : lab p = false, (⟨p, h⟩ : Qt lab) ∈ m) ∨ (lab p = true ∧ rank lab p < j) ↔ _
  constructor
  · rintro (⟨h, hm⟩ | h)
    · exact Or.inl ⟨⟨p, h⟩, hm, rfl⟩
    · exact Or.inr h
  · rintro (⟨q, hq, rfl⟩ | h)
    · exact Or.inl ⟨q.2, hq⟩
    · exact Or.inr h

lemma mem_carrierSet_val (m : LowerSet (Qt lab)) (j : ℕ) (q : Qt lab) :
    (q : P) ∈ carrierSet lab m j ↔ q ∈ m := by
  show (∃ h : lab (q : P) = false, (⟨q, h⟩ : Qt lab) ∈ m) ∨ (lab (q : P) = true ∧ rank lab (q : P) < j) ↔ _
  constructor
  · rintro (⟨_, hm⟩ | ⟨h, _⟩)
    · exact hm
    · exact absurd (q.2.symm.trans h) Bool.false_ne_true
  · intro hm
    exact Or.inl ⟨q.2, hm⟩

lemma coe_eq_carrier (hc : IsChain (· ≤ ·) {p | lab p = true}) (S : LowerSet P) :
    (S : Set P) = carrierSet lab (sQ lab S) (setX lab S).card := by
  ext p
  show p ∈ S ↔ (∃ h : lab p = false, (⟨p, h⟩ : Qt lab) ∈ sQ lab S) ∨
    (lab p = true ∧ rank lab p < (setX lab S).card)
  rcases Bool.eq_false_or_eq_true (lab p) with hp | hp
  · rw [mem_iff_of_lab_true hc hp]
    constructor
    · intro h
      exact Or.inr ⟨hp, h⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd (h.symm.trans hp) Bool.false_ne_true
      · exact h
  · constructor
    · intro h
      exact Or.inl ⟨hp, h⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd (hp.symm.trans h) Bool.false_ne_true

/-- `m ∪ Ξ_j` as a down-set of `P`, for `α(m) ≤ j ≤ bnum lab m`. -/
def downOf (hc : IsChain (· ≤ ·) {p | lab p = true}) (m : LowerSet (Qt lab)) (j : ℕ)
    (h1 : chainAlpha lab m ≤ j) (h2 : j ≤ bnum lab m) : LowerSet P where
  carrier := carrierSet lab m j
  lower' := by
    intro a b hba ha
    have ha' : (∃ h : lab a = false, (⟨a, h⟩ : Qt lab) ∈ m) ∨ (lab a = true ∧ rank lab a < j) := ha
    show (∃ h : lab b = false, (⟨b, h⟩ : Qt lab) ∈ m) ∨ (lab b = true ∧ rank lab b < j)
    rcases ha' with ⟨ha0, ham⟩ | ⟨ha1, har⟩
    · rcases Bool.eq_false_or_eq_true (lab b) with hb | hb
      · refine Or.inr ⟨hb, lt_of_lt_of_le ?_ h1⟩
        rw [chainAlpha_eq]
        exact (mem_seg_iff hc (isSeg_setA m) hb).mp (mem_setA.mpr ⟨hb, ⟨a, ha0⟩, ham, hba⟩)
      · exact Or.inl ⟨hb, m.lower (show (⟨b, hb⟩ : Qt lab) ≤ ⟨a, ha0⟩ from hba) ham⟩
    · have haB : a ∈ setB lab m := (mem_seg_iff hc (isSeg_setB m) ha1).mpr (lt_of_lt_of_le har h2)
      rcases Bool.eq_false_or_eq_true (lab b) with hb | hb
      · exact Or.inr ⟨hb, lt_of_le_of_lt (rank_le_rank hba) har⟩
      · exact Or.inl ⟨hb, (mem_setB.mp haB).2 ⟨b, hb⟩ hba⟩

lemma mem_downOf {hc : IsChain (· ≤ ·) {p | lab p = true}} {m : LowerSet (Qt lab)} {j : ℕ}
    {h1 : chainAlpha lab m ≤ j} {h2 : j ≤ bnum lab m} {p : P} :
    p ∈ downOf hc m j h1 h2 ↔ (∃ h : lab p = false, (⟨p, h⟩ : Qt lab) ∈ m) ∨ (lab p = true ∧ rank lab p < j) :=
  Iff.rfl

lemma sQ_downOf (hc : IsChain (· ≤ ·) {p | lab p = true}) (m : LowerSet (Qt lab)) (j : ℕ)
    (h1 : chainAlpha lab m ≤ j) (h2 : j ≤ bnum lab m) : sQ lab (downOf hc m j h1 h2) = m :=
  SetLike.ext fun q => mem_carrierSet_val m j q

lemma setX_downOf (hc : IsChain (· ≤ ·) {p | lab p = true}) (m : LowerSet (Qt lab)) (j : ℕ)
    (h1 : chainAlpha lab m ≤ j) (h2 : j ≤ bnum lab m) : setX lab (downOf hc m j h1 h2) = initF lab j := by
  ext ξ
  rw [mem_setX, mem_initF, mem_downOf]
  constructor
  · rintro ⟨hl, (⟨h0, _⟩ | ⟨_, hr⟩)⟩
    · exact absurd (h0.symm.trans hl) Bool.false_ne_true
    · exact ⟨hl, hr⟩
  · rintro ⟨hl, hr⟩
    exact ⟨hl, Or.inr ⟨hl, hr⟩⟩

/-- **The down-set description**: the down-sets `S` of `P` with `S ∖ Ξ = m` are the sets `m ∪ Ξ_j` with
`α(m) ≤ j ≤ α(m) + k(m)`. -/
theorem desc (hc : IsChain (· ≤ ·) {p | lab p = true}) (m : LowerSet (Qt lab)) (S : LowerSet P) :
    {q : Qt lab | (q : P) ∈ S} = (m : Set (Qt lab)) ↔
      ∃ j, chainAlpha lab m ≤ j ∧ j ≤ chainAlpha lab m + kf lab m ∧
        (S : Set P) = Subtype.val '' (m : Set (Qt lab)) ∪ chainInit lab j := by
  constructor
  · intro hS
    have hm : sQ lab S = m := SetLike.coe_injective hS
    subst hm
    refine ⟨(setX lab S).card, alpha_le_cardX S, ?_, ?_⟩
    · rw [alpha_add_kf]
      exact cardX_le_bnum S
    · rw [← carrierSet_eq]
      exact coe_eq_carrier hc S
  · rintro ⟨j, _, _, hS⟩
    ext q
    show (q : P) ∈ S ↔ q ∈ m
    rw [← SetLike.mem_coe, hS, ← carrierSet_eq]
    exact mem_carrierSet_val m j q

/-- **The gap datum**: `(𝒪(P ∖ Ξ); k, κ)` with `κ(m, m') = min(k(m), α(m') − α(m))` is a gap datum. -/
theorem datum (hne : ∃ p, lab p = false) (inst : Fintype (LowerSet (Qt lab))) :
    IsGapDatum (@GapDatum.mk (LowerSet (Qt lab)) _ _ inst (kf lab)
      (fun m m' => min (kf lab m) (chainAlpha lab m' - chainAlpha lab m))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hne
    have hbt : (⊥ : LowerSet (Qt lab)) ≠ ⊤ := by
      intro h
      have h2 : (⟨p, hp⟩ : Qt lab) ∈ (⊤ : LowerSet (Qt lab)) := by simp
      rw [← h] at h2
      simp at h2
    have : Nontrivial (LowerSet (Qt lab)) := ⟨⟨⊥, ⊤, hbt⟩⟩
    exact Fintype.one_lt_card
  · intro m
    show min (kf lab m) (chainAlpha lab m - chainAlpha lab m) = 0
    simp
  · intro m m' hmm'
    show kf lab m - kf lab m' ≤ min (kf lab m) (chainAlpha lab m' - chainAlpha lab m) ∧
      min (kf lab m) (chainAlpha lab m' - chainAlpha lab m) ≤ kf lab m
    have h1 := alpha_le_bnum m
    have h2 := alpha_le_bnum m'
    have h3 := alpha_mono hmm'.le
    have h4 := bnum_mono hmm'.le
    unfold kf
    omega
  · intro m m' m'' h12 h23
    show min (kf lab m) (chainAlpha lab m'' - chainAlpha lab m) =
      min (kf lab m) (min (kf lab m) (chainAlpha lab m' - chainAlpha lab m) +
        min (kf lab m') (chainAlpha lab m'' - chainAlpha lab m'))
    have h1 := alpha_le_bnum m
    have h2 := alpha_le_bnum m'
    have h3 := alpha_mono h12.le
    have h4 := bnum_mono h12.le
    have h5 := alpha_mono h23.le
    unfold kf
    omega

end GapChain
end ISP
