import ISP.SpecGapChain

/-!
# Down-set lattices with a chain of one-dimensional gaps: the chain `Ξ`

For a finite poset `P` with labels `lab : P → Bool` whose `1`-labelled points `Ξ = {lab = true}` form a chain:
* `rank lab ξ` is the number of elements of `Ξ` strictly below `ξ`; it is monotone, strictly monotone on `Ξ`,
  injective on `Ξ` (`rank_injOn`), and maps `Ξ` onto `{0, …, |Ξ| − 1}` (`rank_image`);
* `initF lab j`, the finset of `chainInit lab j` (the `ξ ∈ Ξ` of rank `< j`), has `j` elements for `j ≤ |Ξ|`
  (`card_initF`);
* a subset `X ⊆ Ξ` that is down-closed in `Ξ` (`IsSeg`) consists of the `ξ ∈ Ξ` of rank `< |X|` (`mem_seg_iff`), so
  two such subsets are nested iff their cardinalities are (`seg_subset_iff`).
-/

namespace ISP
namespace GapChain

variable {P : Type} [PartialOrder P] [Fintype P]

/-- `Ξ = {lab = true}` as a finset. -/
noncomputable def xi (lab : P → Bool) : Finset P := by
  classical exact Finset.univ.filter (fun p => lab p = true)

/-- The elements of `Ξ` strictly below `ξ`. -/
noncomputable def below (lab : P → Bool) (ξ : P) : Finset P := by
  classical exact Finset.univ.filter (fun ξ' : P => lab ξ' = true ∧ ξ' < ξ)

/-- The number of elements of `Ξ` strictly below `ξ`. -/
noncomputable def rank (lab : P → Bool) (ξ : P) : ℕ := (below lab ξ).card

/-- The finset of `chainInit lab j`: the `ξ ∈ Ξ` of rank `< j`. -/
noncomputable def initF (lab : P → Bool) (j : ℕ) : Finset P := by
  classical exact (xi lab).filter (fun ξ => rank lab ξ < j)

/-- `X ⊆ Ξ` is down-closed in `Ξ`. -/
def IsSeg (lab : P → Bool) (X : Finset P) : Prop :=
  (∀ x ∈ X, lab x = true) ∧ ∀ x ∈ X, ∀ y, lab y = true → y ≤ x → y ∈ X

variable {lab : P → Bool}

omit [PartialOrder P] in
lemma mem_xi {p : P} : p ∈ xi lab ↔ lab p = true := by
  unfold xi; simp

lemma mem_below {ξ ξ' : P} : ξ' ∈ below lab ξ ↔ lab ξ' = true ∧ ξ' < ξ := by
  unfold below; simp

lemma mem_initF {ξ : P} {j : ℕ} : ξ ∈ initF lab j ↔ lab ξ = true ∧ rank lab ξ < j := by
  unfold initF; rw [Finset.mem_filter, mem_xi]

lemma mem_chainInit {ξ : P} {j : ℕ} : ξ ∈ chainInit lab j ↔ lab ξ = true ∧ rank lab ξ < j := by
  unfold chainInit rank below
  exact Iff.rfl

lemma coe_initF (j : ℕ) : (initF lab j : Set P) = chainInit lab j := by
  ext ξ; rw [Finset.mem_coe, mem_initF, mem_chainInit]

lemma rank_le_rank {ξ ξ' : P} (h : ξ ≤ ξ') : rank lab ξ ≤ rank lab ξ' := by
  unfold rank
  apply Finset.card_le_card
  intro x hx
  rw [mem_below] at hx ⊢
  exact ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

lemma rank_lt_rank {ξ ξ' : P} (hξ : lab ξ = true) (h : ξ < ξ') : rank lab ξ < rank lab ξ' := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨ξ, mem_below.mpr ⟨hξ, h⟩, fun hm => lt_irrefl _ (mem_below.mp hm).2⟩
  · intro x hx
    rw [mem_below] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 h⟩

lemma rank_injOn (hc : IsChain (· ≤ ·) {p | lab p = true}) {ξ ξ' : P} (hξ : lab ξ = true)
    (hξ' : lab ξ' = true) (h : rank lab ξ = rank lab ξ') : ξ = ξ' := by
  rcases hc.total (show ξ ∈ {p | lab p = true} from hξ) (show ξ' ∈ {p | lab p = true} from hξ') with h1 | h1
  · rcases h1.lt_or_eq with h2 | h2
    · exact absurd h (rank_lt_rank hξ h2).ne
    · exact h2
  · rcases h1.lt_or_eq with h2 | h2
    · exact absurd h (rank_lt_rank hξ' h2).ne'
    · exact h2.symm

lemma rank_lt_card {ξ : P} (hξ : lab ξ = true) : rank lab ξ < (xi lab).card := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨ξ, mem_xi.mpr hξ, fun hm => lt_irrefl _ (mem_below.mp hm).2⟩
  · intro x hx
    exact mem_xi.mpr (mem_below.mp hx).1

lemma rank_image (hc : IsChain (· ≤ ·) {p | lab p = true}) :
    (xi lab).image (rank lab) = Finset.range (xi lab).card := by
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_range.mpr (rank_lt_card (mem_xi.mp hξ))
  · have h1 : ((xi lab).image (rank lab)).card = (xi lab).card :=
      Finset.card_image_of_injOn (fun x hx y hy hxy => rank_injOn hc (mem_xi.mp hx) (mem_xi.mp hy) hxy)
    simp only [Finset.card_range, h1, le_refl]

lemma card_initF (hc : IsChain (· ≤ ·) {p | lab p = true}) {j : ℕ} (hj : j ≤ (xi lab).card) :
    (initF lab j).card = j := by
  have himg : (initF lab j).image (rank lab) = Finset.range j := by
    ext b
    simp only [Finset.mem_image, Finset.mem_range, mem_initF]
    constructor
    · rintro ⟨ξ, ⟨_, h⟩, rfl⟩
      exact h
    · intro hb
      have hmem : b ∈ (xi lab).image (rank lab) := by
        rw [rank_image hc]
        exact Finset.mem_range.mpr (lt_of_lt_of_le hb hj)
      obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨ξ, ⟨mem_xi.mp hξ, hb⟩, rfl⟩
  calc (initF lab j).card = ((initF lab j).image (rank lab)).card :=
        (Finset.card_image_of_injOn (fun x hx y hy hxy =>
          rank_injOn hc (mem_initF.mp hx).1 (mem_initF.mp hy).1 hxy)).symm
    _ = j := by rw [himg, Finset.card_range]

lemma mem_seg_iff (hc : IsChain (· ≤ ·) {p | lab p = true}) {X : Finset P} (hX : IsSeg lab X) {ξ : P}
    (hξ : lab ξ = true) : ξ ∈ X ↔ rank lab ξ < X.card := by
  classical
  constructor
  · intro h
    unfold rank
    calc (below lab ξ).card ≤ (X.erase ξ).card := by
          apply Finset.card_le_card
          intro y hy
          rw [mem_below] at hy
          exact Finset.mem_erase.mpr ⟨hy.2.ne, hX.2 ξ h y hy.1 hy.2.le⟩
      _ < X.card := Finset.card_erase_lt_of_mem h
  · intro h
    by_contra hn
    apply absurd h
    rw [not_lt]
    unfold rank
    apply Finset.card_le_card
    intro x hx
    rw [mem_below]
    refine ⟨hX.1 x hx, ?_⟩
    rcases hc.total (show x ∈ {p | lab p = true} from hX.1 x hx) (show ξ ∈ {p | lab p = true} from hξ) with h1 | h1
    · exact lt_of_le_of_ne h1 (fun he => hn (he ▸ hx))
    · exact absurd (hX.2 x hx ξ hξ h1) hn

lemma seg_subset_iff (hc : IsChain (· ≤ ·) {p | lab p = true}) {X Y : Finset P} (hX : IsSeg lab X)
    (hY : IsSeg lab Y) : X ⊆ Y ↔ X.card ≤ Y.card := by
  constructor
  · exact Finset.card_le_card
  · intro h x hx
    have hl := hX.1 x hx
    exact (mem_seg_iff hc hY hl).mpr (lt_of_lt_of_le ((mem_seg_iff hc hX hl).mp hx) h)

lemma seg_card_le {X : Finset P} (hX : IsSeg lab X) : X.card ≤ (xi lab).card :=
  Finset.card_le_card (fun x hx => mem_xi.mpr (hX.1 x hx))

end GapChain
end ISP
