import ISP.ThmDistInfA
import ISP.GapChainC
import ISP.GapCore
import ISP.FunctorFinal
import ISP.Main

/-!
# Theorem 8.4 for general `δ` from the case `δ ≡ ∞` (the last paragraph of Section 9)

Let `δ : P → {1, ∞}` with `Ξ = δ⁻¹(1)` a chain and `δ⁻¹(∞) ≠ ∅`, and let `κ(p) = [δ(p) = 1]`. By `gap_chain`,
`(𝒪(P), labelAssign κ)` is isomorphic to `L(M; k, κ)` for a gap datum on the distributive lattice
`M = 𝒪(P ∖ Ξ)`. Theorem 9.1 (iii) ⇒ (i) for distributive `M` (from Theorem 9.8 and the case `δ ≡ ∞`,
`thm_gap_iii_i_dist_of_inf`) gives a quasinilpotent `T` on `ℓ²` and a lattice isomorphism `e : 𝒪(P) ≃ Lat T`
carrying `labelAssign κ` to the gap dimensions. For `p ∉ S` with `S` and `S ∪ {p}` down-sets, `S ⋖ S ∪ {p}` in
`𝒪(P)` and `labelAssign κ S (S ∪ {p}) = κ(p)`, so `M_S = e(S)` is a realization of the form (i) of Theorem 8.4.
The converse is the necessity part of Theorem 8.4 (`thmD_nec`).

* `thmDist_ii_i_of`: (ii) ⇒ (i) of Theorem 8.4, from Theorem 9.8 and the case `δ ≡ ∞`.
* `thmDist_of_inf_of`: the deduction, from Theorem 9.8 and the necessity part of Theorem 8.4.
* `thmDist_of_inf : stmt_thmDist_of_inf`.
-/

namespace ISP

open scoped InnerProductSpace

namespace ThmDistInf

section LowerSets

variable {P : Type} [PartialOrder P]

/-- `S ⋖ S ∪ {p}` in `𝒪(P)` for `p ∉ S`. -/
theorem lowerSet_covBy_insert {S : Set P} (hS : IsLowerSet S) {p : P} (hp : p ∉ S)
    (hins : IsLowerSet (insert p S)) : (⟨S, hS⟩ : LowerSet P) ⋖ ⟨insert p S, hins⟩ := by
  have hle : (⟨S, hS⟩ : LowerSet P) ≤ ⟨insert p S, hins⟩ := show S ⊆ insert p S from Set.subset_insert p S
  have hnge : ¬ (⟨insert p S, hins⟩ : LowerSet P) ≤ ⟨S, hS⟩ := fun h =>
    hp ((show insert p S ⊆ S from h) (Set.mem_insert p S))
  refine ⟨lt_of_le_not_ge hle hnge, fun c hac hcb => ?_⟩
  have h1 : ¬ (c : Set P) ⊆ S := fun h => hac.not_ge h
  obtain ⟨x, hxc, hxS⟩ := Set.not_subset.1 h1
  have hx : x ∈ insert p S := (show (c : Set P) ⊆ insert p S from hcb.le) hxc
  rcases Set.mem_insert_iff.1 hx with hxp | h'
  · rw [hxp] at hxc
    exact hcb.not_ge (show insert p S ⊆ (c : Set P) from Set.insert_subset hxc (show S ⊆ (c : Set P) from hac.le))
  · exact hxS h'

/-- The label of the cover `S ⋖ S ∪ {p}` is `κ(p)`. -/
theorem labelAssign_insert (lab : P → Bool) {S : Set P} (hS : IsLowerSet S) {p : P} (hp : p ∉ S)
    (hins : IsLowerSet (insert p S)) : labelAssign lab ⟨S, hS⟩ ⟨insert p S, hins⟩ = lab p := by
  have h : labelAssign lab ⟨S, hS⟩ ⟨insert p S, hins⟩ = true ↔ lab p = true := by
    unfold labelAssign
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq, hqS, hl⟩
      rcases Set.mem_insert_iff.1 (show q ∈ insert p S from hq) with hqp | h'
      · rw [← hqp]
        exact hl
      · exact absurd h' hqS
    · intro hl
      exact ⟨p, show p ∈ insert p S from Set.mem_insert p S, hp, hl⟩
  cases hl : lab p <;> simp_all

/-- A realization of `(𝒪(P), labelAssign κ)` with `κ(p) = [δ(p) = 1]` gives (i) of Theorem 8.4. -/
theorem thmDist_i_of_gapRealizable (δ : P → ℕ∞) (hδ : ∀ p, δ p = 1 ∨ δ p = ⊤) (lab : P → Bool)
    (hlab : ∀ p, lab p = decide (δ p = 1)) (h : GapRealizable (LowerSet P) (labelAssign lab)) :
    ∃ (T : ell2 →L[ℂ] ell2) (M : Set P → Submodule ℂ ell2), spectralRadius ℂ T = 0 ∧ IsDownsetIso T M ∧
      ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
        HasDim (M (insert p S) ⊓ (M S)ᗮ) (δ p) := by
  obtain ⟨T, e, hT, hgap⟩ := h
  let M : Set P → Submodule ℂ ell2 := fun S => by
    classical exact if hS : IsLowerSet S then (e ⟨S, hS⟩ : Submodule ℂ ell2) else ⊥
  have hM : ∀ (S : Set P) (hS : IsLowerSet S), M S = e ⟨S, hS⟩ := fun S hS => by simp [M, hS]
  refine ⟨T, M, hT, ⟨fun S hS => ?_, fun N hN => ?_, fun S S' hS hS' => ?_⟩, fun p S hS hp hins => ?_⟩
  · rw [hM S hS]
    exact (e _).2
  · refine ⟨(e.symm ⟨N, hN⟩ : Set P), (e.symm ⟨N, hN⟩).lower, ?_⟩
    rw [hM _ (e.symm ⟨N, hN⟩).lower]
    show ((e (e.symm ⟨N, hN⟩) : ↥(Lat T)) : Submodule ℂ ell2) = N
    rw [e.apply_symm_apply]
  · rw [hM S hS, hM S' hS']
    exact ⟨fun h => e.monotone (show (⟨S, hS⟩ : LowerSet P) ≤ ⟨S', hS'⟩ from h),
      fun h => (show (⟨S, hS⟩ : LowerSet P) ≤ ⟨S', hS'⟩ from e.le_iff_le.1 h)⟩
  · have hval : (if labelAssign lab ⟨S, hS⟩ ⟨insert p S, hins⟩ then (1 : ℕ∞) else ⊤) = δ p := by
      rw [labelAssign_insert lab hS hp hins, hlab p]
      rcases hδ p with h1 | h1
      · simp [h1]
      · have h2 : ¬ δ p = 1 := by
          rw [h1]
          exact fun h => ENat.one_ne_top h.symm
        rw [show decide (δ p = 1) = false from decide_eq_false h2]
        simp [h1]
    rw [hM _ hins, hM S hS, ← hval]
    exact hgap _ _ (lowerSet_covBy_insert hS hp hins)

end LowerSets

/-- **Theorem 8.4, (ii) ⇒ (i)**, from Theorem 9.8 (`stmt_thm_functor_gap`) and the case `δ ≡ ∞`. -/
theorem thmDist_ii_i_of (hF : stmt_thm_functor_gap.{0}) (hI : stmt_thmDist_inf) (P : Type) [PartialOrder P]
    [Finite P] (δ : P → ℕ∞) (hδ : ∀ p, δ p = 1 ∨ δ p = ⊤) (hch : ∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p)
    (hinf : ∃ p, δ p = ⊤) :
    ∃ (T : ell2 →L[ℂ] ell2) (M : Set P → Submodule ℂ ell2), spectralRadius ℂ T = 0 ∧ IsDownsetIso T M ∧
      ∀ (p : P) (S : Set P), IsLowerSet S → p ∉ S → IsLowerSet (insert p S) →
        HasDim (M (insert p S) ⊓ (M S)ᗮ) (δ p) := by
  let : Fintype P := Fintype.ofFinite P
  have : Finite (LowerSet P) := GenPos.finite_lowerSet (P := P)
  let : Fintype (LowerSet P) := Fintype.ofFinite _
  let lab : P → Bool := fun p => decide (δ p = 1)
  have hchain : IsChain (· ≤ ·) {p | lab p = true} := by
    intro x hx y hy _
    have hx' : decide (δ x = 1) = true := hx
    have hy' : decide (δ y = 1) = true := hy
    exact hch x y (of_decide_eq_true hx') (of_decide_eq_true hy')
  have hfalse : ∃ p, lab p = false := by
    obtain ⟨p, hp⟩ := hinf
    have h2 : ¬ δ p = 1 := by
      rw [hp]
      exact fun h => ENat.one_ne_top h.symm
    exact ⟨p, decide_eq_false h2⟩
  obtain ⟨k, -, hD, hiso⟩ := gap_chain P lab hchain hfalse
  obtain ⟨instL, -, hL⟩ := gap_lattice _ hD
  have hreal := thm_gap_iii_i_dist_of_inf hF hI (LowerSet P) (labelAssign lab)
    ⟨_, hD, ⟨{p : P // lab p = false}, inferInstance, inferInstance, ⟨OrderIso.refl _⟩⟩, instL, hL, hiso instL hL⟩
  exact thmDist_i_of_gapRealizable δ hδ lab (fun _ => rfl) hreal

/-- **The last paragraph of Section 9**, from Theorem 9.8 (`stmt_thm_functor_gap`) and the necessity part of
Theorem 8.4 (`stmt_thmD_nec`). -/
theorem thmDist_of_inf_of (hF : stmt_thm_functor_gap.{0}) (hN : stmt_thmD_nec) : stmt_thmDist_of_inf := by
  intro hI P _ _ δ hδ
  exact ⟨fun ⟨T, M, hT, hM, hgap⟩ => hN P δ hδ T M hT hM hgap,
    fun ⟨hch, hinf⟩ => thmDist_ii_i_of hF hI P δ hδ hch hinf⟩

end ThmDistInf

/-- **The last paragraph of Section 9**: the equivalence of (i) and (ii) in Theorem 8.4 for general `δ` follows from
the case `δ ≡ ∞`. -/
theorem thmDist_of_inf : stmt_thmDist_of_inf :=
  ThmDistInf.thmDist_of_inf_of thm_functor_gap thmD_nec

end ISP
