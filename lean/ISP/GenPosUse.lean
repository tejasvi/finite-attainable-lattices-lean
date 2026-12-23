import ISP.GenPosCor
import ISP.ThmDistInfB
import ISP.FunctorIIIE
import ISP.FunctorAll

/-!
# Further consequences of `genpos_exists`

`ISP.genpos_exists` (`ISP/GenPosExists.lean`) gives, for every finite lattice `M` with at least two elements, a
quasinilpotent operator on `ℓ²` in general position whose lattice of closed invariant subspaces is isomorphic to `M`,
with only infinite-dimensional gaps. No result in this file has a hypothesis on the existence of operators. [Att] is
"Attainable lattices after a counterexample to the invariant subspace problem", version 4. Theorem B, Theorem 9.1 (iii)
⇒ (i), Corollary 9.2(b) (second assignment) and Corollary 9.2(c) of [Att] are in `ISP/GenPosCor.lean`.

* `genpos_exists_dist`, `thm_gap_iii_i_dist_all`: the operators in general position and Theorem 9.1 (iii) ⇒ (i) for
  distributive `M`, as restrictions of the general statements.
* `gapcases_a_all`, `gapcases_b_all`, `ex_H2_all`, `ex_sixteen_all`: Corollary 9.2(a), Corollary 9.2(b) (first
  assignment), and Examples 9.3 and 9.4 of [Att].
* `thmDist_all`: Theorem 8.4 of [Att], the equivalence of (i) and (ii), for every finite poset. The deduction is that of
  `ThmDistInf.thmDist_ii_i_of` (`ISP/ThmDistInfB.lean`), from Theorem 9.1 (iii) ⇒ (i). The last sentence of Theorem 8.4,
  on an orthogonal decomposition with prescribed dimensions, is not proved here: it does not follow from a lattice
  isomorphism.
* `finite_lattice_realized`: every finite lattice with at least two elements is isomorphic to `Lat T` for a
  quasinilpotent `T` on `ℓ²` with only infinite-dimensional gaps. `finite_chain_realized` and `prod_chains_realized` are
  the special cases of finite chains and of finite products of finite chains.
* `exists_transitive_quasinilpotent`: a quasinilpotent operator on `ℓ²` without closed invariant subspaces other than
  `0` and the whole space, stated with notions of Mathlib only. `exists_isTransitive_quasinilpotent` is the same with
  `IsTransitive`.
* `functor_lattice_realized`: for every finite lattice `M` with at least two elements and every functor `F` from `M` to
  finite-dimensional `ℂ[z]`-modules with `F(0) = 0` and `z` nilpotent on each `F(m)`, the lattice `L(F)` is isomorphic
  to `Lat S` for a quasinilpotent `S` on a separable Hilbert space, with gaps of dimension `dim U' - dim U` between `(m,
  U)` and `(m, U')` and infinite-dimensional ones for different `m`.
-/

namespace ISP

/-! ### Distributive lattices and examples -/

/-- Operators in general position for the finite distributive lattices. -/
theorem genpos_exists_dist : stmt_genpos_exists_dist := fun M _ _ _ hM _ => genpos_exists M hM

/-- **Theorem 9.1** (`thm:gappatterns`), **(iii) ⇒ (i), for distributive `M`**. -/
theorem thm_gap_iii_i_dist_all : stmt_thm_gap_iii_i_dist := fun L _ _ _ δ ⟨D, hD, _, h⟩ =>
  thm_gap_iii_i_all L δ ⟨D, hD, h⟩

/-- `L(M; k, κ)` with its assignment is realized, for every gap datum. -/
theorem gapLat_realizable_all {D : GapDatum} (hD : IsGapDatum D) (instL : Lattice (GapLat D)) (hL : IsGapLat D instL) :
    @GapRealizable (GapLat D) instL gapAssign := by
  let _ : Lattice (GapLat D) := instL
  have : Finite (GapLat D) := FunctorIII.finite_gapLat D
  let _ : Fintype (GapLat D) := Fintype.ofFinite _
  have : Nonempty (GapLat D) := ⟨⟨(⊥, 0), Nat.zero_le _⟩⟩
  let _ : BoundedOrder (GapLat D) := Fintype.toBoundedOrder _
  exact thm_gap_iii_i_all (GapLat D) gapAssign ⟨D, hD, instL, hL, ⟨OrderIso.refl _, fun _ _ _ => rfl⟩⟩

/-- **Corollary 9.2(a)** (`cor:gapcases`): the pentagon `{0 < a < b < 1, 0 < c < 1}` with `b ⊖ a` one-dimensional and
all other gaps infinite-dimensional is realized by a quasinilpotent operator on `ℓ²`. -/
theorem gapcases_a_all : GapRealizable N5 n5Assign := by
  obtain ⟨hD, hiso⟩ := gapcases_a
  obtain ⟨instL, -, hL⟩ := gap_lattice gapPent hD
  exact thm_gap_iii_i_all N5 n5Assign ⟨gapPent, hD, instL, hL, hiso instL hL⟩

/-- **Corollary 9.2(b)** (`cor:gapcases`), first assignment: the lattice `{0 < a < b < 1, 0 < c < d < 1}` with `b ⊖ a`
and `d ⊖ c` one-dimensional and all other gaps infinite-dimensional is realized by a quasinilpotent operator on `ℓ²`. -/
theorem gapcases_b_all : GapRealizable Lat6 lat6Both := by
  obtain ⟨⟨hD, hiso⟩, -⟩ := gapcases_b
  obtain ⟨instL, -, hL⟩ := gap_lattice gapTwoChains hD
  exact thm_gap_iii_i_all Lat6 lat6Both ⟨gapTwoChains, hD, instL, hL, hiso instL hL⟩

/-- **Example 9.3** (`ex:H2`), the realization only: `H_2`, with the assignment `1` on the vertical covers and `∞` on
the others, is realized by a quasinilpotent operator on `ℓ²`. -/
theorem ex_H2_all (instL : Lattice (GapLat gapH2)) (hL : IsGapLat gapH2 instL) :
    @GapRealizable (GapLat gapH2) instL gapAssign := gapLat_realizable_all ex_H2_gap.1 instL hL

/-- **Example 9.4** (`ex:sixteen`), the realization only: the lattice with `16` elements, with the assignment `1` on the
vertical covers and `∞` on the others, is realized by a quasinilpotent operator on `ℓ²`. -/
theorem ex_sixteen_all (instL : Lattice (GapLat gap16)) (hL : IsGapLat gap16 instL) :
    @GapRealizable (GapLat gap16) instL gapAssign := gapLat_realizable_all ex_sixteen.1 instL hL

/-! ### Theorem 8.4 -/

/-- **Theorem 8.4, (ii) ⇒ (i)**. -/
theorem thmDist_ii_i_all (P : Type) [PartialOrder P] [Finite P] (δ : P → ℕ∞) (hδ : ∀ p, δ p = 1 ∨ δ p = ⊤)
    (hch : ∀ p q, δ p = 1 → δ q = 1 → p ≤ q ∨ q ≤ p) (hinf : ∃ p, δ p = ⊤) :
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
  have hreal := thm_gap_iii_i_all (LowerSet P) (labelAssign lab) ⟨_, hD, instL, hL, hiso instL hL⟩
  exact ThmDistInf.thmDist_i_of_gapRealizable δ hδ lab (fun _ => rfl) hreal

/-- **Theorem 8.4** (`thmDist`), the equivalence of (i) and (ii), for every finite poset. -/
theorem thmDist_all : stmt_thmDist := fun P _ _ δ hδ =>
  ⟨fun ⟨T, M, hT, hM, hgap⟩ => thmD_nec P δ hδ T M hT hM hgap,
    fun ⟨hch, hinf⟩ => thmDist_ii_i_all P δ hδ hch hinf⟩

/-! ### Finite lattices -/

/-- Every finite lattice with at least two elements is isomorphic to the lattice of closed invariant subspaces of a
quasinilpotent operator on `ℓ²` with only infinite-dimensional gaps. -/
theorem finite_lattice_realized (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (h : (⊥ : L) ≠ ⊤) :
    ∃ (T : ell2 →L[ℂ] ell2) (e : L ≃o ↥(Lat T)), spectralRadius ℂ T = 0 ∧
      ∀ a b : L, a ⋖ b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ) := by
  obtain ⟨T, Hm, hS, -⟩ := genpos_exists L h
  obtain ⟨e, he⟩ := hS.iso
  refine ⟨T, e, hS.qn, fun a b hab => ?_⟩
  rw [he a, he b]
  exact hS.gaps _ _ (GenPos.coverIn_of_covBy hS.toGPBase hab)

/-- Every finite chain with at least two elements is realized by a quasinilpotent operator on `ℓ²` with only
infinite-dimensional gaps. This contains the last sentence of Theorem 4.4 of [Att]; the operators `𝒥_n(A)` of that
theorem are not treated here. -/
theorem finite_chain_realized (L : Type) [LinearOrder L] [BoundedOrder L] [Fintype L] [Nontrivial L] :
    ∃ (T : ell2 →L[ℂ] ell2) (e : L ≃o ↥(Lat T)), spectralRadius ℂ T = 0 ∧
      ∀ a b : L, a ⋖ b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ) :=
  finite_lattice_realized L bot_ne_top

/-- Every finite product of finite chains that has at least two elements is realized by a quasinilpotent operator on
`ℓ²` with only infinite-dimensional gaps. This contains the last sentence of Corollary 4.5 of [Att]; the operators of
that corollary are not treated here. -/
theorem prod_chains_realized (ι : Type) [Fintype ι] [DecidableEq ι] (C : ι → Type) [∀ i, LinearOrder (C i)]
    [∀ i, BoundedOrder (C i)] [∀ i, Fintype (C i)] [Nontrivial (∀ i, C i)] :
    ∃ (T : ell2 →L[ℂ] ell2) (e : (∀ i, C i) ≃o ↥(Lat T)), spectralRadius ℂ T = 0 ∧
      ∀ a b : ∀ i, C i, a ⋖ b →
        ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ) :=
  finite_lattice_realized (∀ i, C i) bot_ne_top

/-- There is a quasinilpotent operator `T` on `ℓ²(ℕ)` such that every closed subspace `K` with `T K ⊆ K` is `0` or the
whole space. -/
theorem exists_transitive_quasinilpotent :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, spectralRadius ℂ T = 0 ∧
      ∀ K : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2), IsClosed (K : Set (lp (fun _ : ℕ => ℂ) 2)) →
        (∀ x ∈ K, T x ∈ K) → K = ⊥ ∨ K = ⊤ := by
  obtain ⟨T, e, hT, -⟩ := finite_lattice_realized Bool (by decide)
  refine ⟨T, hT, fun K hK hTK => ?_⟩
  have h0 : (⊥ : Submodule ℂ ell2) ∈ Lat T := ⟨isClosed_singleton, fun x hx => by
    rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
    exact Submodule.zero_mem _⟩
  have h1 : (⊤ : Submodule ℂ ell2) ∈ Lat T := ⟨isClosed_univ, fun _ _ => Submodule.mem_top⟩
  let N : ↥(Lat T) := ⟨K, hK, hTK⟩
  have hN : e (e.symm N) = N := e.apply_symm_apply N
  cases hb : e.symm N with
  | false =>
    refine Or.inl (le_bot_iff.1 ?_)
    have h2 : e (e.symm N) ≤ e (e.symm ⟨⊥, h0⟩) := by
      rw [hb]
      exact e.monotone (Bool.false_le _)
    rw [hN, e.apply_symm_apply] at h2
    exact h2
  | true =>
    refine Or.inr (top_le_iff.1 ?_)
    have h2 : e (e.symm ⟨⊤, h1⟩) ≤ e (e.symm N) := by
      rw [hb]
      exact e.monotone (Bool.le_true _)
    rw [hN, e.apply_symm_apply] at h2
    exact h2

/-- There is a quasinilpotent operator on `ℓ²` with `Lat T = {0, ℓ²}`. -/
theorem exists_isTransitive_quasinilpotent : ∃ T : ell2 →L[ℂ] ell2, spectralRadius ℂ T = 0 ∧ IsTransitive T := by
  obtain ⟨T, hT, h⟩ := exists_transitive_quasinilpotent
  refine ⟨T, hT, Set.ext fun K => ⟨fun hK => h K hK.1 hK.2, ?_⟩⟩
  rintro (rfl | rfl)
  · refine ⟨isClosed_singleton, fun x hx => ?_⟩
    rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
    exact Submodule.zero_mem _
  · exact ⟨isClosed_univ, fun _ _ => Submodule.mem_top⟩

/-! ### Functors -/

universe v

/-- For every functor `F` from a finite lattice `M` with at least two elements to finite-dimensional `ℂ[z]`-modules,
with `F(0) = 0` and `z` nilpotent on each `F(m)`, there are a quasinilpotent `S` on a separable Hilbert space and an
isomorphism of `Lat S` onto `L(F)`. If `L ⊆ L'` belong to `(m, U)` and `(m', U')`, then `L' ⊖ L` has dimension
`dim U' - dim U` if `m = m'`, and it is infinite-dimensional if `m ≠ m'`; for a covering pair with `m = m'` the
dimension is `1`. -/
theorem functor_lattice_realized (M : Type) [Lattice M] [BoundedOrder M] [Fintype M] (hM : (⊥ : M) ≠ ⊤)
    (F : ModFunctor.{v} M) (h0 : Subsingleton (F.obj ⊥)) (hz : ∀ m, IsNilpotent (F.z m)) :
    ∃ (R : Type) (_ : NormedAddCommGroup R) (_ : InnerProductSpace ℂ R) (_ : CompleteSpace R) (S : R →L[ℂ] R),
      TopologicalSpace.SeparableSpace R ∧ spectralRadius ℂ S = 0 ∧
      ∃ φ : ↥(Lat S) ≃ FunLat F,
        (∀ L L' : ↥(Lat S), L ≤ L' ↔ funLatLE F (φ L) (φ L')) ∧
        (∀ L L' : ↥(Lat S), L ≤ L' →
          ((φ L).1 = (φ L').1 → HasDim (L'.val ⊓ L.valᗮ)
            ((Module.finrank ℂ ↥(φ L').2.val - Module.finrank ℂ ↥(φ L).2.val : ℕ) : ℕ∞)) ∧
          ((φ L).1 ≠ (φ L').1 → HasDim (L'.val ⊓ L.valᗮ) ⊤)) ∧
        ∀ L L' : ↥(Lat S), IsCoverIn S L.val L'.val → (φ L).1 = (φ L').1 → HasDim (L'.val ⊓ L.valᗮ) 1 := by
  obtain ⟨T, Hm, hS, hG⟩ := genpos_exists M hM
  choose n hn using hz
  have hr : ∀ m, F.z m ^ (Finset.univ.sup n + 1) = 0 := fun m =>
    pow_eq_zero_of_le ((Finset.le_sup (Finset.mem_univ m)).trans (Nat.le_succ _)) (hn m)
  have hsep : TopologicalSpace.SeparableSpace ell2 := Functor.ell2_separableSpace'
  obtain ⟨R, i1, i2, i3, X, S, Φ, h1, -, -, h2, -, -, φ, h3, -, h4, h5⟩ :=
    thm_functor_all_lat ell2 M F T Hm (Finset.univ.sup n + 1) hS.toGPBase hG h0 (Nat.succ_pos _) hr
  exact ⟨R, i1, i2, i3, S, h1, h2 hS.qn, φ, h3, h4, h5⟩

end ISP
