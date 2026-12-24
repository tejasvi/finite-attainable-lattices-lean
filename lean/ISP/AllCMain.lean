import ISP.AllCData
import ISP.AllCLat
import ISP.AllCRunB
import ISP.CountAllNec
import ISP.A5Use

/-!
# Theorem 10.1 of version 4 (Theorem C) for every countable poset, relative to a run block

The statements are in `ISP/SpecAllC.lean`.

* `allC_realizes`: if `δ⁻¹(1)` has a run block, then a quasinilpotent operator on `ℓ²` realizes `P` with
  `dim H_p = δ(p)`. For finite `P` this is Theorem 8.4 (`thmDist_suff_all`). For infinite `P` the blocks are numbered by
  a bijection of `P` with `ℕ`, the data are given by `exists_dat`, the operator is quasinilpotent by
  `spectralRadius_op`, and its lattice is given by `realizes_op`; `count_transport` carries it to `ℓ²`.
* `allC`: the equivalence, with `thm_allcountable_nec` for the necessity.
* `allC_finite`, `allC_omega`, `allC_omegaOp`, `allC_top`: the cases without a premise.
* `runBlock_wellOrdered`, `allC_wellOrdered`: relative to the unicellularity of the operator `𝒱`, which the paper
  derives from results of Aleman and Bergman and the Krein-de Branges formula, by `lem_runblock`.
* `allC_of_runBlock`: the full theorem from run blocks for all countable chains.

The forms with a premise are kept; the theorems without it are `runBlock_every` and `allC_full`
(`ISP/RunElemMain.lean`).
-/

namespace ISP

open AllC CountOp

/-! ### Sufficiency -/

/-- **Theorem 10.1**, sufficiency with its last sentence, relative to a run block. -/
theorem allC_realizes : stmt_allC_realizes := by
  intro P _ _ δ hδ hrun hgap
  rcases finite_or_infinite P with hfin | hinf
  · have htop : ∃ p, δ p = ⊤ := hgap.2.resolve_left fun h => not_finite P
    obtain ⟨T, K, h1, h2, h3⟩ := thmDist_suff_all P δ hδ hgap.1 htop
    exact ⟨T, K, h1, CountDataProof.realizesCountable_of_realizes h2, h3⟩
  · obtain ⟨φ⟩ : Nonempty (P ≃ ℕ) := nonempty_equiv_of_countable
    obtain ⟨ord, hord⟩ : ∃ ord : PartialOrder ℕ, ∀ a b, ord.le a b ↔ φ.symm a ≤ φ.symm b :=
      ⟨PartialOrder.lift φ.symm φ.symm.injective, fun _ _ => Iff.rfl⟩
    obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → Bool, ∀ k, κ k = true ↔ δ (φ.symm k) = ⊤ := by
      classical
      exact ⟨fun k => decide (δ (φ.symm k) = ⊤), fun k => decide_eq_true_iff⟩
    have hκ1 : ∀ k, κ k = false → δ (φ.symm k) = 1 := fun k hk => (hδ _).resolve_right fun h =>
      Bool.false_ne_true (hk.symm.trans ((hκ k).2 h))
    have hrun' : @RunBlock {q : ℕ // κ q = false} (@Subtype.partialOrder ℕ ord fun q => κ q = false) := by
      let _ := ord
      refine runBlock_of_embedding (Ξ := {p : P // δ p = 1})
        { toFun := fun q => ⟨φ.symm q.1, hκ1 q.1 q.2⟩
          inj' := fun a b h => Subtype.ext (φ.symm.injective (congrArg Subtype.val h))
          map_rel_iff' := fun {a b} => (hord a.1 b.1).symm } ?_ hrun
      rintro a b - -
      refine ⟨⟨φ b.1, ?_⟩, Subtype.ext (φ.symm_apply_apply b.1)⟩
      refine Bool.eq_false_iff.2 fun h => ?_
      have h1 := (hκ _).1 h
      rw [φ.symm_apply_apply, b.2] at h1
      exact ENat.one_ne_top h1
    obtain ⟨d, t, rfl, rfl, hd, ht, hη, hR, he⟩ := exists_dat ord κ hrun'
    obtain ⟨T, K, h1, h2, h3⟩ := count_transport d.ord d.κ (d.op hd) (Dat.spectralRadius_op hd hη)
      (realizes_op hd ht hR he)
    have hφ : ∀ a b, d.ord.le (φ a) (φ b) ↔ a ≤ b := fun a b => by
      refine (hord _ _).trans ?_
      rw [φ.symm_apply_apply, φ.symm_apply_apply]
    let ι : @OrderIso P ℕ _ d.ord.toLE := { toEquiv := φ, map_rel_iff' := fun {a b} => hφ a b }
    refine ⟨T, fun p => K (φ p), h1, @WFThmFProof.realizesCountable_of_orderIso ell2 P ℕ _ _ _ d.ord ι T K h2,
      fun p => ?_⟩
    have h4 := h3 (φ p)
    have h5 : (if d.κ (φ p) = true then (⊤ : ℕ∞) else 1) = δ p := by
      by_cases h : d.κ (φ p) = true
      · rw [ite_eq_left h]
        have h6 := (hκ _).1 h
        rw [φ.symm_apply_apply] at h6
        exact h6.symm
      · rw [ite_eq_right h]
        have h6 := hκ1 _ (Bool.eq_false_iff.2 h)
        rw [φ.symm_apply_apply] at h6
        exact h6.symm
    rw [h5] at h4
    exact h4

/-- A realization gives the lattice isomorphism with the gaps. -/
theorem attainedBy_of_realizedBy {P : Type} [PartialOrder P] {δ : P → ℕ∞} (h : RealizedBy P δ) : AttainedBy P δ := by
  obtain ⟨T, K, h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := realizesCountable_downsetIso ell2 P T K h2
  refine ⟨T, closedSumSub K, h1, h4, fun p S hS hp hS' => ?_⟩
  rw [h5 p S hS hp hS']
  exact h3 p

/-- Both forms of the theorem, if the condition gives a run block. -/
theorem allC_aux {P : Type} [PartialOrder P] [Countable P] {δ : P → ℕ∞} (hδ : ∀ p, δ p = 1 ∨ δ p = ⊤)
    (hrun : GapCond P δ → RunBlock {p : P // δ p = 1}) :
    (AttainedBy P δ ↔ GapCond P δ) ∧ (GapCond P δ → RealizedBy P δ) := by
  have h1 : GapCond P δ → RealizedBy P δ := fun h => allC_realizes P δ hδ (hrun h) h
  exact ⟨⟨fun ⟨T, M, h2, h3, h4⟩ => thm_allcountable_nec P δ hδ T M h2 h3 h4, fun h => attainedBy_of_realizedBy (h1 h)⟩,
    h1⟩

/-- **Theorem 10.1**, the equivalence, relative to a run block. -/
theorem allC : stmt_allC := fun _ _ _ _ hδ hrun => (allC_aux hδ fun _ => hrun).1

/-! ### Cases without a premise -/

/-- A partial order in which any two elements are comparable comes from a linear order. -/
theorem runBlock_chain {Ξ : Type} [i : PartialOrder Ξ] (h : ∀ a b : Ξ, a ≤ b ∨ b ≤ a)
    (hrun : ∀ l : LinearOrder Ξ, l.toPartialOrder = i → @RunBlock Ξ l.toPartialOrder) : RunBlock Ξ := by
  classical
  exact hrun { i with le_total := h, toDecidableLE := Classical.decRel _ } rfl

/-- The chain `δ⁻¹(1)`. -/
theorem runBlock_gap {P : Type} [PartialOrder P] {δ : P → ℕ∞} (h : GapCond P δ)
    (hrun : ∀ l : LinearOrder {p : P // δ p = 1}, l.toPartialOrder = Subtype.partialOrder _ →
      @RunBlock {p : P // δ p = 1} l.toPartialOrder) : RunBlock {p : P // δ p = 1} :=
  runBlock_chain (fun a b => h.1 a.1 b.1 a.2 b.2) hrun

/-- **Theorem 10.1** with its last sentence, if `δ⁻¹(1)` is finite. -/
theorem allC_finite : stmt_allC_finite := fun _ _ _ _ hδ _ =>
  allC_aux hδ fun h => runBlock_gap h fun _ _ => runBlock_finite _

/-- If `δ⁻¹(1)` is isomorphic to an infinite chain, then the condition of the theorem is satisfied. -/
theorem gapCond_of_iso {P Ξ : Type} [PartialOrder P] [LinearOrder Ξ] [Infinite Ξ] {δ : P → ℕ∞}
    (φ : {p : P // δ p = 1} ≃o Ξ) : GapCond P δ :=
  ⟨fun p q hp hq => (le_total (φ ⟨p, hp⟩) (φ ⟨q, hq⟩)).imp φ.le_iff_le.1 φ.le_iff_le.1,
    Or.inl (Infinite.of_injective (fun x => (φ.symm x).1) (Subtype.val_injective.comp φ.symm.injective))⟩

theorem allC_of_iso {P Ξ : Type} [PartialOrder P] [Countable P] [LinearOrder Ξ] [Infinite Ξ] (hΞ : RunBlock Ξ)
    {δ : P → ℕ∞} (hδ : ∀ p, δ p = 1 ∨ δ p = ⊤) (φ : {p : P // δ p = 1} ≃o Ξ) : AttainedBy P δ ∧ RealizedBy P δ := by
  have h1 : RunBlock {p : P // δ p = 1} := runBlock_of_embedding φ.toOrderEmbedding
    (fun _ b _ _ => ⟨φ.symm b, φ.apply_symm_apply b⟩) hΞ
  have h2 := allC_realizes P δ hδ h1 (gapCond_of_iso φ)
  exact ⟨attainedBy_of_realizedBy h2, h2⟩

/-- **Theorem 10.1** with its last sentence, if `δ⁻¹(1)` has the order type `ω`. -/
theorem allC_omega : stmt_allC_omega := fun _ _ _ _ hδ ⟨φ⟩ => allC_of_iso runBlock_omega hδ φ

/-- **Theorem 10.1** with its last sentence, if `δ⁻¹(1)` has the order type `ω^op`. -/
theorem allC_omegaOp : stmt_allC_omegaOp := fun _ _ _ _ hδ ⟨φ⟩ => allC_of_iso (runBlock_dual ℕ runBlock_omega) hδ φ

/-- **Theorem 10.1** for `δ ≡ ∞`. -/
theorem allC_top : stmt_allC_top := by
  intro P _ _ hne
  have h0 : ∀ p : {p : P // (⊤ : ℕ∞) = 1}, False := fun p => ENat.one_ne_top p.2.symm
  have : Finite {p : P // (⊤ : ℕ∞) = 1} := @Finite.of_subsingleton _ ⟨fun a => (h0 a).elim⟩
  refine (allC_finite P (fun _ => ⊤) (fun _ => Or.inr rfl) this).2 ⟨fun p q h => ?_, Or.inr ⟨hne.some, rfl⟩⟩
  exact (h0 ⟨p, h⟩).elim

/-! ### Relative to the unicellularity of the operator `𝒱`, and in full -/

theorem chainVec_single {Ξ : Type} [i : DecidableEq Ξ] (q : Ξ) :
    chainVec q = lp.single (E := fun _ : Ξ => ℂ) 2 q (1 : ℂ) := by
  rw [Subsingleton.elim i fun a b => Classical.propDecidable (a = b)]
  rfl

/-- Countable well-ordered chains have run blocks, from the unicellularity of the operator `𝒱`. -/
theorem runBlock_wellOrdered : stmt_runBlock_wellOrdered := by
  classical
  intro hAB Ξ _ _ hwf
  rcases isEmpty_or_nonempty Ξ with hemp | hne
  · exact runBlock_finite Ξ
  intro κ hκ
  obtain ⟨m, θ, W, hm, -, -, -, hW1, hW2, -⟩ := lem_runblock hAB Ξ hwf κ (fun _ => 1) hκ fun _ _ => one_pos
  have hW : ∀ q r, W (chainVec q) r =
      if r < q then ((Real.sqrt (m r * m q) * Real.sin (θ q - θ r) : ℝ) : ℂ) else 0 := fun q r => by
    rw [chainVec_single]
    exact hW1 q r
  refine ⟨W, fun q r h => ?_, fun q r => ?_, ?_⟩
  · rw [hW, ite_eq_right h]
  · rw [hW]
    split_ifs
    · rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)).trans (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul (hm r).2 (hm q).2 (hm q).1.le (hκ r).le
    · rw [norm_zero]
      exact Real.sqrt_nonneg _
  · rw [hW2]
    refine Set.ext fun M => exists_congr fun D => and_congr ⟨fun h a b hab ha => ?_, fun h a b hb hab => h hab.le hb⟩ ?_
    · rcases hab.lt_or_eq with h1 | rfl
      · exact h b a ha h1
      · exact ha
    · have h1 : (⨆ γ ∈ D, Submodule.span ℂ {(lp.single 2 γ (1 : ℂ) : lp (fun _ : Ξ => ℂ) 2)}).topologicalClosure =
          chainSub D := by
        unfold chainSub closedSumSub
        simp only [chainVec_single]
      rw [h1]

/-- **Theorem 10.1** with its last sentence, if `δ⁻¹(1)` or its dual is well-ordered, from the unicellularity of
the operator `𝒱`. -/
theorem allC_wellOrdered : stmt_allC_wellOrdered := by
  intro hAB P _ _ δ hδ hwf
  refine allC_aux hδ fun h => runBlock_gap h fun l hl => ?_
  have key : ∀ i : PartialOrder {p : P // δ p = 1}, l.toPartialOrder = i →
      (WellFounded (fun a b => i.lt a b) ∨ WellFounded fun a b => i.lt b a) →
      WellFounded (fun a b => l.lt a b) ∨ WellFounded fun a b => l.lt b a := by
    rintro _ rfl h
    exact h
  rcases key _ hl hwf with hwf | hwf
  · exact runBlock_wellOrdered hAB _ hwf
  · have : Countable {p : P // δ p = 1}ᵒᵈ := inferInstanceAs (Countable {p : P // δ p = 1})
    exact runBlock_dual {p : P // δ p = 1}ᵒᵈ (runBlock_wellOrdered hAB {p : P // δ p = 1}ᵒᵈ hwf)

/-- If every countable chain has a run block, then Theorem 10.1 holds in full. -/
theorem allC_of_runBlock : stmt_allC_of_runBlock := fun hrun _ _ _ _ hδ =>
  allC_aux hδ fun h => runBlock_gap h fun _ _ => hrun _

end ISP
