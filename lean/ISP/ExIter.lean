import ISP.KExamplesAux
import ISP.KConstruction
import ISP.SpecEx

/-!
# Example 5.8 (iv) from Theorem 5.7

Let `A` have the properties `IsKBase` on a separable space `H`, and assume Theorem 5.7 for the class `𝒦` built from
`A`. The iterates of Example 5.8 (iv) are attained by the following triples of `𝒦`, with the gaps read off from
Theorem 5.7 (infinite-dimensional exactly at the chain points):

* `1 ⊕ ({p} ⊔ C_n) ⊕ 1`: (K1), (K4) with `c = 1`, then the two steps of (K3) (`kBot`, then `kTop`), with the
  vectors of (K3) given by Theorem 5.7;
* `(1 ⊕ (P₁ ⊔ C_n)) ⊔ C_{n'}` for `(P₁, T₁, c_*) ∈ 𝒦`: (K4) with `c = c_* + 1`, (K3) (`kBot`), and (K4) with
  `c = c_* + 2`.

The spaces are separable: every triple of `𝒦` lives on a separable space (`sep_of_inK`).
-/

namespace ISP

open scoped InnerProductSpace

namespace ExIter

open KExamples

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H}

/-- Every triple of `𝒦` lives on a separable space. -/
theorem sep_of_inK {t : KTriple} (ht : InK A t) : TopologicalSpace.SeparableSpace t.K := by
  induction ht with
  | one => exact sep_kOne
  | chain c n _ _ => exact sep_kChain A c n
  | bot t y _ _ ih => exact sep_kBot y ih
  | top t x _ _ ih => exact sep_kTop x ih
  | union t c n _ _ _ ih => exact sep_kUnion A c n ih

/-- Example 5.8 (iv): `1 ⊕ ({p} ⊔ C_n) ⊕ 1`. -/
theorem iter_a (hK : stmt_thm_K) (hA : IsKBase A) (n : ℕ) (hn : 1 ≤ n) :
    AttainsWithGaps (WithTop (WithBot (Unit ⊕ Fin n))) (iterBigA n) := by
  have h0 : InK A (kUnion A kOne 1 n) := InK.union kOne 1 n InK.one (show (0 : ℝ) < 1 by norm_num) hn
  obtain ⟨y, hy⟩ := (hK H A hA _ h0).2.1
  have h1 : InK A (kBot (kUnion A kOne 1 n) y) := InK.bot _ y h0 hy
  obtain ⟨x, hx⟩ := (hK H A hA _ h1).2.2
  have h2 : InK A (kTop (kBot (kUnion A kOne 1 n) y) x) := InK.top _ x h1 hx
  refine attains_of_good (hK H A hA _ h2).1 (sep_kTop x (sep_kBot y (sep_kUnion A 1 n sep_kOne)))
    ⟨some (some (Sum.inr ⟨0, hn⟩)),
      (chain_kTop_some _ x _).mpr ((chain_kBot_some _ y (Sum.inr ⟨0, hn⟩)).mpr trivial)⟩
    (OrderIso.refl _) ?_
  rintro (_ | (_ | (u | k)))
  · exact iff_of_false (by rintro ⟨k, hk⟩; cases hk) (chain_kTop_none _ x)
  · exact iff_of_false (by rintro ⟨k, hk⟩; cases hk)
      (fun h => chain_kBot_none _ y ((chain_kTop_some _ x _).mp h))
  · exact iff_of_false (by rintro ⟨k, hk⟩; cases hk)
      (fun h => ((chain_kBot_some _ y (Sum.inl u)).mp ((chain_kTop_some _ x _).mp h) : False))
  · exact iff_of_true ⟨k, rfl⟩
      ((chain_kTop_some _ x _).mpr ((chain_kBot_some _ y (Sum.inr k)).mpr trivial))

/-- Example 5.8 (iv): `(1 ⊕ (P₁ ⊔ C_n)) ⊔ C_{n'}` for `(P₁, T₁, c_*) ∈ 𝒦`. -/
theorem iter_b (hK : stmt_thm_K) (hA : IsKBase A) {t : KTriple} (ht : InK A t) (n n' : ℕ) (hn : 1 ≤ n)
    (hn' : 1 ≤ n') : AttainsWithGaps (WithBot (t.P ⊕ Fin n) ⊕ Fin n') (iterBigB t n n') := by
  have h0 : InK A (kUnion A t (t.cstar + 1) n) := InK.union t _ n ht (lt_add_one _) hn
  obtain ⟨y, hy⟩ := (hK H A hA _ h0).2.1
  have h1 : InK A (kBot (kUnion A t (t.cstar + 1) n) y) := InK.bot _ y h0 hy
  have h2 : InK A (kUnion A (kBot (kUnion A t (t.cstar + 1) n) y) (t.cstar + 1 + 1) n') :=
    InK.union _ _ n' h1 (lt_add_one _) hn'
  refine attains_of_good (hK H A hA _ h2).1
    (sep_kUnion A _ n' (sep_kBot y (sep_kUnion A _ n (sep_of_inK ht))))
    ⟨Sum.inr ⟨0, hn'⟩, trivial⟩ (OrderIso.refl _) ?_
  rintro ((_ | (q | k)) | k')
  · exact iff_of_false (fun h => h) (chain_kBot_none _ y)
  · exact (chain_kBot_some _ y (Sum.inl q)).symm
  · exact iff_of_true trivial ((chain_kBot_some _ y (Sum.inr k)).mpr trivial)
  · exact iff_of_true trivial trivial

/-- **Example 5.8** (iv), general form, from Theorem 5.7. -/
theorem ex_K_iter_of (hK : stmt_thm_K) : stmt_ex_K_iter := by
  intro H _ _ _ _ A hA
  exact ⟨fun n hn => iter_a hK hA n hn, fun t ht n n' hn hn' => iter_b hK hA ht n n' hn hn'⟩

end ExIter

/-- **Example 5.8** (iv) for the operator of data satisfying (P1)–(P4), (S) and (Q), if it is transitive: the
general form applied on `ℓ²`. -/
theorem ex_K_iter_construction_of (hE : stmt_ex_K_iter) : stmt_ex_K_iter_construction := by
  intro c hc hQ htr
  have := ThmABProof.ell2_separableSpace
  exact hE ell2 c.A (isKBase_construction c hc hQ htr)

end ISP
