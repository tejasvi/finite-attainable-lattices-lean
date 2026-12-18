# FORMALIZATION.md: Lean 4 formalization of part of "Finite attainable lattices after a counterexample to the invariant subspace problem"

This file is the inventory of a Lean 4 formalization of part of the paper. Paper version: version 1 (Zenodo
10.5281/zenodo.25136334, whose record includes the TeX source; `main.tex` sha256
`951d83404d1cd8d483f0b3d9d7af0d96b4e511ebb5b4fb1a59a7aaec8aeb492e`); numbers and `main.tex` line numbers below
refer to it unless stated otherwise. The record is released with version 2 of the paper: there, every formalized
statement of version 1 is unchanged and keeps its number, except Propositions 7.1 and 7.2, which are
Propositions 9.1 and 9.2; the last column of the table in §2 gives the numbers in version 2. Below, [10] is the
preprint Claude (Anthropic), "A counterexample to the invariant subspace problem on ℓ²", Hexagon 2612.00240
(reference [10] in version 2 of the paper and [7] in version 1). The Lean project is the folder `lean/`; paths
below are relative to `lean/`.

## 1. Summary
- **Formalized:**
  - the results of §2: Lemma 2.1, Propositions 2.2 and 2.3, Corollary 2.4;
  - the main **Theorem C** (constraints on a pentagon `Lat T ≅ N₅`, which is Proposition 6.1),
    including its last sentence (`N₅` is not the invariant subspace lattice of an operator on a
    finite-dimensional space);
  - five general results of §§4, 6 and 7, with the hypotheses of the paper: Lemma 4.1 (graph
    criterion), Proposition 4.3 (the invariant subspaces of `𝒥_n(B)` for a transitive `B` with
    persistent powers), Theorem 6.2 (visibility criterion), Proposition 7.1 (commuting couplings split)
    and Proposition 7.2 (normalized polynomial sequences produce bounded intertwiners);
  - the general results of §5 and Lemma 6.5, with the hypotheses of the paper: Proposition 5.1 (an
    operator realizing `1 ⊕ 2²`), Proposition 5.2 (adding a least or greatest element to a poset
    realized by a quasinilpotent operator) and Lemma 6.5 (disjointness of `S₁` and `cA`);
  - Theorem 6.7 (the pentagon construction) in the general form of Remark 6.8(ii): for an operator `A`
    with the properties listed in Lemma 6.5 and for `x₁`, `U` as in Lemma 6.3, the operator `T` of
    Theorem 6.7 has `Lat T ≅ N₅`, with the stated gap dimensions;
  - Lemma 6.3 (a Hilbert hotel for operator ranges). With it, every lemma, proposition, theorem and
    corollary of version 1 whose proof does not use [10] (see the paragraph of its introduction on the
    dependence on [10], l.174–188) is formalized;
  - Theorem A (first part) and Theorem B for every operator `A` on `ℓ²` with the properties of the operator
    of [10] that the paper proves in §3 (`PropsA5S`: transitivity, persistent powers (Lemma 3.1), a nonzero
    WOT cluster point of the normalized powers (Corollary 3.2), bounded ratios (Lemma 3.3 with `s = 1`) and
    `0 ∈ σ(A)` (Lemma 3.4)); and, for such `A` that are moreover quasinilpotent (as (Q) ensures, Lemma 3.4),
    the second part of Theorem A, so that Theorem A is formalized for them;
  - Corollary 4.5 in general form: for a transitive operator `B` on a separable infinite-dimensional space with
    persistent powers that is quasinilpotent,
    `Lat(B ⊗ I + I ⊗ N) = {H ⊗ V : V ∈ Lat N}` for every cyclic matrix `N`, and every finite product of finite
    chains is attained by such an operator with all gaps infinite-dimensional;
  - the results of §8 of version 2 of the paper whose proofs do not use [10] (new in version 2), with their
    summaries in its introduction: Theorem 8.1 (one-dimensional gaps), Corollary 8.2, Theorem E and the
    necessity part of Theorem 8.4 (Theorem D). With
    these, every lemma, proposition, theorem and corollary of version 1 or version 2 whose proof does not use
    [10] is formalized.
- **Not formalized:** the results whose proofs use the transitive operator of [10] as such: that it exists
  with the properties `PropsA5S` and, under (Q), is quasinilpotent (§2.3 and §3 of the paper derive this from
  [10]), Remark 4.6 (products of chains under (S) alone), the class `𝒦` and the other results listed in the
  paragraph of the introduction on the dependence on [10] (l.174–188) beyond Theorems A and B and
  Corollary 4.5; in version 2, §7, the
  sufficiency part of Theorem 8.4 (Theorem D) and Proposition 8.5, whose proofs use [10]; and the remarks.
  See §4.
- **Axioms.** Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`
  (`audit/AxiomsISP.lean`). There is no `sorry`, no `axiom` and no `native_decide`.
- **No named hypothesis** is used. Apart from Theorems A (first part) and B, the proofs of the formalized
  results, in the paper as here, do not use [10].
  Proposition 4.3 and Theorem 6.2 are criteria; the paper applies them to operators built from the
  operator of [10] (Theorems 4.4 and 6.7). Theorem 6.7 is formalized in general form: the properties of
  `A` used by its proof (those of Lemma 6.5) and the conclusion of Lemma 6.3 for `x₁`, `U` are
  hypotheses. Theorems A (first part) and B are formalized for every operator with the properties
  `PropsA5S`; that the operator of [10] has these properties is proved in the paper (§3, from [10]) and is
  not formalized.

## 2. Paper-to-Lean key
Statements are `def stmt_X : Prop`: those of §2 and Theorem C in `ISP/Spec.lean` (with the definitions `Lat`,
`IsTransitive`, `IsCoverIn`, `compression`, `IsPentagon`, `IsOneTwoSq`), those of §§4, 6, 7 in `ISP/Spec2.lean`
(with the definitions `blockOp`, `firstSummand`, `grOp`, `prodSub`, `entry12`, `jordanCLM`, `jordanOp`,
`jordanSub`), those of §5 and Lemma 6.5 in `ISP/Spec3.lean` (with the definitions `opV`, `S1op`, `sumSub`,
`Realizes`, `botFam`, `topFam`, `AddBotCond`, `AddTopCond`), and that of Theorem 6.7 in `ISP/Spec4.lean` (with
the definitions `Mop`, `Jop`, `graphMap`, `pentOp`), that of Lemma 6.3 in `ISP/Spec5.lean` (with three auxiliary
statements `douglasStmt`, `bandsStmt`, `secularStmt` and their combination `hotelAssemblyStmt`, which organize
the proof), and those of Theorem A (first part) and Theorem B in `ISP/Spec6.lean` (with `ell2` and `PropsA5S`),
those of Corollary 4.5 (general form) and the second part of Theorem A in `ISP/Spec8.lean` (with `tensorCLM`,
`tensorOp`, `tensorSub`, `matLat`, `IsCyclicMatrix`, and the auxiliary statements `stmt_spec_sep`,
`stmt_cor_products_lat`), and those of §8 of version 2 in `ISP/Spec7.lean` (with `latIcc`, `latSup`,
`IsDimOneCover`, `IsOneCover`, `IsInfCover`, `IsCoverChain`, `IsMkInterval`, `IsDownsetIso`, `HasDim`, and the
parts `stmt_thm_nec_a`, `stmt_thm_nec_b` of Theorem 8.1, which organize its proof). Proofs are theorems `ISP.X :
stmt_X.{u}` (every universe; `stmt_thmA_first`, `stmt_thmA_second`, `stmt_thmB` and `stmt_thmD_nec`, which are
about `ℓ²`, have no universe parameter). The paper letters its main theorems A, B, C in order (`\Alph` counter);
the Lean names `stmt_thmD`, `thmD`, `thmD_fin` follow the LaTeX label `thmD` of Theorem C (constraints).

| Paper item | main.tex | Lean statement | Lean theorem | File | v2 |
|---|---|---|---|---|---|
| Lemma 2.1(a): a transitive operator on a space of dimension ≥ 2 is injective with dense range, `T` and `T*` have no eigenvectors, the space is separable | 218–222 | `stmt_lem_gaps_a` | `ISP.lem_gaps_a` | `ISP/ThmD.lean` | Lemma 2.1(a) |
| Lemma 2.1(b): the compression to a gap is transitive; a gap has dimension `1` or `∞` | 223–224 | `stmt_lem_gaps_b` | `ISP.lem_gaps_b` | `ISP/ThmD.lean` | Lemma 2.1(b) |
| Proposition 2.2 (finite dimensions): `Lat T` finite ⇒ `T` cyclic and `Lat T ≅ ∏_λ C_{n_λ+1}`; every finite product of finite chains arises; `Lat T` distributive, not `N₅`, not `1 ⊕ 2²` | 236–241 | `stmt_prop_matrices` | `ISP.prop_matrices` | `ISP/MatLin.lean`, `MatJordan.lean`, `MatFin.lean`, `Matrices.lean` | Proposition 2.2 |
| Proposition 2.3 (dichotomy) | 258–261 | `stmt_prop_dichotomy` | `ISP.prop_dichotomy` | `ISP/Dichotomy.lean`, `ISP/Main.lean` | Proposition 2.3 |
| Corollary 2.4 | 272–275 | `stmt_cor_needtransitive` | `ISP.cor_needtransitive` | `ISP/Dichotomy.lean`, `ISP/Main.lean` | Corollary 2.4 |
| Lemma 4.1 (graph criterion): for transitive `B₁`, `B₂` and bounded `X`, `Lat [[B₁, X], [0, B₂]]` consists of `0`, `H₁ ⊕ 0`, `H₁ ⊕ H₂` and the graphs of the closed `Γ : D(Γ) ⊆ H₂ → H₁` with dense domain, `B₂ D(Γ) ⊆ D(Γ)` and `Γ B₂ y − B₁ Γ y = X y` | 403–408 | `stmt_lem_graph` | `ISP.lem_graph` | `ISP/Graph.lean` | Lemma 4.1 |
| Proposition 4.3: if `B` is transitive on a separable infinite-dimensional space and has persistent powers, then `Lat 𝒥_n(B) = {H^{(k)} : 0 ≤ k ≤ n}` for every `n ≥ 1` (definitions of `𝒥_n(B)`, `H^{(k)}`: l.424–426) | 424–432 | `stmt_prop_jordan` | `ISP.prop_jordan` | `ISP/JordanAux.lean`, `JordanCoord.lean`, `Jordan.lean` | Proposition 4.3 |
| Proposition 5.1: for transitive `C` on an infinite-dimensional `H_c`, `α ∈ ℂ`, `x ≠ 0` and `y ∉ ran(C* − ᾱ)`, the operator `T(w, s, z) = (α w + x s + ⟨z, y⟩, α s, C z)` on `ℂ_a ⊕ ℂ_b ⊕ H_c` realizes `{a < b, a < c}`: `Lat T = {0, ℂ_a, ℂ_a ⊕ ℂ_b, ℂ_a ⊕ H_c, H} ≅ 1 ⊕ 2²` ("realizes": l.505–508) | 514–519 | `stmt_prop_V` | `ISP.prop_V` | `ISP/PropV.lean` | Proposition 5.1 |
| Proposition 5.2(a): if a quasinilpotent `T_Q` realizes a finite poset `Q`, then some `y` has `P_{K_S} y ∉ ran T_S^*` for all nonempty down-sets `S`, and for each such `y`, `[[0, y^*], [0, T_Q]]` on `ℂ ⊕ K` is quasinilpotent and realizes `1 ⊕ Q` | 541–551 | `stmt_prop_addtop_a` | `ISP.prop_addtop_a` | `ISP/AddTopAux.lean`, `AddTopA.lean`, `AddTop.lean` | Proposition 5.2 |
| Proposition 5.2(b): likewise some `x` has `P_{K ⊖ K_S} x ∉ ran T^S` for all down-sets `S ≠ Q`, and for each such `x`, `[[T_Q, x], [0, 0]]` on `K ⊕ ℂ` is quasinilpotent and realizes `Q ⊕ 1` | 541–551 | `stmt_prop_addtop_b` | `ISP.prop_addtop_b` | `ISP/AddTopAux.lean`, `AddTopB.lean`, `AddTop.lean` | Proposition 5.2 |
| **Theorem C** (constraints; = Proposition 6.1, 701–708) | 132–137 | `stmt_thmD` | `ISP.thmD` | `ISP/ThmD.lean` | Theorem C (Proposition 6.1) |
| Theorem C, last sentence | 135–136 | `stmt_thmD_fin` | `ISP.thmD_fin` | `ISP/ThmD.lean` | Theorem C |
| Theorem 6.2 (visibility criterion): under (a)–(d), `Lat T = {0, A, B, C, H}`, a pentagon | 725–735 | `stmt_thm_visibility` | `ISP.thm_visibility` | `ISP/Sec67.lean` | Theorem 6.2 |
| Lemma 6.3 (a Hilbert hotel for operator ranges): for injective `A` with dense, non-closed range there are `x₁ ∉ ran A` and a unitary `U` with `U(ran A) = ran A ∔ ℂ x₁ = ran [A, x₁]` | 756–762 | `stmt_lem_hotel` | `ISP.lem_hotel` | `ISP/HotelDouglas.lean`, `HotelBands.lean`, `HotelSecularReal.lean`, `HotelSecularOp.lean`, `HotelSecular.lean`, `HotelForm.lean`, `HotelAssembly.lean`, `ISP/Main.lean` | Lemma 6.3 |
| Lemma 6.5 (disjointness of `S₁` and `cA`): for transitive `A` on `H₀ ≅ ℓ²` and `m_n → ∞` such that `A^{m_n}/‖A^{m_n}‖` has a nonzero WOT cluster point and `‖A^{m_n − 1}‖/‖A^{m_n}‖` is bounded, `x₁ ∉ ran A`, `S₁ = [[A, x₁], [0, 0]]` and `|c| > 1`: `Lat S₁ = {0, H₀ ⊕ 0, H₀ ⊕ ℂ}` and `Lat(S₁ ⊕ cA) = {L₁ ⊕ L₂ : L₁ ∈ Lat S₁, L₂ ∈ {0, H₀}}` | 814–822 | `stmt_lem_disjoint` | `ISP.lem_disjoint` | `ISP/DisjointAux.lean`, `Disjoint.lean` | Lemma 6.5 |
| Theorem 6.7 (the pentagon), general form (Remark 6.8(ii), l.925–926): for `A` with the hypotheses of Lemma 6.5, `x₁ ∉ ran A` and a unitary `U` with `U(ran A) = ran M`, `M = [A, x₁]` (the conclusion of Lemma 6.3): `Ŵ = A⁻¹U^*M` is bounded and invertible with `MŴ⁻¹ = UA`, and `T = [[S₁, 2Ŵ⁻¹ − JU], [0, 2A]]` has `Lat T = {0, 𝒜, ℬ, 𝒞, H}`, a pentagon, with `dim 𝒜 = ∞`, `dim(ℬ ⊖ 𝒜) = 1`, `dim ℬ^⊥ = dim 𝒞 = dim 𝒞^⊥ = ∞` (the last sentence, on the operators of the five intervals, is not stated) | 854–873 | `stmt_thm_pentagon` | `ISP.thm_pentagon` | `ISP/PentagonAux.lean`, `Pentagon.lean` | Theorem 6.7 (Remark 6.8(ii)) |
| Proposition 7.1 (commuting couplings split): for injective `B` on `H ≠ 0` and `0 ≠ c ≠ 1`, the graph of `((c−1)B)^{-1}` on `ran B` is a closed invariant subspace of `[[B, I], [0, cB]]` other than `0`, `H ⊕ 0`, `H ⊕ H` | 936–941 | `stmt_prop_split` | `ISP.prop_split` | `ISP/Sec67.lean` | Proposition 9.1 |
| Proposition 7.2 (normalized polynomial sequences produce bounded intertwiners): `q_k(B₁) → 0`, `q_k(B₂) → 0` strongly and `Δ_{q_k} → W` in the WOT imply `B₁ W = W B₂` | 960–963 | `stmt_prop_certificate` | `ISP.prop_certificate` | `ISP/Sec67.lean` | Proposition 9.2 |
| Theorem A, first part, for `A` with `PropsA5S`: for every `n ≥ 1`, `Lat 𝒥_n(A)` is the `(n+1)`-element chain `{H ⊗ span(e_1, …, e_k) : 0 ≤ k ≤ n}`, all of whose gaps are infinite-dimensional | 110–111 | `stmt_thmA_first` | `ISP.thmA_first` | `ISP/ThmAB.lean` | Theorem A |
| Theorem A, second part, for quasinilpotent `A` with `PropsA5S`: `Lat(A ⊗ I + I ⊗ N) = {ℓ² ⊗ V : V ∈ Lat N}` for every cyclic matrix `N`; every finite product of finite chains is attainable on `ℓ² ⊗ ℂᵐ ≅ ℓ²` with all gaps infinite-dimensional | 111–113 | `stmt_thmA_second` | `ISP.thmA_second` | `ISP/ProductsAttain.lean`, `ISP/Main.lean` | Theorem A |
| Corollary 4.5, general form: for transitive `B` with persistent powers (as in Proposition 4.3) that is quasinilpotent, `Lat(B ⊗ I + I ⊗ N) = {H ⊗ V : V ∈ Lat N}` for every cyclic `N`, and every finite product of finite chains is attained by some `B ⊗ I + I ⊗ N` with all gaps infinite-dimensional | 467–471 | `stmt_cor_products_gen` | `ISP.cor_products_gen` | `ISP/SpecSepAux.lean`, `SpecSep.lean`, `ProductsTensor.lean`, `ProductsQN.lean`, `Products.lean`, `ProductsAttain.lean`, `ISP/Main.lean` | Corollary 4.5 |
| Theorem B (the pentagon) for `A` with `PropsA5S`: the operator `T` of Theorem 6.7 on `ℓ² = H₀ ⊕ ℂ ⊕ H₀` (with `x₁`, `U` from Lemma 6.3) has `Lat T = {0, 𝒜, ℬ, 𝒞, ℓ²} ≅ N₅`, `𝒞` the graph of `G = U^* [A, x₁]`, with gap dimensions `(∞, 1, ∞)` and `(∞, ∞)` | 123–130 | `stmt_thmB` | `ISP.thmB` | `ISP/ThmAB.lean`, `ISP/Main.lean` | Theorem B |
| Theorem 8.1 (one-dimensional gaps; new in version 2): for finite `Lat T` and a `1`-cover `x ⋖ x'` with eigenvalue `λ`: (a) if `x ≤ y` and `x' ≰ y`, then `[x, x' ∨ y] ≅ [x, y] × 2` via `w ↦ w`, `w ↦ w ∨ x'`, every `w ⋖ w ∨ x'` is a `1`-cover with eigenvalue `λ`, and no `1`-cover in `[x, y]` has eigenvalue `λ`; (b) dually for `z ≤ x'`, `z ≰ x`; for quasinilpotent `T`, every cover in these intervals is an `∞`-cover | — | `stmt_thm_nec` | `ISP.thm_nec` | `ISP/NecA.lean`, `NecB.lean`, `NecFull.lean`, `ISP/Main.lean` | Theorem 8.1 |
| Corollary 8.2 (a)–(d) (new in version 2): for `dim H = ∞` and finite `Lat T`: every maximal chain has an `∞`-cover, and if one maximal chain of `[a, b]` consists of `1`-covers, all do; no member has two distinct upper (or lower) `1`-covers with the same eigenvalue; in `Lat T ≅ N₅` only `A ⋖ B` can be a `1`-cover; in an interval `≅ M_k`, `k ≥ 3`, every cover is an `∞`-cover | — | `stmt_cor_nec_abcd` | `ISP.cor_nec_abcd` | `ISP/CorNecAux.lean`, `CorNec.lean`, `ISP/Main.lean` | Corollary 8.2 |
| Corollary 8.2(e): if `Lat T ≅ 𝒪(P)`, the dimension of the gap of `S ⋖ S ∪ {p}`, and its eigenvalue if it is one-dimensional, depend only on `p`; incomparable elements with one-dimensional gaps have different eigenvalues | — | `stmt_cor_nec_e` | `ISP.cor_nec_e` | `ISP/CorNecEAux.lean`, `CorNecE.lean`, `ISP/Main.lean` | Corollary 8.2 |
| Corollary 8.2, last sentence: for quasinilpotent `T`, no member has two distinct `1`-covers above or below it, every interval all of whose covers are `1`-covers is a chain, and in (e) the elements with one-dimensional gaps form a chain | — | `stmt_cor_nec_qn` | `ISP.cor_nec_qn` | `ISP/CorNecAux.lean`, `CorNec.lean`, `ISP/Main.lean` | Corollary 8.2 |
| Theorem E (one-dimensional gaps; new in version 2): the isomorphisms of Theorem 8.1(a), (b) and the exclusion of `1`-covers with eigenvalue `λ`; all gaps in an interval `≅ M_k`, `k ≥ 3`, are infinite-dimensional; for quasinilpotent `T`, no member has two distinct one-dimensional gaps above or below it | — | `stmt_thmE` | `ISP.thmE` | `ISP/CorNec.lean`, `ISP/Main.lean` | Theorem E |
| Theorem 8.4 (Theorem D), necessity (new in version 2): if there are a quasinilpotent `T` on `ℓ²` and a lattice isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T` with gap dimensions `δ : P → {1, ∞}`, then `δ⁻¹(1)` is a chain and `δ⁻¹(∞) ≠ ∅` | — | `stmt_thmD_nec` | `ISP.thmD_nec` | `ISP/CorNecE.lean`, `ISP/Main.lean` | Theorem 8.4 (Theorem D) |

## 3. Encoding choices
- Hilbert spaces are complex inner product spaces with `CompleteSpace` (for the finite-dimensional
  statements, `FiniteDimensional`, which implies completeness); operators are continuous linear
  maps `H →L[ℂ] H`. Spaces range over an arbitrary universe `u`; in Lemma 4.1 and Proposition 7.2
  the two spaces `H₁`, `H₂` lie in the same universe.
- `Lat T` is the set of closed `T`-invariant subspaces, ordered by inclusion (as a subtype of
  `Submodule ℂ H`). "`Lat T ≅ L`" is an order isomorphism `↥(Lat T) ≃o L`.
- A *gap* is `N ⊓ Mᗮ` for a covering pair `M ⊂ N` of `Lat T` (`IsCoverIn T M N`). The *compression*
  of `T` to a subspace `K` is `P_K T|_K` (`compression T K`); for an invariant `A` it is the
  restriction `T|_A`. The statements quantify over the (`Prop`-valued) `HasOrthogonalProjection`
  instance of `K`, which holds for every closed subspace.
- "`Lat T ≅ N₅` with `A ⊂ B`" is `IsPentagon T A B C`: `Lat T = {0, A, B, C, H}` with `A ⊊ B` and
  `C` incomparable to `A` and `B` (the paper's definition, §6, l.695–697); "`Lat T ≅ 1 ⊕ 2²`" is
  `IsOneTwoSq T D X Y`; `∃ A B C, IsPentagon T A B C` is equivalent to `Lat T ≅ N₅`, and
  `∃ D X Y, IsOneTwoSq T D X Y` to `Lat T ≅ 1 ⊕ 2²`.
- In Proposition 2.2, the eigenvalues index the product (the subtype of eigenvalues of `T`) and
  `n_λ` is the dimension of the maximal generalized eigenspace (algebraic multiplicity); distributivity
  is stated with the submodule operations, which are the lattice operations of `Lat T` in finite
  dimensions.
- "Infinite-dimensional" is `¬ FiniteDimensional`; "dimension 1" is `finrank = 1`.
- Theorem C does not restate the remark `B ∩ C = 0` of the paragraph defining pentagons (l.696); it is
  used in the proof.
- `H₁ ⊕ H₂` is the Hilbert direct sum `WithLp 2 (H₁ × H₂)`; `blockOp B₁ X B₂` is the block operator
  `[[B₁, X], [0, B₂]]`, `firstSummand` is `H₁ ⊕ 0`, `prodSub L₁ L₂` is `L₁ ⊕ L₂`, and `entry12 S` is the
  `(1,2)` entry `P_{H₁} S|_{H₂}` of an operator `S` on `H₁ ⊕ H₂`.
- An operator `Γ : D(Γ) ⊆ H₂ → H₁` is a `LinearPMap` `H₂ →ₗ.[ℂ] H₁`; "closed" is `LinearPMap.IsClosed`
  (closed graph); its graph in the paper's orientation `{(Γ y, y)} ⊆ H₁ ⊕ H₂` (l.206–207) is `grOp Γ`.
  The equation `Γ B₂ y − B₁ Γ y = X y` is stated for `y ∈ D(Γ)` with `B₂ y ∈ D(Γ)`, next to the
  invariance condition `B₂ D(Γ) ⊆ D(Γ)`.
- `𝒥_n(B) = B ⊗ I + I ⊗ J_n` on `H^n = H ⊗ ℂ^n` is `jordanOp B n` on `PiLp 2 (fun _ : Fin n => H)`, with
  `(𝒥_n(B) z)_i = B z_i + z_{i+1}` (`z_n = 0`; coordinates are indexed from `0`); `H^{(k)}` is
  `jordanSub H n k`, the vectors whose coordinates `i ≥ k` vanish. Under the identification
  `z ↦ ∑_i z_i ⊗ e_{i+1}` of `H^n` with `H ⊗ ℂ^n`, this is `H ⊗ span(e_1, …, e_k)`. The persistent powers
  hypothesis is the paper's: `m_k → ∞`, unit vectors `ξ`, `ζ`, `c > 0` and
  `c ‖B^{m_k}‖ ≤ |⟨B^{m_k} ξ, ζ⟩|` for all `k`.
- In Theorem 6.2, `T|_B ⊕ T|_C` is `blockOp (compression T B) 0 (compression T C)` on `B ⊕ C` (the
  compressions are the restrictions, as `B` and `C` are invariant); `A` as a subspace of `B` is
  `A.comap B.subtype`; `A + C` and `B + C` are algebraic sums (`⊔` of submodules); `T⁻¹(B) = B` is
  `B.comap T = B`. Hypothesis (d) quantifies over the `HasOrthogonalProjection` instances of `B`, `C`,
  as above for compressions; as these instances are proofs of a proposition, this is equivalent to (d)
  for the canonical instances.
- In Proposition 7.2, `q_k(B)` is `Polynomial.aeval B (q k)`; strong convergence to `0` is
  `q_k(B) x → 0` for every vector `x`; `Δ_{q_k}` is `entry12 (q_k(T))`; WOT convergence `Δ_{q_k} → W`
  is `⟨Δ_{q_k} y, x⟩ → ⟨W y, x⟩` for all `y`, `x`, with `W` a bounded operator.
- In Proposition 5.1, `ℂ_a ⊕ ℂ_b ⊕ H_c` is `WithLp 2 (ℂ × WithLp 2 (ℂ × H_c))` and `T` is `opV α x y C`;
  "`T` realizes `V`" is stated as `IsOneTwoSq T ℂ_a (ℂ_a ⊕ ℂ_b) (ℂ_a ⊕ H_c)` with the explicit subspaces
  `firstSummand`, `prodSub ⊤ firstSummand`, `prodSub ⊤ (prodSub ⊥ ⊤)`, the sums of the gaps over the
  down-sets of `V`. The paper's inner product is linear in the first argument and Mathlib's `⟪·, ·⟫_ℂ`
  in the second: the paper's `⟨z, y⟩` is `⟪y, z⟫_ℂ`, and `y^* : u ↦ ⟨u, y⟩` (Proposition 5.2) is
  `innerSL ℂ y`.
- In Proposition 5.2, a finite poset `Q` is a type with `[PartialOrder Q] [Finite Q]` (in the universe of
  the space); down-sets are the sets `S` with `IsLowerSet S`; `1 ⊕ Q` and `Q ⊕ 1` are `WithBot Q` and
  `WithTop Q`. `Realizes T Kq` says that the subspaces `K_q` are nonzero, closed, pairwise orthogonal and
  span the space, and that `Lat T` consists of the sums `K_S = sumSub Kq S` over the down-sets `S`. The new
  operator is required to realize `1 ⊕ Q` (resp. `Q ⊕ 1`) with the decomposition `ℂ ⊕ 0`, `0 ⊕ K_q`
  (resp. `K_q ⊕ 0`, `0 ⊕ ℂ`) (`botFam`, `topFam`), which is what the paper's proof gives.
  "Quasinilpotent" is `spectralRadius ℂ T = 0`. The conditions `P_{K_S} y ∉ ran T_S^*` and
  `P_{K ⊖ K_S} x ∉ ran T^S` are stated without projections (`AddBotCond`, `AddTopCond`): no `g ∈ K_S`
  has `T_Q^* g − y ∈ K_S^⊥`, resp. no `g ∈ K_S^⊥` has `x − T_Q g ∈ K_S^⊥⊥`. This is equivalent, as
  `T_S^* g = P_{K_S} T_Q^* g` for `g ∈ K_S` and `T^S g = P_{K_S^⊥} T_Q g` for `g ∈ K_S^⊥`.
- In Lemma 6.5, `S₁ = [[A, x₁], [0, 0]]` on `H₀ ⊕ ℂ` is `S1op A x₁` and `S₁ ⊕ cA` is
  `blockOp (S1op A x₁) 0 (c • A)`; "`H₀ ≅ ℓ²`" is: separable and infinite-dimensional; a WOT cluster
  point is a `MapClusterPt` in Mathlib's weak operator topology `H₀ →WOT[ℂ] H₀`; the ratio
  `‖A^{m_n − 1}‖/‖A^{m_n}‖` uses natural-number subtraction (for `m_n = 0` it is `1`).
- In Theorem 6.7, `K = H₀ ⊕ ℂ` is `WithLp 2 (H₀ × ℂ)` and the space is `K ⊕ H₀`; `M = [A, x₁]` is
  `Mop A x₁` and `J : a ↦ (a, 0)` is `Jop`; `U` is a linear isometry equivalence, and
  `U(ran A) = ran A ∔ ℂ x₁ = ran M` is stated as `x₁ ∉ ran A` and `U(ran A) = ran M`. `Ŵ` enters through
  its inverse `V = Ŵ⁻¹`, the bounded operator with `M V = U A` (unique, as `M` is injective): the statement
  asserts that such a `V` exists as a bounded invertible operator, and that for it
  `T = [[S₁, 2V − J U], [0, 2A]]` (`pentOp A x₁ U V`) has the stated lattice. `𝒜`, `ℬ` and
  `𝒞 = {(k, U^* M k) : k ∈ K}` are `prodSub firstSummand ⊥`, `firstSummand` and the range of
  `graphMap (U^* M)`; `ℬ ⊖ 𝒜` is `ℬ ⊓ 𝒜ᗮ`. `0 ∈ σ(A)`, mentioned in Remark 6.8(ii), follows from
  `x₁ ∉ ran A`.
- In Lemma 6.3, `U(ran A) = ran A ∔ ℂ x₁ = ran M` is stated as `x₁ ∉ ran A` and `U(ran A) = ran M`
  (`M = Mop A x₁`), as in Theorem 6.7. `ISP/Spec5.lean` also states three auxiliary facts used in the proof,
  a range inclusion of Douglas type (`douglasStmt`), spectral bands of a positive injective operator that is
  not bounded below (`bandsStmt`) and the eigenvalues of a rank-one perturbation of a diagonal operator
  (`secularStmt`), and the deduction of Lemma 6.3 from them (`hotelAssemblyStmt`); all four are proved, and
  `lem_hotel` combines them.
- In Theorems A and B, `ℓ²` is `ell2 = lp (fun _ : ℕ => ℂ) 2`. `PropsA5S A` lists the properties of the
  operator of [10] built under (S) that the paper proves in §3 (from [10] and its construction, §2.3): `A` is
  transitive; there are unit vectors `ξ`, `ζ` and `m_n → ∞` with `Re ⟨A^{m_n} ξ, ζ⟩ ≥ ‖A^{m_n}‖/2 > 0`
  (Lemma 3.1, without the condition `ξ, ζ ∈ K₁`, which the proofs do not use; the paper's `⟨A^{m_n} ξ, ζ⟩`
  is `⟪ζ, A^{m_n} ξ⟫_ℂ`); `A^{m_n}/‖A^{m_n}‖` has a nonzero WOT cluster point (Corollary 3.2);
  `sup_n ‖A^{m_n − 1}‖/‖A^{m_n}‖ < ∞` (Lemma 3.3 with `s = 1`); and `0 ∈ σ(A)`, i.e. `¬ IsUnit A`
  (Lemma 3.4). In Theorem A, the gaps of the chain are `jordanSub ell2 n (k+1) ⊓ (jordanSub ell2 n k)ᗮ`. In
  Theorem B, `ℓ² = H₀ ⊕ ℂ ⊕ H₀` is `WithLp 2 (WithLp 2 (ell2 × ℂ) × ell2)`, and `T`, `𝒜`, `ℬ`, `𝒞` are as in
  Theorem 6.7, with `x₁`, `U` as in Lemma 6.3 and `V = Ŵ⁻¹`.
- In §8 of version 2 (`ISP/Spec7.lean`), the interval `[a, b]` of `Lat T` is `latIcc T a b`; the join `a ∨ b`
  in `Lat T` is the closed span `latSup a b` (the closure of `a ⊔ b`), the meet is `a ⊓ b`. A cover `a ⋖ b`
  (`IsCoverIn T a b`) is a `1`-cover if `finrank (b ⊓ aᗮ) = 1` (`IsDimOneCover`) and an `∞`-cover if `b ⊓ aᗮ`
  is infinite-dimensional (`IsInfCover`); a `1`-cover has eigenvalue `λ` if `(T − λ) b ⊆ a` (`IsOneCover`),
  the form of the definition that the paper notes as equivalent. "`[x, y] × 2 ≅ [x, x' ∨ y]` via
  `(w, 0) ↦ w`, `(w, 1) ↦ w ∨ x'`" is an order isomorphism `↥(latIcc T x y) × Bool ≃o ↥(latIcc T x (latSup x' y))`
  with these values (`false < true`, componentwise order); maximal chains of `[a, b]` are sequences of covers
  `a = c_0 ⋖ ⋯ ⋖ c_n = b` (`IsCoverChain`); an interval `≅ M_k` is one whose members other than `a`, `b` are
  `k ≥ 3` pairwise incomparable subspaces (`IsMkInterval`); "`Lat T ≅ 𝒪(P)` via `S ↦ M_S`" is `IsDownsetIso T M`,
  with the gap of `S ⋖ S ∪ {p}` equal to `M (S ∪ {p}) ⊓ (M S)ᗮ`; gap dimensions `δ : P → {1, ∞}` take values in
  `ℕ∞` (`HasDim`).
- In Corollary 4.5 and the second part of Theorem A (`ISP/Spec8.lean`), `H ⊗ ℂⁿ` is `PiLp 2 (Fin n → H)` and
  `B ⊗ I + I ⊗ N` is `tensorOp B N`, `(tensorOp B N z)_i = B z_i + ∑_j N_{ij} z_j` (for `N = J_n` this is
  `jordanOp B n`); `H ⊗ V` is `tensorSub H n V`, the span of the vectors `h ⊗ v = (v_i h)_i` with `v ∈ V`;
  `Lat N` is `matLat N`; `N` is cyclic if some `v` has `span{N^k v} = ℂⁿ`. "Every finite product of finite
  chains `∏_i C_{n_i + 1}` is attainable with all gaps infinite-dimensional" is an operator `T = tensorOp B N` with
  `↥(Lat T) ≃o (∀ i, Fin (n_i + 1))` and every cover an `∞`-cover; `H ⊗ ℂᵐ` is isometric to `ℓ²` (for `ℓ²`)
  when `m ≥ 1`, which holds unless the product has one element. Persistent powers are as in Proposition 4.3;
  "quasinilpotent" is `spectralRadius ℂ B = 0`.

## 4. Not formalized
- The results whose proofs use the operator `A` of [10] as such, which the paper lists in its paragraph on the
  dependence on [10] (l.174–188): that `A` exists with the properties `PropsA5S` (§2.3 and §3: persistent powers
  of `A`, …), Theorems A and B for that operator (they are formalized for every operator with the properties
  `PropsA5S`, the second part of Theorem A for quasinilpotent ones), Theorem 4.4 and Corollary 4.5 for that
  operator (Corollary 4.5 is formalized in general form), Remark 4.6, the last sentence of Proposition 5.1, the
  class `𝒦` (Definition 5.4 through Example 5.8), the parenthetical example in Lemma 6.5, Theorem 6.7 for the
  operator of [10] (its general form is formalized, except the last sentence on the operators of the five
  intervals), and the statements about `A` elsewhere.
- The remarks.
- In version 2: §7 (test vectors and heterogeneous couplings), the sufficiency part of Theorem 8.4 (Theorem D)
  and the example after it, and Proposition 8.5, whose proofs use [10].
- The §2.1 conventions are used inside the proofs only as far as needed (for example the interval
  isomorphism `[M, N] ≅ Lat` of the gap compression is used in one direction).

## 5. Proof notes
- Lemma 2.1: as in the paper; the finite-dimensional case of (b) uses an eigenvalue
  (`Module.End.exists_eigenvalue`).
- Proposition 2.2: generalized eigenspace decomposition (`Submodule.eq_iSup_inf_genEigenspace`); inside
  one generalized eigenspace with a one-dimensional eigenspace, every invariant subspace is a kernel of a
  power (by a rank count instead of the paper's minimal-`k` argument); cyclicity and the one-dimensional
  eigenspaces use that a space over an infinite field is not a finite union of proper subspaces. The
  realization of a product of chains uses `⊕_i J_{n_i}(λ_i)` on a Euclidean space. `1 ⊕ 2²` is excluded
  through its unique atom `D`, contained in every nonzero member: two distinct eigenvalues would give two
  disjoint nonzero eigenspaces in `Lat T`, so there is one eigenvalue and `Lat T` is a chain (instead of the
  paper's "5 is prime").
- Proposition 2.3: a maximal finite-dimensional member `M` of `Lat T` and a minimal member `N` above it
  give an infinite-dimensional gap when `dim H = ∞`; the finite-dimensional case is Proposition 2.2.
- Theorem C: as in Proposition 6.1 (its last sentence is derived from `¬ FiniteDimensional A`, not through
  Proposition 2.2) (modular law; finite-dimensional plus closed is closed; for `B + C`
  closed, the bounded projection onto `B` along `C` makes `A + C` closed; `Lat T*` for `B^⊥`, `C^⊥`).
- Lemma 4.1: as in the paper (l.410–416). For `M ∈ Lat T`, `M ∩ (H₁ ⊕ 0)` is `0` or `H₁ ⊕ 0`, and the
  closure of the projection of `M` to `H₂` is `0` or `H₂`; in the remaining case `M` is the graph of a
  closed operator on the projection.
- Proposition 4.3: a variant of the paper's proof that avoids weak compactness. By induction on `n`, a
  member `M` of `Lat 𝒥_{n+1}(B)` either contains `H^{(1)}` (and comes from `Lat 𝒥_n(B)`) or meets it in
  `0`; in the second case, downward induction on the last nonvanishing coordinate `p` and the binomial
  expansion of `𝒥^m` make normalized vectors of `M` asymptotic to vectors `(B^{m_k} v/‖B^{m_k}‖, 0, …, 0)`
  of `H^{(1)}`. Such sequences tend to `0` weakly because `H^{(1)} ∩ M = 0` (the lemma
  `inner_tendsto_zero_of_inf_eq_bot`, which replaces the weak compactness step), and this contradicts
  persistence, so `M = 0`. The proof does not use separability, `‖ξ‖ = 1` or `n ≥ 1`; the theorem keeps
  the paper's hypotheses.
- Proposition 5.1: as in the paper, with two simplifications: `Lat(α ⊕ C)` is computed through the
  intersection with `H_c` (using that `C` has no eigenvectors), and when `M ∩ ℂ_a = 0`, the closedness
  of `M` gives `γ` with `M ⊆ {(⟨u, γ⟩, u)}` directly, without the closed-functional argument, and the
  invariance identity extends to the closure of the projection of `M`.
- Proposition 5.2: for a down-set `S`, the set of excluded `y` (resp. `x`) is the subspace `A(L) + L^⊥`
  with `L = K_S`, `A = T_Q^*` (resp. `L = K_S^⊥`, `A = T_Q`); if it were the whole space, the open mapping
  theorem would make `A^*` bounded below on `L`, which contradicts quasinilpotence (Gelfand's formula);
  finitely many proper subspaces do not cover the space. The lattices are computed as in the paper; in
  (a), the case `M ∩ (ℂ ⊕ 0) = 0` uses a vector of `M^⊥` instead of the closed-functional argument.
  Quasinilpotence of `T`: `‖T^{m+1}‖ ≤ ‖T‖ ‖T_Q^m‖`.
- Theorem 6.2: as in the paper (l.737–748), with `Ψ(b, c) = b + c` from `B ⊕ C` to `H`: every
  `N ∈ Lat T` pulls back to one of the six subspaces of (d), and (a)–(c) and the density of `A + C`
  then determine `N`.
- Lemma 6.5: `Lat S₁` from the case analysis of Lemma 4.1 with `B₂ = 0` on `ℂ`. For `Lat(S₁ ⊕ cA)`,
  normalizing by `c^{m_n} ‖A^{m_n}‖` instead of `|c|^{m_n} ‖A^{m_n}‖`, along an ultrafilter on which
  `A^{m_n}/‖A^{m_n}‖ → W` in the WOT, replaces the paper's subsequence and phase limit `ω₀`; the argument
  uses only `N ∩ (0 ⊕ H₀) = 0`, so the paper's case distinction on `N₁` is not needed. The proof does not
  use separability or infinite dimension.
- Theorem 6.7: `V h` is the preimage of `U A h` under the injective `M`; `V` is bounded by the closed
  graph theorem and invertible by the open mapping theorem. Instead of checking the hypotheses of
  Theorem 6.2, the proof uses `Ψ(k, h) = (k + V h, A h)`, which satisfies `Ψ (S₁ ⊕ 2A) = T Ψ`: for
  `N ∈ Lat T`, `Ψ⁻¹(N)` lies in `Lat(S₁ ⊕ 2A)`, which Lemma 6.5 (with `c = 2`) describes, and the three
  possible cases give `N = 0, 𝒜, ℬ`, `N = 𝒞`, or `N ⊇ 𝒜 + 𝒞`, which is dense. Separability is not
  needed: it is only passed on to Lemma 6.5, whose proof does not use it.
- Lemma 6.3: the paper's proof, organized through the auxiliary statements of `ISP/Spec5.lean`. Douglas'
  range inclusion (`douglas`) by the Hahn–Banach theorem and the Riesz representation. Instead of the
  spectral projections of the dyadic model, closed spectral subspaces `F_k` of `P = A A^*`, the closures of
  the ranges of `f_k(P)` for continuous tent functions `f_k` on disjoint bands, in the continuous functional
  calculus (`bands`); points of `σ(P)` close to `0` exist because `P` is injective and not bounded below.
  The eigenvalues of `Λ + x ⊗ x` (`secular`): one root of the secular equation in each interval by the
  intermediate value theorem on explicit intervals, and completeness of the eigenvectors by Mathlib's
  spectral theorem for compact selfadjoint operators. The assembly (`hotel_assembly`) compares `‖A^* h‖²`
  with the paper's operator `D` through finite partial sums over the `F_k` and a limit, and applies Douglas'
  inclusion in both directions; `x₁ ∉ ran A` follows from test vectors. The assembly does not use the
  injectivity of `A` (dense range suffices).
- Theorem A (first part): Proposition 4.3 with `c = 1/2`; each gap contains a copy of `ℓ²`. Theorem B:
  Lemma 2.1(a) gives injectivity and dense range, `¬ IsUnit A` a non-closed range, Lemma 6.3 then `x₁`
  and `U`, and Theorem 6.7 the rest; separability of `ℓ²` is proved directly.
- Theorem 8.1: part (a) directly with subspaces. For `w ∈ [x, y]` and `g ∈ y` with `(T − λ) g ∈ w`, `g ∈ w`:
  otherwise `ν ↦ w ⊔ ℂ(e + νg)` (with `x' = x ⊕ ℂe`) would give infinitely many members of `Lat T`; this
  replaces the compressions of the paper. Then the members of `[x, x' ∨ y]` are the `w ∈ [x, y]` and the
  `w ⊔ ℂe`. Part (b) from (a) for `T^*`, through `m ↦ mᗮ`, as in the paper. The last sentence: on a
  one-dimensional gap, a quasinilpotent operator has eigenvalue `0` (`|λ|^n ≤ ‖T^n‖` and Gelfand's formula).
- Corollary 8.2 and Theorem E: (a) without Theorem 8.1 (finite-dimensional gaps add up along a chain, and gaps
  have dimension `1` or `∞` by Lemma 2.1(b)); (b)–(d) and the `M_k` part of Theorem E from Theorem 8.1 as in
  the paper; (e) through the projection onto `M_{S'}^⊥`, injective with dense range between the two gaps (its
  first part without Theorem 8.1); the last sentence through Theorem 8.1 directly. Parts (e) and the last
  sentence do not use `dim H = ∞`.
- Theorem 8.4 (necessity): the quasinilpotent clause of Theorem 8.1 gives the chain condition; if every gap
  were one-dimensional, every `M_S` would be finite-dimensional, but `M_P = ℓ²` is not.
- Corollary 4.5 (general form): spectral separation (`spec_sep`) without holomorphic functional calculus: for
  each eigenvalue, polynomials in `T` obtained by splitting the binomial expansion of `((1 − q) + q)^{2k−1} = 1`,
  with `q` the Lagrange basis polynomial, converge pointwise to the components of the decomposition, since the
  powers of the quasinilpotent parts decay faster than the coefficients `(8K)^k` grow. The lattice is computed
  without the Jordan normal form: the cyclic vector is split along the generalized eigenspaces of `N`, matrices
  `U_λ` built from it intertwine `J_n` with `N − λ`, and on each block Proposition 4.3 applies. The products of
  chains use the realization of Proposition 2.2 (`⊕_i J_{n_i}(λ_i)`), and `V ↦ H ⊗ V` is an order embedding. The
  second part of Theorem A follows as Theorem A's first part (persistent powers from `PropsA5S` with `c = 1/2`).
- Proposition 7.1: as in the paper; the graph of `Γ` is the kernel of a bounded operator, hence closed.
  The hypothesis `c ≠ 0` is not used.
- Proposition 7.2: as in the paper (l.965–967): compare the `(1,2)` entries of `T q(T) = q(T) T`, test
  against vectors (with the adjoint of `B₁`) and pass to the limit.

## 6. Checks and audits
- **Build:** the project is set up to build with `lake build` (default target `ISP`). The verification
  of this release compiled every module from source with `lean` in dependency order, into an empty
  build directory, with Lean 4 v4.35.0, the lakefile's options and Mathlib v4.35.0 (pinned in `lean-toolchain` and
  `lake-manifest.json`); `lake` itself was not run in that verification.
- **Axioms:** `audit/AxiomsISP.lean` (e.g. `lake env lean audit/AxiomsISP.lean`) prints the axioms of the
  twenty-eight theorems and checks, by `example`, that each proves its statement, in every universe.
- **Audits:** independent reviews compared every statement with the paper (all twenty-eight faithful; the
  encoding notes are in §3) and checked every proof, the composition of the final theorems and their
  axioms (no problem found); their corrections to this documentation are applied.
