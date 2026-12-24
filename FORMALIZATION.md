# FORMALIZATION.md: Lean 4 formalization of part of "Attainable lattices after a counterexample to the invariant subspace problem"

This file is the inventory of a Lean 4 formalization of part of the paper (titled "Finite attainable lattices after a
counterexample to the invariant subspace problem" in versions 1 and 2). Paper version: version 1 (Zenodo
10.5281/zenodo.25136334, whose record includes the TeX source; `main.tex` sha256
`951d83404d1cd8d483f0b3d9d7af0d96b4e511ebb5b4fb1a59a7aaec8aeb492e`); numbers and `main.tex` line numbers below refer to
it unless stated otherwise. The present version accompanies version 4 of the paper (Zenodo 10.5281/zenodo.25511091;
`main.tex` sha256 `112336d563a9a2aa82fcf937486aac4e912ed09793e299cae04078d6e2e50aa6`); version 7 of this record, which
was written for version 3 of the paper (Zenodo 10.5281/zenodo.25404283), is the one cited in version 4. In versions 2
and 3, every formalized statement of version 1 is unchanged and keeps its number, except Propositions 7.1 and 7.2, which
are Propositions 9.1 and 9.2 in version 2 and Propositions 12.1 and 12.2 in version 3 (Lemmas 7.1–7.3 and the §8 results
new in version 2 are unchanged and keep their numbers in version 3); the numbering of version 4 is described in §1. The
last column of the table in §2 gives the numbers in versions 2 and 3, and in version 4 for the results taken from it.
Version 1 of this record (Zenodo 10.5281/zenodo.25381451) was released with version 2 of the paper (Zenodo
10.5281/zenodo.25381446); version 2 (Zenodo 10.5281/zenodo.25393178) added §3, the last sentence of Theorem 6.7, §5.3
and further results for the construction of [10]; version 3 (Zenodo 10.5281/zenodo.25404282, released with version 3 of
the paper) added Corollary 3.2 and Proposition 5.6 for the construction of [10]; version 4 (Zenodo
10.5281/zenodo.25425103) added Lemmas 7.1–7.3 and Theorem 7.5 (v3: Theorem 7.7) of §7, the sufficiency part and full
equivalence of Theorem 8.4 (Theorem D), Proposition 8.5 (`L_7`), and §9 of version 3; version 5 (Zenodo
10.5281/zenodo.25440457) added §7.3 of version 3 (Lemmas 7.5 and 7.6), Donoghue's theorem on weighted backward shifts,
§10 of version 3 (Theorem 10.1 in full and Lemma 10.2), and §11 of version 3 (Theorem 11.1, Corollary 11.2, Lemmas
11.3–11.6, and Theorem F, the form of Theorem 11.7 with a lattice isomorphism, relative to Lemma 11.8); version 6
(Zenodo 10.5281/zenodo.25445101) added Lemma 11.8 (`ISP.lem_runblock`, relative to the Aleman–Bergman canonical-system
unicellularity input `stmt_AB25_unicellular`, with its Hilbert–Schmidt construction, elementary symmetric function
decay, and `L²` Volterra operator proved without Aleman–Bergman) and Theorem F directly from `stmt_AB25_unicellular`;
version 7 (Zenodo 10.5281/zenodo.25509314) added three inline examples: the example after Proposition 5.6 (`Lat(A ⊕
cA)`), Example 5.8 (iv) (iterates), and the example after Theorem 8.4 (`diag(α, β) ⊕ A`); version 8 (Zenodo
10.5281/zenodo.25515601) added, from Section 9 of version 4, the equivalence of (ii) and (iii) in Theorem 9.1 with the
description of the gap datum, the lattice part of Corollary 9.2, Subsection 9.2 (apart from one remark), Examples 9.3
and 9.4, the display (5), Lemmas 9.5 and 9.6, the first sentence of Lemma 9.7(a), the strong limit in Step 3 of the
proof of Theorem 9.8 and the lattice part of the closing paragraph of Section 9, and, from §9 of version 3, its inline
example after the definition of doubling-generated assignments and the statements of Example 9.6 that `H_2` is not
congruence normal; version 9 (Zenodo 10.5281/zenodo.25533729) added, from version 4, Proposition 8.5 ((ii) relative to
the facts taken from [10]), Theorem 9.8 for the functor of a gap datum with `k(0) = 0` (part (a) and the last two
sentences, for bounded `T`, with quasinilpotence of `T|_𝓡` when `T` is quasinilpotent), Theorem 9.1 (iii) ⇒ (i)
(relative to a named premise for the input from Lemma 9.7(b), and, for gap data whose lattice is distributive, relative
to the facts taken from [10]), the second sentence of Lemma 9.7(a) (existence, relative to the facts taken from [10]),
the realization of the assignments of Corollary 9.2(a), of the first assignment of Corollary 9.2(b) and of Examples 9.3
and 9.4 by quasinilpotent operators (relative to the facts taken from [10]), and the necessity in Theorem 10.1 (Theorem
C of version 4) for every countable poset; version 10 (Zenodo 10.5281/zenodo.25563011) added part (b) of Theorem 9.8 for
the functor of a gap datum with `k(0) = 0`, in generator form, and, relative to the named premise for the input from
Lemma 9.7(b), the realization of the second assignment of Corollary 9.2(b) and of the assignment of Corollary 9.2(c) by
quasinilpotent operators, and Theorem 9.1 (i) ⇒ (ii), without premises; version 11 (Zenodo 10.5281/zenodo.25581908)
proved the input from Lemma 9.7(b), a named premise in versions 9 and 10 (`ISP.genpos_exists`), and with it, without
premises, Theorem 9.1, Theorem B of version 4, the realizations of Corollary 9.2 and of Examples 9.3 and 9.4 and the
equivalence of (i) and (ii) in Theorem 8.4, and added Theorem 9.8 for every functor `F` with `F(0) = 0`, in full and
without premises, and the deduction of the equivalence of (i) and (ii) in Theorem 8.4 for general `δ` from the case `δ ≡
∞`; version 12 (Zenodo 10.5281/zenodo.25586880) proved `stmt_A5_exists` and `stmt_A5_dual_exists`, which were named
premises in earlier versions, and with them the results listed in §1 ("The input from [10]"), and stated Theorem 11.7 of
version 3 in full; and the present version proves Theorem 10.1 of version 4 (Theorem C) for every countable poset, and
its Lemma 10.2, Theorem F, Theorem 11.7 and Lemma 11.8 of version 3, and further sentences of Sections 7–9 of version 4,
without a premise, so that no result depends on a named premise. Below, [10] is the preprint Claude (Anthropic), "A
counterexample to the invariant subspace problem on ℓ²", Hexagon 2612.00240 (reference [11] in versions 3 and 4 of the
paper, [10] in version 2 and [7] in version 1). The Lean project is the folder `lean/`; paths below are relative to
`lean/`.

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
  - §3 of the paper: Corollary 3.2 and Lemma 3.4 in general form; and, for any data satisfying the description of the
    construction in §2.3 (`D_n ≥ 3` slots, `T_n` nilpotent with a cyclic vector), the facts (P1)–(P4) and condition (S)
    of Definition 2.6 (`IsA5Construction`), Lemmas 3.1 and 3.3 and, when the operator `A` of the construction is
    transitive, Corollary 3.2, Lemma 3.4 (its second sentence under (Q)), the properties `PropsA5S` and Theorems A (the
    second part under (Q); with Theorem 4.4 and Corollary 4.5) and B for `A`. These results take from [10] exactly what
    the paper takes (l.174–185): the description of the construction in §2.3, the facts (P1)–(P4) and the transitivity
    of `A` ([10, Theorem 1.1]), as hypotheses on the data; (P5), which provides parameters satisfying (S) and (Q), is
    not needed for them. Data with all these properties exist (`ISP.A5_exists`);
  - the last sentence of Theorem 6.7 (the restrictions and compressions of `T` to the five intervals are similar
    to `A`, `0`, `2A`, `2A`, `A`), in the general form of Remark 6.8(ii), so that Theorem 6.7 is formalized in
    full in that form;
  - §5.3: Proposition 5.6 (adjoining a disjoint chain) in general form, with the bound of Lemma 5.5 on `T₁` as
    hypothesis; the class `𝒦` of Definition 5.4 (an inductive predicate), Lemma 5.5 and Theorem 5.7, and
    Example 5.8 (i) and (iii) (`1 ⊕ 2²` with gaps `(1; 1, ∞)` and `(1; ∞, ∞)`, their duals, and the chains with
    gaps `(1, …, 1, ∞, …, ∞, 1, …, 1)`), for every operator `A` with the properties used in §5 (`IsKBase`:
    transitive on an infinite-dimensional space, `‖A‖ ≤ 1`, quasinilpotent, persistent powers, bounded ratios for
    every `s`; the space separable); Example 5.8 (ii) (Boolean lattices) is a case of the second part of Theorem A;
  - for the operator `A` of the construction (with (Q) for §5.3), when it is transitive: the properties `IsKBase`, hence
    Proposition 5.6, Theorem 5.7 and Example 5.8 (i), (iii) for `A`; the last sentence of Proposition 5.1 (`1 ⊕ 2²` with
    gaps `1, 1, ∞`), the example of Lemma 6.5, and Theorem 6.7 including its last sentence. With these, every lemma,
    proposition, theorem and corollary of version 1 is formalized, those whose proofs use [10] with the facts taken from
    [10] (above) as hypotheses on the operator;
  - Corollary 4.5 in general form: for a transitive operator `B` on a separable infinite-dimensional space with
    persistent powers that is quasinilpotent,
    `Lat(B ⊗ I + I ⊗ N) = {H ⊗ V : V ∈ Lat N}` for every cyclic matrix `N`, and every finite product of finite
    chains is attained by such an operator with all gaps infinite-dimensional;
  - the results of §8 of version 2 of the paper whose proofs do not use [10] (new in version 2, unchanged in
    version 3), with their summaries in its introduction: Theorem 8.1 (one-dimensional gaps), Corollary 8.2,
    Theorem E and the necessity part of Theorem 8.4 (Theorem D). With these, every lemma, proposition, theorem and
    corollary of version 1 or version 2 whose proof does not use [10] is formalized;
  - Lemmas 7.1–7.3 of §7 (prescribed decay of powers, test vectors, and WOT limit estimates) and the sufficiency part
    and full equivalence of **Theorem 8.4 (Theorem D)**: for a finite poset `P` and `δ : P → {1, ∞}`, `𝒪(P)` with gap
    dimensions `δ` is attainable by a quasinilpotent operator on `ℓ²` iff `δ⁻¹(1)` is a chain and `δ⁻¹(∞) ≠ ∅`. Theorem
    D is formalized both in general form (relative to `stmt_tv_supply`) and relative to the paper's input from [10] via
    (P5)–(P7) (`stmt_A5_exists` in `ISP/Spec16.lean`), which is proved here; so it holds without premises
    (`ISP.thmDist_suff_all`, with the last sentence of Theorem 8.4). The equivalence is also proved by another route
    (`ISP.thmDist_all`, see below);
  - Theorem 7.5 (v3: Theorem 7.7, heterogeneous three-element chain `Lat [[A, u ⊗ v^*], [0, B]] = {0, ℓ² ⊕ 0, ℓ² ⊕ H₂}`,
    in general form and for the construction under `(S_u)` alone) and Proposition 8.5 (the non-modular `7`-element
    lattice `L_7` with prescribed gap dimensions, in general form and for the construction under `(S)` and `(Q)`). With
    these, **every numbered/lettered theorem, lemma, proposition and corollary of version 2** (37 results, including all
    five main theorems A–E) is formalized, those whose proofs use [10] with the ingredients taken from [10] as
    hypotheses or through `stmt_A5_exists`, which is proved here;
  - §9 of version 3 (admissible assignments and doubling; does not use [10]): Theorem 9.1 (Day doubling preserves
    admissibility iff (D1)–(D3)), Lemma 9.2 (every doubling-generated assignment is bad-pair-free), Proposition 9.3
    (semimodular lattices), Theorem 9.4 (doubling-generated characterization for quotient-bad-pair-free, upper/lower
    semimodular and modular lattices, plus a `14`-element non-doubling-generated admissible assignment; omitting
    only the `|L| ≤ 13` computer-search clause), Proposition 9.5 (twisted doubling `M[C; R]`), and Example 9.6
    (`H_2 = 2^3[C; R]`);
  - §7.3 and §10 of version 3: Lemma 7.5 (`ker T_n = ℂ k_n` under (P7) and the `ran T_n^*` criterion) and Lemma 7.6
    (dual test vectors `φ_n^{(t)}`, finite-stage bounds and WOT limits `W_(s)` under `(S^*_v)`), completing all of §7 of
    version 3; Donoghue's theorem on weighted backward shifts on `ℓ²` (does not use [10]); Lemma 10.2 (path expansion
    and high-index tail bound on convex `V`, does not use [10]); and Theorem 10.1 in full (necessity, which does not use
    [10], plus sufficiency and the full equivalence from `stmt_tv_supply`, which is proved here;
    `ISP.thm_countable_all`);
  - §11 of version 3 (well-founded posets): adjoint duality for `RealizesCountable` and necessity of Theorem 11.7 /
    Theorem F for both well-founded and co-well-founded countable posets (without [10] or Aleman–Bergman); the dual
    test-vector supply `ISP.tv_dual_supply`; Lemmas 11.3–11.6 (`wf_qn`, `wf_path`, `wf_Aprime`, `wf_Rcomp`); Theorem
    11.1 in full (`δ⁻¹(1)` of order type `< ω · 2`, plus all-`∞` realizations for nonempty well-founded and
    co-well-founded countable posets, without Aleman–Bergman); Corollary 11.2 (every gap pattern on `ω + 2`); Lemma 11.8
    (`ISP.lem_runblock_decay`; the form of earlier versions is `stmt_runblock`, `ISP.runblock_all`); and Theorem 11.7 /
    Theorem F, in the form of Theorem F (`ISP.thm_wfiff_all`) and in the wording of Theorem 11.7
    (`ISP.thm_wfiff_realizes_all`), all without a premise. Theorem 11.7 of version 3 says that some quasinilpotent
    operator *realizes* `P` with `dim H_p = δ(p)`; the statement `stmt_thm_wfiff` has a lattice isomorphism with these
    gap dimensions instead, which is the form of Theorem F. Versions 5 to 11 of this record called it Theorem 11.7 in
    full. This was wrong from version 5 on: the sufficiency in `stmt_thm_wfiff` states less than the sufficiency in
    Theorem 11.7. (Docstrings in `ISP/Spec22.lean`, `Main6.lean`, `Main7.lean` and `WFThmFRealizes.lean`, which are
    unchanged, still name it "Theorem 11.7 / Theorem F".) The full wording is now a theorem as well
    (`stmt_thm_wfiff_realizes`, `ISP.thm_wfiff_realizes_all`), without a premise. Together with the earlier items, all
    six main theorems (Theorems A–F) and every numbered theorem, lemma, proposition, and corollary of version 3 are
    formalized (omitting only the `|L| ≤ 13` computer-search clause of Theorem 9.4);
  - three inline examples: the example after Proposition 5.6 (`Lat(A ⊕ cA) = {L₁ ⊕ L₂ : L₁, L₂ ∈ {0, ℓ²}}`
    for `0 < c ≠ 1`, although `A` and `cA` both have spectrum `{0}`) and Example 5.8 (iv) (the iterates
    `1 ⊕ ({p} ⊔ C_n) ⊕ 1` and `(1 ⊕ (P₁ ⊔ C_n)) ⊔ C_{n'}` for `(P₁, T₁, c_*) ∈ 𝒦` are attainable, with the gap
    dimensions given by Theorem 5.7), for every operator `A` with the properties `IsKBase` on a separable space
    and for the operator of the construction under (Q) when it is transitive; and the example after Theorem 8.4
    (new in version 2: for nonzero `α ≠ β`, `diag(α, β) ⊕ A` realizes the three-element antichain with gaps
    `(1, 1, ∞)`), for every transitive quasinilpotent operator `A` on an infinite-dimensional Hilbert space and
    for the operator of the construction under (S) and (Q) when it is transitive;
  - from Section 8 of version 4 (operators that are not quasinilpotent): **Proposition 8.5** of version 4, for a finite
    poset `P` and `δ : P → {1, ∞}`. Part (i), without premises: if a bounded operator `T` on `ℓ²` has a lattice
    isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T` with `dim (M_{S ∪ {p}} ⊖ M_S) = δ(p)` for every cover `S ⋖ S ∪ {p}`,
    then `δ⁻¹(∞) ≠ ∅` and every cover-connected component of `δ⁻¹(1)` (a connected component of the graph on `δ⁻¹(1)`
    whose edges are the covering pairs of `P`) is a chain. By Corollary 1.2 of T. S. Tomar, "Operators with finitely
    many invariant subspaces" (Zenodo 10.5281/zenodo.25516295) and the paragraph after it, this condition is also
    sufficient; this is not formalized here; the equivalence is `FinInv.nonqn_iff` in version 5 of the Lean record of
    that paper (Zenodo 10.5281/zenodo.25592516). Part (ii), without premises (`ISP.prop_nonqn_suff_all`; its proof uses
    Theorem 8.4 with its last sentence): if `δ⁻¹(∞) ≠ ∅` and `δ⁻¹(1) ∩ K` is a chain for every connected component `K`
    of `P`, then some bounded operator on `ℓ²` realizes `P` with `dim H_p = δ(p)`. Part (iii), without premises: for `V
    = {a < p, a < q}` with `δ(a) = ∞` and `δ(p) = δ(q) = 1`, some bounded operator on `ℓ²` has a lattice isomorphism of
    `𝒪(V)` onto `Lat T` with gap dimensions `δ` iff some transitive operator on `ℓ²` has at least two points in its
    spectrum, and then `V` is realized with `dim H_x = δ(x)`; the same holds for `V^op = {p < a, q < a}`. Part (iii) is
    an equivalence and asserts neither side;
  - from Section 9 of version 4 of the paper (finite lattices; does not use [10]): the equivalence of (ii) and (iii) in
    **Theorem 9.1**: an assignment `δ` of `1` or `∞` to the covers of a finite lattice `L` is admissible iff `(L, δ)` is
    isomorphic to `L(M; k, κ)` for a gap datum `(M; k, κ)`, with admissibility as defined in version 4 (the three
    conditions (A1)–(A3), `IsAdmissible3`) and as defined in §9 of version 3 (the four conditions `IsAdmissible`, whose
    (A3) and (A4) are (A2) and (A3) of version 4 and which agree with the three conditions), together with the
    description of the datum in (iii) (`M` is the quotient of `L` by the congruence generated by the `1`-covers, `k(m) +
    1` is the number of elements of the class `m`, and `κ(m, m')` is the largest `i` with `(m, i) ≤ (m', 0)`); the
    implication (i) ⇒ (ii) of **Theorem 9.1**, without premises: if there are a quasinilpotent operator `T` on `ℓ²` and
    a lattice isomorphism of `L` onto `Lat T` that carries `δ` to the gap dimensions, then `δ` is admissible (as in the
    paper, this is contained in Theorem 8.1 and Corollary 8.2(a)); the implication (iii) ⇒ (i), also without premises,
    see below; the facts about gap data stated before Theorem 9.1 (the functor `F` of a gap datum is well defined, maps
    the `i`-dimensional submodule of `F(m)` onto the submodule of `F(m')` of dimension `max(i − κ(m, m'), 0)`, and `L(M;
    k, κ) ≅ L(F)`), and that `L(M; k, κ)` is a lattice (proof of (iii) ⇒ (ii)); the lattice part of **Corollary 9.2**,
    that is, its proof (data with `k` taking the values `0` and `1`, and `1` only at pairwise incomparable elements, are
    gap data, with `κ(m, m') = k(m)` forced, and the data named there give the lattices with the assignments (a)–(c));
    **Subsection 9.2** (for `k ≤ 1`, `L(M; k, κ)` is the twisted doubling `M[C; R]`, and Day's doubling `M[C]` with `C`
    convex if `R = ∅`; translated vertical covers generate the same congruence; a cover created by a twisted doubling
    generates a congruence inside the kernel of the projection, whose classes have at most two elements; the other
    covers lie over covers of `M`, `ISP.doub_cover`, `ISP.gap_cover`); **Examples 9.3 and 9.4** (the gap data on `2³`;
    `H_2` has `14` elements, is the lattice `H_2` of Example 9.6 of version 3, and its assignment is not obtained by
    iterating Day's doublings; the lattice of Example 9.4 has `16` elements, and its assignment is not obtained by
    iterating doublings and twisted doublings; in both, every `1`-cover generates the congruence whose classes are the
    fibres over `M`); and the lattice part of the **closing paragraph of Section 9**: for a finite poset `P` whose
    `1`-labelled points `Ξ` form a chain `Ξ ≠ P`, the down-sets `S` with `S ∖ Ξ = m` are the `m ∪ Ξ_j`, `α(m) ≤ j ≤
    α(m) + k(m)` (`Ξ_j` the set of the `j` smallest elements of `Ξ`, `α(m)` the number of elements of `Ξ` below some
    element of `m`), and `𝒪(P)` with its gap assignment is `L(𝒪(P ∖ Ξ); k, κ)` for the gap datum with `κ(m, m') =
    min(k(m), α(m') − α(m))`; and the deduction in that paragraph: if every finite nonempty poset is realized by a
    quasinilpotent operator on `ℓ²` with only infinite-dimensional spaces `ℋ_p` (Theorem 8.4 for `δ ≡ ∞`, a hypothesis
    of the implication `stmt_thmDist_of_inf`), then the equivalence of (i) and (ii) in Theorem 8.4 holds for every `δ`;
  - from Section 9 of version 4 (general position and realizing functors): the display (5) (`T^{-1} H_m = H_m`,
    and `T H_m` is dense in `H_m`, also for the powers of `T`) and **Lemmas 9.5 and 9.6**, stated for every bounded
    `T` under the other standing hypotheses of §9.4 (without quasinilpotence, which their proofs do not use; so
    these statements are more general than the paper's), with the theorem of Fillmore and Williams used in the
    proof of Lemma 9.6 (an operator range of finite codimension is closed; reference [19] in version 4), proved
    here; the first sentence of **Lemma 9.7(a)** (a quasinilpotent operator that realizes a finite nonempty poset
    `P` and has only infinite-dimensional gaps is in general position for `𝒪(P)`); and the strong limit in Step 3
    of the proof of **Theorem 9.8**, for every bounded operator `Λ` between Hilbert spaces (`Λ^*Λ + t⁻¹` is
    invertible for `t > 0`, `G_t = (Λ^*Λ + t⁻¹)⁻¹ Λ^*Λ` converges strongly to the orthogonal projection onto
    `(ker Λ)^⊥` as `t → ∞`, and `‖G_t ξ‖ ≤ t^{1/2} ‖Λ ξ‖`);
  - from Section 9 of version 4 (realizing functors): **Theorem 9.8** in full, for every functor `F : M → Mod` with
    `F(0) = 0` and without premises (`stmt_thm_functor_all_lat`): for `T` in general position for an isomorphism `m ↦
    H_m` of `M` onto `Lat T` with only infinite-dimensional gaps, and for `r ≥ 1` with `z^r F(m) = 0` for all `m`, there
    is a separable Hilbert space `𝓡 ⊆ H`, continuously included, with `T^r H ⊆ 𝓡` and `T 𝓡 ⊆ 𝓡`, with part (a), with
    isomorphisms `𝒴_m/𝒳_m ≅ F(m)`, natural in `m`, under which `T` acts as `z` (part (b)), and with `Lat(T|_𝓡) ≅ L(F)`;
    `T|_𝓡` is quasinilpotent if `T` is. The gap dimensions are given for every `F`, not only for uniserial `F(m)`: `dim
    U' − dim U` for `(m, U) ≤ (m, U')`, and infinite for different `m`. Without the statements on `Lat(T|_𝓡)` and on
    quasinilpotence this is Theorem 5.3 of T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo
    10.5281/zenodo.25516295) (`stmt_thm_functor_all`). For the functors of gap data, `L(F)` is identified with `L(M; k,
    κ)` in the next item;
  - from Section 9 of version 4, for gap data: **Theorem 9.8** for the functor of a gap datum with `k(0) = 0`: parts (a)
    and (b) and the last two sentences, for bounded `T`, with quasinilpotence of `T|_𝓡` when `T` is quasinilpotent. That
    is, for the functor `F` of a gap datum `(M; k, κ)` with `F(0) = 0`, for `T` in general position for an isomorphism
    `m ↦ H_m` of `M` onto `Lat T` with only infinite-dimensional gaps (under the other standing hypotheses of §9.4; the
    paper assumes `T` quasinilpotent), and for `r ≥ 1` with `z^r F(m) = 0` for all `m`, there is a Hilbert space `𝓡 ⊆
    H`, continuously included, with `T^r H ⊆ 𝓡` and `T 𝓡 ⊆ 𝓡`, such that `Lat(T|_𝓡)` is the disjoint union over `m ∈ M`
    of the sets of closed invariant `𝓛` with `𝒳_m ⊆ 𝓛 ⊆ 𝒴_m`, the closure of such an `𝓛` in `H` is `H_m`, `Lat(T|_𝓡) ≅
    L(F) ≅ L(M; k, κ)`, the gaps `(m, U) ⋖ (m, U')` are one-dimensional and all other gaps are infinite-dimensional;
    and, for part (b), there are `g_m ∈ 𝒴_m` such that the classes of the `S^a g_m`, `a < k(m)`, form a basis of
    `𝒴_m/𝒳_m`, `S^{k(m)} g_m ∈ 𝒳_m`, and `g_m − S^{e(m, m')} g_{m'} ∈ 𝒳_{m'}` for `m ≤ m'`, where `S = T|_𝓡` and `F(m →
    m')` is multiplication by `z^{e(m, m')}`, `e(m, m') = k(m') − k(m) + κ(m, m')`; this generator form of part (b) is
    equivalent to isomorphisms `𝒴_m/𝒳_m ≅ F(m)` of `ℂ[z]`-modules, natural in `m`, under which `T` acts as `z` (§3).
    This case of Theorem 9.8 contains Theorem 5.3 of T. S. Tomar, "Operators with finitely many invariant subspaces"
    (Zenodo 10.5281/zenodo.25516295) for the functor of a gap datum with the single label 0 (the statement of Theorem
    5.3 is part (b)). With Theorem 9.8, **Theorem 9.1**, (iii) ⇒ (i): if `(L, δ) ≅ L(M; k, κ)` for a gap datum `(M; k,
    κ)`, there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism of `L` onto `Lat T` that carries `δ`
    to the gap dimensions. This is formalized without premises (`ISP.thm_gap_iii_i_all`). The input from Lemma 9.7(b),
    `stmt_genpos_exists` (every finite lattice with at least two elements is the lattice of a quasinilpotent operator on
    `ℓ²` in general position with only infinite-dimensional gaps), is proved here (`ISP.genpos_exists`; see §4 and §5).
    The forms relative to `stmt_genpos_exists` and, for gap data whose lattice `M` is distributive, relative to
    `stmt_A5_exists`, through Theorem 8.4 and Lemma 9.7(a) as in the paper, are kept. With (i) ⇒ (ii) and (ii) ⇔ (iii),
    this gives **Theorem B** of version 4 (finite lattices) as a single statement, without premises (`ISP.thmB_v4`): for
    a finite lattice `L` and an assignment `δ` of `1` or `∞` to its covers, there are a quasinilpotent operator `T` on
    `ℓ²` and a lattice isomorphism of `L` onto `Lat T` that carries `δ` to the gap dimensions iff `δ` is admissible.
    Further, without premises, the second sentence of **Lemma 9.7(a)**, existence (for every finite distributive lattice
    `M` with at least two elements, a quasinilpotent operator on `ℓ²` in general position for an isomorphism of `M` onto
    `Lat T` with only infinite-dimensional gaps), with its example `c_1A ⊕ ⋯ ⊕ c_nA` for an antichain
    (`ISP.genpos_sum`); and the realization of the assignments of **Corollary 9.2(a), (b) and (c)** and of **Examples
    9.3 and 9.4** (the sentence after Example 9.4) by quasinilpotent operators on `ℓ²`. For the second assignment of
    Corollary 9.2(b) and the assignment of Corollary 9.2(c) the paper uses the theorem of Liu and Guo (reference [34] in
    version 4); their gap data have the lattices `M = N₅` (`k = 1` at the atom `c`) and `M = M₃` (`k = 1` at one atom),
    which are not distributive. The other data have `M = 2²` or `M = 2³`, and for them the forms relative to
    `stmt_A5_exists` are kept as well;
  - consequences of `ISP.genpos_exists`, without premises: **Theorem 8.4**, the equivalence of (i) and (ii), for every
    finite poset (`ISP.thmDist_all`), deduced from Theorem 9.1 as in the closing paragraph of Section 9; the last
    sentence of Theorem 8.4, that the operator can be chosen to realize `P` with `dim H_p = δ(p)`, does not follow from
    a lattice isomorphism; it is `ISP.thmDist_suff_all`, from `ISP.A5_exists`. Every finite lattice with at least two
    elements is isomorphic to `Lat T` for a quasinilpotent operator `T` on `ℓ²` with only infinite-dimensional gaps
    (`ISP.finite_lattice_realized`), in particular every finite chain with at least two elements
    (`ISP.finite_chain_realized`) and every finite product of finite chains that has at least two elements
    (`ISP.prod_chains_realized`); these two contain the last sentences of Theorem 4.4 and Corollary 4.5, but say nothing
    about the operators constructed there. There is a quasinilpotent operator on `ℓ²` without nontrivial closed
    invariant subspaces (`ISP.exists_transitive_quasinilpotent`, stated with notions of Mathlib only, and
    `ISP.exists_isTransitive_quasinilpotent`). For every functor `F` from a finite lattice with at least two elements to
    finite-dimensional `ℂ[z]`-modules, with `F(0) = 0` and `z` nilpotent on each `F(m)`, `L(F)` is isomorphic to `Lat S`
    for a quasinilpotent operator `S` on a separable Hilbert space, with the gap dimensions of Theorem 9.8
    (`ISP.functor_lattice_realized`). The negative answer to the invariant subspace problem for `ℓ²` is a result of
    [10], and the realization of every finite lattice with at least two elements by a quasinilpotent operator on `ℓ²` is
    a theorem of Liu and Guo, also proved by Yuan and Ren (Hexagon 2612.04896, Theorem 4); neither is new here (§4);
  - **The input from [10]**, without premises: for every positive sequence `ρ` there are data `D_n`, `T_n`, `τ_n`,
    `ε_n`, … as in §2.3 of the paper with (P1)–(P4), (S), (Q), the consequences of (P7) that are used, and the bounds
    for the decay of the powers, whose limit operator `A` on `ℓ²` has no nontrivial closed invariant subspaces, and
    vectors `u ∉ ran T_1` and `v ∉ ran T_1^*` with `(S_u)` and `(S^*_v)` (`ISP.A5_dual_exists : stmt_A5_dual_exists`;
    without `v` it is `ISP.A5_exists : stmt_A5_exists`). The construction itself is that of [10]; the form used in the
    proof is the one-block case of the argument of Liu and Guo. The operator is constructed by the proof given here; the
    text of [10] is not verified, and it is not claimed that every admissible choice of the parameters gives an operator
    without nontrivial closed invariant subspaces (§4, §5). With them, without premises: the sufficiency in Theorem 8.4
    with its last sentence (a quasinilpotent operator on `ℓ²` that realizes `P` with `dim H_p = δ(p)`;
    `ISP.thmDist_suff_all`), Proposition 8.5(ii) of version 4 (`ISP.prop_nonqn_suff_all`), and, from version 3, Theorem
    10.1 (countable posets with finite principal ideals; `ISP.thm_countable_all`), Theorem 11.1
    (`ISP.thm_wellfounded_all`) and Corollary 11.2 (`ISP.cor_omega2_all`); also the supply of operators with test
    vectors and prescribed decay (`ISP.tv_supply_all`, `ISP.tv_dual_supply_all`; Lemmas 7.1–7.3 and 7.6). Moreover,
    there is one transitive quasinilpotent operator `A` on `ℓ²` with `‖A‖ ≤ 1` for which Lemma 3.4, Theorem 4.4,
    Corollary 4.5, Propositions 5.1 and 5.6, Theorem 5.7, the second lattice of Example 5.8 (iv), the examples on `A ⊕
    cA` and `diag(α, β) ⊕ A`, the example of Lemma 6.5, Theorem 6.7 in the form of Theorem B of versions 1–3 (the
    pentagon; for some `x₁` and `U` as in Lemma 6.3, without the sentences on similarity), Theorem 7.7 (7.5 in version
    2) and Proposition 8.5 of versions 2 and 3 hold (`ISP.operator_exists`), and Example 5.8 (i), (iii) and the first
    lattice of (iv) (`ISP.ex_K_all`, `ISP.ex_K_iter_all`) hold without premises; it is not stated that the operator of
    [10] is such an operator. Theorem 11.7 and Theorem F of version 3 are special cases of Theorem 10.1 of version 4
    (below);
  - from Section 10 of version 4 (countable posets): **Theorem 10.1** (Theorem C of version 4) in full, for every
    countable poset and without a premise (`ISP.allC_full : stmt_allC_full`): for every countable poset `P` and `δ : P →
    {1, ∞}`, there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T`
    with `dim (M_{S ∪ {p}} ⊖ M_S) = δ(p)` iff `δ⁻¹(1)` is a chain and either `P` is infinite or `δ⁻¹(∞) ≠ ∅`; and then
    `T` can be chosen to realize `P` with `dim H_p = δ(p)`. The necessity (`ISP.thm_allcountable_nec`) contains the
    necessity parts of Theorems 10.1 and 11.7 of version 3. The sufficiency is proved from a run block for the chain
    `δ⁻¹(1)` (`stmt_allC_realizes`), and every countable chain has one (`ISP.runBlock_every`, §5). This construction is
    elementary and does not use canonical systems. Barría and Davidson (1984) constructed unicellular operators whose
    lattices are the ordinal sums `α + X + β*`, where `α` and `β` are countable ordinals and `X` is one of the few
    chains then known to be attained. That every countable chain is attained in this way by a compact quasinilpotent
    operator, without the bounds on the entries, is contained in a claim of the preprint of Z. He cited in the paper.
    That preprint has not been refereed; for the chain of the rational numbers it also gives a matrix of the form (W1)
    of Lemma 10.2. If all gaps are infinite-dimensional, the realizations are also contained in a theorem of Yuan and
    Ren (Hexagon 2612.04896, Theorem 4); Liu, Guo and Deng realize the same lattices by operators that are not
    quasinilpotent. Also: every countably infinite chain is realized by a compact quasinilpotent operator with
    one-dimensional spaces `H_p` (`ISP.chain_one_compact_all`); and Lemma 10.2 of version 4 and Lemma 11.8 of version 3,
    as stated in the paper (in one statement for every countable chain: the masses, the angles, compactness,
    quasinilpotence, (W1), (W2) for every convex set, and (W3) with prescribed `ρ_n`; `ISP.lem_runblock_all`,
    `ISP.lem_runblock_decay`);
  - further sentences of version 4, without premises (`ISP/SpecSmall4.lean`): a transitive operator with prescribed
    decay of its powers (Lemma 7.1, first sentence); Theorem 7.7 as an existence statement; the example after
    Proposition 8.5; that `c_1A ⊕ ⋯ ⊕ c_nA` is in general position (Lemma 9.7(a)); the realizations of the assignments
    of Corollary 9.2(a), of the first one in (b), and of Examples 9.3 and 9.4 by restrictions of `A ⊕ 2A` and `A ⊕ 2A ⊕
    3A`; and that every cover of a twisted doubling, or of `L(M; k, κ)`, that is not a new (vertical) one lies over a
    cover of `M` (Subsection 9.2);
  - from §9 of version 3: the inline example after the definition of doubling-generated assignments (`(∞, 1, ∞)`
    on `N_5` is Day's doubling of an atom of `2²`, the assignment of Proposition 8.5 on `L_7` is Day's doubling of
    the down-set `{0, y₁, y₂}` of `2²`, and the lattices of Proposition 5.2 with the gap assignments of its operators
    are the doublings of the bottom and of the top of `𝒪(Q)`), and the statements of Example 9.6 that `H_2` is not
    congruence normal (`j = (1, 1)` is join-irreducible, `m = (13, 0) ≥ j` is meet-irreducible, the covers
    `j_* ⋖ j` and `m ⋖ m^*` generate the same congruence, and `H_2` is not obtained from the one-element lattice by
    doubling convex sets).
- **Version 4 of the paper.** All numbered items of Sections 2–7, and Theorem 8.1, Corollary 8.2, Remark 8.3 and Theorem
  8.4, keep their numbers of version 3, and Section 11 of version 4 is Section 12 of version 3 (Propositions 12.1 and
  12.2 are Propositions 11.1 and 11.2). Their statements are unchanged, with two exceptions, which the Lean statements
  cover. The last sentences of Theorem 4.4 and Corollary 4.5 (and of Theorem D of version 4) now speak of finite chains,
  and finite products of finite chains, "with at least two elements": `stmt_thmA_first` is stated for `n ≥ 1`, and
  `stmt_thmA_second` and `stmt_cor_products_gen` attain every finite product of finite chains, on a space isometric to
  `ℓ²` whenever the product has at least two elements (§3). The closing sentence of Corollary 8.2 (and the last sentence
  of Theorem A of version 4) now says that no member has two distinct upper covers with one-dimensional gaps and none
  has two distinct lower covers with one-dimensional gaps, which is the form of `stmt_cor_nec_qn` and `stmt_thmE`. The
  main theorems are lettered differently: Theorems A, B, C and E of version 3 are Theorems D, E, F and A of version 4;
  Theorem B of version 4 (finite lattices) is new; Theorem D of version 3 is Theorem 8.4, which has no letter in version
  4; and Theorem C of version 4 covers every countable poset, its case of posets in which every nonempty subset has a
  minimal element, or every nonempty subset has a maximal element, being Theorem F of version 3 (Theorem 11.7). Lemma
  11.8 of version 3 is Lemma 10.2 of version 4, which covers every countable chain and has no condition (W3), and
  Example 9.6 of version 3 is Example 9.3 of version 4, which now says that the assignment of `H_2` is not obtained by
  iterating Day's doublings. Proposition 8.5 of version 3 (`L_7`) and the other results of §§9–11 of version 3 are not
  in version 4, which uses several of their numbers for other results (Proposition 8.5, Theorems 9.1 and 10.1, Lemma
  10.2 and Propositions 11.1 and 11.2 of version 4 are not those of version 3). Below, results of version 3 keep their
  version 3 numbers, results new in version 4 are cited with "version 4", and letters of main theorems refer to versions
  1–3.
- **Not formalized:** the text of [10] (in particular that every admissible choice of the parameters there gives a
  transitive operator; the data that the proofs use are constructed here, see above); the unicellularity of the operator
  `𝒱` (`stmt_AB25_unicellular`), which the paper derives in §11.1 of version 3 and §10.1 of version 4 from results of
  Aleman and Bergman and the Krein–de Branges formula, and on which no result here depends; the remarks (among them
  Remark 4.6, products of chains under (S) alone), the discussions in §7.3 and §7.4 of version 1 (§12.3 and §12.4 of
  version 3), the unnumbered paragraph at the end of §8 showing that, for `L = O(P)`, admissibility is condition (ii) of
  Theorem 8.4, the `|L| ≤ 13` computer-search clause of Theorem 9.4 of version 3 and the last sentence of its Example
  9.6 (`H_2` is the smallest case and the only one with `14` elements), which rest on a computer search; and, of version
  4, Lemma 9.7(b) itself, which is about the numbers in the recursion of Liu and Guo (its conclusion, as used for
  Theorem 9.1 (iii) ⇒ (i), is proved for a variant of their construction, `ISP.genpos_exists`), and Lemmas 10.3–10.5 in
  their printed form (the formal proof has its own versions). See §4.
- **Axioms.** Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`
  (`audit/AxiomsISP.lean`). There is no `sorry`, no `axiom` and no `native_decide`.
- **No extra axiom** is used, and no result depends on a named premise. The theorems on the operators of the
  construction of [10] (§3, Theorems A and B, Theorem 4.4, Corollary 4.5, §5.3, Proposition 5.1, Lemma 6.5, Theorem 6.7,
  Lemmas 7.1–7.3, Lemmas 7.5–7.6, Theorem 7.5 (v3: 7.7), the example after Theorem 8.4 and Proposition 8.5 of version 2)
  have the facts about the construction as hypotheses on the data; data with these properties are constructed here
  (`ISP.A5_dual_exists`), and `ISP.operator_exists` states most of these results for one operator, without hypotheses.
  The forms relative to `stmt_A5_exists`, `stmt_A5_dual_exists` and `stmt_genpos_exists`, which are theorems now, are
  kept, next to the theorems without them; so are the forms relative to `stmt_tv_supply`, `stmt_tv_dual_supply`,
  `stmt_runblock` or a run block (`RunBlock`), which are proved, and those relative to `stmt_AB25_unicellular` and
  `stmt_AB25_unicellular_chain`, which are not proved. The last sentences of Theorem 4.4 and Corollary 4.5 are also
  proved for operators that need not come from the construction (`ISP.finite_chain_realized`,
  `ISP.prod_chains_realized`). That some quasinilpotent operator has the lattice and the gaps of Theorem B is also
  proved by another route (`ISP.gapcases_a_all`); the operator of that theorem, for an `A` constructed here, is in
  `ISP.operator_exists`. The results of Section 9 of version 4 that the paper deduces from Theorem 8.4 or from the
  theorem of Liu and Guo are proved without premises from `ISP.genpos_exists`; their forms with the premise
  `stmt_A5_exists` or `stmt_genpos_exists` are kept. The theorem of Fillmore and Williams used in the proof of Lemma 9.6
  of version 4 is proved here (`ISP.fw71`), not taken as a premise. Proposition 4.3 and Theorem 6.2 are criteria; the
  paper applies them to operators built from the operator of [10] (Theorems 4.4 and 6.7). Theorem 6.7 is formalized in
  general form (the properties of `A` used by its proof, those of Lemma 6.5, and the conclusion of Lemma 6.3 for `x₁`,
  `U` are hypotheses) and for the operator of the construction. Theorems A and B are formalized for every operator with
  the properties `PropsA5S` (the second part of Theorem A for quasinilpotent ones), and the paper's proof (§3) that the
  operator of the construction of [10] has these properties is formalized from the description of the construction in
  §2.3, the facts (P1)–(P4) and condition (S) (together `IsA5Construction` in `ISP/Spec10.lean`) and the transitivity of
  the operator, which are hypotheses of the statements.

## 2. Paper-to-Lean key
Statements are `def stmt_X : Prop`: those of §2 and Theorem C in `ISP/Spec.lean` (with the definitions `Lat`,
`IsTransitive`, `IsCoverIn`, `compression`, `IsPentagon`, `IsOneTwoSq`), those of §§4, 6, 7 in `ISP/Spec2.lean` (with
the definitions `blockOp`, `firstSummand`, `grOp`, `prodSub`, `entry12`, `jordanCLM`, `jordanOp`, `jordanSub`), those of
§5 and Lemma 6.5 in `ISP/Spec3.lean` (with the definitions `opV`, `S1op`, `sumSub`, `Realizes`, `botFam`, `topFam`,
`AddBotCond`, `AddTopCond`), and that of Theorem 6.7 in `ISP/Spec4.lean` (with the definitions `Mop`, `Jop`, `graphMap`,
`pentOp`), that of Lemma 6.3 in `ISP/Spec5.lean` (with three auxiliary statements `douglasStmt`, `bandsStmt`,
`secularStmt` and their combination `hotelAssemblyStmt`, which organize the proof), and those of Theorem A (first part)
and Theorem B in `ISP/Spec6.lean` (with `ell2` and `PropsA5S`), those of Corollary 4.5 (general form) and the second
part of Theorem A in `ISP/Spec8.lean` (with `tensorCLM`, `tensorOp`, `tensorSub`, `matLat`, `IsCyclicMatrix`, and the
auxiliary statements `stmt_spec_sep`, `stmt_cor_products_lat`), those of §3 in `ISP/Spec9.lean` (general forms of
Corollary 3.2 and Lemma 3.4, with the auxiliary statements `stmt_wot_cluster` and `stmt_props_of_primitive`) and
`ISP/Spec10.lean` (for the construction of [10], with `blockDim`, `Blk`, `mSeq`, `A5Data`, `piSlotProj`, `viaSlot`,
`xOp`, `yOp`, `slotProj`, `zOp`, `embedBlk`, `SatisfiesQ`, `IsA5Construction` and the auxiliary statement
`stmt_level_estimate`), the last sentence of Theorem 6.7 in `ISP/Spec11.lean` (with `IsSimilar`), Proposition 5.6 in
`ISP/Spec12.lean` (with `interFst`, `interSnd`, `sumFam`, `coordSub`), the class `𝒦`, Lemma 5.5 and Theorem 5.7 in
`ISP/Spec13.lean` (with `IsKBase`, `KProps`, `KTriple`, `kOne`, `kChain`, `kBot`, `kTop`, `kUnion`, `InK`, `KGood` and
the induction steps `stmt_K_one`, …, `stmt_K_union`), Example 5.8 and the results of §5.3 for the construction in
`ISP/Spec14.lean` (with `AttainsWithGaps` and the auxiliary statement `stmt_isKBase_construction`), the results of §§5,
6 for the construction in `ISP/Spec15.lean`, Corollary 3.2 and Proposition 5.6 for the construction in
`ISP/Spec17.lean`, Lemmas 7.1–7.3 and the sufficiency part and full equivalence of Theorem 8.4 (Theorem D) in
`ISP/Spec16.lean` (with `TVProps`, `TVBase`, `HasP7`, `testSet`, `SatisfiesSu`, `DecayParams`, `stmt_A5_exists`,
`BlockSp`, `DistSp`, `DistData`, `DistData.op`, `DistData.Good`, `DistData.IsStep`, `DistData.StepDone`, and the
auxiliary statements `stmt_hat_star`, `stmt_level_estimate_adj`, `stmt_tvbase_construction`, `stmt_dist_case_one`,
`stmt_dist_step1`, `stmt_dist_step2`, `stmt_triangular_pow`, `stmt_tv_limits`, `stmt_weak_lim`, `stmt_dist_qn`,
`stmt_dist_realizes`, `stmt_dist_data_exists`, `stmt_dist_transport`, `stmt_realizes_downsetIso`), §9 of version 3
(admissible assignments and doubling) in `ISP/Spec18.lean` (with `IsOneCov`, `IsInfCov`, `IsMaxChain`, `IsAdmissible`,
`IsConvex`, `DoubCond`, `TwistCond`, `DoubCarrier`, `doubProj`, `twistLE`, `doubAssign`, `twistedAssign`,
`IsTwistedLat`, `TwistAdj`, `AdmLat`, `AdmLatIso`, `IsDoubGen`, `IsUpTrans`, `IsDownTrans`, `SameClass`, `HasBadPair`,
`BadPairFree`, `IsUpperSemimod`, `IsLowerSemimod`, `h2C`, `h2R`), Theorem 7.5 (v3: 7.7) and Proposition 8.5 in
`ISP/Spec19.lean` (with `opL7`, `phiL7`, `uSubL7`, `y1SubL7`, `aSubL7`, `cSubL7`, `bSubL7`, `IsL7Lat`), §7.3 of version
3 in `ISP/Spec20.lean` (with `kerVec`, `HasP7Jordan`, `dualTestSet`, `SatisfiesSuStar`), Donoghue's theorem and §10 of
version 3 in `ISP/Spec21.lean` (with `closedSumSub`, `RealizesCountable`, `initSpan`, `bShift`, `CountSp`,
`blockAsEll2`, `lpIncl`, `lpProj`, `countBlockSub`, `lpDiagCLM`, `lpProjOn`, `CountData`, `CountData.op`,
`CountData.Good`), §11 of version 3 in `ISP/Spec22.lean` (with `DualTVProps`, `TVDualBase`, `stmt_tv_dual_supply`,
`stmt_A5_dual_exists`, `ChainTypeLt`, `ell2ProjOn`, `stmt_runblock`, `blockAsC`, `barRatioConst`, `WFBaseData`,
`WFBaseData.op`, `WFBaseData.GoodBase`, `WFBaseData.GoodFin`, `rankOneCLM`), §11.1 of version 3 in `ISP/Spec23.lean`
(with `cumMass`, `singInterval`, `runH`, `runTheta`, `runThetaVal`, `runMeas`, `runKSpace`, `IsVolterraOp`,
`stmt_AB25_unicellular`), the three inline examples in `ISP/SpecEx.lean` (with `diagSumOp`, `antichainFam`,
`AntichainProps`, `LatDisjointProps`, `iterBigA`, `iterBigB`), the inline example in §9 of version 3 and the statements
of its Example 9.6 that `H_2` is not congruence normal in `ISP/SpecEx9.lean` (with `N5`, `n5Assign`, `n5C`, `L7`,
`l7Assign`, `l7C`, `labelAssign`, `botLabel`, `topLabel`, `h2Atom`, `h2Coatom`, `IsLatCong`, `FinLat`, `FinLatIso`,
`IsDoubFromOne`), the gap data and Theorem 9.1 (ii) ⇔ (iii) of version 4 in `ISP/SpecGap.lean` (with `IsAdmissible3`,
`GapDatum`, `IsGapDatum`, `GapLat`, `gapLE`, `gapAssign`, `IsGapLat`, `IsGapIso`, `gapE`, `gapImgDim`, `oneCovRel`),
Corollary 9.2, Subsection 9.2 and Examples 9.3 and 9.4 of version 4 in `ISP/SpecGapEx.lean` (with `Lat6`, `M3`, `M3x`,
`lat6Both`, `lat6One`, `m3xAssign`, `simpleDatum`, `sqAtom0`, `sqAtom1`, `gapPent`, `gapTwoChains`, `gapN5c`, `gapM3`,
`gapC`, `gapR`, `toGap`, `CongGen`, `IsTwistDoubIter`, `IsDayDoubIter`, `h2At2`, `h2At3`, `h2Co12`, `h2Co23`, `gapH2`,
`k16`, `gap16`), the display (5) and Lemmas 9.5–9.7 of version 4 in `ISP/SpecGenPos.lean` (with `InGenPos`, `GPBase`,
`GPSetting`, `InfCodimIn`, `adjRangeIn`, and `stmt_fw71`, the theorem of Fillmore and Williams used in the proof of
Lemma 9.6), the strong limit in Step 3 of the proof of Theorem 9.8 of version 4 in `ISP/SpecStrongLim.lean` (with
`strongLimG`), the lattice part of the closing paragraph of Section 9 of version 4 in `ISP/SpecGapChain.lean` (with
`chainAlpha`, `chainInit`), Proposition 8.5 of version 4 in `ISP/SpecNonQn.lean` (parts (i) and (iii), with `OneCovAdj`,
`AttainsGapsL2`, `RealizesGapsL2`, `TransTwoSpec`, `Vee`, `veeDelta`) and `ISP/SpecNonQn2.lean` (part (ii)), Theorem 9.8
for the functor of a gap datum with `k(0) = 0` (without part (b)) and Theorem 9.1 (iii) ⇒ (i) of version 4 in
`ISP/SpecFunctor.lean` (with `funY`, `funX`, `GapRealizable` and the statement `stmt_genpos_exists`, proved in
`ISP/GenPosExists.lean`) and `ISP/SpecFunctorPres.lean` (with `PresLat`, `presLE` and the auxiliary statement
`Functor.stmt_gap_presentation`, which organizes the proof of Theorem 9.8), Theorem 9.8 for the functor of a gap datum
with `k(0) = 0` including part (b), in generator form, in `ISP/SpecFunctorB.lean`, Theorem 9.8 for every functor in
`ISP/SpecFunctorAll.lean` (with `ModFunctor`, `FunLat`, `funLatLE`, `FunQuot`, `funCls`, `IsRangeOf`, `IsFunctorIso`),
the second sentence of Lemma 9.7(a) and Theorem 9.1 (iii) ⇒ (i) for distributive `M` in `ISP/SpecGenPosDist.lean`, the
realizations of the assignments of Corollary 9.2(a), of the first assignment of Corollary 9.2(b) and of Examples 9.3 and
9.4 in `ISP/SpecGapReal.lean`, the realizations of the second assignment of Corollary 9.2(b) and of the assignment of
Corollary 9.2(c) in `ISP/SpecGapReal2.lean`, Theorem 9.1 (i) ⇒ (ii) of version 4 in `ISP/SpecGapNec.lean`, Theorem B of
version 4 in `ISP/SpecThmFin.lean`, the deduction in the last paragraph of Section 9 of version 4 in
`ISP/SpecThmDistInf.lean`, the necessity in Theorem 10.1 of version 4 in `ISP/SpecCountAll.lean`, and the necessity
results of §8 of version 2 in `ISP/Spec7.lean` (with `latIcc`, `latSup`, `IsDimOneCover`, `IsOneCover`, `IsInfCover`,
`IsCoverChain`, `IsMkInterval`, `IsDownsetIso`, `HasDim`, and the parts `stmt_thm_nec_a`, `stmt_thm_nec_b` of Theorem
8.1, which organize its proof). The statements for Section 10 of version 4 are in `ISP/SpecAllC.lean` (with `RunBlock`,
`RealizedBy`, `AttainedBy`, `GapCond`, `chainVec`, `chainSub`), `ISP/SpecRunElem.lean`, `ISP/SpecRunSin.lean` and
`ISP/SpecRunAll.lean` (with `stmt_AB25_unicellular_chain`); those for the sentences of Sections 7–9 in
`ISP/SpecSmall4.lean` (with `scaledSum`, `boolSub`, `RestrictionRealizes`, `sqDelta`). Four statements stand next to
their proofs: `stmt_thm_wfiff_realizes` in `ISP/A5Use.lean`, and `stmt_operator`, `stmt_ex_K_all` and
`stmt_ex_K_iter_all` in `ISP/A5Use2.lean` (with `BasicProps`, `ChainProps`, `ProductProps`, `VProps`, `DisjointProps`,
`KClassProps`, `KIterProps`, `TopSumProps`, `PentagonProps`, `HeteroProps`, `L7Props`). Proofs are theorems `ISP.X :
stmt_X.{u}` (every universe; `stmt_thmA_first`, `stmt_thmA_second`, `stmt_thmB`, `stmt_thmD_nec` and those of
`ISP/Spec10.lean`, `ISP/Spec13.lean`, …, `ISP/Spec23.lean`, `ISP/SpecEx.lean`, `ISP/SpecEx9.lean`, `ISP/SpecGap.lean`,
`ISP/SpecGapEx.lean`, `ISP/SpecGapChain.lean`, `ISP/SpecNonQn.lean`, `ISP/SpecNonQn2.lean`, `ISP/SpecFunctorPres.lean`,
`ISP/SpecGenPosDist.lean`, `ISP/SpecGapReal.lean`, `ISP/SpecGapReal2.lean`, `ISP/SpecGapNec.lean`,
`ISP/SpecThmFin.lean`, `ISP/SpecThmDistInf.lean`, `ISP/SpecCountAll.lean`, `ISP/A5Use.lean`, `ISP/A5Use2.lean`,
`ISP/SpecAllC.lean`, `ISP/SpecRunElem.lean`, `ISP/SpecRunSin.lean`, `ISP/SpecRunAll.lean` and `ISP/SpecSmall4.lean`, and
`stmt_genpos_exists → stmt_thm_gap_iii_i` (`ISP/SpecFunctor.lean`), except `stmt_realizesCountable_adjoint` and
`stmt_wf_Aprime`, which are about `ℓ²` or in `Type`, have no universe parameter). The paper letters its main theorems A,
B, C in order (`\Alph` counter); the Lean names `stmt_thmD`, `thmD`, `thmD_fin` follow the LaTeX label `thmD` of Theorem
C (constraints), which is Theorem F in version 4.

| Paper item | main.tex | Lean statement | Lean theorem | File | v2 / v3 / v4 |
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
| Lemma 6.5 (disjointness of `S₁` and `cA`): for transitive `A` on `H₀ ≅ ℓ²` and `m_n → ∞` such that `A^{m_n}/‖A^{m_n}‖` has a nonzero WOT cluster point and `‖A^{m_n − 1}‖/‖A^{m_n}‖` is bounded, `x₁ ∉ ran A`, `S₁ = [[A, x₁], [0, 0]]` and `\|c\| > 1`: `Lat S₁ = {0, H₀ ⊕ 0, H₀ ⊕ ℂ}` and `Lat(S₁ ⊕ cA) = {L₁ ⊕ L₂ : L₁ ∈ Lat S₁, L₂ ∈ {0, H₀}}` | 814–822 | `stmt_lem_disjoint` | `ISP.lem_disjoint` | `ISP/DisjointAux.lean`, `Disjoint.lean` | Lemma 6.5 |
| Theorem 6.7 (the pentagon), general form (Remark 6.8(ii), l.925–926): for `A` with the hypotheses of Lemma 6.5, `x₁ ∉ ran A` and a unitary `U` with `U(ran A) = ran M`, `M = [A, x₁]` (the conclusion of Lemma 6.3): `Ŵ = A⁻¹U^*M` is bounded and invertible with `MŴ⁻¹ = UA`, and `T = [[S₁, 2Ŵ⁻¹ − JU], [0, 2A]]` has `Lat T = {0, 𝒜, ℬ, 𝒞, H}`, a pentagon, with `dim 𝒜 = ∞`, `dim(ℬ ⊖ 𝒜) = 1`, `dim ℬ^⊥ = dim 𝒞 = dim 𝒞^⊥ = ∞` (the last sentence is in the next row) | 854–873 | `stmt_thm_pentagon` | `ISP.thm_pentagon` | `ISP/PentagonAux.lean`, `Pentagon.lean` | Theorem 6.7 (Remark 6.8(ii)) |
| Theorem 6.7, last sentence, general form: the compressions of `T` to `𝒜`, `ℬ ⊖ 𝒜`, `ℬ^⊥`, `𝒞`, `𝒞^⊥` are similar to `A`, `0`, `2A`, `2A`, `A` | 871–872 | `stmt_thm_pentagon_last` | `ISP.thm_pentagon_last` | `ISP/PentagonLast.lean` | Theorem 6.7 |
| Proposition 7.1 (commuting couplings split): for injective `B` on `H ≠ 0` and `0 ≠ c ≠ 1`, the graph of `((c−1)B)^{-1}` on `ran B` is a closed invariant subspace of `[[B, I], [0, cB]]` other than `0`, `H ⊕ 0`, `H ⊕ H` | 936–941 | `stmt_prop_split` | `ISP.prop_split` | `ISP/Sec67.lean` | Proposition 9.1 (v3: 12.1) |
| Proposition 7.2 (normalized polynomial sequences produce bounded intertwiners): `q_k(B₁) → 0`, `q_k(B₂) → 0` strongly and `Δ_{q_k} → W` in the WOT imply `B₁ W = W B₂` | 960–963 | `stmt_prop_certificate` | `ISP.prop_certificate` | `ISP/Sec67.lean` | Proposition 9.2 (v3: 12.2) |
| Theorem A, first part, for `A` with `PropsA5S`: for every `n ≥ 1`, `Lat 𝒥_n(A)` is the `(n+1)`-element chain `{H ⊗ span(e_1, …, e_k) : 0 ≤ k ≤ n}`, all of whose gaps are infinite-dimensional | 110–111 | `stmt_thmA_first` | `ISP.thmA_first` | `ISP/ThmAB.lean` | Theorem A |
| Theorem A, second part, for quasinilpotent `A` with `PropsA5S`: `Lat(A ⊗ I + I ⊗ N) = {ℓ² ⊗ V : V ∈ Lat N}` for every cyclic matrix `N`; every finite product of finite chains is attainable on `ℓ² ⊗ ℂᵐ ≅ ℓ²` with all gaps infinite-dimensional | 111–113 | `stmt_thmA_second` | `ISP.thmA_second` | `ISP/ProductsAttain.lean`, `ISP/Main.lean` | Theorem A |
| Corollary 4.5, general form: for transitive `B` with persistent powers (as in Proposition 4.3) that is quasinilpotent, `Lat(B ⊗ I + I ⊗ N) = {H ⊗ V : V ∈ Lat N}` for every cyclic `N`, and every finite product of finite chains is attained by some `B ⊗ I + I ⊗ N` with all gaps infinite-dimensional | 467–471 | `stmt_cor_products_gen` | `ISP.cor_products_gen` | `ISP/SpecSepAux.lean`, `SpecSep.lean`, `ProductsTensor.lean`, `ProductsQN.lean`, `Products.lean`, `ProductsAttain.lean`, `ISP/Main.lean` | Corollary 4.5 |
| Theorem B (the pentagon) for `A` with `PropsA5S`: the operator `T` of Theorem 6.7 on `ℓ² = H₀ ⊕ ℂ ⊕ H₀` (with `x₁`, `U` from Lemma 6.3) has `Lat T = {0, 𝒜, ℬ, 𝒞, ℓ²} ≅ N₅`, `𝒞` the graph of `G = U^* [A, x₁]`, with gap dimensions `(∞, 1, ∞)` and `(∞, ∞)` | 123–130 | `stmt_thmB` | `ISP.thmB` | `ISP/ThmAB.lean`, `ISP/Main.lean` | Theorem B |
| Corollary 3.2, general form: if `Re ⟨A^{m_n} ξ, ζ⟩ ≥ ‖A^{m_n}‖/2 > 0` for all `n`, then `A^{m_n}/‖A^{m_n}‖` has a WOT cluster point, and every WOT cluster point `W` has `Re ⟨W ξ, ζ⟩ ≥ 1/2` and `A W = W A`, and, for transitive `A`, `ker W = 0` and dense range | 361–364 | `stmt_cor_W_gen` | `ISP.cor_W_gen` | `ISP/WotCluster.lean` | Corollary 3.2 |
| Lemma 3.4, general form (first sentence): a transitive operator on an infinite-dimensional space that is a norm limit of nilpotent operators is injective with dense, non-closed range, `0 ∈ σ(A)`, `A^*` is not surjective, and `A` and `A^*` have no eigenvectors | 386–389 | `stmt_abasic_gen` | `ISP.abasic_gen` | `ISP/Abasic.lean` | Lemma 3.4 |
| Lemma 3.4, general form (the argument under (Q)): if for every `n ≥ 1` some `N_n` with `N_n^{d_n} = 0` and `R_n > 0` with `R_n ≥ ∑_{k<d_n} n^{k+1} ‖N_n^k‖` have `‖A − N_n‖ ≤ 1/(2 R_n)`, then `A` is quasinilpotent | 386–389 | `stmt_abasic_qn_gen` | `ISP.abasic_qn_gen` | `ISP/Abasic.lean` | Lemma 3.4 |
| Lemma 3.1 (persistent powers) for data satisfying (P1)–(P4) and (S): `m_n → ∞`, and unit vectors `ξ, ζ ∈ K_1 ⊂ ℓ²` with `Re ⟨A^{m_n} ξ, ζ⟩ ≥ ‖A^{m_n}‖/2 > 0` for all `n ≥ 1` | 329–332 | `stmt_lem_persistent` | `ISP.lem_persistent` | `ISP/LevelEstimateAux.lean`, `LevelEstimate.lean`, `PersistentAux.lean`, `PersistentAux2.lean`, `Persistent.lean`, `ISP/Main.lean` | Lemma 3.1 |
| Lemma 3.3 (bounded ratios) for such data: `sup {‖A^{m_n − s}‖/‖A^{m_n}‖ : m_n ≥ s} < ∞` for every `s` | 371–373 | `stmt_lem_ratios` | `ISP.lem_ratios` | `ISP/Ratios.lean` (with the files of Lemma 3.1), `ISP/Main.lean` | Lemma 3.3 |
| Lemma 3.4 for such data with transitive `A` (quasinilpotence under (Q)) | 386–389 | `stmt_abasic_construction` | `ISP.abasic_construction` | `ISP/Construction.lean`, `ISP/Main.lean` | Lemma 3.4 |
| The operator of such data has the properties `PropsA5S` if it is transitive (§3) | 324–400 | `stmt_propsA5S_of_construction` | `ISP.propsA5S_of_construction` | `ISP/Construction.lean`, `ISP/Main.lean` | §3 |
| Theorem A, first part (Theorem 4.4), for the operator of such data, if it is transitive | 110–111, 458–461 | `stmt_thmA_first_construction` | `ISP.thmA_first_construction` | `ISP/Construction.lean`, `ISP/Main.lean` | Theorem A (Theorem 4.4) |
| Theorem A, second part (Corollary 4.5), for the operator of such data under (Q), if it is transitive | 111–113, 467–471 | `stmt_thmA_second_construction` | `ISP.thmA_second_construction` | `ISP/Construction.lean`, `ISP/Main.lean` | Theorem A (Corollary 4.5) |
| Theorem B for the operator of such data, if it is transitive | 123–130 | `stmt_thmB_construction` | `ISP.thmB_construction` | `ISP/Construction.lean`, `ISP/Main.lean` | Theorem B |
| Proposition 5.6 (adjoining a disjoint chain), general form: for `A` transitive on a separable infinite-dimensional space with `‖A‖ ≤ 1`, persistent powers and bounded ratios for every `s`, and `T₁` with the bound of Lemma 5.5, every `M ∈ Lat(T₁ ⊕ 𝒥_n(cA))` (`c > c_*`) is `(M ∩ K₁) ⊕ (M ∩ K₂)`; if `T₁` realizes `P₁`, then `T₁ ⊕ 𝒥_n(cA)` realizes `P₁ ⊔ C_n` | 618–622 | `stmt_prop_disjoint_gen` | `ISP.prop_disjoint_gen` | `ISP/DisjointChainAux.lean`, `DisjointChainSplit.lean`, `DisjointChainReal.lean`, `DisjointChain.lean` | Proposition 5.6 |
| Lemma 5.5 and Theorem 5.7 (the class `𝒦` of Definition 5.4), general form: for `(P, T, c_*) ∈ 𝒦` (with `A` as in §5), the bound of Lemma 5.5; `T` is quasinilpotent and realizes `P`; vectors as in (K3) exist; the gaps are one-dimensional for the points of (K1), (K3) and infinite-dimensional for the points of the chains of (K2), (K4) | 580–596, 601–607, 661–665 | `stmt_thm_K` | `ISP.thm_K` | `ISP/KClassBase.lean`, `KClassChain.lean`, `KClassStep.lean` (with Proposition 5.6), `ISP/Main2.lean` | Definition 5.4, Lemma 5.5, Theorem 5.7 |
| Theorem 5.7 for the class `𝒦` built from the operator of data satisfying (P1)–(P4), (S) and (Q), if it is transitive | 661–665 | `stmt_thm_K_construction` | `ISP.thm_K_construction` | `ISP/KConstruction.lean`, `ISP/Main2.lean` | Theorem 5.7 |
| Example 5.8 (i) and (iii), general form: `1 ⊕ 2²` with gaps `(1; 1, ∞)` and `(1; ∞, ∞)`, their duals, and the chains with gaps `(1, …, 1, ∞, …, ∞, 1, …, 1)` are attainable | 678–692 | `stmt_ex_K` | `ISP.ex_K` | `ISP/KExamplesAux.lean`, `KExamples.lean`, `ISP/Main2.lean` | Example 5.8 |
| Example 5.8 (i) and (iii) for the operator of data satisfying (P1)–(P4), (S) and (Q), if it is transitive | 678–692 | `stmt_ex_K_construction` | `ISP.ex_K_construction` | `ISP/KConstruction.lean`, `ISP/Main2.lean` | Example 5.8 |
| Proposition 5.1, last sentence, for the operator of data satisfying (P1)–(P4) and (S), if it is transitive: `1 ⊕ 2²` with gap dimensions `1, 1, ∞` | 517–518 | `stmt_prop_V_construction` | `ISP.prop_V_construction` | `ISP/ConstructionV1.lean` | Proposition 5.1 |
| Lemma 6.5 for the operator of such data (its parenthetical example) | 814–822 | `stmt_lem_disjoint_construction` | `ISP.lem_disjoint_construction` | `ISP/ConstructionV1.lean` | Lemma 6.5 |
| Theorem 6.7, including its last sentence, for the operator of such data, if it is transitive | 854–873 | `stmt_thm_pentagon_construction` | `ISP.thm_pentagon_construction` | `ISP/ConstructionV1.lean` | Theorem 6.7 |
| Corollary 3.2 for the operator of data satisfying (P1)–(P4) and (S), if it is transitive: for the vectors `ξ`, `ζ` and exponents `m_n` of Lemma 3.1, `(A^{m_n}/‖A^{m_n}‖)` has a WOT cluster point, and every WOT cluster point `W` has `Re ⟨W ξ, ζ⟩ ≥ 1/2`, `A W = W A`, `ker W = 0` and dense range | 361–364 | `stmt_cor_W_construction` | `ISP.cor_W_construction` | `ISP/ConstructionV2.lean` | Corollary 3.2 |
| Proposition 5.6 for the operator of data satisfying (P1)–(P4), (S) and (Q), if it is transitive: for `(P₁, T₁, c_*) ∈ 𝒦`, `c > c_*` and `n ≥ 1`, every `M ∈ Lat(T₁ ⊕ 𝒥_n(cA))` is `(M ∩ K₁) ⊕ (M ∩ K₂)` and `T₁ ⊕ 𝒥_n(cA)` realizes `P₁ ⊔ C_n` | 618–622 | `stmt_prop_disjoint_construction` | `ISP.prop_disjoint_construction` | `ISP/ConstructionV2.lean` | Proposition 5.6 |
| Theorem 8.1 (one-dimensional gaps; new in version 2): for finite `Lat T` and a `1`-cover `x ⋖ x'` with eigenvalue `λ`: (a) if `x ≤ y` and `x' ≰ y`, then `[x, x' ∨ y] ≅ [x, y] × 2` via `w ↦ w`, `w ↦ w ∨ x'`, every `w ⋖ w ∨ x'` is a `1`-cover with eigenvalue `λ`, and no `1`-cover in `[x, y]` has eigenvalue `λ`; (b) dually for `z ≤ x'`, `z ≰ x`; for quasinilpotent `T`, every cover in these intervals is an `∞`-cover | — | `stmt_thm_nec` | `ISP.thm_nec` | `ISP/NecA.lean`, `NecB.lean`, `NecFull.lean`, `ISP/Main.lean` | Theorem 8.1 |
| Corollary 8.2 (a)–(d) (new in version 2): for `dim H = ∞` and finite `Lat T`: every maximal chain has an `∞`-cover, and if one maximal chain of `[a, b]` consists of `1`-covers, all do; no member has two distinct upper (or lower) `1`-covers with the same eigenvalue; in `Lat T ≅ N₅` only `A ⋖ B` can be a `1`-cover; in an interval `≅ M_k`, `k ≥ 3`, every cover is an `∞`-cover | — | `stmt_cor_nec_abcd` | `ISP.cor_nec_abcd` | `ISP/CorNecAux.lean`, `CorNec.lean`, `ISP/Main.lean` | Corollary 8.2 |
| Corollary 8.2(e): if `Lat T ≅ 𝒪(P)`, the dimension of the gap of `S ⋖ S ∪ {p}`, and its eigenvalue if it is one-dimensional, depend only on `p`; incomparable elements with one-dimensional gaps have different eigenvalues | — | `stmt_cor_nec_e` | `ISP.cor_nec_e` | `ISP/CorNecEAux.lean`, `CorNecE.lean`, `ISP/Main.lean` | Corollary 8.2 |
| Corollary 8.2, last sentence: for quasinilpotent `T`, no member has two distinct upper `1`-covers and none has two distinct lower `1`-covers, every interval all of whose covers are `1`-covers is a chain, and in (e) the elements with one-dimensional gaps form a chain | — | `stmt_cor_nec_qn` | `ISP.cor_nec_qn` | `ISP/CorNecAux.lean`, `CorNec.lean`, `ISP/Main.lean` | Corollary 8.2 |
| Theorem E (one-dimensional gaps; new in version 2): the isomorphisms of Theorem 8.1(a), (b) and the exclusion of `1`-covers with eigenvalue `λ`; all gaps in an interval `≅ M_k`, `k ≥ 3`, are infinite-dimensional; for quasinilpotent `T`, no member has two distinct upper covers with one-dimensional gaps, and none has two distinct lower covers with one-dimensional gaps | — | `stmt_thmE` | `ISP.thmE` | `ISP/CorNec.lean`, `ISP/Main.lean` | Theorem E |
| Theorem 8.4 (Theorem D), necessity (new in version 2): if there are a quasinilpotent `T` on `ℓ²` and a lattice isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T` with gap dimensions `δ : P → {1, ∞}`, then `δ⁻¹(1)` is a chain and `δ⁻¹(∞) ≠ ∅` | — | `stmt_thmD_nec` | `ISP.thmD_nec` | `ISP/CorNecE.lean`, `ISP/Main.lean` | Theorem 8.4 (Theorem D) |
| Lemma 7.1 (prescribed decay of powers; new in version 2), for the construction: under `DecayParams β ρ`, `‖(β A)^a‖ ≤ ρ_a` for all `a ≥ 1` | — | `stmt_decay_construction` | `ISP.decay_construction` | `ISP/DistDecay.lean` | Lemma 7.1 |
| Lemma 7.2 (test vectors; new in version 2), for the construction under `HasP7`: `u^{(n)} ∉ ran T_n`, unique `ψ_n^{(t)} = (T_n^*)^{t−1} ψ_n^{(1)}` with `‖ψ_n^{(t)}‖ ≤ ‖ψ_n^{(1)}‖` | — | `stmt_testvectors` | `ISP.testvectors` | `ISP/DistTestVec.lean` | Lemma 7.2 |
| Lemma 7.3 (a), (b) (test-vector estimates; new in version 2), for the construction under `(S_u)`, at finite stages | — | `stmt_W2_construction` | `ISP.w2_construction` | `ISP/HatStar.lean`, `LevelEstimateAdj.lean`, `DistW2Aux.lean`, `DistW2.lean`, `ISP/Main3.lean` | Lemma 7.3 |
| Lemma 7.1 + Lemmas 7.2–7.3 (`stmt_tv_supply`), relative to `stmt_A5_exists` (the paper's input from [10] via (P5)–(P7)) | — | `stmt_A5_exists → stmt_tv_supply` | `ISP.tv_supply` | `ISP/DistTVBase.lean`, `DistDataExists.lean`, `ISP/Main3.lean` | Lemmas 7.1–7.3 |
| Theorem 8.4 (Theorem D), sufficiency, general form (from `stmt_tv_supply`): if `δ⁻¹(1)` is a chain and `δ⁻¹(∞) ≠ ∅`, a quasinilpotent `T` on `ℓ²` realizes `P` with gap dimensions `δ` | — | `stmt_tv_supply → stmt_thmDist_suff` | `ISP.thmDist_suff_of_supply` | `ISP/DistTransport.lean`, `DistOp*.lean`, `DistLimits.lean`, `DistTriPow.lean`, `DistCaseOne.lean`, `DistStep1*.lean`, `DistStep2.lean`, `DistRealizes.lean`, `DistDataExists.lean`, `ISP/Main3.lean` | Theorem 8.4 (Theorem D) |
| Theorem D (Theorem 8.4), full iff, general form (from `stmt_tv_supply`, combining necessity and sufficiency) | — | `stmt_tv_supply → stmt_thmDist` | `ISP.thmDist_of_supply` | `ISP/Main3.lean` | Theorem D (Theorem 8.4) |
| Theorem 8.4 (Theorem D), sufficiency, relative to `stmt_A5_exists` (the paper's input from [10] via (P5)–(P7)) | — | `stmt_A5_exists → stmt_thmDist_suff` | `ISP.thmDist_suff` | `ISP/Main3.lean` | Theorem 8.4 (Theorem D) |
| **Theorem D** (Theorem 8.4), full iff, relative to `stmt_A5_exists`: `𝒪(P)` with gap dimensions `δ : P → {1, ∞}` is attainable by a quasinilpotent operator on `ℓ²` iff `δ⁻¹(1)` is a chain and `δ⁻¹(∞) ≠ ∅` | — | `stmt_A5_exists → stmt_thmDist` | `ISP.thmDist` | `ISP/Main3.lean` | Theorem D (Theorem 8.4) |
| Theorem 7.5 (v3: Theorem 7.7, heterogeneous three-element chain), general form: for transitive `A` with `‖A‖ ≤ 1`, `TVProps A u m ψ`, transitive `B` on separable infinite-dimensional `H₂` with `‖B^i‖ ≤ ρ_i`, and `v ≠ 0`, `Lat [[A, u ⊗ v^*], [0, B]] = {0, ℓ² ⊕ 0, ℓ² ⊕ H₂}` | — | `stmt_thm_hetero_gen` | `ISP.thm_hetero_gen` | `ISP/ThmHeteroAux.lean`, `ThmHetero.lean` | Theorem 7.5 (v3: 7.7) |
| Theorem 7.5 (v3: Theorem 7.7) for the operator of the construction under `(S_u)` (no `(Q)` needed), if transitive | — | `stmt_thm_hetero_construction` | `ISP.thm_hetero_construction` | `ISP/ThmHetero.lean` | Theorem 7.5 (v3: 7.7) |
| Proposition 8.5 (`L_7`, non-modular `7`-element lattice; new in version 2), general form: for `A` with `IsKBase A` on separable `H` and `ψ ∉ ran A^*`, `T(h, s, k) = (A h + k, 2 ⟨k, ψ⟩, 2 A k)` is quasinilpotent with `ker T = u` and `Lat T ≅ L_7` with prescribed gap dimensions | — | `stmt_prop_L7_gen` | `ISP.prop_L7_gen` | `ISP/PropL7Aux.lean`, `PropL7Lat.lean`, `PropL7.lean` | Proposition 8.5 |
| Proposition 8.5 (`L_7`) for the operator of the construction under `(S)` and `(Q)`, if transitive (`∃ ψ ∉ ran A^*` and `Lat T ≅ L_7` for every such `ψ`) | — | `stmt_prop_L7_construction` | `ISP.prop_L7_construction` | `ISP/PropL7.lean` | Proposition 8.5 |
| Theorem 9.1 (Day doubling preserves admissibility; new in version 3): for convex `C ⊆ M`, `M[C]` is a lattice with `π` a lattice hom, and if `(M, δ)` is admissible then `(M[C], δ')` is admissible iff `C` satisfies (D1)–(D3) | — | `stmt_thm_F3` | `ISP.thm_F3` | `ISP/DoubAdm.lean`, `DoubCore.lean`, `DoubF3.lean` | v3: Theorem 9.1 |
| Lemma 9.2 (new in version 3): every doubling-generated assignment is bad-pair-free | — | `stmt_lem_badpairinv` | `ISP.lem_badpairinv` | `ISP/DoubF3.lean` | v3: Lemma 9.2 |
| Proposition 9.3 (new in version 3): on upper or lower semimodular finite lattices, every admissible assignment is bad-pair-free and every maximal chain contains a unique cover from each translation class `Π(e)` | — | `stmt_prop_S1semimod` | `ISP.prop_S1semimod` | `ISP/DoubDual.lean`, `DoubSemimod.lean` | v3: Proposition 9.3 |
| Proposition 9.5 (twisted doubling `M[C; R]`; new in version 3): under (R1)–(R3), `M[C; R]` is a lattice with `π` a lattice hom; if `\|M\| ≥ 2`, `δ_R` is admissible, classes correspond to components of `G(C, R)`, `f_c⁺ ≤ f_d⁻ ↔ R c d`, and a component meeting `R` is not doubling-generated | — | `stmt_prop_twisted` | `ISP.prop_twisted` | `ISP/DoubTwisted.lean` | v3: Proposition 9.5 |
| Example 9.6 (`H_2`; new in version 3): `2^3[h2C; h2R]` is a `14`-element lattice whose assignment `δ_R` is admissible and not doubling-generated | — | `stmt_ex_H2` | `ISP.ex_H2` | `ISP/DoubTwisted.lean` | v3: Example 9.6 |
| Theorem 9.4 (doubling characterization; new in version 3, without `\|L\| ≤ 13` computer search): doubling-generated ⇒ admissible & bad-pair-free; quotient-bad-pair-free, upper/lower semimodular and modular lattices have all admissible assignments doubling-generated; a `14`-element non-doubling-generated admissible assignment exists | — | `stmt_thm_doubling` | `ISP.thm_doubling` | `ISP/DoubQuot.lean`, `DoubQuotLift.lean`, `DoubQuotAdm.lean`, `DoubThm.lean`, `ISP/Main4.lean` | v3: Theorem 9.4 |
| Lemma 7.5 (kernel of `T_n`; new in version 3): under (P1)–(P4) and (P7), `ker T_n = ℂ k_n` (`k_n = [k_{n-1}]_{D_n - 1}`), and for `v ∈ K_1`, `(∀ k, v^{(k+1)} ∉ ran T_{k+1}^*) ↔ v ∉ ran T_1^*` | — | `stmt_lem_kerTn` | `ISP.lem_kerTn` | `ISP/DualKer.lean` | v3: Lemma 7.5 |
| Lemma 7.6, part 1 (dual test vectors; new in version 3): under (P1)–(P4) and (P7), for `v ∈ K_1 \ ran T_1^*`, `n = k + 1 ≥ 2` and `1 ≤ t ≤ m_n − 1`, unique `φ_1` with `dualTestSet c v k t = {T_n^{t-1} φ_1}` and `‖T_n^{t-1} φ_1‖ ≤ ‖φ_1‖` | — | `stmt_dual_testvectors` | `ISP.dual_testvectors` | `ISP/DualKer.lean` | v3: Lemma 7.6 |
| Lemma 7.6, part 2 (`W_2*` finite-stage bounds; new in version 3): under (P1)–(P4), (P7), (S) and `(S^*_v)`, `‖A^{m_{k'}} (J_n φ)‖ ≤ 2^{3-n} ‖A^{m_{k'}}‖` and `\|⟨A^{m_{k'}-s} (J_n φ), J_1 v⟩ − δ_{st} ‖A^{m_{k'}}‖\| ≤ (4·2^{-n} + e) ‖A^{m_{k'}}‖` | — | `stmt_W2star_construction` | `ISP.w2star_construction` | `ISP/DualW2Aux.lean`, `DualW2.lean`, `ISP/Main5.lean` | v3: Lemma 7.6 |
| Lemma 7.6, part 3 (`W_2*` WOT limits and scaling; new in version 3): for `A = β A'` (`0 < β ≤ 1`) under `(S^*_v)`, along every ultrafilter `𝒰 ≤ atTop`, WOT limits `W_(s)` satisfy (a*), (b*), (c*) and `J_1 v ∉ ran A^*` | — | `stmt_W2star_limits` | `ISP.w2star_limits` | `ISP/DualW2Aux.lean`, `DualW2.lean`, `ISP/Main5.lean` | v3: Lemma 7.6 |
| Donoghue's theorem (used in §10 of version 3): for positive nonincreasing square-summable weights `w`, `Lat (bShift w) = {⊤} ∪ {initSpan k : k ∈ ℕ}` on `ℓ²` | — | `stmt_donoghue` | `ISP.donoghue` | `ISP/Donoghue.lean` | v3: §10 (cited) |
| Theorem 10.1, necessity (new in version 3): if a countable poset `P` with finite principal ideals and gap dimensions `δ : P → {1, ∞}` is realized by a quasinilpotent operator on `ℓ²`, then `δ⁻¹(1)` is a chain and either `P` is infinite or `δ⁻¹(∞) ≠ ∅` | — | `stmt_thm_countable_nec` | `ISP.thm_countable_nec` | `ISP/CountNec.lean` | v3: Theorem 10.1 (necessity) |
| Lemma 10.2 (path expansion and high-index tail bound; new in version 3): on a convex set `V ⊆ ℕ` for `T' = P_V T P_V`, `(T'^m x)_i = A_i^m x_i + ∑_{s=1}^m γ_s(x) A_i^{m-s} u_i` with `‖γ_s(x)‖ ≤ c_i (s+1)^s ζ^{(i)}_s ‖x‖` and `‖(T'^m x)_j‖ ≤ c_hi (m+1)^{m+1} ζ^{(i)}_m 2^{-j} ‖x‖` (`j > i`) | — | `stmt_count_path` | `ISP.count_path` | `ISP/CountPathAux.lean`, `CountPathBounds.lean`, `CountPath.lean` | v3: Lemma 10.2 |
| Theorem 10.1, sufficiency (new in version 3), from `stmt_tv_supply` | — | `stmt_tv_supply → stmt_thm_countable_suff` | `ISP.thm_countable_suff_of_supply` | `ISP/CountOpAux.lean`, `CountOp.lean`, `CountTransport.lean`, `CountDataExists.lean`, `CountRealizes*.lean`, `ISP/Main5.lean` | v3: Theorem 10.1 (sufficiency) |
| Theorem 10.1, full equivalence (new in version 3), from `stmt_tv_supply` | — | `stmt_tv_supply → stmt_thm_countable` | `ISP.thm_countable_of_supply` | `ISP/CountDataExists.lean`, `CountNec.lean`, `ISP/Main5.lean` | v3: Theorem 10.1 |
| Theorem 10.1, sufficiency (new in version 3), from `stmt_A5_exists` | — | `stmt_A5_exists → stmt_thm_countable_suff` | `ISP.thm_countable_suff` | `ISP/Main5.lean` | v3: Theorem 10.1 (sufficiency) |
| Theorem 10.1, full equivalence (new in version 3): for a countable poset `P` with finite principal ideals and `δ : P → {1, ∞}`, `P` with gap dimensions `δ` is realized by a quasinilpotent operator on `ℓ²` iff `δ⁻¹(1)` is a chain and either `P` is infinite or `δ⁻¹(∞) ≠ ∅`, from `stmt_A5_exists` | — | `stmt_A5_exists → stmt_thm_countable` | `ISP.thm_countable` | `ISP/Main5.lean` | v3: Theorem 10.1 |
| Adjoint duality for `RealizesCountable` (used in §11 of version 3): if `T` realizes `P` through `K`, then `T^*` realizes `Pᵒᵈ` through the same subspaces `K` | — | `stmt_realizesCountable_adjoint` | `ISP.realizesCountable_adjoint` | `ISP/WFNec.lean` | v3: §11 |
| Theorem 11.7 / Theorem F, necessity (new in version 3): for a countable well-founded or co-well-founded poset `P` and `δ : P → {1, ∞}`, quasinilpotent realization on `ℓ²` implies `δ⁻¹(1)` is a chain and either `P` is infinite or `δ⁻¹(∞) ≠ ∅` | — | `stmt_thm_wf_nec` | `ISP.thm_wf_nec` | `ISP/WFNec.lean` | v3: Theorem 11.7 / Theorem F (necessity) |
| Dual test-vector supply (new in version 3): from `stmt_A5_dual_exists`, operators `B'` with `TVDualBase` (both forward and dual test vectors) and prescribed decay `‖(β B')^a‖ ≤ ρ_a` | — | `stmt_A5_dual_exists → stmt_tv_dual_supply` | `ISP.tv_dual_supply` | `ISP/WFDualSupply.lean` | v3: §11(i), Lemmas 7.1, 7.3, 7.6 |
| Lemma 11.3 (well-founded quasinilpotence; new in version 3): under `WFBaseData.GoodBase`, `T = d.op hB` is quasinilpotent | — | `stmt_wf_qn` | `ISP.wf_qn` | `ISP/WFOpAux.lean`, `WFQn.lean` | v3: Lemma 11.3 |
| Lemma 11.4 (well-founded path expansion and `≻ i` tail bound; new in version 3): on a convex `V ⊆ ℕ` with `s_i = 12 (i+1)²`, `(T_V^m x)_i = A_i^m x_i + ∑_{s=1}^m γ_s(x) A_i^{m-s} u_i` with `‖γ_s(x)‖ ≤ c_i (s+1)^{s+1} ζ^{(i)}_s ‖x‖` (`s ≥ s_i`) and `‖P_{≻ i}(T_V^m x)‖ ≤ c_i (m+1)^{m+2} ζ^{(i)}_m ‖x‖` (`m ≥ s_i`) | — | `stmt_wf_path` | `ISP.wf_path` | `ISP/WFPathAux.lean`, `WFPathBounds.lean`, `WFPath.lean` | v3: Lemma 11.4 |
| Lemma 11.5 (graph exclusion; new in version 3): no closed subspace `G ⊆ K ⊕ ℓ²` meeting `K ⊕ 0` in `0` with dense projection to `ℓ²` is invariant under `[[T_Y, c' ⊗ v^*], [0, A]]` (`c' ≠ 0`) under the dual test-vector decay bounds | — | `stmt_wf_Aprime` | `ISP.wf_Aprime` | `ISP/WFAprime.lean` | v3: Lemma 11.5 |
| Lemma 11.6 (`R`-component bound; new in version 3): under `WFBaseData.GoodBase` and the `(iii)` decay bounds on `S_R` and `ζ^{(i)}`, `‖P_R(T_V^{m_n} x)‖ = O(‖A_i^{m_n}‖)` | — | `stmt_wf_Rcomp` | `ISP.wf_Rcomp` | `ISP/WFRcompAux.lean`, `WFRcompInf.lean`, `WFRcomp.lean`, `ISP/Main6.lean` | v3: Lemma 11.6 |
| Theorem 11.1, finite `δ⁻¹(1)` case (new in version 3), from `stmt_tv_supply` | — | `stmt_tv_supply → stmt_thm_wellfounded_fin` | `ISP.thm_wellfounded_fin_of_supply` | `ISP/WFOrder.lean`, `WFFinData.lean`, `WFFin*.lean`, `ISP/Main6.lean` | v3: Theorem 11.1 (finite `δ⁻¹(1)`) |
| Theorem 11.1, finite `δ⁻¹(1)` case (new in version 3), from `stmt_A5_exists` | — | `stmt_A5_exists → stmt_thm_wellfounded_fin` | `ISP.thm_wellfounded_fin` | `ISP/Main6.lean` | v3: Theorem 11.1 (finite `δ⁻¹(1)`) |
| Theorem 11.1 in full (new in version 3), from `stmt_tv_dual_supply` | — | `stmt_tv_dual_supply → stmt_thm_wellfounded` | `ISP.thm_wellfounded_of_dual` | `ISP/WFOmega*.lean`, `ISP/Main6.lean` | v3: Theorem 11.1 |
| Theorem 11.1 in full (new in version 3): for a countable well-founded poset `P` with `δ⁻¹(1)` a chain of order type `< ω · 2` and either `P` infinite or `δ⁻¹(∞) ≠ ∅`, quasinilpotent realization on `ℓ²` exists; in particular every nonempty countable well-founded or co-well-founded poset has an all-`∞` quasinilpotent realization, from `stmt_A5_dual_exists` | — | `stmt_A5_dual_exists → stmt_thm_wellfounded` | `ISP.thm_wellfounded` | `ISP/Main6.lean` | v3: Theorem 11.1 |
| Corollary 11.2 (`ω + 2`; new in version 3), from `stmt_tv_dual_supply` | — | `stmt_tv_dual_supply → stmt_cor_omega2` | `ISP.cor_omega2_of_dual` | `ISP/WFOmegaRealizes.lean`, `ISP/Main6.lean` | v3: Corollary 11.2 |
| Corollary 11.2 (`ω + 2`; new in version 3): every `{1, ∞}` assignment of gap dimensions to the chain `ω + 2 = 𝒪(ω + 1)` (`WithTop ℕ`) is attained by a quasinilpotent operator on `ℓ²`, from `stmt_A5_dual_exists` | — | `stmt_A5_dual_exists → stmt_cor_omega2` | `ISP.cor_omega2` | `ISP/Main6.lean` | v3: Corollary 11.2 |
| Theorem F (Theorem 11.7 in the form of a lattice isomorphism), full equivalence (new in version 3), from `stmt_runblock` and `stmt_tv_dual_supply` | — | `stmt_runblock → stmt_tv_dual_supply → stmt_thm_wfiff` | `ISP.thm_wfiff_of_dual` | `ISP/WFThmF*.lean`, `ISP/Main6.lean` | v3: Theorem F |
| Theorem F (Theorem 11.7 in the form of a lattice isomorphism), full equivalence (new in version 3): for a countable well-founded or co-well-founded poset `P` and `δ : P → {1, ∞}`, a quasinilpotent realization on `ℓ²` exists iff `δ⁻¹(1)` is a chain and either `P` is infinite or `δ⁻¹(∞) ≠ ∅`, from `stmt_runblock` and `stmt_A5_dual_exists` | — | `stmt_runblock → stmt_A5_dual_exists → stmt_thm_wfiff` | `ISP.thm_wfiff` | `ISP/Main6.lean` | v3: Theorem F |
| Lemma 11.8, elementary part (new in version 3, no Aleman–Bergman): for any nonempty countable well-ordered `(α, <)` and positive `κ`, `ρ`, existence of positive summable `m_γ ≤ κ_γ` and a compact quasinilpotent Hilbert–Schmidt operator `𝔚` on `ℓ²(α)` satisfying `(W1)` and `(W3)` | — | `stmt_runblock_op_decay` | `ISP.runblock_op_decay` | `ISP/RunBlockMass.lean`, `RunBlockHS.lean`, `RunBlockElem.lean` | v3: Lemma 11.8 ((W1), (W3), compact, qn) |
| Lemma 11.8, Volterra operator (new in version 3, no Aleman–Bergman): singular-interval partition of `(0, L)` up to a null set, closedness of `𝒦 = runKSpace m`, existence of the Volterra operator `𝒱` on `𝒦`, and explicit Fubini integral formula for `𝒱^*` | — | `stmt_runblock_volterra` | `ISP.runblock_volterra` | `ISP/RunBlockIntervals.lean`, `RunBlockVolterra.lean` | v3: Lemma 11.8 (`𝒱`, `𝒱^*`) |
| Lemma 11.8 (compact quasinilpotent run block; new in version 3), without the clause of (W2) on compressions to intervals: for every nonempty countable well-ordered `(α, <)` and positive `κ`, `ρ`, existence of `0 < m_γ ≤ κ_γ`, angles `θ_γ`, and compact quasinilpotent `𝔚` on `ℓ²(α)` satisfying `(W1)`–`(W3)`, from `stmt_AB25_unicellular` | — | `stmt_AB25_unicellular → stmt_runblock` | `ISP.lem_runblock` | `ISP/RunBlock*.lean`, `ISP/Main7.lean` | v3: Lemma 11.8 |
| Theorem F (Theorem 11.7 in the form of a lattice isomorphism), full equivalence (new in version 3), directly from `stmt_AB25_unicellular` and `stmt_tv_dual_supply` | — | `stmt_AB25_unicellular → stmt_tv_dual_supply → stmt_thm_wfiff` | `ISP.thm_wfiff_of_AB25_dual` | `ISP/Main7.lean` | v3: Theorem F |
| Theorem F (Theorem 11.7 in the form of a lattice isomorphism), full equivalence (new in version 3), directly from `stmt_AB25_unicellular` and `stmt_A5_dual_exists` | — | `stmt_AB25_unicellular → stmt_A5_dual_exists → stmt_thm_wfiff` | `ISP.thm_wfiff_of_AB25` | `ISP/Main7.lean` | v3: Theorem F |
| The input from [10] for §§7–8 and, of version 3, §§10–11, without premises: for every positive sequence `ρ` there are data `D_n`, `T_n`, `τ_n`, `ε_n`, … as in §2.3 of the paper with (P1)–(P4), (S), (Q), the consequences of (P7) that are used, and the bounds for the decay of the powers, whose limit operator `A` on `ℓ²` has no nontrivial closed invariant subspaces, and vectors `u ∉ ran T_1` and `v ∉ ran T_1^*` with `(S_u)` and `(S^*_v)` | — | `stmt_A5_dual_exists` | `ISP.A5_dual_exists` | `ISP/A5A.lean`–`A5F.lean`, `ISP/Base41*.lean` | §2.3, v3: §11(i) |
| The same without `v` (the input for Theorem 8.4) | — | `stmt_A5_exists` | `ISP.A5_exists` | `ISP/A5F.lean` | §2.3, Lemma 7.1 |
| Lemmas 7.1–7.3 (supply of operators with test vectors and prescribed decay), without premises | — | `stmt_tv_supply` | `ISP.tv_supply_all` | `ISP/A5Use.lean` | Lemmas 7.1–7.3 |
| The supply with dual test vectors, without premises | — | `stmt_tv_dual_supply` | `ISP.tv_dual_supply_all` | `ISP/A5Use.lean` | v3: §11(i), Lemma 7.6 |
| **Theorem 8.4** (Theorem D), sufficiency with its last sentence, without premises: a quasinilpotent operator on `ℓ²` realizes `P` with `dim H_p = δ(p)` | — | `stmt_thmDist_suff` | `ISP.thmDist_suff_all` | `ISP/A5Use.lean` | Theorem 8.4 (Theorem D) |
| Proposition 8.5(ii) of version 4, without premises | — | `stmt_prop_nonqn_suff` | `ISP.prop_nonqn_suff_all` | `ISP/A5Use.lean` | v4: Proposition 8.5(ii) |
| Theorem 10.1 of version 3 (finite principal ideals), sufficiency, without premises | — | `stmt_thm_countable_suff` | `ISP.thm_countable_suff_all` | `ISP/A5Use.lean` | v3: Theorem 10.1 (sufficiency) |
| **Theorem 10.1** of version 3 (finite principal ideals), without premises | — | `stmt_thm_countable` | `ISP.thm_countable_all` | `ISP/A5Use.lean` | v3: Theorem 10.1 |
| Theorem 11.1, finite `δ⁻¹(1)`, without premises | — | `stmt_thm_wellfounded_fin` | `ISP.thm_wellfounded_fin_all` | `ISP/A5Use.lean` | v3: Theorem 11.1 (finite `δ⁻¹(1)`) |
| **Theorem 11.1**, without premises | — | `stmt_thm_wellfounded` | `ISP.thm_wellfounded_all` | `ISP/A5Use.lean` | v3: Theorem 11.1 |
| **Corollary 11.2**, without premises | — | `stmt_cor_omega2` | `ISP.cor_omega2_all` | `ISP/A5Use.lean` | v3: Corollary 11.2 |
| Theorem F (Theorem 11.7 in the form of a lattice isomorphism), relative to `stmt_AB25_unicellular` only | — | `stmt_AB25_unicellular → stmt_thm_wfiff` | `ISP.thm_wfiff_of_unicellular` | `ISP/A5Use.lean` | v3: Theorem F |
| **Theorem 11.7** in full (a quasinilpotent operator on `ℓ²` realizes `P` with `dim H_p = δ(p)`), relative to `stmt_AB25_unicellular` only | — | `stmt_AB25_unicellular → stmt_thm_wfiff_realizes` | `ISP.thm_wfiff_realizes_of_unicellular` | `ISP/A5Use.lean` | v3: Theorem 11.7 |
| **Theorem F** of version 3, without a premise | — | `stmt_thm_wfiff` | `ISP.thm_wfiff_all` | `ISP/RunElemMain.lean` | v3: Theorem F |
| **Theorem 11.7** of version 3 in full, without a premise | — | `stmt_thm_wfiff_realizes` | `ISP.thm_wfiff_realizes_all` | `ISP/RunElemMain.lean` | v3: Theorem 11.7 |
| **Lemma 11.8** of version 3 (with (W1), (W2) for every convex set, and (W3)) and Lemma 10.2 of version 4 in one statement, for every countable chain, without a premise | — | `stmt_lem_runblock_decay` | `ISP.lem_runblock_decay` | `ISP/SpecRunSin.lean`, `RunSinA.lean`, `RunSinB.lean`, `RunSinMain.lean` | v3: Lemma 11.8; v4: Lemma 10.2 |
| Lemma 11.8 in the form of `stmt_runblock`, without a premise | — | `stmt_runblock` | `ISP.runblock_all` | `ISP/SpecRunSin.lean`, `RunSinA.lean`, `RunSinB.lean`, `RunSinMain.lean` | v3: Lemma 11.8 |
| There is one transitive quasinilpotent operator `A` on `ℓ²` with `‖A‖ ≤ 1` for which Lemma 3.4, Theorem 4.4, Corollary 4.5, Propositions 5.1 and 5.6, Theorem 5.7, the second lattice of Example 5.8 (iv), the examples on `A ⊕ cA` and `diag(α, β) ⊕ A`, the example of Lemma 6.5, Theorem 6.7 in the form of Theorem B of versions 1–3 (the pentagon; for some `x₁` and `U` as in Lemma 6.3, without the sentences on similarity), Theorem 7.7 (7.5 in version 2) and Proposition 8.5 of versions 2 and 3 hold | — | `stmt_operator` | `ISP.operator_exists` | `ISP/A5Use2.lean` | §§3–8 (Theorems 4.4, 5.7, 6.7; v2: Theorem 7.5, v3: Theorem 7.7; v2, v3: Proposition 8.5) |
| Example 5.8 (i) and (iii), without premises | — | `stmt_ex_K_all` | `ISP.ex_K_all` | `ISP/A5Use2.lean` | Example 5.8 (i), (iii) |
| Example 5.8 (iv), first lattice, without premises | — | `stmt_ex_K_iter_all` | `ISP.ex_K_iter_all` | `ISP/A5Use2.lean` | Example 5.8 (iv) |
| The example after Proposition 5.6, general form: for `A` with the properties `IsKBase` on a separable space and `0 < c ≠ 1`, `Lat(A ⊕ cA) = {L₁ ⊕ L₂ : L₁, L₂ ∈ {0, H}}`, and `A`, `cA` both have spectrum `{0}` | 657–659 | `stmt_ex_lat_disjoint` | `ISP.ex_lat_disjoint` | `ISP/ExDisj.lean` | example after Proposition 5.6 |
| The example after Proposition 5.6 for the operator of data satisfying (P1)–(P4), (S) and (Q), if it is transitive | 657–659 | `stmt_ex_lat_disjoint_construction` | `ISP.ex_lat_disjoint_construction` | `ISP/ExDisj.lean`, `ISP/ExMain.lean` | example after Proposition 5.6 |
| Example 5.8 (iv), general form: the iterates `1 ⊕ ({p} ⊔ C_n) ⊕ 1` (`n ≥ 1`) and, for every `(P₁, T₁, c_*) ∈ 𝒦`, `(1 ⊕ (P₁ ⊔ C_n)) ⊔ C_{n'}` (`n, n' ≥ 1`) are attainable, with the gap dimensions given by Theorem 5.7 | 686 | `stmt_ex_K_iter` | `ISP.ex_K_iter` | `ISP/ExIter.lean`, `ISP/ExMain.lean` | Example 5.8 |
| Example 5.8 (iv) for the operator of data satisfying (P1)–(P4), (S) and (Q), if it is transitive | 686 | `stmt_ex_K_iter_construction` | `ISP.ex_K_iter_construction` | `ISP/ExIter.lean`, `ISP/ExMain.lean` | Example 5.8 |
| The example after Theorem 8.4 (new in version 2; version 3, l.1357–1359), general form: for `A` transitive and quasinilpotent on an infinite-dimensional Hilbert space and nonzero `α ≠ β`, `diag(α, β) ⊕ A` realizes the three-element antichain with gaps `(1, 1, ∞)` | — | `stmt_ex_antichain` | `ISP.ex_antichain` | `ISP/ExAnti.lean` | example after Theorem 8.4 |
| The example after Theorem 8.4 (new in version 2): if `A` is built under (S) and (Q) (data satisfying (P1)–(P4), (S) and (Q), with `A` transitive) and `α ≠ β` are nonzero, then `diag(α, β) ⊕ A` realizes the three-element antichain with gaps `(1, 1, ∞)` | — | `stmt_ex_antichain_construction` | `ISP.ex_antichain_construction` | `ISP/ExMain.lean` | example after Theorem 8.4 |
| The inline example in §9 of version 3 after the definition of doubling-generated assignments (new in version 3; version 3, l.1595–1596), `N₅`: `(∞, 1, ∞)` on `N₅` is Day's doubling of an atom of `2²` with the assignment `∞`, hence doubling-generated | — | `stmt_ex9_N5` | `ISP.ex9_N5` | `ISP/Ex9Dbl.lean` | v3: §9 (inline example) |
| The inline example in §9 of version 3, `L₇` (version 3, l.1596–1597): the assignment of Proposition 8.5 on `L₇` (`1` exactly on `0 ⋖ u`, `y₁ ⋖ a`, `y₂ ⋖ b`) is Day's doubling of the down-set `{0, y₁, y₂}` of `2²` with the assignment `∞`, hence doubling-generated | — | `stmt_ex9_L7` | `ISP.ex9_L7` | `ISP/Ex9Dbl.lean` | v3: §9 (inline example) |
| The inline example in §9 of version 3, Proposition 5.2 (version 3, l.1597–1598): for a finite poset `Q` with labels `κ`, `𝒪(1 ⊕ Q)` and `𝒪(Q ⊕ 1)` with the gap assignments of the operators of Proposition 5.2 are Day's doublings of the bottom and of the top of `𝒪(Q)`, and they are doubling-generated if the assignment on `𝒪(Q)` is | — | `stmt_ex9_addtop` | `ISP.ex9_addtop` | `ISP/Ex9AddTop.lean` | v3: §9 (inline example) |
| Example 9.6 of version 3 (`H_2`; version 3, l.1714–1716), not congruence normal: in `H_2 = 2³[h2C; h2R]`, `j = (1, 1)` is join-irreducible with lower cover `j_* = (1, 0)`, `m = (13, 0) ≥ j` is meet-irreducible with upper cover `m^* = (13, 1)`, and every lattice congruence collapses `j_* ⋖ j` iff it collapses `m ⋖ m^*` | — | `stmt_ex9_H2_day` | `ISP.ex9_H2_day` | `ISP/Ex9H2.lean` | v3: Example 9.6 (v4: Example 9.3) |
| Example 9.6 of version 3 (version 3, l.1716): `H_2` is not obtained from the one-element lattice by doubling convex sets (Day's characterization of congruence-normal lattices) | — | `stmt_ex9_H2_not_doubling` | `ISP.ex9_H2_not_doubling` | `ISP/Ex9H2.lean` | v3: Example 9.6 (v4: Example 9.3) |
| Proposition 8.5(i) (`prop:nonqn`; new in version 4, not Proposition 8.5 of version 3): for a finite poset `P` and `δ : P → {1, ∞}`, if a bounded operator `T` on `ℓ²` has a lattice isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T` with `dim (M_{S ∪ {p}} ⊖ M_S) = δ(p)` for every cover `S ⋖ S ∪ {p}`, then `δ⁻¹(∞) ≠ ∅` and every cover-connected component of `δ⁻¹(1)` (a component of the graph on `δ⁻¹(1)` whose edges are the covering pairs of `P`) is a chain | — | `stmt_prop_nonqn_nec` | `ISP.prop_nonqn_nec` | `ISP/NonQnA.lean`, `NonQnB.lean` | v4: Proposition 8.5(i) |
| Proposition 8.5(ii) (new in version 4), relative to `stmt_A5_exists` (the proof uses Theorem 8.4): for a finite poset `P` and `δ : P → {1, ∞}`, if `δ⁻¹(∞) ≠ ∅` and `δ⁻¹(1) ∩ K` is a chain for every connected component `K` of `P`, then some bounded operator `T` on `ℓ²` realizes `P` with `dim H_p = δ(p)` | — | `stmt_A5_exists → stmt_prop_nonqn_suff` | `ISP.prop_nonqn_suff` | `ISP/NonQn2A.lean`, `NonQn2B.lean`, `NonQn2C.lean`, `NonQn2D.lean` | v4: Proposition 8.5(ii) |
| Proposition 8.5(iii) (new in version 4): for `V = {a < p, a < q}` with `δ(a) = ∞` and `δ(p) = δ(q) = 1`, some bounded operator `T` on `ℓ²` has a lattice isomorphism of `𝒪(V)` onto `Lat T` with gap dimensions `δ` iff some transitive operator on `ℓ²` has at least two points in its spectrum, and then `T` can be chosen to realize `V` with `dim H_x = δ(x)`; the same holds for `V^op = {p < a, q < a}` | — | `stmt_prop_nonqn_vee` | `ISP.prop_nonqn_vee` | `ISP/NonQnVA.lean`, `NonQnVB.lean`, `NonQnVC.lean` | v4: Proposition 8.5(iii) |
| Admissibility as defined in version 4 (§9.1; new in version 4): the three conditions (A1)–(A3) (`IsAdmissible3`) agree with the four conditions `IsAdmissible` of §9 of version 3, whose (A1), (A3), (A4) are (A1), (A2), (A3) of version 4 and whose (A2) follows from them | — | `stmt_adm_iff_three` | `ISP.adm_iff_three` | `ISP/GapAdm.lean` | v4: §9.1, (A1)–(A3) |
| Gap data (version 4, after the display (4) `eq:gapdatum`): for `m ≤ m' ≤ m''`, `0 ≤ e(m, m') ≤ k(m')`, `k(m) + e(m, m') ≥ k(m')` and `e(m, m'') = min(k(m''), e(m, m') + e(m', m''))`, so the functor `F` is well defined; the `i`-dimensional submodule of `F(m)` is mapped onto the submodule of `F(m')` of dimension `max(i − κ(m, m'), 0)`; hence `L(M; k, κ) ≅ L(F)` | — | `stmt_gap_functor` | `ISP.gap_functor` | `ISP/GapCore.lean` | v4: §9.1 |
| `L(M; k, κ)` is a lattice (version 4, proof of Theorem 9.1, (iii) ⇒ (ii)) | — | `stmt_gap_lattice` | `ISP.gap_lattice` | `ISP/GapCore.lean` | v4: Theorem 9.1 (proof) |
| Theorem 9.1, (ii) ⇒ (iii) (`thm:gappatterns`; new in version 4), with the description of the datum: for admissible `δ`, the equivalence relation generated by the `1`-covers is a lattice congruence, and there is a gap datum `(M; k, κ)` with `(L, δ) ≅ L(M; k, κ)` such that the classes are the fibres over `M`, the class of `m` has `k(m) + 1` elements, and `κ(m, m')` is the largest `i` with `(m, i) ≤ (m', 0)` | — | `stmt_gap_ii_iii` | `ISP.gap_ii_iii` | `ISP/GapQuot.lean`, `GapClass.lean`, `GapRho.lean`, `GapII.lean` | v4: Theorem 9.1, (ii) ⇒ (iii) |
| Theorem 9.1, (iii) ⇒ (ii) (new in version 4): the assignment of `L(M; k, κ)` is admissible (in the four-condition form `IsAdmissible` of version 3, whose (A3) and (A4) are (A2) and (A3) of version 4) | — | `stmt_gap_iii_ii` | `ISP.gap_iii_ii` | `ISP/GapIII.lean`, `GapA4.lean` | v4: Theorem 9.1, (iii) ⇒ (ii) |
| Theorem 9.1, (ii) ⇔ (iii) (new in version 4), with admissibility as defined in version 3 (`IsAdmissible`): `δ` is admissible iff `(L, δ) ≅ L(M; k, κ)` for a gap datum `(M; k, κ)` | — | `stmt_thm_gap_ii_iff_iii` | `ISP.thm_gap_ii_iff_iii` | `ISP/GapThm.lean`, `GapII.lean` | v4: Theorem 9.1, (ii) ⇔ (iii) |
| Theorem 9.1, (ii) ⇔ (iii) (new in version 4), with admissibility as defined in version 4 (the three conditions (A1)–(A3), `IsAdmissible3`): `δ` is admissible iff `(L, δ) ≅ L(M; k, κ)` for a gap datum `(M; k, κ)` | — | `stmt_thm_gap_ii_iff_iii3` | `ISP.thm_gap_ii_iff_iii3` | `ISP/GapAdm.lean`, `GapII.lean` | v4: Theorem 9.1, (ii) ⇔ (iii) |
| Theorem 9.1, (i) ⇒ (ii) (`thm:gappatterns`; new in version 4), without premises: if there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism of `L` onto `Lat T` that carries `δ` to the gap dimensions, then `δ` is admissible (the three conditions (A1)–(A3), `IsAdmissible3`; `ISP.thm_gap_i_ii_four` gives the four conditions `IsAdmissible` of version 3); as in the paper, this is contained in Theorem 8.1 and Corollary 8.2(a) | — | `stmt_thm_gap_i_ii` | `ISP.thm_gap_i_ii` | `ISP/GapNecA.lean`, `GapNecB.lean` | v4: Theorem 9.1, (i) ⇒ (ii) |
| Corollary 9.2, proof (`cor:gapcases`; new in version 4): if `k` takes the values `0` and `1`, and `1` only at pairwise incomparable elements, then `κ(m, m') = k(m)` (`m < m'`) gives a gap datum, and every gap datum with this `k` has these values | — | `stmt_gapcases_simple` | `ISP.gapcases_simple` | `ISP/GapEx1.lean` | v4: Corollary 9.2 (proof) |
| Corollary 9.2(a), lattice part: `L(2²; k, κ)` with `k = 1` at one atom is the pentagon with `b ⊖ a` one-dimensional | — | `stmt_gapcases_a` | `ISP.gapcases_a` | `ISP/GapEx1.lean` | v4: Corollary 9.2(a) (lattice part) |
| Corollary 9.2(b), lattice part: `L(2²; k, κ)` with `k = 1` at both atoms is `{0 < a < b < 1, 0 < c < d < 1}` with `b ⊖ a` and `d ⊖ c` one-dimensional; `L(N₅; k, κ)` with `k = 1` at `c` is the same lattice with only `d ⊖ c` one-dimensional | — | `stmt_gapcases_b` | `ISP.gapcases_b` | `ISP/GapEx1.lean` | v4: Corollary 9.2(b) (lattice part) |
| Corollary 9.2(c), lattice part: `L(M₃; k, κ)` with `k = 1` at one atom is `M₃` with that atom replaced by a two-element chain whose gap is one-dimensional | — | `stmt_gapcases_c` | `ISP.gapcases_c` | `ISP/GapEx1.lean` | v4: Corollary 9.2(c) (lattice part) |
| Subsection 9.2 (`ss:doubling`; new in version 4): for a gap datum with `k ≤ 1`, `C = {k = 1}` and `R = {(c, d) : c < d, κ(c, d) = 1}`, `L(M; k, κ)` is the twisted doubling `M[C; R]` of §9 of version 3 (with (R1)–(R3)), with the same assignment; if `R = ∅`, then `C` is convex and this is Day's doubling `M[C]` | — | `stmt_gap_doubling` | `ISP.gap_doubling` | `ISP/GapDoub.lean` | v4: Subsection 9.2 |
| Subsection 9.2: if `m < m'` and `κ(m, m') ≤ i < k(m)`, the vertical covers `(m, i) ⋖ (m, i + 1)` and `(m', j) ⋖ (m', j + 1)`, `j = i − κ(m, m')`, generate the same congruence (with the joins and meets of the paper) | — | `stmt_gap_cong_translate` | `ISP.gap_cong_translate` | `ISP/GapDoub.lean` | v4: Subsection 9.2 |
| Subsection 9.2: the kernel of the projection `M[C; R] → M` is a lattice congruence whose classes have at most two elements, and it contains the congruence generated by a new cover `(c, 0) ⋖ (c, 1)` | — | `stmt_doub_kernel` | `ISP.doub_kernel` | `ISP/GapDoub.lean` | v4: Subsection 9.2 |
| Example 9.3 (`ex:H2`; Example 9.6 of version 3, with a new statement in version 4): the datum on `2³` is a gap datum; `H_2 = L(M; k, κ)` has `14` elements and is the lattice `H_2 = 2³[h2C; h2R]` of Example 9.6 of version 3, with the same assignment; each of its six `1`-covers generates the congruence whose classes are the fibres over `M`; its assignment is not obtained by iterating Day's doublings | — | `stmt_ex_H2_gap` | `ISP.ex_H2_gap` | `ISP/GapIter.lean`, `GapEx2.lean` | v4: Example 9.3 |
| Example 9.4 (`ex:sixteen`; new in version 4): the datum on `2³` is a gap datum; `L(M; k, κ)` has `16` elements; each of its eight `1`-covers generates the congruence whose classes are the fibres `{(m, i) : 0 ≤ i ≤ k(m)}`; its assignment is not obtained by iterating doublings and twisted doublings | — | `stmt_ex_sixteen` | `ISP.ex_sixteen` | `ISP/GapIter.lean`, `GapEx2.lean` | v4: Example 9.4 |
| The closing paragraph of Section 9 of version 4 (the paragraph after the proof of (iii) ⇒ (i) of Theorem 9.1; new in version 4), lattice part: for a finite poset `P` whose `1`-labelled points `Ξ` form a chain `Ξ ≠ P`, there is `k : 𝒪(P ∖ Ξ) → ℕ` such that the down-sets `S` with `S ∖ Ξ = m` are the `m ∪ Ξ_j` with `α(m) ≤ j ≤ α(m) + k(m)`, and `𝒪(P)` with the assignment given by the labels is `L(𝒪(P ∖ Ξ); k, κ)` for the gap datum with `κ(m, m') = min(k(m), α(m') − α(m))` | — | `stmt_gap_chain` | `ISP.gap_chain` | `ISP/GapChainA.lean`, `GapChainB.lean`, `GapChainC.lean` | v4: Section 9, closing paragraph (lattice part) |
| The display (5) (`eq:TinvH`; new in version 4), for the powers of `T` and for bounded `T` (without quasinilpotence): under the other standing hypotheses of §9.4, `T^{-n} H_m = H_m` and `T^n H_m` is dense in `H_m` for all `m ∈ M` and `n ≥ 0` | — | `stmt_genpos_TinvH` | `ISP.genpos_TinvH` | `ISP/GenPosA.lean` | v4: display (5) |
| Lemma 9.5 (`lem:genposeq`; new in version 4), for bounded `T` (without quasinilpotence): if `c ≰ d` and `H_c ⊆ T H + H_d` or `P_c a ∈ ran T_c^*` for all `a ∈ H_d^⊥`, then both hold, `(I − P_d)` restricted to `H_c` is `Z T_c` for a bounded `Z : H_c → H_d^⊥`, and `‖P_c y‖ ≤ C ‖T^* y‖` for `y ∈ H_d^⊥` | — | `stmt_lem_genposeq` | `ISP.lem_genposeq` | `ISP/GenPosB.lean`, `GenPosD.lean` | v4: Lemma 9.5 |
| The theorem of Fillmore and Williams used in the proof of Lemma 9.6 (reference [19] in version 4): for bounded `A : E → F` between Hilbert spaces and finite-dimensional `G ⊆ F` with `ran A + G = F`, `ran A` is closed | — | `stmt_fw71` | `ISP.fw71` | `ISP/GenPosE.lean` | v4: Lemma 9.6 (cited) |
| Lemma 9.6 (`lem:codim`; new in version 4), for bounded `T` (without quasinilpotence): if `T` is in general position and `c ≰ d`, then `{x ∈ H_c : x ∈ T H + H_d}` has infinite codimension in `H_c` and `{a ∈ H_d^⊥ : P_c a ∈ ran T_c^*}` has infinite codimension in `H_d^⊥` | — | `stmt_lem_codim` | `ISP.lem_codim` | `ISP/GenPosE.lean`, `GenPosF.lean` | v4: Lemma 9.6 |
| Lemma 9.7(a), first sentence (`lem:genpos`; new in version 4): if `T` realizes a finite nonempty poset `P` (in the sense of §5), is quasinilpotent and has only infinite-dimensional gaps, then `T` is in general position for `S ↦ K_S`, `S ∈ 𝒪(P)` | — | `stmt_lem_genpos_a` | `ISP.lem_genpos_a` | `ISP/GenPosA.lean`, `GenPosB.lean`, `GenPosC.lean` | v4: Lemma 9.7(a) |
| Lemma 9.7(a), second sentence (new in version 4), existence, relative to `stmt_A5_exists` (Theorem 8.4 with `δ ≡ ∞` and the first sentence): for every finite lattice `M` with at least two elements that is isomorphic to `𝒪(P)` for a finite poset `P`, there are a quasinilpotent operator `T` on `ℓ²` and an isomorphism `m ↦ H_m` of `M` onto `Lat T` with only infinite-dimensional gaps for which `T` is in general position | — | `stmt_A5_exists → stmt_genpos_exists_dist` | `ISP.FunctorIII.genpos_exists_dist_of` | `ISP/FunctorIIID.lean` | v4: Lemma 9.7(a) |
| Theorem 9.8 (`thm:functor`; new in version 4), the strong limit in Step 3 of its proof, for every bounded `Λ` between Hilbert spaces: `Λ^*Λ + t⁻¹` is invertible for `t > 0`, `G_t = (Λ^*Λ + t⁻¹)⁻¹ Λ^*Λ` converges strongly to the orthogonal projection onto `(ker Λ)^⊥` as `t → ∞`, and `‖G_t ξ‖ ≤ t^{1/2} ‖Λ ξ‖` | — | `stmt_strong_lim` | `ISP.strong_lim` | `ISP/StrongLimA.lean` | v4: Theorem 9.8, Step 3 |
| Theorem 9.8 (`thm:functor`; new in version 4) for the functor of a gap datum with `k(0) = 0`: part (a) and the last two sentences, for bounded `T`, with quasinilpotence of `T\|_𝓡` when `T` is quasinilpotent. For the functor `F` of a gap datum `(M; k, κ)` with `F(0) = 0` and `T` on a separable `H` in general position for an isomorphism `m ↦ H_m` of `M` onto `Lat T` with only infinite-dimensional gaps and `r ≥ 1` with `z^r F(m) = 0` for all `m`, there is a separable Hilbert space `𝓡 ⊆ H`, continuously included, with `T^r H ⊆ 𝓡` and `T 𝓡 ⊆ 𝓡`, such that `Lat(T\|_𝓡)` is the disjoint union over `m ∈ M` of the sets of closed invariant `𝓛` with `𝒳_m ⊆ 𝓛 ⊆ 𝒴_m`, the closure of such an `𝓛` in `H` is `H_m`, and `Lat(T\|_𝓡) ≅ L(F) ≅ L(M; k, κ)`, with the gaps `(m, U) ⋖ (m, U')` one-dimensional and all other gaps infinite-dimensional (part (b): next row) | — | `stmt_thm_functor_gap` | `ISP.thm_functor_gap` | `ISP/FunctorBase.lean`, `FunctorStep*.lean`, `FunctorSynth.lean`, `FunctorMain.lean`, `FunctorGlueA.lean`, `FunctorGlueB.lean`, `FunctorGlueC.lean`, `FunctorFinal.lean` | v4: Theorem 9.8, for the functor of a gap datum with `k(0) = 0` |
| Theorem 9.8 (`thm:functor`; new in version 4) for the functor of a gap datum with `k(0) = 0`, including part (b) in generator form: the conclusion of the previous row and, in addition, `g_m ∈ 𝒴_m` (`m ∈ M`) such that `𝒴_m ⊆ 𝒳_m + span {S^a g_m : a < k(m)}`, `S^{k(m)} g_m ∈ 𝒳_m`, the `S^a g_m`, `a < k(m)`, are linearly independent modulo `𝒳_m`, and `g_m − S^{e(m, m')} g_{m'} ∈ 𝒳_{m'}` for `m ≤ m'` (`S = T\|_𝓡`, `e(m, m') = k(m') − k(m) + κ(m, m')`); equivalently, isomorphisms `𝒴_m/𝒳_m ≅ F(m)` of `ℂ[z]`-modules, natural in `m`, under which `T` acts as `z` (§3) | — | `stmt_thm_functor_gap_b` | `ISP.thm_functor_gap_b` | `ISP/FunctorB0.lean`, `FunctorB1.lean`, `FunctorB2.lean`, `FunctorB3.lean` (with the files of the previous row) | v4: Theorem 9.8 with part (b), for the functor of a gap datum with `k(0) = 0` |
| Theorem 9.8 for the functor of a gap datum with `k(0) = 0` (new in version 4): `stmt_thm_functor_gap_b` implies `stmt_thm_functor_gap` (its conclusion is that of `stmt_thm_functor_gap` with one more conjunct) | — | `stmt_thm_functor_gap_b → stmt_thm_functor_gap` | `ISP.thm_functor_gap_of_b` | `ISP/FunctorBImp.lean` | v4: Theorem 9.8 |
| Theorem 9.8 (`thm:functor`; new in version 4) in full, for every functor `F : M → Mod` with `F(0) = 0`: the space `𝓡`, part (a), the natural isomorphisms `𝒴_m/𝒳_m ≅ F(m)` of part (b), `Lat(T\|_𝓡) ≅ L(F)` and the gap dimensions, for bounded `T` in general position; `T\|_𝓡` is quasinilpotent if `T` is | — | `stmt_thm_functor_all_lat` | `ISP.thm_functor_all_lat` | `ISP/FunctorAllA.lean`, `FunctorAllB.lean`, `FunctorAllC.lean`, `FunctorAll.lean` | v4: Theorem 9.8 |
| Theorem 5.3 of "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295), for every functor `F` with `F(0) = 0`: the space `𝓡`, separable, and the natural isomorphisms `𝒴_m/𝒳_m ≅ F(m)` | — | `stmt_thm_functor_all` | `ISP.thm_functor_all` | `ISP/FunctorAll.lean` | v4: Theorem 9.8 |
| Theorem 9.1, (iii) ⇒ (i) (`thm:gappatterns`; new in version 4), relative to `stmt_genpos_exists` (the input from Lemma 9.7(b), proved as `ISP.genpos_exists`): if `(L, δ)` is isomorphic to `L(M; k, κ)` for a gap datum `(M; k, κ)`, then there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism of `L` onto `Lat T` that carries `δ` to the gap dimensions | — | `stmt_genpos_exists → stmt_thm_gap_iii_i` | `ISP.thm_gap_iii_i` | `ISP/FunctorIIIA.lean`, `FunctorIIIB.lean`, `FunctorIIIC.lean`, `FunctorFinal.lean` | v4: Theorem 9.1, (iii) ⇒ (i) |
| Theorem 9.1, (iii) ⇒ (i), for gap data whose lattice `M` is distributive (`M ≅ 𝒪(P)` for a finite poset `P`; new in version 4), relative to `stmt_A5_exists` (through Theorem 8.4 and Lemma 9.7(a), as in the paper) | — | `stmt_A5_exists → stmt_thm_gap_iii_i_dist` | `ISP.thm_gap_iii_i_dist` | `ISP/FunctorIIID.lean`, `FunctorIIID2.lean`, `FunctorFinal.lean` | v4: Theorem 9.1, (iii) ⇒ (i) |
| Corollary 9.2(a) (`cor:gapcases`; new in version 4), relative to `stmt_A5_exists`: the pentagon `{0 < a < b < 1, 0 < c < 1}` with `b ⊖ a` one-dimensional and all other gaps infinite-dimensional is realized by a quasinilpotent operator on `ℓ²` | — | `stmt_gapcases_a_real` (`stmt_A5_exists → …`) | `ISP.gapcases_a_real` | `ISP/FunctorIIIE.lean`, `FunctorFinal.lean` | v4: Corollary 9.2(a) |
| Corollary 9.2(b), first assignment (new in version 4), relative to `stmt_A5_exists`: the lattice `{0 < a < b < 1, 0 < c < d < 1}` (`a`, `b` incomparable to `c`, `d`) with `b ⊖ a` and `d ⊖ c` one-dimensional and all other gaps infinite-dimensional is realized by a quasinilpotent operator on `ℓ²` | — | `stmt_gapcases_b_real` (`stmt_A5_exists → …`) | `ISP.gapcases_b_real` | `ISP/FunctorIIIE.lean`, `FunctorFinal.lean` | v4: Corollary 9.2(b) |
| Corollary 9.2(b), second assignment (new in version 4), relative to `stmt_genpos_exists` (the input from Lemma 9.7(b), proved as `ISP.genpos_exists`): the lattice `{0 < a < b < 1, 0 < c < d < 1}` (`a`, `b` incomparable to `c`, `d`) with only `d ⊖ c` one-dimensional and all other gaps infinite-dimensional is realized by a quasinilpotent operator on `ℓ²` | — | `stmt_gapcases_b2_real` (`stmt_genpos_exists → …`) | `ISP.gapcases_b2_real` | `ISP/FunctorIIIF.lean` | v4: Corollary 9.2(b) |
| Corollary 9.2(c) (new in version 4), relative to `stmt_genpos_exists`: `M₃` with one atom replaced by a two-element chain whose gap is one-dimensional, and all other gaps infinite-dimensional, is realized by a quasinilpotent operator on `ℓ²` | — | `stmt_gapcases_c_real` (`stmt_genpos_exists → …`) | `ISP.gapcases_c_real` | `ISP/FunctorIIIF.lean` | v4: Corollary 9.2(c) |
| **Theorem B** of version 4 (`thmFin`, finite lattices; new in version 4), relative to `stmt_genpos_exists` (used only for "if"): for a finite lattice `L` and an assignment `δ` of `1` or `∞` to its covers, there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism of `L` onto `Lat T` that carries `δ` to the gap dimensions iff `δ` is admissible (the three conditions (A1)–(A3), `IsAdmissible3`) | — | `stmt_thmFin` (`stmt_genpos_exists → …`) | `ISP.thmFin` | `ISP/ThmFin.lean` | v4: Theorem B, Theorem 9.1 (i) ⇔ (ii) |
| The conclusion of Lemma 9.7(b) as used in Theorem 9.1 (new in version 4), without premises: for every finite lattice `M` with at least two elements, there are a quasinilpotent operator on `ℓ²` and an isomorphism of `M` onto its lattice of closed invariant subspaces, with only infinite-dimensional gaps, for which the operator is in general position; this is Theorem 4.1 of "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295) for Σ = {0}, ℋ' = 0 | — | `stmt_genpos_exists` | `ISP.genpos_exists` | `ISP/Base41A.lean`–`Base41O.lean`, `ISP/GenPosExists.lean` | v4: Lemma 9.7(b), conclusion |
| **Theorem B** of version 4 (`thmFin`), without premises: the statement of `stmt_thmFin` without its hypothesis | — | in the theorem | `ISP.thmB_v4` | `ISP/GenPosCor.lean` | v4: Theorem B, Theorem 9.1 (i) ⇔ (ii) |
| Theorem 9.1, (iii) ⇒ (i), without premises | — | `stmt_thm_gap_iii_i` | `ISP.thm_gap_iii_i_all` | `ISP/GenPosCor.lean` | v4: Theorem 9.1, (iii) ⇒ (i) |
| Theorem 9.1, (iii) ⇒ (i), for distributive `M`, without premises | — | `stmt_thm_gap_iii_i_dist` | `ISP.thm_gap_iii_i_dist_all` | `ISP/GenPosUse.lean` | v4: Theorem 9.1, (iii) ⇒ (i) |
| Corollary 9.2(a), the realization, without premises | — | `GapRealizable N5 n5Assign` | `ISP.gapcases_a_all` | `ISP/GenPosUse.lean` | v4: Corollary 9.2(a) |
| Corollary 9.2(b), first assignment, the realization, without premises | — | `GapRealizable Lat6 lat6Both` | `ISP.gapcases_b_all` | `ISP/GenPosUse.lean` | v4: Corollary 9.2(b) |
| Corollary 9.2(b), second assignment, the realization, without premises | — | `GapRealizable Lat6 lat6One` | `ISP.gapcases_b2_all` | `ISP/GenPosCor.lean` | v4: Corollary 9.2(b) |
| Corollary 9.2(c), the realization, without premises | — | `GapRealizable M3x m3xAssign` | `ISP.gapcases_c_all` | `ISP/GenPosCor.lean` | v4: Corollary 9.2(c) |
| Example 9.3, the realization of `H_2`, without premises | — | in the theorem | `ISP.ex_H2_all` | `ISP/GenPosUse.lean` | v4: Example 9.3 |
| Example 9.4, the realization of the lattice with `16` elements, without premises | — | in the theorem | `ISP.ex_sixteen_all` | `ISP/GenPosUse.lean` | v4: Example 9.4 |
| Lemma 9.7(a), second sentence, existence, without premises | — | `stmt_genpos_exists_dist` | `ISP.genpos_exists_dist` | `ISP/GenPosUse.lean` | v4: Lemma 9.7(a) |
| **Theorem 8.4** (Theorem D), (i) ⇔ (ii), without premises (not its last sentence) | — | `stmt_thmDist` | `ISP.thmDist_all` | `ISP/GenPosUse.lean` | Theorem D (Theorem 8.4) |
| Every finite lattice with at least two elements is isomorphic to `Lat T` for a quasinilpotent operator `T` on `ℓ²` with only infinite-dimensional gaps (a theorem of Liu and Guo, also proved by Yuan and Ren) | — | in the theorem | `ISP.finite_lattice_realized` | `ISP/GenPosUse.lean` | v4: used in §9 |
| The same for finite chains with at least two elements (contains the last sentence of Theorem 4.4) | — | in the theorem | `ISP.finite_chain_realized` | `ISP/GenPosUse.lean` | Theorem 4.4, last sentence |
| The same for finite products of finite chains that have at least two elements (contains the last sentence of Corollary 4.5) | — | in the theorem | `ISP.prod_chains_realized` | `ISP/GenPosUse.lean` | Corollary 4.5, last sentence |
| There is a quasinilpotent operator on `ℓ²` without closed invariant subspaces other than `0` and `ℓ²` (stated with notions of Mathlib only) | — | in the theorem | `ISP.exists_transitive_quasinilpotent` | `ISP/GenPosUse.lean` | — |
| The same, with `IsTransitive` | — | in the theorem | `ISP.exists_isTransitive_quasinilpotent` | `ISP/GenPosUse.lean` | — |
| For every functor `F` from a finite lattice with at least two elements, with `F(0) = 0` and `z` nilpotent on each `F(m)`: `L(F) ≅ Lat S` for a quasinilpotent operator `S` on a separable Hilbert space, with the gap dimensions of Theorem 9.8 | — | in the theorem | `ISP.functor_lattice_realized` | `ISP/GenPosUse.lean` | v4: Theorem 9.8 |
| Last paragraph of Section 9 (new in version 4), the deduction: Theorem 8.4 for `δ ≡ ∞` (every finite nonempty poset is realized by a quasinilpotent operator on `ℓ²` with only infinite-dimensional spaces `ℋ_p`) implies the equivalence of (i) and (ii) of Theorem 8.4 for every `δ` | — | `stmt_thmDist_of_inf` (`stmt_thmDist_inf → stmt_thmDist`) | `ISP.thmDist_of_inf` | `ISP/ThmDistInfA.lean`, `ThmDistInfB.lean` | v4: Section 9, last paragraph |
| Example 9.3 (`ex:H2`; new in version 4), the sentence after Example 9.4, relative to `stmt_A5_exists`: `H_2 = L(M; k, κ)`, with its assignment, is realized by a quasinilpotent operator on `ℓ²` | — | `stmt_ex_H2_real` (`stmt_A5_exists → …`) | `ISP.ex_H2_real` | `ISP/FunctorIIIE.lean`, `FunctorFinal.lean` | v4: Example 9.3 |
| Example 9.4 (`ex:sixteen`; new in version 4), the sentence after it, relative to `stmt_A5_exists`: the `16`-element lattice `L(M; k, κ)`, with its assignment, is realized by a quasinilpotent operator on `ℓ²` | — | `stmt_ex_sixteen_real` (`stmt_A5_exists → …`) | `ISP.ex_sixteen_real` | `ISP/FunctorIIIE.lean`, `FunctorFinal.lean` | v4: Example 9.4 |
| Theorem 10.1 (`thm:allcountable`; Theorem C of version 4), necessity, for every countable poset (new in version 4): for a countable poset `P` and `δ : P → {1, ∞}`, if there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T` with `dim (M_{S ∪ {p}} ⊖ M_S) = δ(p)` whenever `p ∉ S` and `S, S ∪ {p} ∈ 𝒪(P)`, then `δ⁻¹(1)` is a chain in `P` and either `P` is infinite or `δ⁻¹(∞) ≠ ∅` (the necessity parts of Theorems 10.1 and 11.7 of version 3 are special cases) | — | `stmt_thm_allcountable_nec` | `ISP.thm_allcountable_nec` | `ISP/CountAllNec.lean` | v4: Theorem 10.1 (necessity) |
| **Theorem 10.1** (Theorem C of version 4) in full, without a premise: for every countable poset `P` and `δ : P → {1, ∞}`, there are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T` with `dim (M_{S ∪ {p}} ⊖ M_S) = δ(p)` iff `δ⁻¹(1)` is a chain and either `P` is infinite or `δ⁻¹(∞) ≠ ∅`; and then `T` can be chosen to realize `P` with `dim H_p = δ(p)` | — | `stmt_allC_full` | `ISP.allC_full` | `ISP/RunElemMain.lean` | v4: Theorem 10.1 (Theorem C) |
| Theorem 10.1, sufficiency with its last sentence, if `δ⁻¹(1)` has a run block | — | `stmt_allC_realizes` | `ISP.allC_realizes` | `ISP/SpecAllC.lean`, `AllC*.lean` | v4: Theorem 10.1 (Theorem C) |
| Theorem 10.1, the equivalence, if `δ⁻¹(1)` has a run block | — | `stmt_allC` | `ISP.allC` | `ISP/SpecAllC.lean`, `AllC*.lean` | v4: Theorem 10.1 (Theorem C) |
| Theorem 10.1 with its last sentence, if `δ⁻¹(1)` is finite | — | `stmt_allC_finite` | `ISP.allC_finite` | `ISP/AllCMain.lean` | v4: Theorem 10.1 (Theorem C) |
| The same, if `δ⁻¹(1)` has the order type `ω` | — | `stmt_allC_omega` | `ISP.allC_omega` | `ISP/AllCMain.lean` | v4: Theorem 10.1 (Theorem C) |
| The same, if `δ⁻¹(1)` has the order type `ω^op` | — | `stmt_allC_omegaOp` | `ISP.allC_omegaOp` | `ISP/AllCMain.lean` | v4: Theorem 10.1 (Theorem C) |
| The case `δ ≡ ∞`: every nonempty countable poset is realized with infinite-dimensional `H_p` (also contained in a theorem of Yuan and Ren) | — | `stmt_allC_top` | `ISP.allC_top` | `ISP/AllCMain.lean` | v4: Theorem 10.1 (Theorem C) |
| Theorem 10.1 in full, if every countable chain has a run block | — | `stmt_allC_of_runBlock` | `ISP.allC_of_runBlock` | `ISP/AllCMain.lean` | v4: Theorem 10.1 (Theorem C) |
| Finite chains have run blocks | — | `stmt_runBlock_finite` | `ISP.AllC.runBlock_finite` | `ISP/AllCRunB.lean` | v4: after Lemma 10.2 |
| `ω` has a run block (Donoghue) | — | `stmt_runBlock_omega` | `ISP.AllC.runBlock_omega` | `ISP/AllCRunB.lean` | v4: after Lemma 10.2 |
| The dual of a countable chain with a run block has a run block | — | `stmt_runBlock_dual` | `ISP.AllC.runBlock_dual` | `ISP/AllCRunB.lean` | v4: after Lemma 10.2 |
| Every countable chain has a run block | — | `stmt_runBlock_every` | `ISP.runBlock_every` | `ISP/SpecRunElem.lean`, `RunElemA.lean`, `RunElemB.lean`, `RunElemMain.lean` | v4: used for Theorem 10.1 |
| The same with a compact quasinilpotent operator with positive entries above the diagonal | — | `stmt_runBlock_strong` | `ISP.runBlock_strong` | `ISP/SpecRunElem.lean`, `RunElemA.lean`, `RunElemB.lean`, `RunElemMain.lean` | v4: used for Theorem 10.1 |
| Every countably infinite chain is realized by a compact quasinilpotent operator on `ℓ²` with one-dimensional `H_p` | — | `stmt_chain_one_compact_all` | `ISP.chain_one_compact_all` | `ISP/RunElemMain.lean` | v4: introduction, Section 10 |
| **Lemma 10.2** of version 4, without a premise | — | `stmt_lem_runblock_all` | `ISP.lem_runblock_all` | `ISP/SpecRunSin.lean`, `RunSinA.lean`, `RunSinB.lean`, `RunSinMain.lean` | v4: Lemma 10.2 |
| The unicellularity of `𝒱` for all countable chains contains the one for well-ordered chains | — | `stmt_AB25_unicellular_chain → stmt_AB25_unicellular` | `ISP.AB25_chain_imp` | `ISP/SpecRunAll.lean`, `RunAllOp.lean`, `RunAllMain.lean` | v4: proof of Lemma 10.2 |
| Lemma 10.2, relative to the unicellularity of `𝒱`, as in the paper | — | `stmt_lem_runblock_chain` | `ISP.lem_runblock_chain` | `ISP/SpecRunAll.lean`, `RunAllOp.lean`, `RunAllMain.lean` | v4: Lemma 10.2 |
| Every countable chain has a run block, relative to the unicellularity of `𝒱` | — | `stmt_runBlock_chain` | `ISP.runBlock_chain_all` | `ISP/SpecRunAll.lean`, `RunAllOp.lean`, `RunAllMain.lean` | v4: Lemma 10.2 |
| Theorem 10.1 in full, relative to the unicellularity of `𝒱` | — | `stmt_allC_of_AB25` | `ISP.allC_of_AB25` | `ISP/SpecRunAll.lean`, `RunAllOp.lean`, `RunAllMain.lean` | v4: Theorem 10.1 (Theorem C) |
| Countably infinite chains with one-dimensional gaps, compact operator, relative to the unicellularity of `𝒱` | — | `stmt_chain_one_compact` | `ISP.chain_one_compact` | `ISP/SpecRunAll.lean`, `RunAllOp.lean`, `RunAllMain.lean` | v4: introduction, Section 10 |
| The same without compactness | — | `stmt_chain_one_of_AB25` | `ISP.chain_one_of_AB25` | `ISP/SpecRunAll.lean`, `RunAllOp.lean`, `RunAllMain.lean` | v4: introduction, Section 10 |
| Countable well-ordered chains have run blocks, relative to `stmt_AB25_unicellular` | — | `stmt_runBlock_wellOrdered` | `ISP.runBlock_wellOrdered` | `ISP/AllCMain.lean` | v4: Lemma 10.2 |
| Theorem 10.1, if `δ⁻¹(1)` or its dual is well-ordered, relative to `stmt_AB25_unicellular` | — | `stmt_allC_wellOrdered` | `ISP.allC_wellOrdered` | `ISP/AllCMain.lean` | v4: Theorem 10.1 (Theorem C) |
| Lemma 7.1, first sentence: a transitive operator `B` on `ℓ²` with `‖B^i‖ ≤ ρ_i` | — | `stmt_decay_exists` | `ISP.decay_exists` | `ISP/SpecSmall4.lean`, `Small4A.lean`, `Small4B.lean` | v4: Lemma 7.1 |
| Theorem 7.7 as an existence statement | — | `stmt_hetero_exists` | `ISP.hetero_exists` | `ISP/SpecSmall4.lean`, `Small4A.lean`, `Small4B.lean` | v4: Theorem 7.7 |
| The example after Proposition 8.5, first half: `2²` with `δ = (1, 1, 1, ∞)` is excluded | — | `stmt_ex_nonqn_square` | `ISP.ex_nonqn_square` | `ISP/SpecSmall4.lean`, `Small4A.lean`, `Small4B.lean` | v4: after Proposition 8.5 |
| The example after Proposition 8.5, second half: `V` satisfies the condition of (i) and not that of (ii) | — | `stmt_ex_nonqn_V` | `ISP.ex_nonqn_V` | `ISP/SpecSmall4.lean`, `Small4A.lean`, `Small4B.lean` | v4: after Proposition 8.5 |
| There is an operator `A` on `ℓ²` as in the next two rows | — | `stmt_kbase_exists` | `ISP.kbase_exists` | `ISP/SpecSmall4.lean`, `Small4A.lean`, `Small4B.lean` | v4: Section 9 |
| Lemma 9.7(a), second sentence, the example: `c_1A ⊕ ⋯ ⊕ c_nA` is quasinilpotent, has the lattice `2ⁿ` with infinite-dimensional gaps, and is in general position | — | `stmt_genpos_sum` | `ISP.genpos_sum` | `ISP/SpecSmall4.lean`, `Small4A.lean`, `Small4B.lean` | v4: Lemma 9.7(a) |
| Closing paragraph of Section 9: the assignments of Corollary 9.2(a), of the first one in (b), and of Examples 9.3 and 9.4 are attained by restrictions of `A ⊕ 2A` and `A ⊕ 2A ⊕ 3A` | — | `stmt_restriction_real` | `ISP.restriction_real` | `ISP/SpecSmall4.lean`, `Small4A.lean`, `Small4B.lean` | v4: end of Section 9 |
| Subsection 9.2: every cover of a twisted doubling that is not a new one lies over a cover of `M` | — | `stmt_doub_cover` | `ISP.doub_cover` | `ISP/SpecSmall4.lean`, `Small4A.lean`, `Small4B.lean` | v4: Subsection 9.2 |
| The same for `L(M; k, κ)` | — | `stmt_gap_cover` | `ISP.gap_cover` | `ISP/SpecSmall4.lean`, `Small4A.lean`, `Small4B.lean` | v4: Subsection 9.2 |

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
- In §3 (`ISP/Spec9.lean`), a WOT cluster point is a `MapClusterPt` in `H →WOT[ℂ] H`; "`A` is a norm limit of
  nilpotent operators" is: for every `ε > 0` some `N` with `N^k = 0` has `‖A − N‖ < ε`.
- For the construction of [10] (`ISP/Spec10.lean`): `d_n = D_1 ⋯ D_n` is `blockDim D n` and `K_n` is
  `EuclideanSpace ℂ (Fin d_n)`; `K_{n+1} = K_n^{D_{n+1}}` is a linear isometry onto `PiLp 2 (Fin D_{n+1} → K_n)`
  (part of the data); `xOp n`, `yOp n`, `slotProj n k` and `zOp n` act on `K_{n+1}` and are the paper's `x`,
  `y_{n+1}`, the slot projections and `Z_{n+1}`; the embedding `b ↦ ([b]_0 + [b]_{D_{n+1}−1})/√2` is
  `embedBlk n`; `K_1 ⊂ K_2 ⊂ ⋯ ⊂ ℓ²` is a compatible family of linear isometries `J n`, and `B ↦ B̂` a family of
  isometric unital algebra homomorphisms `hat n` extending `B`. `IsA5Construction` assumes what §3 uses:
  `D_n ≥ 3`, `T_n^{d_n} = 0` and `T_n^k ≠ 0` for `k < d_n`, (P1)–(P3) at the levels `n ≥ 2`, (P4) for `n ≥ 1`,
  and (S), stated for every `1 ≤ k < d_{n−1}` in place of `κ_{n−1}`; the conditions on the multipliers `u_j`
  and `T_0 = 0` are not needed, and `Z² = x²(E_+ + E_−)`, `‖x‖ ≤ 1` and the isometry of the embedding follow
  from the definitions. (Q) is `SatisfiesQ`. The exponents of Lemma 3.1 are `mSeq` (`m_1 = 2`,
  `m_{n+1} = m_n − 2 + 2 d_n`).
- In the last sentence of Theorem 6.7 (`ISP/Spec11.lean`), `X` is similar to `Y` if `S X = Y S` for a continuous
  linear equivalence `S` (`IsSimilar`); the restriction to the invariant `𝒜`, `𝒞` is the compression; the
  orthogonal projections onto the five subspaces are instance arguments (as in Lemma 2.1(b)); "similar to `0`" on
  `ℬ ⊖ 𝒜` is stated as: the compression is `0`.
- In Proposition 5.6 (`ISP/Spec12.lean`), `M ∩ K₁`, `M ∩ K₂` are `interFst M`, `interSnd M`; `P₁ ⊔ C_n` is the
  disjoint union `Q ⊕ Fin n` (Mathlib's order on `Sum`), with summands `sumFam` (`K_q ⊕ 0` and `0 ⊕ (ℓ² ⊗ ℂ e_k)`,
  `coordSub`); the bound of Lemma 5.5 is assumed with `∑_{0 ≤ s ≤ N}` in place of `max_{0 ≤ s ≤ N}` (a weaker
  hypothesis, equivalent up to the constant).
- In §5.3 (`ISP/Spec13.lean`), a triple `(P, T, c_*)` with its decomposition is a `KTriple` (a finite poset, a
  Hilbert space in `Type`, the subspaces `K_p`, the operator, `c_*`, and a mark `chain` for the points of the chains
  of (K2), (K4)); the class `𝒦` is the inductive predicate `InK A` (the smallest class containing the triples of
  (K1), (K2) and closed under (K3), (K4)); `IsKBase A` lists the properties of `A` used in §5 (where `A` is built
  under (S) and (Q)); `KProps` and `KGood` collect the conclusions of Lemma 5.5 and Theorem 5.7 (the bound with `∑`
  in place of `max`, equivalent since the constant is existential).
- In Example 5.8 (`ISP/Spec14.lean`), "`𝒪(P)` is attainable on `ℓ²` with given gap dimensions" is
  `AttainsWithGaps`: some operator on a separable infinite-dimensional Hilbert space realizes `P` through subspaces
  of these dimensions (bundled as a `KTriple`, with an order isomorphism to `P`); in (i), `V` is
  `WithBot (Unit ⊕ Unit)` and its dual `WithTop (Unit ⊕ Unit)`; in (iii), the chain is `Fin (r + n + s)`.
- In Proposition 5.1 for the construction (`ISP/Spec15.lean`), the gaps of `a`, `b`, `c` are `ℂ_a`,
  `(ℂ_a ⊕ ℂ_b) ⊖ ℂ_a` and `(ℂ_a ⊕ ℓ²) ⊖ ℂ_a`; in Theorem 6.7 for the construction, `x₁` and `U` are any as in
  Lemma 6.3. In Corollary 3.2 and Proposition 5.6 for the construction (`ISP/Spec17.lean`), the exponents of
  Lemma 3.1 are `mSeq c.D (n + 1)` and `(P₁, T₁, c_*)` ranges over `InK c.A`.
- In §7 and Theorem 8.4 (Theorem D) (`ISP/Spec16.lean`): `HasP7` records the three consequences of (P7) used by Lemma
  7.2 (last slot in `ran T_{n+1}`, `slot0 (ran T_n) ⊆ ran T_{n+1}`, and `slot0 (K_n) ⊄ ran T_{n+1}`); `SatisfiesSu`
  encodes `(S_u)` and `DecayParams` the parameter bounds of the proof of Lemma 7.1; `stmt_A5_exists` packages the
  paper's input from [10] via (P5)–(P7) as a single statement, which is proved as `ISP.A5_exists` (comments in some
  earlier files still call it and `stmt_A5_dual_exists` premises; §4 compares it with a public Lean development of the
  construction of [10]). `TVProps` and `TVBase` collect the properties of `B'` and `u` used by §8.2 (Lemma 7.3(a) at
  finite stages `k ≥ n`, Lemma 7.3(b) eventually with `+ e`, which passes to `4 · 2^{−n}` in the limit), and
  `stmt_tv_supply` is Lemma 7.1 in general form. `DistSp κ = PiLp 2 (fun p => BlockSp (κ p))` is the block space (`ℂ`
  for `false`, `ℓ²` for `true`), `DistData.op` is the cover-coupled block operator `T`, and `DistData.Good` encodes the
  linear extension, chain condition, couplings, decay (2) and sequence bounds (3). `stmt_thmDist` states Theorem D as an
  equivalence whose forward direction matches `stmt_thmD_nec` (`ISP/Spec7.lean`) verbatim.
- In §9 of version 3 (`ISP/Spec18.lean`): finite lattices are `(L : Type)` with `[Lattice L] [BoundedOrder L]
  [Fintype L]`; cover assignments are `δ : L → L → Bool` (`true` for `1`-covers, `false` for `∞`-covers);
  `IsAdmissible` encodes (A1)–(A4) (matching Corollary 8.2(a) and Theorem 8.1(a),(b) for quasinilpotent operators;
  (A1), (A3) and (A4) are (A1), (A2) and (A3) of version 4, whose three-condition form is `IsAdmissible3`, see below);
  `M[C; R]` has carrier `DoubCarrier M C = {p : M × Bool // p.1 ∈ C ∨ p.2 = false}` with order `twistLE R` (Day's
  doubling `M[C]` is `R = fun _ _ => False`), and `IsTwistedLat` packages its lattice structure and the lattice
  homomorphism `doubProj`; `IsDoubGen` is the inductive predicate of assignments obtained up to `AdmLatIso` from
  `(L, ∞)` (`|L| ≥ 2`) by convex doublings satisfying (D1)–(D3); upper/lower semimodularity are the Birkhoff cover
  conditions (equivalent to standard semimodularity on finite lattices).
- In Theorem 7.5 (v3: 7.7) and Proposition 8.5 (`ISP/Spec19.lean`): `‖B^i‖ ≤ ρ_i` is stated as the equivalent
  universal inequalities without finite-maximum boilerplate (`stmt_thm_hetero_construction` assumes `(S_u)` without
  `(Q)`, as in the paper); `opL7 A ψ` acts on `H ⊕ ℂ ⊕ H = WithLp 2 (WithLp 2 (H × ℂ) × H)`, and `IsL7Lat` states
  the exact lattice relations and all nine covering pairs and gap dimensions of `L_7`.
- In §7.3 of version 3 (`ISP/Spec20.lean`): `HasP7Jordan` packages the Jordan-chain basis relations of (P7)
  (`g_{i, j} = x^i y_{n+1}^j [e_n]_0`, `T_{n+1} g_{i, j} = g_{i+1, j}`, `T_{n+1} g_{d_n-1, j} = ε_{n+1} g_{0, j+1}`,
  `T_{n+1} g_{d_n-1, D_{n+1}-1} = 0`, with `T_0 = 0`, `τ_{n+1} ≠ 0`, `ε_1 ≠ 0`); `kerVec c n` is the canonical
  unit vector `k_n` (`k_0 = 1`, `k_{n+1} = [k_n]_{D_{n+1}-1}`); `dualTestSet c v k t` encodes the defining
  equations of `φ_n^{(t)}` (`T_n^{m_n} φ = 0` and `⟨T_n^{*j} v^{(n)}, φ⟩ = δ_{j, m_n - t} ‖T_n^{m_n}‖`); and
  `SatisfiesSuStar c v` encodes `(S^*_v)`.
- In Donoghue's theorem and §10 of version 3 (`ISP/Spec21.lean`): `bShift w` is the weighted backward shift
  `(bShift w x) n = w n * x (n + 1)` on `ℓ²` and `initSpan k = {x : ℓ² | ∀ n ≥ k, x n = 0}`. For a countable
  poset `P` (`[PartialOrder P] [Countable P]`) with finite principal ideals (`∀ p, Set.Finite {q | q ≤ p}`),
  `RealizesCountable T K` asks for nonzero closed pairwise orthogonal subspaces `K : P → Submodule ℂ H` with
  dense linear span such that `Lat T = {closedSumSub K S : IsLowerSet S}` (`stmt_realizesCountable_downsetIso`
  shows this gives `IsDownsetIso T (closedSumSub K)` with covering gap `K p`). For countably infinite `P`,
  enumerating `P` as a linear extension puts the partial order `ord` on `ℕ` with `ord.lt i j → i < j`; the
  ambient space is `CountSp κ := lp (blk κ) 2`, and `CountData` packages the block operators, weights `w k j`,
  couplings, and decay sequences `ζ` (with `K = 4` in `CountData.Good`; finite `P` is reduced to Theorem 8.4).
- In §11 of version 3 (`ISP/Spec22.lean`): a well-founded poset is `WellFounded ((· < ·) : P → P → Prop)`, and a poset
  in which every nonempty subset has a maximal element (co-well-founded) is `WellFounded ((· > ·))`. `ChainTypeLt P S
  (Ordinal.omega0 * 2)` encodes that `S` is a chain of order type `< ω · 2` (equivalent on a well-founded `P` to `S`
  finite or order-isomorphic to `ω + k` for some `k : ℕ`). Corollary 11.2 uses `WithTop ℕ` for the poset `ω + 1` (whose
  down-set lattice is `ω + 2`). `DualTVProps`, `TVDualBase`, `stmt_tv_dual_supply` and `stmt_A5_dual_exists` package
  blocks built under both `(S_u)` and `(S^*_v)` along a common exponent sequence `m`. For countably infinite `P`, fixing
  `P ≃ ℕ` puts the potential at `π(p) = p + 1` on `CountSp κ = lp (blk κ) 2`, with a well-order `wo : LinearOrder ℕ`
  extending `ord`; `WFBaseData.op` adds the diagonal to the absolutely operator-norm-convergent `ℕ × ℕ` coupling sum,
  and `WFBaseData.GoodBase` encodes `(eq:wf1)`–`(eq:wf2)` (`K = 4`) uniformly across all three cases of §11.
  `stmt_runblock` encodes Lemma 11.8 `(W1)–(W3)` on `ℓ²(α) = lp (fun _ : α => ℂ) 2` for every nonempty countable
  well-ordered `(α, <)` (its interval-compression lattice property follows directly from `(W2)`;
  `stmt_lem_runblock_decay` contains it).
- In §11.1 of version 3 (`ISP/Spec23.lean`): for positive summable masses `m : α → ℝ` with total mass `L = ∑' γ, m γ`,
  `cumMass m γ = ∑'_{a < γ} m a`, `singInterval m γ = (c(γ), c(γ) + m γ)`, `runTheta m` is `runH m / (4 (L + 1))`
  (constant value `runThetaVal m γ` on `I_γ`), `runMeas L` is Lebesgue measure restricted to `(0, L + 1)`, and
  `runKSpace m` is the subspace `𝒦` of `L²(0, L + 1)` of functions constant a.e. on each `I_γ`. `IsVolterraOp m V`
  characterizes `(𝒱 u)(t) = -∫_0^t sin(θ(t) - θ(r)) u(r) dr` on `𝒦`, and `stmt_AB25_unicellular` states that `Lat 𝒱` is
  a chain. The paper derives this from results of Aleman and Bergman and the Krein–de Branges formula (first part of the
  proof of Lemma 11.8 of version 3, and of Lemma 10.2 of version 4); it is not a theorem as printed there. It is not
  proved here, and no result depends on it.
- In the three inline examples formalized here (`ISP/SpecEx.lean`): `A ⊕ cA` is `blockOp A 0 ((c : ℂ) • A)` on `H ⊕ H`
  and `L₁ ⊕ L₂` is `prodSub L₁ L₂`; `diag(α, β) ⊕ A` is `diagSumOp α β A = blockOp (α • 1) 0 (blockOp (β • 1) 0 A)` on
  `ℂ ⊕ (ℂ ⊕ H)`, the three-element antichain is `Unit ⊕ (Unit ⊕ Unit)` with the disjoint-sum order, and its summands `ℂ
  ⊕ 0 ⊕ 0`, `0 ⊕ ℂ ⊕ 0`, `0 ⊕ 0 ⊕ H` are `antichainFam` (built with `sumFam`). In Example 5.8 (iv), `1 ⊕ ({p} ⊔ C_n) ⊕
  1` is `WithTop (WithBot (Unit ⊕ Fin n))` and `(1 ⊕ (P₁ ⊔ C_n)) ⊔ C_{n'}` is `WithBot (P₁ ⊕ Fin n) ⊕ Fin n'` for `(P₁,
  T₁, c_*) ∈ 𝒦` (`InK A t`, `P₁ = t.P`); attainability is `AttainsWithGaps` with the gap dimensions of Theorem 5.7
  (`iterBigA`, `iterBigB`: infinite-dimensional exactly at the points of `C_n`, `C_{n'}` and at the chain points of
  `P₁`). Each example is stated in a general form (for `IsKBase` operators on a separable space; for the antichain, for
  transitive quasinilpotent operators on an infinite-dimensional space) and for the operator of the construction.
- In the inline example of §9 of version 3 and Example 9.6 (`ISP/SpecEx9.lean`): `2²` is `Fin 2 → Bool`; `N₅` and
  `L₇` are the types `N5` and `L7`, given by order tables and join and meet tables (the lattice axioms are checked by
  `decide`); `n5Assign` and `l7Assign` are the assignments of Theorem B and of Proposition 8.5; for a finite poset
  `Q` with labels `κ`, `labelAssign κ` gives the cover `S ⋖ S ∪ {p}` of `𝒪(Q)` the label of `p`, and `1 ⊕ Q`, `Q ⊕ 1`
  are `WithBot Q`, `WithTop Q`, with the new point labelled `1` (`botLabel`, `topLabel`) as for the operators of
  Proposition 5.2. Each doubling is stated for every lattice structure on `DoubCarrier` realizing Day's doubling, as
  in `IsDoubGen`. A lattice congruence (`IsLatCong`) is an equivalence relation compatible with `⊔` and `⊓`; join- and
  meet-irreducibility are Mathlib's `SupIrred` and `InfIrred`; "obtained from the one-element lattice by doubling
  convex sets" (`IsDoubFromOne`, on bundled finite lattices `FinLat`) is the inductive predicate of Day's
  characterization of congruence-normal lattices, which the paper cites.
- In Section 9 of version 4 (`ISP/SpecGap.lean`, `ISP/SpecGapEx.lean`): a gap datum is a bundled finite lattice `M` with
  `k : M → ℕ` and `κ : M → M → ℕ` (`GapDatum`) satisfying `IsGapDatum` (`|M| ≥ 2`, `κ(m, m) = 0`, and the display (4),
  its first line for `m < m'` and its second for `m < m' < m''`; the values `κ(m, m')` with `m ≰ m'` are not used).
  `L(M; k, κ)` is `GapLat D = {(m, i) : i ≤ k(m)}` with the order `gapLE` and the assignment `gapAssign` (`1` exactly on
  the covers inside a fibre, which are the vertical covers); as in §9 of version 3, statements are made for every
  lattice structure with this order (`IsGapLat`), and `stmt_gap_lattice` says that one exists. The modules are encoded
  by their dimensions, not as `ℂ[z]`-modules: the uniserial module `ℂ[z]/(z^k)` is encoded by `k`, its submodules by
  their dimensions `0, …, k` (the `d`-dimensional one is `(z^{k − d})`), and the map `F(m → m')`, multiplication by
  `z^{e(m, m')}`, by `e(m, m')` (`gapE`); `gapImgDim` is the dimension of the image of a submodule, and `L(F)` is the
  set of pairs `(m, dim U)`, since the submodules of a uniserial module form a chain. Admissibility as defined in
  version 4, by the three conditions (A1)–(A3), is `IsAdmissible3`. In the four conditions `IsAdmissible` of §9 of
  version 3 (`ISP/Spec18.lean`), (A1) is (A1) of version 4, (A3) and (A4) are (A2) and (A3) of version 4, and (A2), that
  if one maximal chain of `[a, b]` consists of `1`-covers then all do, follows from the others (`stmt_adm_iff_three`).
  The congruence generated by the `1`-covers is the equivalence relation `oneCovRel δ` they generate, which
  `stmt_gap_ii_iii` shows to be a lattice congruence, and "`M` is the quotient of `L` by it" is the statement that its
  classes are the fibres of `L ≃o GapLat D → M`. "The congruence generated by `(a, b)` relates `x` and `y`" is `CongGen
  a b x y`. Twisted doublings and gap data with `k ≤ 1` are related through the bijection `toGap : DoubCarrier M C →
  GapLat D`, and (R1)–(R3) of version 3 (`TwistCond`), which version 4 does not name, are part of `stmt_gap_doubling`:
  for `M` with at least two elements, the pairs `(C, R)` satisfying (R1)–(R3) are exactly those that come from gap data
  with `k ≤ 1` (on a one-element `M`, `({⊥}, ∅)` satisfies (R1)–(R3), but there is no gap datum), and the direction from
  gap data is the one stated in `stmt_gap_doubling`. Iterated Day's doublings of convex sets (`IsDayDoubIter`) and
  iterated twisted doublings with (R1)–(R3) (`IsTwistDoubIter`) start from any finite lattice with the constant
  assignment `∞`, including the one-element lattice, and impose no further condition on the steps (no (D1)–(D3) and no
  admissibility); so the statements that the assignments of Examples 9.3 and 9.4 are not of this form are slightly
  stronger than the paper's.
- In the closing paragraph of Section 9 of version 4 (`ISP/SpecGapChain.lean`): the labels are `lab : P → Bool` (`true`
  for `1`), `Ξ = {lab = true}`, the gap assignment of `𝒪(P)` is `labelAssign lab` (`ISP/SpecEx9.lean`), `P ∖ Ξ` is the
  subtype `{p // lab p = false}`, `α(m)` (`chainAlpha lab m`) is the number of elements of `Ξ` below some element of
  `m`, and `Ξ_j` (`chainInit lab j`) is the set of the `ξ ∈ Ξ` with fewer than `j` elements of `Ξ` below them (the `j`
  smallest elements of `Ξ`). The statement asserts the existence of `k`; the proof takes for `α(m) + k(m)` the number of
  `ξ ∈ Ξ` all of whose lower bounds in `P ∖ Ξ` lie in `m`. As for the other gap data, the isomorphism is stated for
  every lattice structure on `GapLat D` with the order `gapLE`.
- In the general-position part of Section 9 of version 4 (`ISP/SpecGenPos.lean`): `M` is a finite bounded lattice and
  `m ↦ H_m` a family of closed subspaces; `GPBase T Hm` states, for a bounded `T`, that it is an order isomorphism of
  `M` onto `Lat T` (`M ≃o ↥(Lat T)`), that every gap of `Lat T` is infinite-dimensional and that `⊥ ≠ ⊤` in `M`.
  `GPSetting` adds quasinilpotence; it records the standing hypotheses of §9.4 apart from the separability of the
  space, which the proofs do not use. The display (5) and Lemmas 9.5 and 9.6 are stated under `GPBase`, since their
  proofs do not use quasinilpotence; Lemma 9.7(a) assumes the realization of `P` (`Realizes`, as in §5),
  quasinilpotence and infinite-dimensional gaps. General position is `InGenPos` (`H_c ⊄ T H + H_d` for `c ≰ d`),
  `T H + H_d` is `range T ⊔ H_d`, `P_c a ∈ ran T_c^*` is stated as "some `g ∈ H_c` has `T^* g − a ∈ H_c^⊥`" (as in
  `ISP/Spec3.lean`), and "`W` has infinite codimension in `K`" (`InfCodimIn W K`) is that `K ⊄ W + G` for every
  finite-dimensional `G`. The operator `Z : H_c → H_d^⊥` of Lemma 9.5 is a bounded operator on `H` with values in
  `H_d^⊥`, and the constant `C` is stated through `|⟨x, y⟩| ≤ C ‖x‖ ‖T^* y‖` for `x ∈ H_c` and `y ∈ H_d^⊥`. The
  consequences of (5) that `T` and `T_m^*` are injective (the "in particular" after (5)) are auxiliary lemmas toward
  Theorem 9.8 in `ISP/GenPosG.lean` (`GenPos.hm_bot`, `GenPos.injective_T`, `GenPos.adjoint_restrict_injective`,
  `GenPos.compression_adjoint_injective`), not paper statements: they have no `stmt_` statement, no row in the table
  of §2 and no line in `audit/AxiomsISP.lean`.
- In the strong limit of Theorem 9.8 (`ISP/SpecStrongLim.lean`): `(·)⁻¹` is `Ring.inverse`, which is `0` at
  non-units, and `strongLimG Λ t = Ring.inverse (Λ^*Λ + t⁻¹) Λ^*Λ`; the statement also asserts that `Λ^*Λ + t⁻¹` is a
  unit (`IsUnit`) for `t > 0`, so that for `t > 0` this is the paper's `G_t` and the value `0` does not occur. The
  projection is `(ker Λ)ᗮ.starProjection`, and "strongly as `t → ∞`" is pointwise convergence along `Filter.atTop` on
  `ℝ`.
- In Proposition 8.5 of version 4 (`ISP/SpecNonQn.lean`, `ISP/SpecNonQn2.lean`): gap dimensions take values in `ℕ∞` with
  `δ p ∈ {1, ⊤}`; "a lattice isomorphism of `𝒪(P)` onto `Lat T` with gap dimensions `δ`" is `IsDownsetIso T M` with
  `HasDim` of the gap of every cover `S ⋖ S ∪ {p}` (`AttainsGapsL2`), as in `stmt_thmDist` but without quasinilpotence,
  and "realizing `P` with `dim H_p = δ(p)`" is `Realizes T K` with `HasDim (K p) (δ p)` (`RealizesGapsL2`); the
  operators are not required to be quasinilpotent. The two notions of component are kept apart. In (i), the
  cover-connected components of `δ⁻¹(1)` are the classes of the equivalence relation generated by `OneCovAdj δ` (`x, y ∈
  δ⁻¹(1)` with `x ⋖ y` or `y ⋖ x`), and "every component is a chain" says that any two elements related by it are
  comparable. In (ii), the connected components of `P` are the classes of the equivalence relation generated by `≤`, and
  "`δ⁻¹(1) ∩ K` is a chain for every component `K`" says that any two elements of `δ⁻¹(1)` related by it are comparable.
  In (iii), `V` is the type `Vee` with elements `a`, `p`, `q` and `a ≤ x` for all `x`, `V^op` is `Veeᵒᵈ`, and "at least
  two points in the spectrum" is `TransTwoSpec`. Part (ii) is `stmt_prop_nonqn_suff`; its proof uses the last sentence
  of Theorem 8.4 (an orthogonal decomposition with prescribed dimensions), which `ISP.genpos_exists` does not give and
  which comes from `ISP.A5_exists`.
- In Theorem 9.8 for the functor of a gap datum with `k(0) = 0`, Theorem 9.1 (iii) ⇒ (i) and their applications
  (`ISP/SpecFunctor.lean`, `ISP/SpecFunctorPres.lean`, `ISP/SpecGenPosDist.lean`, `ISP/SpecGapReal.lean`,
  `ISP/SpecGapReal2.lean`): the functor `F` of a gap datum is not encoded separately; `L(F)` is replaced by `L(M; k, κ)`
  (`GapLat D` with the order `gapLE D`) through `(m, U) ↦ (m, dim U)` of `stmt_gap_functor`, "`F(0) = 0`" is `D.k ⊥ =
  0`, and "`z^r F(m) = 0` for all `m`" is `D.k m ≤ r`. "A Hilbert space `𝓡 ⊆ H`, continuously included, with `T 𝓡 ⊆ 𝓡`"
  is a Hilbert space `R` with a bounded injective `X : R → H` (the inclusion) and a bounded `S : R → R` with `X S = T X`
  (so `S = T|_𝓡`); "`T^r H ⊆ 𝓡`" is `ran T^r ⊆ ran X`; `𝒴_m = 𝓡 ∩ H_m` is `funY X H_m = X⁻¹(H_m)`, and `𝒳_m` is `funX X
  T r H_m`, the closure in `R` of `X⁻¹(T^r H_m)`. The theorem assumes `GPBase T Hm` and `InGenPos T Hm` on a separable
  `H` and states the quasinilpotence of `T|_𝓡` as "if `T` is quasinilpotent, so is `T|_𝓡`"; quasinilpotence of `T` is
  used in the proof only for this clause, and the paper's statement follows at once. "`Lat(T|_𝓡) ≅ L(M; k, κ)`" is a
  bijection `φ : Lat S ≃ GapLat D` with `L ≤ L' ↔ gapLE D (φ L) (φ L')`; the `𝓛` with `φ 𝓛 = (m, i)` lies between `𝒳_m`
  and `𝒴_m`, and `𝓛 ⊖ 𝒳_m` has dimension `i`; for a covering pair `𝓛 ⋖ 𝓛'` of `Lat S`, `𝓛' ⊖ 𝓛` has dimension `1` if `φ
  𝓛` and `φ 𝓛'` have the same first coordinate and `∞` otherwise. In Step 1, `r = n + 1` and `V` is `EuclideanSpace ℂ
  (Fin p × Fin (n + 1))` with the action `zop` of `z`; `Functor.stmt_gap_presentation` gives generators `c_i ≠ 0` and
  `z`-invariant `N_m ⊆ V_m`, increasing in `m`, whose pairs `(m, W)` (`W` `z`-invariant, `N_m ⊆ W ⊆ V_m`; `PresLat`,
  `presLE`) form a lattice isomorphic to `L(M; k, κ)` by `(m, W) ↦ (m, dim W − dim N_m)`. In Theorem 9.1 (i)
  (`GapRealizable`), "a lattice isomorphism of `L` onto `Lat T` that carries `δ` to the gap dimensions" is an order
  isomorphism `e : L ≃o Lat T` such that for every cover `a ⋖ b` of `L`, `e b ⊖ e a` has dimension `1` if `δ a b = true`
  and `∞` otherwise. Theorem 9.1 (i) ⇒ (ii) (`ISP/SpecGapNec.lean`) is `GapRealizable L δ → IsAdmissible3 L δ` for every
  finite bounded lattice `L` in `Type`, without premises; `thm_gap_i_ii_four` gives the four-condition form
  `IsAdmissible` through `stmt_adm_iff_three`. `stmt_genpos_exists` asserts, for every finite bounded lattice `M` with
  `⊥ ≠ ⊤`, a quasinilpotent `T` on `ℓ²` and `m ↦ H_m` with `GPSetting T Hm` and `InGenPos T Hm`. Theorem 9.1 (iii) ⇒ (i)
  is stated as `stmt_genpos_exists → stmt_thm_gap_iii_i`, and for distributive `M` as `stmt_A5_exists →
  stmt_thm_gap_iii_i_dist`, in which the gap data are restricted to those with `M ≃o LowerSet P` for a finite poset `P`
  (the finite distributive lattices, by Birkhoff's theorem); likewise the second sentence of Lemma 9.7(a) is
  `stmt_A5_exists → stmt_genpos_exists_dist`, the restriction of `stmt_genpos_exists` to such `M`. The premise
  `stmt_genpos_exists` is proved in `ISP/GenPosExists.lean` (comments in some earlier files still call it a premise or
  an input); the forms without premises are the theorems `…_all`, `thmB_v4` and `genpos_exists_dist` of
  `ISP/GenPosCor.lean` and `ISP/GenPosUse.lean`. The realizations with premises are `stmt_A5_exists → GapRealizable L δ`
  for lattices and assignments of `ISP/SpecGapEx.lean`: `N5` with `n5Assign`, `Lat6` with `lat6Both`, and `GapLat
  gapH2`, `GapLat gap16` with `gapAssign`, for every lattice structure with the order `gapLE`; and, in
  `ISP/SpecGapReal2.lean`, `stmt_genpos_exists → GapRealizable L δ` for `Lat6` with `lat6One` (the elements `a0, a1, b0,
  b1` of `Lat6` are the paper's `a, b, c, d`, so `lat6One` makes `d ⊖ c` one-dimensional) and for `M3x` with `m3xAssign`
  (the doubled atom is `p₀ < p₁`).
- In Theorem B of version 4 (`ISP/SpecThmFin.lean`), `stmt_thmFin` is `stmt_genpos_exists → …`: the equivalence of
  `GapRealizable L δ` and `IsAdmissible3 L δ` for every finite lattice `L` in `Type` and every `δ`. In
  `ISP/SpecThmDistInf.lean`, `stmt_thmDist_inf` is `stmt_thmDist_suff` for the constant assignment `δ ≡ ∞`, and
  `stmt_thmDist_of_inf` is `stmt_thmDist_inf → stmt_thmDist`; it does not include the last sentence of Theorem 8.4 (a
  realization with `dim ℋ_p = δ(p)`), which the last paragraph of Section 9 does not deduce.
- In `ISP/A5Use.lean`, `stmt_thm_wfiff_realizes` is `stmt_thm_wfiff` with a realization (`RealizesCountable T K` and
  `HasDim (K p) (δ p)`) in place of the lattice isomorphism (`IsDownsetIso`). In `ISP/A5Use2.lean`, `stmt_operator` has
  one `A` in front of all its clauses; they are the conclusions of the statements `stmt_…_construction`, with `A` for
  the operator of the data. In the clause on Theorem B of versions 1–3 (the pentagon), `x₁` and `U` exist; they are not
  arbitrary. In the clause on Theorem 7.7 (7.5 in version 2) the vector `u` exists, and the bounds for the powers of `B`
  are hypotheses.
- In the results without premises (`ISP/GenPosCor.lean`, `ISP/GenPosUse.lean`): the statements that are not a `stmt_X`
  are written in the theorems themselves. `thmB_v4` is `GapRealizable L δ ↔ IsAdmissible3 L δ`; `ex_H2_all` and
  `ex_sixteen_all` hold for every lattice structure on `GapLat gapH2` and `GapLat gap16` with the order `gapLE`. In
  `finite_lattice_realized` the isomorphism is `e : L ≃o ↥(Lat T)`, and `e b ⊖ e a` is infinite-dimensional for every
  cover `a ⋖ b`. `exists_transitive_quasinilpotent` does not use definitions of this record: `T` is a bounded linear
  operator on `lp (fun _ : ℕ => ℂ) 2` with `spectralRadius ℂ T = 0`, and every closed subspace `K` with `T x ∈ K` for
  all `x ∈ K` is `⊥` or `⊤`. In `functor_lattice_realized` the functor is a `ModFunctor` (see the next item) and the
  isomorphism is a bijection `φ : Lat S ≃ FunLat F` with `L ≤ L' ↔ funLatLE F (φ L) (φ L')`.
- In Theorem 9.8 for every functor (`ISP/SpecFunctorAll.lean`): a functor `F : M → Mod` is a structure `ModFunctor` of
  finite-dimensional complex vector spaces `F(m)`, in any universe, with an operator `z` and linear maps `F(m → m')`
  that commute with `z`; `F(0) = 0` is a hypothesis of the theorems. `𝒴_m/𝒳_m` is a quotient of vector spaces, and the
  isomorphisms are linear equivalences whose compatibility with `z` and with `F(m → m')` is stated on representatives.
  `Lat(T|_𝓡) ≅ L(F)` is an order isomorphism onto the pairs `(m, U)`, under which `𝓛` corresponds to `(m, U)` with `U`
  the image of `𝓛/𝒳_m`. `T` is any bounded operator, and its quasinilpotence is needed only for that of `T|_𝓡`.
- In Theorem 9.8 with part (b) (`ISP/SpecFunctorB.lean`): `stmt_thm_functor_gap_b` is `stmt_thm_functor_gap` with one
  more conjunct, the generator clause, so it implies `stmt_thm_functor_gap` (`thm_functor_gap_of_b`,
  `ISP/FunctorBImp.lean`). The functor of the gap datum is `F(m) = ℂ[z]/(z^{k(m)})`, and for `m ≤ m'` the map
  `F(m → m')` is multiplication by `z^{e(m, m')}`, `e(m, m') = k(m') − k(m) + κ(m, m')` (`gapE`), written
  `(gapE D m m').toNat` (for `m ≤ m'`, `0 ≤ gapE D m m'` by `stmt_gap_functor`). `T` acts on `𝒴_m/𝒳_m` through
  `S = T|_𝓡`, which leaves `𝒴_m` and `𝒳_m` invariant, since they are the elements of `Lat S` with coordinates
  `(m, k(m))` and `(m, 0)`. Part (b) is stated through generators: there are `g_m ∈ 𝒴_m` (`m ∈ M`) such that (1)
  `𝒴_m ⊆ 𝒳_m + span {S^a g_m : a < k(m)}`; (2) `S^{k(m)} g_m ∈ 𝒳_m`; (3) the `S^a g_m`, `a < k(m)`, are linearly
  independent modulo `𝒳_m`; and (4) `g_m − S^{e(m, m')} g_{m'} ∈ 𝒳_{m'}` for `m ≤ m'`. This is equivalent to the
  existence of isomorphisms `Φ_m : 𝒴_m/𝒳_m → F(m)` of `ℂ[z]`-modules, natural in `m`, with `z` acting on `𝒴_m/𝒳_m` as
  `S`. Given the generators, the classes `[S^a g_m]`, `a < k(m)`, form a basis by (1) and (3), and `Φ_m [S^a g_m] = z^a`
  defines `Φ_m`; it intertwines `S` and `z` by (2); for naturality, applying `S^a` to (4) gives
  `S^a g_m − S^{a+e} g_{m'} ∈ 𝒳_{m'}` (`e = e(m, m')`), and if `a + e ≥ k(m')`, then `S^{a+e} g_{m'} ∈ 𝒳_{m'}` by (2),
  while `z^{a+e} = 0` in `F(m')`. Conversely, `g_m` representing `Φ_m⁻¹(1)` satisfies (1)–(3), and naturality applied to
  `1 ∈ F(m)` gives (4). A statement that `𝒴_m/𝒳_m` is `S`-cyclic of dimension `k(m)` would determine each `F(m)` only up
  to isomorphism, and not the maps `F(m → m')`; (4) records the naturality.
- In Theorem 10.1 of version 4 (`ISP/SpecAllC.lean`): `AttainedBy P δ` is the left side of the equivalence, `GapCond P
  δ` the right side, and `RealizedBy P δ` the last sentence, with the encodings of `ISP/Spec21.lean`. `RunBlock Ξ` says
  that for all positive `κ` there is an operator `W` on `ℓ²(Ξ)` with `⟨W e_q, e_r⟩ = 0` unless `r < q`, `|⟨W e_q, e_r⟩|
  ≤ √(κ_r κ_q)`, and `Lat W = {ℓ²(D) : D a down-set}`; this is less than Lemma 10.2 asserts. Lemma 10.2 and Lemma 11.8
  say that some masses `m_q ≤ κ_q`, some numbers `θ_q` and an operator exist. In the proofs of the paper the `θ_q` come
  from the masses; the statements do not say so, and here the `θ_q` are chosen first. The intervals of Lemma 11.8 are
  convex sets, and the compression to `Y` is `P_Y 𝔚 P_Y`.
- In the necessity in Theorem 10.1 of version 4 (`ISP/SpecCountAll.lean`): `stmt_thm_allcountable_nec` is
  `stmt_thm_countable_nec` (`ISP/Spec21.lean`) without its hypothesis that principal ideals are finite, with the
  encodings of `ISP/Spec21.lean` and `ISP/Spec7.lean` (`IsDownsetIso`, `HasDim`; quasinilpotent is
  `spectralRadius ℂ T = 0`).

## 4. Not formalized
- **The text of [10].** The paper takes from [10] the description of the construction and (P1)–(P7) in §2.3, and the
  transitivity of the operators of the construction ([10, Theorem 1.1]) for every admissible choice of the parameters.
  The latter is not formalized here. What the proofs of this record use is `stmt_A5_dual_exists` (with
  `stmt_A5_exists`): for every positive sequence `ρ` there are data `D_n`, `T_n`, `τ_n`, `ε_n`, … as in §2.3 of the
  paper with (P1)–(P4), (S), (Q), the consequences of (P7) that are used, and the bounds for the decay of the powers,
  whose limit operator `A` on `ℓ²` has no nontrivial closed invariant subspaces, and vectors `u ∉ ran T_1` and `v ∉ ran
  T_1^*` with `(S_u)` and `(S^*_v)`. This was a named premise in earlier versions and is now proved
  (`ISP.A5_dual_exists`, §5). The construction itself is that of [10]; the form used in the proof is the one-block case
  of the argument of Liu and Guo. The operator is constructed by the proof given here; the text of [10] is not verified,
  and it is not claimed that every admissible choice of the parameters gives an operator without nontrivial closed
  invariant subspaces. The theorems on the operators of the construction (§3, Theorems A and B, §5.3 and the results
  listed in §1) are stated for all data with these properties.
- **A public Lean development of the construction of [10].** The transitivity theorem of [10] has a public Lean 4
  development by Anthropic: the repository `github.com/anthropics/formal-math`, folder `isp-hilbert-spaces`, commit
  `6bb031d` (Apache License 2.0; Lean 4.34.1). Its theorem `IspMinimal.exists_tower` (`Minimal/Construction.lean`) gives
  a sequence of finite-dimensional models (the structure `IspMinimal.Tower`), and
  `IspMinimal.Tower.no_invariant_subspace` (`Minimal/Limit.lean`) shows, for every such sequence, that the limit
  operator has no closed invariant subspace other than `{0}` and the whole space; together they give [10, Theorem 1.1]
  (`IspMinimal.exists_no_invariant_subspace`, `Minimal/Main.lean`). This is related work. Parts of it, statements and
  some of the proofs, were read as text while this record and the paper were prepared; the files were not built, no text
  or code was copied from them, and nothing here depends on them. They do not contain `stmt_A5_exists`, which asks for
  further data and bounds: for every positive sequence `ρ`, data whose `τ_n` and `ε_n` satisfy upper bounds that depend
  on `ρ` (`DecayParams`) and on earlier data ((S), (Q) and `(S_u)`), with the slot structure, the numbers `ε_n`, the
  multipliers `u_j`, the relation (P1), the homomorphisms of (P4) and the consequences of (P7) as part of the data. Our
  proof of `stmt_A5_exists` was not obtained from these files.
- **The unicellularity of `𝒱`** (`stmt_AB25_unicellular`, `stmt_AB25_unicellular_chain`), which the paper derives from
  results of Aleman and Bergman (reference `[1]` in versions 3 and 4) and the Krein–de Branges formula. No result of
  this record depends on it: Lemma 10.2 and Theorem 10.1 of version 4, and Lemma 11.8, Theorem F and Theorem 11.7 of
  version 3, are proved without it, by a different proof (§5). The forms relative to it (`ISP.lem_runblock`,
  `ISP.thm_wfiff_of_AB25`, `ISP.lem_runblock_chain`, `ISP.allC_of_AB25` and others) are kept.
- **Lemma 9.7(b) of version 4** itself: it says that the operator of Liu and Guo (reference [34] in version 4) is in
  general position if the numbers `v_k` in their recursion are chosen subject to one more upper bound at each step.
  Their recursion is not formalized here. What the proof of Theorem 9.1 (iii) ⇒ (i) uses is the conclusion,
  `stmt_genpos_exists` (for every finite lattice `M` with at least two elements, there are a quasinilpotent operator on
  `ℓ²` and an isomorphism of `M` onto its lattice of closed invariant subspaces, with only infinite-dimensional gaps,
  for which the operator is in general position), and this is proved here (`ISP.genpos_exists`, §5) for a variant of
  their construction. It is the case Σ = {0}, ℋ' = 0 of Theorem 4.1 of T. S. Tomar, "Operators with finitely many
  invariant subspaces" (Zenodo 10.5281/zenodo.25516295); for other Σ and ℋ' that theorem is not formalized here. The
  negative answer to the invariant subspace problem for `ℓ²` is a result of [10], and the realization of every finite
  lattice with at least two elements by a quasinilpotent operator on `ℓ²` is a theorem of Liu and Guo, also proved by
  Yuan and Ren (Hexagon 2612.04896, Theorem 4); neither is new here. According to their manuscript, Liu and Guo have
  formalized their theorem on finite lattices in Lean 4 (`github.com/liushanshan999/invariant-subspace-lattices`, commit
  `503c8f7`, `JoinTheorem.explicit` in `operator-powers/JoinTheorem.lean`): every finite lattice with at least two
  elements is `Lat T` for a quasinilpotent operator `T` on `ℓ²` with infinite-dimensional gaps. As stated there, the
  theorem does not contain general position, which is part of `stmt_genpos_exists`. According to the page of the
  repository `github.com/CoolRmal/transitive-operators`, Y. Lin has formalized in Lean 4 that there is a quasinilpotent
  operator on `ℓ²` without nontrivial closed invariant subspaces (`spectra_seqLp` for `p = 2` and the set `{0}`). We
  have not built the files of either repository, and nothing in this record uses them. The theorem of [10] has a Lean
  development by Anthropic, described above.
- The discussions of the operators of [10] in §7.3 and §7.4 of version 1 (§12.3 and §12.4 of version 3).
- The remarks (among them Remark 4.6).
- In version 2: the remarks and the unnumbered paragraph at the end of §8 showing that, for `L = O(P)`, admissibility is
  condition (ii) of Theorem 8.4; every numbered/lettered theorem, lemma, proposition and corollary of version 2, and its
  inline example after Theorem 8.4, are formalized.
- In version 3: the `|L| ≤ 13` computer-search clause of Theorem 9.4 and the last sentence of Example 9.6 (`H_2` is the
  smallest case and the only one with `14` elements), which rest on a computer search, and the unicellularity of `𝒱`
  (see above). Every main theorem (A–F), every numbered theorem, lemma, proposition, and corollary of version 3 (apart
  from the `|L| ≤ 13` clause), the statements of Example 9.6 that `H_2` is not congruence normal, and four of its inline
  examples (the example after Proposition 5.6, Example 5.8 (iv), the example after Theorem 8.4, and the example in §9
  after the definition of doubling-generated assignments) are formalized.
- In version 4: the application of Proposition 8.5(iii) to the transitive operators with `|σ(B)| ≥ 2` claimed in recent
  drafts; in Section 9, its unnumbered introductory paragraph (a closed invariant subspace of `T` restricted to `𝓡` lies
  between the closure of `T^r N` and `𝓡 ∩ N`, where `N` is its closure; for the space `𝓡` of Theorem 9.8 this is
  contained in part (a), which is formalized for every functor `F` with `F(0) = 0`), Lemma 9.7(b) itself (see above; its
  conclusion is `ISP.genpos_exists`), and Lemmas 10.3–10.5 in their printed form: they are steps of the proof of Theorem
  10.1, and the formal proof has its own versions (`ISP/AllCQn.lean`, `AllCPow.lean`, `AllCCapB.lean`; §5). All six main
  theorems of version 4 are formalized, without premises. Proposition 8.5 of version 4 is formalized without premises;
  that the condition of (i) is also sufficient (Corollary 1.2 of T. S. Tomar, "Operators with finitely many invariant
  subspaces" (Zenodo 10.5281/zenodo.25516295), and the paragraph after it) is not formalized here; the equivalence is
  `FinInv.nonqn_iff` in version 5 of the Lean record of that paper (Zenodo 10.5281/zenodo.25592516). The results of
  Section 9 of version 4 that are formalized are the equivalence of (ii) and (iii) in Theorem 9.1, with the description
  of the datum and in both forms of admissibility, the facts about gap data stated before it and that `L(M; k, κ)` is a
  lattice, the implications (i) ⇒ (ii) and (iii) ⇒ (i) of Theorem 9.1, the lattice part of Corollary 9.2, Subsection
  9.2, Examples 9.3 and 9.4, the realization of the assignments of Corollary 9.2 and of Examples 9.3 and 9.4, the
  display (5), Lemmas 9.5 and 9.6 (for bounded `T`), Lemma 9.7(a), Theorem 9.8 for every functor `F` with `F(0) = 0`, in
  full, and, for the functor of a gap datum with `k(0) = 0`, with `L(F)` replaced by `L(M; k, κ)` (parts (a) and (b),
  part (b) in generator form, and the last two sentences, for bounded `T`, with quasinilpotence of `T|_𝓡` when `T` is
  quasinilpotent), with the strong limit in Step 3 of its proof, and, of the closing paragraph of Section 9, the lattice
  part and the deduction of the equivalence of (i) and (ii) in Theorem 8.4 for general `δ` from the case `δ ≡ ∞`, and
  the realizations by restrictions of `A ⊕ 2A` and `A ⊕ 2A ⊕ 3A`. All of these are proved without premises.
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
- Corollary 3.2 (general form): WOT cluster points by ultrafilter limits of `⟪F_n v, w⟫` (closed discs are
  compact) and the Riesz representation of the resulting bounded sesquilinear form; the properties pass to the
  limit along an ultrafilter.
- Lemma 3.4 (general form): `A` is not invertible because the invertible operators form an open set; `A^*` is
  injective (no eigenvector for `0`), so `A^*` onto would make `A^*`, hence `A`, invertible. Under (Q): an
  explicit inverse of `z − N_n` (a finite geometric sum) and a Neumann series for `z − A`.
- Lemmas 3.1 and 3.3 for the construction: the estimate at one level (`stmt_level_estimate`, with `Q = x^p Z²`,
  which acts by `T_n^{p+2}` in the slots `0` and `D_{n+1} − 1` and by `0` elsewhere) and the recursions of the
  paper for `ρ_n = a_n/b_n` and `r_n(s)`; the vectors `ξ^{(n)}` are iterated embeddings, and the start vectors are
  chosen with `Re ρ_1 > 7/8` (in place of a norming vector, `ρ_1 = 1`), which leaves the margin `7/8 − 3/8 = 1/2`.
  Lemma 3.4: `A` is the norm limit of the nilpotent `T̂_n`, since (S) with `k = 1` gives `6 τ_{n+1} ≤ η_{n+1}` and
  `η_n → 0`.
- Theorem 6.7, last sentence (the statement keeps the setting of Theorem 6.7; the proof uses neither separability
  nor the hypotheses on `m`, the WOT cluster point and the ratios): `𝒜` through the first coordinate;
  `T ℬ ⊆ 𝒜` gives the compression `0` on `ℬ ⊖ 𝒜`;
  `ℬ^⊥` through the last coordinate; on `𝒞` the bounded bijection `h ↦ (V h, A h)` intertwines `2A` (using
  `M J = A` and `M V = U A`); on `𝒞^⊥`, `z ↦ z₂ − U^* M z₁` vanishes on `𝒞` and intertwines the compression with
  `U^* A U`.
- Proposition 5.6: without compressions or the graph operator: if the closure of the projection of `M` to `K₂` (a
  member `H^{(j')}` of `Lat 𝒥_n(cA)`) is larger than `M ∩ K₂ = H^{(j)}`, normalized orbit vectors give, along an
  ultrafilter, a weak limit that makes the WOT cluster point `W` vanish on `H^{(j')}`, contradicting
  `Re ⟨W ξ, ζ⟩ ≥ 1/2`.
- Lemma 5.5 and Theorem 5.7: induction along `InK`; quasinilpotence follows from the bound of Lemma 5.5 by
  Gelfand's formula (`‖A^{k−s}‖ ≤ ‖A^{k−N}‖` for `s ≤ N`); (K2) by Proposition 4.3 for `cA`, (K3) by
  Proposition 5.2, (K4) by Proposition 5.6. Example 5.8: explicit members of `𝒦` (the vectors of (K3) chosen by
  Theorem 5.7), with order isomorphisms to the target posets.
- Lemmas 7.1–7.3 (`ISP/DistDecay.lean`, `DistTestVec.lean`, `HatStar.lean`, `LevelEstimateAdj.lean`,
  `DistW2*.lean`): Lemma 7.1 splits `a < d₁` vs `d_n ≤ a < d_{n+1}` with (P1)–(P4) and `DecayParams`; Lemma 7.2
  builds the cyclic basis `{T_n^j u^{(n)} : j < d_n}` from `HasP7` and applies Riesz representation; `hat_star`
  proves that isometric unital homomorphisms of `B(K_n)` preserve adjoints via contractive idempotents and
  polarization of matrix units (no spectral theorem); Lemma 7.3(a) uses a Weierstrass product telescoping bound
  (`r_d ≤ (8/7) 2^{−n}`), and Lemma 7.3(b) telescopes `‖q_d − δ_st‖ ≤ (24/7)(2^{−n} − 2^{−(n+d)})` (achieving
  `< 4 · 2^{−n}` for all `k' ≥ n + 5`).
- Theorem 8.4 (Theorem D), sufficiency (`ISP/Dist*.lean`): works in a single block space `DistSp κ` (no nested
  types or `LinearPMap`), proving `M ≤ H_{P_k} ⇒ M = H_S` by induction along a linear extension; quasinilpotence
  of `DistData.op` follows algebraically from block upper triangularity (`spectrum ⊆ ⋃ spectrum(diag)`); Step 1
  replaces path counting by `ISP.triangular_pow` (induction on `|F|` splitting off a minimum-rank block) applied to
  the final segment `F`, ultrafilter weak limits (`ISP.weak_lim`, `ISP.tv_limits`), dominated convergence, and
  test-vector pairing; Step 2 uses compactness of the unit sphere of the finite-dimensional `1`-block sum and Riesz
  representation; `ISP.dist_data_exists` chooses the blocks sequentially via `ρ a = (1 + ∑ ζ_i(N a)⁻¹)⁻¹` and
  running minima for `ζ`; `ISP.dist_transport` transports `DistSp κ` to `ℓ²` via an explicit countable orthonormal
  basis.
- §9 of version 3 (`ISP/Doub*.lean`): `DoubCore` builds the bounded lattice `M[C; R]` under (R1)–(R3) (with Day's
  `M[C]` as `R = False`) and characterizes its covers; `DoubF3` proves Theorem 9.1 and Lemma 9.2; `DoubTwisted`
  proves Proposition 9.5 and verifies Example 9.6 (`H_2`, `|H_2| = 14`, explicit 5-edge path in `G(h2C, h2R)`);
  `DoubDual`/`DoubSemimod` prove Proposition 9.3 by induction on `|[u, v]|` and order duality; `DoubQuot*`/`DoubThm`
  form the quotient `L / θ` by the congruence generated by a `1`-cover `e`, show `L ≃o (L / θ)[C]`, descend
  admissibility, and prove Theorem 9.4 (with quotient preservation of semimodularity and `IsModularLattice →
  IsUpperSemimod`).
- Theorem 7.5 (v3: 7.7) (`ISP/ThmHetero*.lean`): Lemma 4.1 (`lem_graph`) + `ISP.tv_limits` (`β = 1`) + Tannery
  dominated convergence + pairing with `ψ_n^{(1)}`; `thm_hetero_construction` builds `TVProps` directly under `(S_u)`
  without `(Q)`. Proposition 8.5 (`ISP/PropL7*.lean`): quasinilpotence via direct bijectivity of `z − T`; `Lat(A ⊕ 2A)`
  via `ISP.prop_disjoint_gen`; classification via `Ψ : a ⊕ 𝒞 → H` and preimage checks; all 9 covers and gap
  dimensions (`bᗮ` contains `(-A^* y, 0, y)`).
- §7.3 of version 3 (`ISP/DualKer.lean`, `DualW2Aux.lean`, `DualW2.lean`): Lemma 7.5 derives `ker T_n = ℂ k_n`
  inductively from the Jordan-chain relations (P7) and deduces the `ran T_n^*` equivalence via orthogonality to
  `ker T_n`; Lemma 7.6 solves the linear system for `φ_n^{(1)}` and propagates `T_n^{t-1} φ_n^{(1)}`, then
  proves the finite-stage bounds and ultrafilter WOT limits `W_(s)` under `(S^*_v)` using `DistW2Aux` and
  `LevelEstimateAdj`.
- Donoghue's theorem (`ISP/Donoghue.lean`): by duality (`adjoint (bShift w) = fShift w`), any nonzero closed
  invariant subspace `N` of `fShift w` with first active coordinate `k₀` yields perturbations `z_m` with
  `‖z_m‖ ≤ C w_{k₀+m}` via weight-ratio cancellation; the tail operator `K x = ∑' m, x(k₀+m₀+m) • z_{m₀+m}` has
  `‖K‖ < 1` for large `m₀`, making `1 + K` invertible and giving `tailSpan (k₀ + m₀) ≤ N`, after which downward
  induction yields `tailSpan k₀ ≤ N`.
- §10 of version 3 (`ISP/Count*.lean`): necessity (`CountNec`) proves the chain condition directly for any pair
  of incomparable `1`-gaps `p₁, p₂` via the down-set `S₀ = {q | q < p₁ ∨ q < p₂}` and the invariant fifth
  subspace `M S₀ ⊔ ℂ(v₁ + v₂)` (using quasinilpotence for eigenvalue `0`), and rules out finite `P` with all gaps
  `1`-dimensional by finite-dimensionality of `M Set.univ = ⊤` (contradicting `¬ FiniteDimensional ℂ ℓ²`). For
  sufficiency, finite `P` is delegated to Theorem 8.4; for countably infinite `P`, `CountDataExists` enumerates
  `P ≃ ℕ` as a linear extension and builds `CountData` sequentially; `CountOpAux`/`CountOp`/`CountTransport`
  prove quasinilpotence of `CountData.op` on `CountSp κ` and transport to `ℓ²`; `CountPath*` proves Lemma 10.2
  using the elementary telescoping bound `∑_{d=1}^M 1/d² ≤ 2` (`K = 4`, avoiding `π`); `CountRealizes*` extracts
  `∞`-blocks via Lemma 10.2 and test-vector limits and classifies the `1`-chain via Donoghue's theorem.
- §11 of version 3 (`ISP/WF*.lean`): `WFNec` proves adjoint duality (`(closedSumSub K S)ᗮ = closedSumSub K Sᶜ`)
  and Theorem 11.7 / Theorem F necessity for both well-founded and co-well-founded posets via the same fifth
  subspace `M S₀ ⊔ ℂ(v₁ + v₂)` and finite-dimensionality check; `WFDualSupply` combines `testvectors`,
  `w2_construction_of`, `decay_construction`, `dual_testvectors`, `w2star_construction` and `w2star_limits` along
  the common sequence `mSeq c.D`. `WFQn` proves Lemma 11.3 by ordinal-free transfinite induction on `wo`-initial
  segments (using Gelfand power-norm monotonicity on `H_{D_n}` and the `4^{-n}` compression bound on `I \ D_n`).
  `WFPath*`
  proves Lemma 11.4 with the exact constant `s_i = 12 (i + 1)²` (`K = 4`) via the elementary rational telescoping
  bound `∑_{d=1}^M 1/d² ≤ 5969/3600` (giving `1/2 − 5969/14400 = 1231/14400 > 1/12`, avoiding `π`). `WFAprime`
  proves Lemma 11.5 via ultrafilter WOT limits, dominated convergence and evaluation on `φ_n^{(1)}`. `WFRcomp*`
  proves Lemma 11.6 uniformly for both `ω + k` and `F = ∅, k = 0`. `WFOrder`/`WFFinData`/`WFFin*` prove
  Theorem 11.1 for finite `δ⁻¹(1)` (well-order via `WellFounded.rank` + `Prod.Lex`, condition `(†)`, ordinal-free
  transfinite induction). `WFOmega*` handles `δ⁻¹(1)` of order type `ω + k` (cases `(C1)` and `(C2)`, Donoghue
  limit step, all-`∞` well-founded and co-well-founded corollary) and deduces Corollary 11.2 on `WithTop ℕ`.
  `WFThmF*` derives the interval-compression minimal-vector property directly from `(W2)` of `stmt_runblock` and
  proves Theorem 11.7 / Theorem F for both well-founded and co-well-founded posets.
- The input from [10] (`ISP.A5_dual_exists`; `ISP/A5A.lean`–`A5F.lean`): `PROOF_A5.md` is a readable account of this
  proof, with a table of the Lean names. The construction itself is that of [10]; the form used in the proof is the
  one-block case of the argument of Liu and Guo. The operator is constructed by the proof given here; the text of [10]
  is not verified, and it is not claimed that every admissible choice of the parameters gives an operator without
  nontrivial closed invariant subspaces. One step (`exists_step`) takes a nilpotent operator `T` with a cyclic vector to
  an operator on `D` copies of its space, as in §2.3, with the multipliers `u_0 = −1`, `u_{D−1} = 1` and the others at
  most `τ`; the constants are chosen in the order `τ`, `D` and the `u_j`, `ε`. Every condition ((S), (Q), `(S_u)`,
  `(S^*_v)` and the bounds for the decay of the powers) is an upper bound for `τ_{n+1}` or `ε_{n+1}` in terms of the
  data chosen before, and the recursion satisfies all of them (`exists_next`). `u ∉ ran T_1`, `v ∉ ran T_1^*` and the
  scaling `β` are chosen after the first step. That the limit operator has no nontrivial closed invariant subspaces is
  proved as for `ISP.genpos_exists`, with one block: if `v ≠ 0` and `w ≠ 0`, then `⟨q(A)v, w⟩ ≠ 0` for some polynomial
  `q` (`no_pair`). The finite-dimensional models are carried over to the coordinate spaces of `A5Data` by unitary maps.
- Theorem 11.7 of version 3 in full (`ISP.thm_wfiff_realizes_of_unicellular`): the sufficiency for well-founded `P` is
  contained in the proof of Theorem F (`thm_wfiff_wf_suff_of`), and the other case follows by passing to adjoints, which
  realize the dual poset; the necessity is that of Theorem F.
- Theorem 10.1 of version 4 (`ISP/AllC*.lean`), relative to a run block: as in Section 10 of the paper, with four
  changes of form. All couplings are chosen after the diagonal blocks; quasinilpotence (Lemma 10.3) is proved by the
  same estimate as the bounds for the powers, without resolvents; in Lemma 10.4 there is no expansion into paths, a
  maximal block is split off instead, with the constant `3 (m + 2)^{m+1}` in place of `(m + 1)^{m+1}`; and in its part
  (c) the double sum is a product. Finite `P` is Theorem 8.4.
- A run block for every countable chain (`ISP/RunElem*.lean`): `PROOF_RUNBLOCK.md` is a readable account of the
  construction and the proof used here. Enumerate `Ξ = {p_1, p_2, …}`, let `F_n` be the set of the first `n` points, and
  put `W_{rq} = w_r w_q` for `r < q`, with `w` chosen along the enumeration. The part `W_n` on `F_n` is strictly upper
  triangular with nonzero entries between neighbours; so for `x` supported in `F_n` with `x_t ≠ 0` and `r < t` there is
  a polynomial `p` with `p(0) = 0` and `p(W_n)x = e_r`. By compactness finitely many polynomials bring all such `x` with
  `‖x‖ ≤ 1` and `|x_t| ≥ 1/n` close to `e_r`, and the later `w` are chosen so small that `‖W − W_n‖` is small against
  their coefficients. Since `p(0) = 0`, the part of a vector outside `F_n` does no harm. So `e_r ∈ M` whenever `M ∈ Lat
  W`, `x ∈ M` and `x_t ≠ 0` for some `t > r`, which gives `Lat W`. `W` is a norm limit of operators of finite rank, and
  an eigenvector for an eigenvalue other than `0` would contradict the form of `Lat W`. This construction is elementary
  and does not use canonical systems. Barría and Davidson (1984) constructed unicellular operators whose lattices are
  the ordinal sums `α + X + β*`, where `α` and `β` are countable ordinals and `X` is one of the few chains then known to
  be attained. That every countable chain is attained in this way by a compact quasinilpotent operator, without the
  bounds on the entries, is contained in a claim of the preprint of Z. He cited in the paper. That preprint has not been
  refereed; for the chain of the rational numbers it also gives a matrix of the form (W1) of Lemma 10.2.
- Lemmas 10.2 (version 4) and 11.8 (version 3) without a premise (`ISP/RunSin*.lean`): the same argument with `W_{rq} =
  √(m_r m_q) sin(θ_q − θ_r)`, where the `θ_q` are fixed first, strictly increasing with differences in `(0, 1/4)`. (W3):
  `W_n^n = 0`, so `‖W^n‖ ≤ n‖W − W_n‖`, and the powers of the compression to a convex set are the compressions of the
  powers.
- §11.1 of version 3 (`ISP/RunBlock*.lean`): `RunBlockMass`/`RunBlockHS`/`RunBlockElem` construct `m`
  recursively along an injection `α ↪ ℕ` with super-exponential target `ρ'_n = min(ρ_n, 2^{-n²})`, bound the
  elementary symmetric sums `σ_k(m) ≤ 2^k μ_0 ⋯ μ_{k-1}`, build the Hilbert–Schmidt operator `𝔚` on `ℓ²(α)`,
  prove compactness via finite-rank row truncations (`isCompactOperator_of_tendsto`), prove power entry bounds
  and interval-compression multiplicativity `(W3)`, and deduce quasinilpotence from Gelfand's formula.
  `RunBlockIntervals`/`RunBlockVolterra` verify the singular-interval partition of `(0, L)` up to a null set,
  closedness of `runKSpace m`, invariance of `runKSpace m` under `𝒱` (via `sin(θ(t) - θ(r)) = sin θ(t) cos θ(r) -
  cos θ(t) sin θ(r)` and vanishing on `I_γ × I_γ`), and the Fubini integral formula for `𝒱^*`.
  `RunBlockSigma`/`RunBlockNest`/`RunBlockLat` prove that `{𝒦_s : s ∈ Σ'}` (`Σ' = [0, L+1] \ ⋃ I_γ`) is a
  maximal nest in `𝒦` (using strong continuity and connectedness of gap intervals `(a, b) = I_γ`), deduce
  `Lat 𝒱^* = {𝒦_s}` from `stmt_AB25_unicellular`, and conjugate `-𝒱^*|_{𝒦_L}` to `𝔚` via the orthonormal basis
  `φ_γ = m_γ^{-1/2} 1_{I_γ}` of `𝒦_L`.
- The three inline examples formalized here (`ISP/ExDisj.lean`, `ExIter.lean`, `ExAnti.lean`, assembled in
  `ISP/ExMain.lean`). `Lat(A ⊕ cA)`: for `0 < a < b`, Proposition 5.6 with `T₁ = aA` (`‖(aA)^k‖ = a^k ‖A^k‖`, `N = 0`,
  `C = 1`, `c_* = a`), scale `b` and `n = 1`, transported from `𝒥₁(bA)` to `bA` on `H` as in Proposition 8.5
  (`PropL7Proof.unpack1`), splits every closed invariant subspace of `aA ⊕ bA`; `(a, b) = (1, c)` for `c > 1`, and `(a,
  b) = (c, 1)` with the summands swapped for `c < 1`; the spectra are `{0}` by quasinilpotence and the nonemptiness of
  the spectrum. Example 5.8 (iv): Theorem 5.7 for `kTop (kBot (kUnion A kOne 1 n) y) x` and `kUnion A (kBot (kUnion A t
  (c_* + 1) n) y) (c_* + 2) n'`, with the vectors of (K3) given by Theorem 5.7 (every triple of `𝒦` lives on a separable
  space). The example after Theorem 8.4: for `x = (w, s, z)` in a closed invariant subspace `M` of `T = diag(α, β) ⊕ A`,
  `(α^N (α − β))⁻¹ (T^{N+1} x − β T^N x) = (w, 0, (α^N (α − β))⁻¹ (A^{N+1} z − β A^N z)) → (w, 0, 0)` by Gelfand's
  formula (`‖A^N‖ ≤ (|α|/2)^N` eventually), so `M` splits along `ℂ ⊕ (ℂ ⊕ H)`, and likewise for `β ⊕ A` along `ℂ ⊕ H`; a
  general lemma (`ExAnti.realizes_sumFam_gen`) turns the splitting into the realization of the disjoint union `Unit ⊕
  (Unit ⊕ Unit)`.
- The inline example of §9 of version 3 and Example 9.6 (`ISP/Ex9Dbl.lean`, `Ex9AddTop.lean`, `Ex9H2.lean`,
  assembled in `ISP/Ex9Main.lean`): explicit order isomorphisms of Day's doublings of `2²` with `N₅` and `L₇` (checked
  by `decide`) and of `𝒪(Q)[{⊥}]`, `𝒪(Q)[{⊤}]` with `𝒪(1 ⊕ Q)`, `𝒪(Q ⊕ 1)`; (D1)–(D3) hold because `2²` has no
  `1`-covers, and for `{⊥}`, `{⊤}` in general. For `H_2`: a congruence that collapses one new cover collapses the new
  covers along a path of `G(C, R)` (the translations of Proposition 9.5 of version 3); lattices obtained from the
  one-element lattice by doubling convex sets have no two covers `f`, `g` in one translation class with `f⁺ ≤ g⁻` (the
  computation of Lemma 9.2 of version 3, which needs no (D1)–(D3) for the assignment `1` on all covers), while
  `f_1⁺ ≤ f_13⁻` in `H_2`.
- Section 9 of version 4, gap data (`ISP/Gap*.lean`, assembled in `ISP/GapMain.lean`): `GapCore` gives the joins `(m, i)
  ⊔ (m', j) = (m ⊔ m', max(i − κ(m, s), j − κ(m', s)))` (`s = m ⊔ m'`) and the meets of `L(M; k, κ)`, and shows that
  every lattice structure with the order `gapLE` has them; `GapIII` and `GapA4` prove (A1)–(A3) of version 4 ((A1), (A3)
  and (A4) of `IsAdmissible`) for `L(M; k, κ)` by computing the intervals `[x, y]` and `[x, x' ⊔ y]` as in the paper,
  with (A3) of version 4 (`gap_A4` in `ISP/GapA4.lean`, where `gap_iii_ii` is assembled) proved directly as the mirror
  image of (A2) instead of through the opposite datum (the remaining condition of `IsAdmissible` follows as in
  `GapAdm`); `GapAdm` shows that the equivalence relation generated by the `1`-covers of an admissible assignment is a
  lattice congruence, and that the splitting conditions imply the condition on maximal chains of `1`-covers, which gives
  `stmt_adm_iff_three`; `GapQuot`, `GapClass`, `GapRho` and `GapII` form the quotient lattice `L / θ`, show that each
  class is a chain of `1`-covers, prove that `z ↦ z ⊔ b` lowers heights by `κ` as in the paper (with (A2) of version 4,
  (A3) of `IsAdmissible`), and build the isomorphism `x ↦ ([x], ht x)` onto `L(M; k, κ)`; `GapDoub` relates gap data
  with `k ≤ 1` to the twisted doublings of §9 of version 3 and computes the kernel of the projection; `GapEx1` checks
  the finite examples by `decide`; `GapIter` proves two invariants of iterated doublings (no two `1`-covers in one
  translation class with `f⁺ ≤ g⁻`, preserved by Day's doublings; some `1`-cover, if there is one, generates a
  congruence whose classes have at most two elements, which holds after every twisted doubling), and `GapEx2` shows that
  the assignments of Examples 9.3 and 9.4 violate them.
- The closing paragraph of Section 9 of version 4 (`ISP/GapChainA.lean`, `GapChainB.lean`, `GapChainC.lean`): the rank
  of `ξ ∈ Ξ` (the number of elements of `Ξ` below it) is injective on the chain `Ξ` and maps it onto `{0, …, |Ξ| − 1}`,
  so a subset of `Ξ` that is down-closed in `Ξ` is `Ξ_j` for `j` its cardinality, and two such subsets are nested iff
  their cardinalities are; a down-set `S` of `P` is determined by `S ∖ Ξ` and `|S ∩ Ξ|`, which lies between `α(S ∖ Ξ)`
  and the number of `ξ ∈ Ξ` whose lower bounds in `P ∖ Ξ` lie in `S ∖ Ξ`; the conditions on the gap datum reduce to
  arithmetic with the monotonicity of these two numbers; and the isomorphism `S ↦ (S ∖ Ξ, |S ∩ Ξ| − α(S ∖ Ξ))` matches
  the labels on covers, which add a single point (a minimal point of `T ∖ S`). The isomorphism is built from inverse
  maps with the assignment checked on covers only (`GapChain.gapIso_of_maps_cov`).
- Section 9 of version 4, general position and the strong limit (`ISP/GenPos*.lean`, `ISP/StrongLimA.lean`,
  assembled in `ISP/Main9.lean`): the display (5) as in the paper (an annihilated infinite-dimensional gap would make
  `Lat T` infinite), with the powers by induction, and the auxiliary lemmas that `T` and `T_m^*` are injective
  (`ISP/GenPosG.lean`, see §3); Lemma 9.5 by the closed graph theorem, in both directions; the theorem of Fillmore and
  Williams by the open mapping theorem for `(e, g) ↦ A e + g` on `(ker A)^⊥ × G₁`, with `G₁` a complement of
  `ran A ∩ G` in `G`, and Lemma 9.6 from it as in the paper; Lemma 9.7(a) as in the paper, through
  `‖x‖ ≤ ‖Z‖^n ‖T^n‖ ‖x‖` and Gelfand's formula. The strong limit uses only
  `Re ⟨(Λ^*Λ + s) x, x⟩ = ‖Λ x‖² + s ‖x‖²` (`s = t⁻¹`): invertibility, `‖G_t‖ ≤ 1`, the bound by `t^{1/2} ‖Λ ξ‖`,
  convergence on the range of `Λ^*Λ`, whose closure contains `(ker Λ)^⊥`, and an `ε/3` argument.
- Proposition 8.5 of version 4 (`ISP/NonQnA.lean`, `NonQnB.lean`; `ISP/NonQn2A.lean`–`NonQn2D.lean`;
  `ISP/NonQnVA.lean`–`NonQnVC.lean`): (i) as in the paper: `δ⁻¹(∞) ≠ ∅`, since otherwise every gap, and hence `ℓ²`,
  would be finite-dimensional; Corollary 8.2(e) gives the eigenvalue of each point of `δ⁻¹(1)` and distinct eigenvalues
  for incomparable points; for a cover `x ⋖ y` in `P` with `x, y ∈ δ⁻¹(1)`, the down-sets between `↓y ∖ {x, y}` and `↓y`
  form a three-element chain, and two successive one-dimensional gaps in a three-element interval of `Lat T` have the
  same eigenvalue (`NonQn.eig_eq_of_chain`: otherwise a fourth closed invariant subspace is constructed as in the proof
  of Lemma 2.1(b), in place of the paper's triangular `2 × 2` matrix). (ii) as in the paper, with the splitting of
  `ISP.spec_sep` (Corollary 4.5) in place of Runge's theorem: realizations with finitely many spectral blocks are
  combined into direct sums with shifted spectra, by induction over the connected components, from Theorem 8.4
  (`stmt_thmDist_suff`, from `stmt_A5_exists`, which is proved here) for the components that contain an element of
  `δ⁻¹(∞)` and nilpotent Jordan blocks for the components contained in `δ⁻¹(1)`, which are chains; the space is
  separable and infinite-dimensional and is identified with `ℓ²` (`FunctorIII.exists_unitary_ell2`). (iii) as in the
  paper: necessity through the restriction `B` of `T` to `M_{a}`, transitive by Lemma 2.1(b), and the eigenvector `u +
  (λ_r − B)⁻¹(T u − λ_r u)` that would exist for `λ_r ∉ σ(B)`; sufficiency with `T(h, s₁, s₂) = (B h + s₁ x₁ + s₂ x₂, λ₁
  s₁, λ₂ s₂)` on `ℓ² ⊕ ℂ ⊕ ℂ`, transported to `ℓ²`; `V^op` by passing to adjoints.
- Theorem 9.8 for the functor of a gap datum with `k(0) = 0` (`ISP/FunctorBase.lean`, `FunctorStep*.lean`,
  `FunctorSynth.lean`, `FunctorMain.lean`; `ISP/FunctorGlueA.lean`–`FunctorGlueC.lean`; assembled in
  `ISP/FunctorFinal.lean`): Steps 1–6 as in the paper, for a presentation of the functor (`thm_functor_gap_of_pres`,
  `ISP/FunctorMain.lean`). Step 1 chooses the generators `x_i ∉ T H + H_m + span {x_j : j < i}` (`c_i ≰ m`) through
  Lemma 9.6 and the fact that a vector space is not a finite union of proper subspaces, and proves `eq:Gen` and
  `eq:Tiota`; Step 2 chooses the functionals `f_l` in the same way. Step 3 carries out the recursion for the `t_k` and
  `h_{kj}` (each `t_k` chosen after the `h_{k'j}`, `k' < k`, and before the `h_{kj}`) and puts `𝓡 = (ker Θ)^⊥` in
  `H ⊕ V ⊕ ⊕_{(j,a)} ℓ²(ℕ)`, for `Θ(h, s, γ) = T^r h + ι(s) + Σ_{j,a,k} γ_{j,a,k} 2^k T^a ω_{kj}`, with `X = Θ|_𝓡` and
  `S = P_𝓡 Φ|_𝓡` for the lift `Φ` with `Θ Φ = T Θ`; `‖S^{k+r}‖ ≤ ‖X‖ ‖T^k‖` gives the quasinilpotence of `S` when `T` is
  quasinilpotent. The strong limit of Step 3 (`ISP.strong_lim`) enters the recursion of Step 3 and, with the bound
  `‖G_t ξ‖ ≤ t^{1/2} ‖Λ ξ‖`, the density argument of Step 4. Step 5 identifies `𝒴_m/𝒳_m` with `V_m/N_m`, through the
  functionals `(f_l, b_l, 0) ∈ 𝓡`; Step 6 shows that the closure in `H` of each `𝓛 ∈ Lat S` is some `H_m`, that the `𝓛`
  with `𝒳_m ⊆ 𝓛 ⊆ 𝒴_m` are the `𝒳_m + ι(W)` for the `z`-invariant `W` with `N_m ⊆ W ⊆ V_m`, and computes the gaps:
  `dim W − dim W₀` inside a fibre, and infinite-dimensional between fibres, since the gaps of `Lat T` are. The
  presentation lemma (`Functor.stmt_gap_presentation`, `ISP/FunctorGlue*.lean`) realizes `L(M; k, κ)` by a presentation
  of the uniserial modules `ℂ[z]/(z^{k(m)})`: one generator `X_c` at each `c ≠ 0`; `π_m` maps `V_m` to the coefficient
  vectors of `ℂ[z]/(z^{k(m)})` by `z^a X_c ↦ z^{a + e(c, m)}`, `e(c, m) = k(m) − k(c) + κ(c, m)`, so that `π_{m'}` on
  `V_m` is `π_m` followed by `F(m → m')`; `N_m = V_m ∩ ker π_m`, the `z`-invariant subspaces between `N_m` and `V_m` are
  the preimages `W_i(m)` of `(z^{k(m) − i})` (`π_m(W)` is invariant under the truncated shift, which is nilpotent), and
  `W_i(m) ⊆ W_j(m')` iff `i ≤ κ(m, m') + j`.
  Part (b) (`ISP/FunctorB0.lean`–`FunctorB3.lean`): in `V`, the generators `gV_m` (the generator `X_c` with `c = m`, and
  `0` if there is none) satisfy the conditions (1)–(4) of §3 modulo `N_m`, with `z` in place of `S`, `V_m` in place of
  `𝒴_m` and the exponents `k(m)` and `e(m, m')`, read off from the coefficients of `π_m` (`FunctorB.vgen_of`; for (4),
  `π_{m'}(gV_m) = z^{e(m, m')} = π_{m'}(z^{e(m, m')} gV_{m'})`). The conditions pass to `𝓡` with `g_m = ι(gV_m)`
  (`FunctorB.genClause_of_vgen`): `S^a ι(s) − ι(z^a s) ∈ 𝒳_m` for `s ∈ V_m`, by induction on `a`, since
  `S ι(s) − ι(z s)` lies in the image of `H_m` in `𝓡`, which is contained in `𝒳_m`, and `S 𝒳_m ⊆ 𝒳_m`; further
  `ι(V_m) ⊆ 𝒴_m ⊆ 𝒳_m + ι(V_m)`, `ι(N_m) ⊆ 𝒳_m`, and `ι(s) ∈ 𝒳_m` implies `s ∈ N_m` for `s ∈ V_m` (Step 5).
  `ISP.thm_functor_gap_b` (`ISP/FunctorB3.lean`) carries out the proof of `thm_functor_gap_of_pres`, with the
  presentation of `gap_presentation` introduced, together with the generators, through an existential statement.
- Theorem 9.1 (i) ⇒ (ii) (`ISP/GapNecA.lean`, `GapNecB.lean`): as in the paper, from Theorem 8.1 and Corollary 8.2(a).
  An order isomorphism `e : L ≃o Lat T` carries the covers of `L` to the covering pairs of `Lat T`, joins to closed
  spans and meets to intersections, and restricts to isomorphisms of intervals (`GapNecA`). (A1): a maximal chain of `L`
  gives a maximal chain of `Lat T`, which contains an infinite-dimensional gap by Corollary 8.2(a) (`cor_nec_abcd_of`).
  (A2): a `1`-cover `x ⋖ x'` has an eigenvalue, and for `x ≤ y`, `x' ≰ y`, Theorem 8.1(a) (`thm_nec_of`) gives `[x, y] ×
  2 ≅ [x, x' ⊔ y]` with the `1`-covers `w ⋖ w ⊔ x'`, and, as `T` is quasinilpotent, the covers in `[x, y]` are
  infinite-dimensional. (A3): dually, from Theorem 8.1(b). `ISP.thm_gap_i_ii_four` follows by `adm_iff_three`.
- Theorem 9.8 for every functor (`ISP/FunctorAllA.lean`–`FunctorAllC.lean`, `FunctorAll.lean`): the construction of `𝓡`
  (Steps 1–6 of the proof) is carried out in `ISP/FunctorBase.lean`, `FunctorStep*.lean` and `FunctorMain.lean` for a
  free module `V` over `ℂ[z]/(z^r)` with submodules `N_m ⊆ V_m`. Here `V` has a generator for each element of a basis of
  each `F(m)`, `V_m` is the submodule generated by the generators that belong to elements `≤ m`, and `N_m` is the kernel
  of the map `V_m → F(m)`. Then `𝒴_m/𝒳_m ≅ V_m/N_m ≅ F(m)`, and the `𝓛` between `𝒳_m` and `𝒴_m` correspond to the
  submodules of `F(m)`. A cover with the same `m` has a one-dimensional gap, because `z` is nilpotent on `U'/U` and so
  has an invariant line there.
- Theorem 9.1 (iii) ⇒ (i) and its applications (`ISP/FunctorIIIA.lean`–`FunctorIIIF.lean`): as in the paper. A new least
  element is adjoined (`botDatum`, again a gap datum, with `k(0) = κ(0, ·) = 0`); `stmt_genpos_exists`
  (`ISP.genpos_exists`) gives a quasinilpotent operator on `ℓ²` in general position for the enlarged lattice, and
  Theorem 9.8, with `r = max(1, max k)`, gives a quasinilpotent `S = T|_𝓡` with `Lat S ≅ L(M ∪ {0}; k, κ)`. For `L₀` the
  subspace belonging to `(⊥_M, 0)`, `N ↦ P_K⁻¹(N)` is an isomorphism of `Lat S'` onto `[L₀, 𝓡]` for the compression `S'`
  of `S` to `K = L₀^⊥`, with the same gap dimensions (`compIso`, `map_gap_eq`); `S'` is quasinilpotent, and `K`,
  separable and infinite-dimensional, is identified with `ℓ²` (`exists_unitary_ell2`). For `M ≅ 𝒪(P)`, `M ∪ {0} ≅ 𝒪(1 ⊕
  P)` (`withBotLowerSetIso`), and in the form relative to `stmt_A5_exists` the operator in general position comes from
  Theorem 8.4 with `δ ≡ ∞`: it realizes `P` through infinite-dimensional `K_p`, which are its gaps, and is in general
  position by the first sentence of Lemma 9.7(a) (`genpos_exists_dist_of`). In the realizations, `2ⁿ = Fin n → Bool` is
  the lattice of down-sets of an `n`-element antichain (`boolFunIso`), so the distributive case applies to the gap data
  of `gapcases_a`, `gapcases_b`, `ex_H2_gap` and `ex_sixteen`. The realizations of the second assignment of Corollary
  9.2(b) and of the assignment of Corollary 9.2(c) (`ISP/FunctorIIIF.lean`) apply Theorem 9.1 (iii) ⇒ (i) for general
  gap data (`thm_gap_iii_i_of`, with `thm_functor_gap`) to `gapN5c` on `N₅` and `gapM3` on `M₃`, through the
  isomorphisms `(Lat6, lat6One) ≅ L(N₅; k, κ)` and `(M3x, m3xAssign) ≅ L(M₃; k, κ)` of the lattice part of Corollary 9.2
  (`gapcases_b`, `gapcases_c`).
- Operators in general position for a finite lattice (`ISP.genpos_exists`; `ISP/Base41A.lean`–`Base41O.lean`,
  `ISP/GenPosExists.lean`): `stmt_genpos_exists` is Theorem 4.1 of T. S. Tomar, "Operators with finitely many invariant
  subspaces" (Zenodo 10.5281/zenodo.25516295) for Σ = {0} and ℋ' = 0. The formal proof is not a transcription of the
  printed proof. It follows a simplified version, prepared for this formalization and written out in `PROOF_GENPOS.md`,
  where a table gives the Lean names. The differences are these. (a) The step that produces the join relations treats
  one relation `i ≤ b ∨ c` at a time (`Base41.graph_step`); in the paper all triples are treated at once. It also
  supplies the vectors for general position. So the normal step, Lemmas 4.2 and 4.3 and the operators `Π_e` of the paper
  are not used. (b) Other invariant subspaces are excluded by a statement on pairs of vectors (`Base41.exists_pair`): if
  `⟨q(T)v, w⟩ = 0` for all polynomials `q` divisible by `z^B` (`B` a fixed number), then `v ∈ H_c` and `w ⊥ H_c` for
  some `c ∈ M`. A single `c` for a whole invariant subspace is then found by using that a complex vector space is not a
  finite union of proper subspaces (`Base41.lat_eq`). For their operators, Yuan and Ren (Hexagon 2612.04896, Lemma 5.9
  and the remark after it) argue in this way. (c) `T` is shown to be quasinilpotent by estimates of powers of `T`
  instead of resolvents. The construction itself follows Liu and Guo, whose work develops the construction of [10]; see
  the credits in Section 4.1 of "Operators with finitely many invariant subspaces". The proof uses no result of these
  works as a premise.
- The results without premises (`ISP/GenPosCor.lean`, `ISP/GenPosUse.lean`): Theorem 9.1 (iii) ⇒ (i), Theorem B of
  version 4 and the realizations of the second assignment of Corollary 9.2(b) and of Corollary 9.2(c) are the theorems
  relative to `stmt_genpos_exists`, applied to `ISP.genpos_exists`; the other realizations follow from Theorem 9.1 (iii)
  ⇒ (i) and the lattice part of Section 9. For Theorem 8.4, (ii) ⇒ (i), the closing paragraph of Section 9 gives `𝒪(P) ≅
  L(𝒪(P ∖ Ξ); k, κ)`, which is realized by Theorem 9.1 (iii) ⇒ (i); (i) ⇒ (ii) is `ISP.thmD_nec`. The operator for the
  lattice with two elements has no nontrivial closed invariant subspaces. For functors, Theorem 9.8
  (`ISP.thm_functor_all_lat`) is applied to the operator of `ISP.genpos_exists`.
- Theorem B of version 4 (`ISP/ThmFin.lean`): "only if" is Theorem 9.1 (i) ⇒ (ii) (`thm_gap_i_ii`); "if" is (ii) ⇒ (iii)
  ⇒ (i) (`thm_gap_ii_iff_iii3`, `thm_gap_iii_i`); `ISP.thmB_v4` is this with `ISP.genpos_exists`.
- The deduction in the last paragraph of Section 9 (`ISP/ThmDistInfA.lean`, `ThmDistInfB.lean`): the case `δ ≡ ∞` gives
  operators in general position for finite distributive lattices, and so Theorem 9.1 (iii) ⇒ (i) for distributive `M`;
  for `δ⁻¹(1) = Ξ` a chain with `Ξ ≠ P`, `𝒪(P)` with the assignment given by `δ` is `L(𝒪(P ∖ Ξ); k, κ)` by the lattice
  part of that paragraph. This gives (ii) ⇒ (i); (i) ⇒ (ii) is the necessity part of Theorem 8.4 and does not use the
  hypothesis.
- The necessity in Theorem 10.1 of version 4 (`ISP/CountAllNec.lean`): the proof of `ISP.thm_countable_nec`
  (`ISP/CountNec.lean`), which does not use the finiteness of principal ideals, with that hypothesis removed. For
  incomparable `p, q ∈ δ⁻¹(1)`, `S₀ = (↓p ∪ ↓q) ∖ {p, q}` is a down-set (possibly infinite); quasinilpotence maps unit
  vectors `v₁`, `v₂` of the gaps of `S₀ ⋖ S₀ ∪ {p}` and `S₀ ⋖ S₀ ∪ {q}` into `M_{S₀}`, so `M_{S₀} ⊔ ℂ (v₁ + v₂)` is a
  closed invariant subspace that is none of the four `M_S` with `S₀ ⊆ S ⊆ S₀ ∪ {p, q}` (the paper argues through the
  compression to the two-dimensional gap). For finite `P` with `δ ≡ 1`, every `M_S` would be finite-dimensional.
  `ISP.countable_nec_of_allcountable_nec` and `ISP.wf_nec_of_allcountable_nec` record that it contains the necessity
  statements of version 3.

## 6. Checks and audits
- **Build:** the project is set up to build with `lake build` (default target `ISP`). The verification of this release
  compiled every module (the 353 modules of `ISP/` and the root `ISP.lean`) from source with `lean` in dependency order,
  into an empty build directory, with Lean 4 v4.35.0, the lakefile's options and Mathlib v4.35.0 (pinned in
  `lean-toolchain` and `lake-manifest.json`); `lake` itself was not run in that verification.
- **Axioms:** `audit/AxiomsISP.lean` (e.g. `lake env lean audit/AxiomsISP.lean`) prints the axioms of the 224 theorems
  (the 223 of the table and `ISP.thm_gap_i_ii_four`, named in the row of Theorem 9.1 (i) ⇒ (ii)) and checks, by
  `example`, that each proves its statement (which is repeated there if it is not a `stmt_X`), in every universe
  (`ISP.doub_kernel` depends only on `propext`).
- **Audits:** independent reviews compared every statement that has a counterpart in the paper with it, and Theorem 5.3
  of "Operators with finitely many invariant subspaces" with that paper (all 224 faithful, with the difference between
  Theorem 11.7 and Theorem F described in §1, and Theorem 6.7 in `stmt_operator` in the form of Theorem B of versions
  1–3; the encoding notes are in §3) and checked the composition of the final theorems, their premises and their axioms.
  The proofs themselves are checked by Lean; the reviews read some of them in full, most only in part, and a few not at
  all. The proof of `ISP.genpos_exists` and its consequences (`ISP/Base41A.lean`–`Base41O.lean`,
  `ISP/GenPosExists.lean`, `GenPosCor.lean`, `GenPosUse.lean`) and the proof of `ISP.A5_dual_exists` with its
  consequences (`ISP/A5A.lean`–`A5F.lean`, `A5Use.lean`, `A5Use2.lean`), the proofs of Theorem 10.1 of version 4 and of
  Lemmas 10.2 and 11.8, with and without the unicellularity of `𝒱` (`ISP/AllC*.lean`, `RunAll*.lean`, `RunElem*.lean`,
  `RunSin*.lean`), and those of the sentences of Sections 7–9 of version 4 (`Small4A.lean`, `Small4B.lean`) were read in
  full, and so were `PROOF_A5.md` and `PROOF_RUNBLOCK.md`. No error was found in the proofs, and the corrections to this
  documentation are applied. The statement of Theorem 9.8 for every functor and for the functor of a gap datum with
  `k(0) = 0`, with and without part (b), and the presentation lemma were reviewed in the same way, with no problem
  found.
