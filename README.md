# Lean 4 formalization of part of "Attainable lattices after a counterexample to the invariant subspace problem"

**License:** Apache-2.0 (see `LICENSE`).

**Changes from version 12** (Zenodo 10.5281/zenodo.25586880). Like versions 8 to 12, this version accompanies version 4
of the paper (Zenodo 10.5281/zenodo.25511091; `main.tex` sha256
`112336d563a9a2aa82fcf937486aac4e912ed09793e299cae04078d6e2e50aa6`). **Theorem C of version 4** (Theorem 10.1) is now
formalized in full and without a premise (`ISP.allC_full`): for every countable poset `P` and `δ : P → {1, ∞}`, there
are a quasinilpotent operator `T` on `ℓ²` and a lattice isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T` with `dim (M_{S ∪
{p}} ⊖ M_S) = δ(p)` iff `δ⁻¹(1)` is a chain and either `P` is infinite or `δ⁻¹(∞) ≠ ∅`; and then `T` can be chosen to
realize `P` with `dim H_p = δ(p)`. Before, only the necessity was formalized for every countable poset. Theorem F and
Theorem 11.7 of version 3 are special cases (`ISP.thm_wfiff_all`, `ISP.thm_wfiff_realizes_all`) and no longer depend on
a premise. The proof uses, for the chain of the one-dimensional gaps, an operator with small entries above the diagonal
whose closed invariant subspaces are given by the down-sets of the chain; such an operator is constructed here for every
countable chain (`ISP.runBlock_every`). This construction is elementary and does not use canonical systems.
`PROOF_RUNBLOCK.md` is a readable account of the construction and the proof used here. Barría and Davidson (1984)
constructed unicellular operators whose lattices are the ordinal sums `α + X + β*`, where `α` and `β` are countable
ordinals and `X` is one of the few chains then known to be attained. That every countable chain is attained in this way
by a compact quasinilpotent operator, without the bounds on the entries, is contained in a claim of the preprint of Z.
He cited in the paper. That preprint has not been refereed; for the chain of the rational numbers it also gives a matrix
of the form (W1) of Lemma 10.2. If all gaps are infinite-dimensional, the realizations are also contained in a theorem
of Yuan and Ren (Hexagon 2612.04896, Theorem 4); Liu, Guo and Deng realize the same lattices by operators that are not
quasinilpotent. The argument of this construction also proves Lemma 10.2 of version 4 and Lemma 11.8 of version 3, as
stated in the paper (in one statement for every countable chain: the masses, the angles, compactness, quasinilpotence,
(W1), (W2) for every convex set, and (W3) with prescribed `ρ_n`; `ISP.lem_runblock_all`, `ISP.lem_runblock_decay`). The
paper proves Lemma 10.2 by the unicellularity of the operator `𝒱`, which the paper derives from results of Aleman and
Bergman and the Krein–de Branges formula; that `𝒱` is unicellular is not proved here.

**No result of this record depends on a named premise:** every result with a named premise is also proved without it.
The statement `stmt_AB25_unicellular` on the operator `𝒱` was the last one; earlier versions called it the
unicellularity theorem of Aleman and Bergman, which is less exact than the wording above. It is not proved, but it is
only a hypothesis of forms that are kept next to the theorems without it. Also new are, from version 4: a transitive
operator with prescribed decay of its powers (Lemma 7.1, first sentence); Theorem 7.7 as an existence statement; the
example after Proposition 8.5; that `c_1A ⊕ ⋯ ⊕ c_nA` is in general position (Lemma 9.7(a)); the realizations of the
assignments of Corollary 9.2(a), of the first one in (b), and of Examples 9.3 and 9.4 by restrictions of `A ⊕ 2A` and `A
⊕ 2A ⊕ 3A`; and that every cover of a twisted doubling, or of `L(M; k, κ)`, that is not a new (vertical) one lies over a
cover of `M` (Subsection 9.2) (`lean/ISP/SpecSmall4.lean`).

The table in `FORMALIZATION.md` called the form of Lemma 11.8 in versions 6 to 12 (`stmt_runblock`) "Lemma 11.8 in
full"; this form leaves out the clause of (W2) on compressions to intervals, which follows from the rest, as §3 of that
file said. The new statement contains it.

The main theorems of version 4 are lettered differently (see `FORMALIZATION.md`, §1); below, letters refer to versions
1–3 unless version 4 is named. `lean/audit/AxiomsISP.lean` now covers 224 theorems, and the root `lean/ISP.lean` imports
the new assembly `lean/ISP/Main14.lean`. The modules of version 12 in `lean/ISP/` are unchanged; comments in some of
them still call statements premises that are proved now, say that Theorem F, Theorem 11.7 or Lemma 11.8 needs
`stmt_AB25_unicellular`, call the unicellularity of `𝒱` a theorem of Aleman and Bergman, or say of facts that are proved
in later files that they are not proved.

This folder contains a Lean 4 formalization of part of the paper above (titled "Finite attainable lattices after a
counterexample to the invariant subspace problem" in versions 1 and 2): results whose proofs do not use [10], the
preprint Claude (Anthropic), "A counterexample to the invariant subspace problem on ℓ²", Hexagon 2612.00240 (reference
[11] in versions 3 and 4 of the paper, [10] in version 2 and [7] in version 1; denoted [10] below); Theorems A and B for
every operator with the properties that the paper derives for the operator of [10] (the second part of Theorem A for
quasinilpotent such operators); that derivation (§3 of the paper), with the facts about the construction of [10] that
the paper takes from [10] as hypotheses on the operator (operators with these properties are constructed in
`lean/ISP/A5F.lean`); the results of §5.3 (the class `𝒦`) and the remaining results of version 1 for the operators of
[10], on the same terms; and, from version 2 (kept in version 3), all remaining results of version 2 (§7: Lemmas 7.1–7.3
and Theorem 7.5; §8: Theorem 8.1, Corollary 8.2, Theorem 8.4 / Theorem D in full, Proposition 8.5, and Theorem E)
together with §7.3 (dual test vectors), §9 (admissible assignments and doubling, which does not use [10]), §10
(countable posets with finite principal ideals, plus Donoghue's theorem on weighted backward shifts), and §11
(well-founded posets: Theorem 11.1, Corollary 11.2, Lemmas 11.3–11.6, Lemma 11.8, and Theorem 11.7 / Theorem F) of
version 3; three inline examples of the paper (the example after Proposition 5.6, Example 5.8 (iv), and the example
after Theorem 8.4 of versions 2 and 3); the inline example in §9 of version 3 and the statements of its Example 9.6 that
`H_2` is not congruence normal; and parts of Section 8 (Proposition 8.5), Section 9 (finite lattices) and Section 10
(countable posets) of version 4, listed below. The present version accompanies version 4 of the paper; version 7, which
was written for version 3 of the paper (Zenodo 10.5281/zenodo.25404283), is the one cited in version 4. Version 1
(Zenodo 10.5281/zenodo.25381451) was released with version 2 of the paper (Zenodo 10.5281/zenodo.25381446); version 2
(Zenodo 10.5281/zenodo.25393178) added §3, the last sentence of Theorem 6.7, §5.3 and the remaining results of version 1
(Corollary 3.2 and Proposition 5.6 in general form); version 3 (Zenodo 10.5281/zenodo.25404282, released with version 3
of the paper) added Corollary 3.2 and Proposition 5.6 for the operators of the construction; version 4 (Zenodo
10.5281/zenodo.25425103) added Lemmas 7.1–7.3 and Theorem 7.5 (v3: Theorem 7.7) of §7, the sufficiency part and full
equivalence of Theorem 8.4 (Theorem D), Proposition 8.5 (`L_7`), and §9 of version 3; version 5 (Zenodo
10.5281/zenodo.25440457) added §7.3 of version 3 (Lemmas 7.5 and 7.6), Donoghue's theorem on weighted backward shifts,
§10 of version 3 (Theorem 10.1 in full and Lemma 10.2), and §11 of version 3 (Theorem 11.1, Corollary 11.2, Lemmas
11.3–11.6, and Theorem F, the form of Theorem 11.7 with a lattice isomorphism, relative to Lemma 11.8); version 6
(Zenodo 10.5281/zenodo.25445101) added Lemma 11.8 (compact quasinilpotent run block: Hilbert–Schmidt construction,
elementary symmetric function decay, `L²` Volterra operator, maximal nest, and unitary identification, relative to the
Aleman–Bergman unicellularity input `stmt_AB25_unicellular`) and Theorem F directly from `stmt_AB25_unicellular`;
version 7 (Zenodo 10.5281/zenodo.25509314) added three inline examples: the example after Proposition 5.6 (`Lat(A ⊕
cA)`), Example 5.8 (iv) (iterates), and the example after Theorem 8.4 (`diag(α, β) ⊕ A`); version 8 (Zenodo
10.5281/zenodo.25515601), which accompanied version 4 of the paper, added, from Section 9 of version 4, the equivalence
of (ii) and (iii) in Theorem 9.1 with the description of the gap datum, the facts about gap data stated before it, the
lattice part of Corollary 9.2, Subsection 9.2 (apart from one remark), Examples 9.3 and 9.4, the display (5) and Lemmas
9.5 and 9.6, the first sentence of Lemma 9.7(a), the strong limit in Step 3 of the proof of Theorem 9.8 and the lattice
part of the closing paragraph of Section 9, and, from version 3, the inline example in §9 after the definition of
doubling-generated assignments and the statements of Example 9.6 that `H_2` is not congruence normal (the statements
reworded in version 4 are covered by the existing Lean statements, see `FORMALIZATION.md`, §1); version 9 (Zenodo
10.5281/zenodo.25533729), which also accompanied version 4 of the paper, added, from version 4, Proposition 8.5 ((i) and
(iii) without premises and (ii) relative to `stmt_A5_exists`), Theorem 9.8 for the functor of a gap datum with `k(0) =
0` (part (a) and the last two sentences, for bounded `T`, with quasinilpotence of `T|_𝓡` when `T` is quasinilpotent),
Theorem 9.1 (iii) ⇒ (i) (relative to `stmt_genpos_exists`, and, for gap data whose lattice is distributive, relative to
`stmt_A5_exists`), the second sentence of Lemma 9.7(a) (existence, relative to `stmt_A5_exists`), the realization of the
assignments of Corollary 9.2(a), of the first assignment of Corollary 9.2(b) and of Examples 9.3 and 9.4 by
quasinilpotent operators, relative to `stmt_A5_exists`, and the necessity in Theorem 10.1 (Theorem C of version 4) for
every countable poset; version 10 (Zenodo 10.5281/zenodo.25563011), which also accompanied version 4 of the paper, added
part (b) of Theorem 9.8 for the functor of a gap datum with `k(0) = 0`, in generator form, the realization of the second
assignment of Corollary 9.2(b) and of the assignment of Corollary 9.2(c) by quasinilpotent operators, relative to
`stmt_genpos_exists`, and Theorem 9.1 (i) ⇒ (ii), without premises; version 11 (Zenodo 10.5281/zenodo.25581908), which
also accompanied version 4 of the paper, proved `stmt_genpos_exists` (`ISP.genpos_exists`) and with it, without
premises, Theorem 9.1, Theorem B of version 4 as a single statement, the realizations of Corollary 9.2 and of Examples
9.3 and 9.4, the second sentence of Lemma 9.7(a), the equivalence of (i) and (ii) in Theorem 8.4, and that every finite
lattice with at least two elements is isomorphic to `Lat T` for a quasinilpotent operator `T` on `ℓ²`, and added Theorem
9.8 for every functor and the deduction in the last paragraph of Section 9; version 12 (Zenodo 10.5281/zenodo.25586880),
which also accompanied version 4 of the paper, proved `stmt_A5_exists` and `stmt_A5_dual_exists` (`ISP.A5_exists`,
`ISP.A5_dual_exists`) and with them, without premises, the sufficiency in Theorem 8.4 with its last sentence,
Proposition 8.5(ii) of version 4, and Theorems 10.1 and 11.1 and Corollary 11.2 of version 3; it added
`ISP.operator_exists` and Theorem 11.7 of version 3 in its full wording, relative to `stmt_AB25_unicellular`, and
corrected the description of `stmt_thm_wfiff`, which versions 5 to 11 had wrongly called Theorem 11.7 in full (it is
Theorem F); for the present version see "Changes from version 12" above. Numbers refer to version 1 (Zenodo
10.5281/zenodo.25136334) unless stated otherwise; in versions 2 and 3 every formalized statement of version 1 is
unchanged and keeps its number, except Propositions 7.1, 7.2, which are numbered 9.1, 9.2 in version 2 and 12.1, 12.2 in
version 3 (Lemmas 7.1–7.3 and the §8 results new in version 2 keep their numbers in version 3); results of version 4 are
cited with "version 4". The formalized results are:
- Lemma 2.1, Propositions 2.2 and 2.3, Corollary 2.4;
- the main Theorem C (constraints on a pentagon `Lat T ≅ N₅`, including that `N₅` is not attainable on
  a finite-dimensional space);
- the general results Lemma 4.1 (graph criterion), Proposition 4.3 (the invariant subspaces of
  `𝒥_n(B)` for a transitive `B` with persistent powers), Theorem 6.2 (visibility criterion) and
  Propositions 7.1 and 7.2 (the limits of the method), with the hypotheses of the paper;
- the general results Proposition 5.1 (realizing `1 ⊕ 2²`), Proposition 5.2 (adding a least or greatest
  element) and Lemma 6.5 (disjointness of `S₁` and `cA`), with the hypotheses of the paper;
- Theorem 6.7 (the pentagon construction) in the general form of Remark 6.8(ii): with the properties of
  the operator `A` (those of Lemma 6.5) and the conclusion of Lemma 6.3 as hypotheses;
- Lemma 6.3 (a Hilbert hotel for operator ranges);
- Theorem A (first part) and Theorem B for every operator on `ℓ²` with the properties of the operator of
  [10] that the paper proves in §3 (`PropsA5S` in `lean/ISP/Spec6.lean`);
- the second part of Theorem A for every quasinilpotent such operator, and Corollary 4.5 (products of chains)
  in general form;
- §3: Corollary 3.2 and Lemma 3.4 in general form; and, for data satisfying the description of the construction
  of [10] in §2.3 (`D_n ≥ 3` slots, `T_n` nilpotent with a cyclic vector), the facts (P1)–(P4) and condition (S)
  of Definition 2.6 (`IsA5Construction` in `lean/ISP/Spec10.lean`), Lemmas 3.1 and 3.3 for the operator `A` of
  the construction and, when `A` is transitive, Corollary 3.2, Lemma 3.4 (the quasinilpotence under (Q)), the
  properties `PropsA5S` and Theorems A (the second part under (Q)) and B for `A`;
- the last sentence of Theorem 6.7 (the operators of the five intervals), in the general form of Remark 6.8(ii);
- §5.3: Proposition 5.6 (adjoining a disjoint chain) in general form; the class `𝒦` (Definition 5.4), Lemma 5.5
  and Theorem 5.7, and Example 5.8 (i) and (iii), for every operator `A` with the properties that §5 uses
  (`IsKBase` in `lean/ISP/Spec13.lean`) and for the operator of the construction under (Q) when it is transitive
  (Example 5.8 (ii), the Boolean lattices, is a case of the second part of Theorem A);
- for the operator of the construction, when it is transitive: the last sentence of Proposition 5.1,
  Proposition 5.6 (under (Q)), the example of Lemma 6.5, and Theorem 6.7 including its last sentence;
- new in version 2 of the paper (unchanged in version 3, except Theorem 7.5 → 7.7): Lemmas 7.1–7.3 (prescribed decay of
  powers and test vectors), Theorem 7.5 (v3: Theorem 7.7, heterogeneous three-element chain), Theorem 8.1
  (one-dimensional gaps), Corollary 8.2, **Theorem 8.4 (Theorem D)** in full (both necessity and sufficiency: `𝒪(P)`
  with prescribed gap dimensions `δ : P → {1, ∞}` is attainable by a quasinilpotent operator on `ℓ²` iff `δ⁻¹(1)` is a
  chain and `δ⁻¹(∞) ≠ ∅`; without premises, see below), Proposition 8.5 (the non-modular `7`-element lattice `L_7`), and
  Theorem E — completing every numbered/lettered theorem, lemma, proposition and corollary of version 2;
- new in version 3 of the paper (§9, admissible assignments and doubling, no use of [10]): Theorem 9.1 (Day
  doubling preserves admissibility iff (D1)–(D3)), Lemma 9.2 (doubling-generated ⇒ bad-pair-free), Proposition 9.3
  (semimodular lattices), Theorem 9.4 (doubling-generated characterization for quotient-bad-pair-free, semimodular
  and modular lattices, plus a `14`-element counterexample; without the computer-search clause `|L| ≤ 13`),
  Proposition 9.5 (twisted doubling `M[C; R]`), and Example 9.6 (`H_2`);
- new in version 3 of the paper (§7.3 and §10): Lemma 7.5 (`ker T_n = ℂ k_n` under (P7) and the `ran T_n^*`
  criterion), Lemma 7.6 (dual test vectors `φ_n^{(t)}`, finite-stage estimates and WOT limits `W_(s)` under
  `(S^*_v)`, completing all of §7 of version 3), Donoghue's theorem on weighted backward shifts on `ℓ²`,
  Lemma 10.2 (path expansion and high-index tail bound on convex `V`), and **Theorem 10.1** in full (both
  necessity and sufficiency: for a countable poset `P` with finite principal ideals and `δ : P → {1, ∞}`, `P`
  with gap dimensions `δ` is realized by a quasinilpotent operator on `ℓ²` iff `δ⁻¹(1)` is a chain and either
  `P` is infinite or `δ⁻¹(∞) ≠ ∅`);
- new in version 3 of the paper (§11, well-founded posets): adjoint duality for `RealizesCountable`, necessity of
  **Theorem 11.7 / Theorem F** for both well-founded and co-well-founded countable posets (without [10] or
  Aleman–Bergman), Lemmas 11.3–11.6 (quasinilpotence, well-founded path expansion with `s_i = 12 π(i)²`, graph exclusion
  `lem:Aprime`, and `R`-component bound `lem:Rcomp`), **Theorem 11.1** in full (every countable well-founded poset with
  `δ⁻¹(1)` a chain of order type `< ω · 2` and either `P` infinite or `δ⁻¹(∞) ≠ ∅`, plus all-`∞` realizations for
  nonempty well-founded and co-well-founded countable posets — without Aleman–Bergman), **Corollary 11.2** (every `{1,
  ∞}` gap pattern on the chain `ω + 2 = 𝒪(ω + 1)`), **Lemma 11.8** (compact quasinilpotent run block `𝔚` with
  `(W1)`–`(W3)`; `ISP.lem_runblock_decay`), and **Theorem 11.7 / Theorem F** in full for well-founded and
  co-well-founded countable posets (`ISP.thm_wfiff_all` in the form of Theorem F, `ISP.thm_wfiff_realizes_all` in the
  wording of Theorem 11.7), all without a premise;
- three inline examples: the example after Proposition 5.6 (`Lat(A ⊕ cA) = {L₁ ⊕ L₂ : L₁, L₂ ∈ {0, ℓ²}}` for
  `0 < c ≠ 1`, although `A` and `cA` both have spectrum `{0}`) and Example 5.8 (iv) (the iterates
  `1 ⊕ ({p} ⊔ C_n) ⊕ 1` and `(1 ⊕ (P₁ ⊔ C_n)) ⊔ C_{n'}` are attainable), for every operator `A` with the
  properties `IsKBase` and for the operator of the construction under (Q) when it is transitive; and the example
  after Theorem 8.4 (new in version 2: `diag(α, β) ⊕ A` realizes the three-element antichain with gaps
  `(1, 1, ∞)` for nonzero `α ≠ β`), for every transitive quasinilpotent operator `A` on an infinite-dimensional
  space and for the operator of the construction under (S) and (Q) when it is transitive;
- from §9 of version 3: the inline example after the definition of doubling-generated assignments (`(∞, 1, ∞)` on
  `N_5`, the assignment of Proposition 8.5 on `L_7`, and the lattices of Proposition 5.2 with the gap assignments of
  its operators are doublings) and the statements of Example 9.6 that `H_2` is not congruence normal;
- from Section 8 of version 4: **Proposition 8.5** (operators that are not quasinilpotent; `P` a finite poset, `δ : P →
  {1, ∞}`): (i), without premises: if a bounded operator on `ℓ²` has a lattice isomorphism of `𝒪(P)` onto `Lat T` with
  gap dimensions `δ`, then `δ⁻¹(∞) ≠ ∅` and every cover-connected component of `δ⁻¹(1)` is a chain (this condition is
  also sufficient by Corollary 1.2 of T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo
  10.5281/zenodo.25516295) and the paragraph after it; this is not formalized here; the equivalence is
  `FinInv.nonqn_iff` in version 5 of the Lean record of that paper (Zenodo 10.5281/zenodo.25592516)); (ii), without
  premises (`ISP.prop_nonqn_suff_all`): if `δ⁻¹(∞) ≠ ∅` and `δ⁻¹(1) ∩ K` is a chain for every connected component `K` of
  `P`, a bounded operator on `ℓ²` realizes `P` with `dim H_p = δ(p)`; (iii), without premises: `V = {a < p, a < q}` with
  gaps `(∞; 1, 1)`, and likewise `V^op`, is attained by a bounded operator on `ℓ²` iff some transitive operator on `ℓ²`
  has at least two points in its spectrum (neither side is asserted);
- from Section 9 of version 4 (finite lattices, no use of [10]): **Theorem 9.1**, (ii) ⇔ (iii) (an assignment of `1` or
  `∞` to the covers of a finite lattice is admissible iff it is isomorphic to `L(M; k, κ)` for a gap datum `(M; k, κ)`),
  with the description of the datum and in both forms of admissibility (the three conditions of version 4,
  `IsAdmissible3`, and the four of version 3, `IsAdmissible`, whose (A3) and (A4) are (A2) and (A3) of version 4), and
  (i) ⇒ (ii), without premises (an assignment realized by a quasinilpotent operator on `ℓ²` is admissible; contained in
  Theorem 8.1 and Corollary 8.2(a)), and (iii) ⇒ (i), also without premises, see below; the facts about gap data stated
  before it, and that `L(M; k, κ)` is a lattice; Corollary 9.2 (the lattice part: the data and lattices of its proof);
  Subsection 9.2 (gap data with `k ≤ 1` are twisted doublings; congruences generated by vertical covers; covers that are
  not new or vertical lie over covers of `M`); Examples 9.3 (`H_2`) and 9.4 (`16` elements), whose assignments are not
  obtained by iterating Day's doublings, and doublings and twisted doublings, respectively; the display (5) and Lemmas
  9.5 and 9.6, for every bounded operator `T` under the other hypotheses of §9.4 (more general than the paper, which
  assumes `T` quasinilpotent), with the theorem of Fillmore and Williams that an operator range of finite codimension is
  closed; the first sentence of Lemma 9.7(a) (general position of a quasinilpotent realization of a finite poset with
  infinite-dimensional gaps); the strong limit in Step 3 of the proof of Theorem 9.8, for every bounded operator between
  Hilbert spaces; and the lattice part of the closing paragraph of Section 9 (for a finite poset `P` whose `1`-labelled
  points form a chain `Ξ ≠ P`, `𝒪(P)` with its gap assignment is `L(𝒪(P ∖ Ξ); k, κ)`, with the down-sets described as in
  the paper) and the deduction there of the equivalence of (i) and (ii) in Theorem 8.4 for every `δ` from Theorem 8.4
  for `δ ≡ ∞`;
- from Section 9 of version 4 (realizing functors): **Theorem 9.8** in full, for every functor `F : M → Mod` with `F(0)
  = 0` and without premises (`stmt_thm_functor_all_lat`): for `T` in general position for an isomorphism `m ↦ H_m` of
  `M` onto `Lat T` with only infinite-dimensional gaps, and for `r ≥ 1` with `z^r F(m) = 0` for all `m`, there is a
  separable Hilbert space `𝓡 ⊆ H`, continuously included, with `T^r H ⊆ 𝓡` and `T 𝓡 ⊆ 𝓡`, with part (a), with
  isomorphisms `𝒴_m/𝒳_m ≅ F(m)`, natural in `m`, under which `T` acts as `z` (part (b)), and with `Lat(T|_𝓡) ≅ L(F)`;
  `T|_𝓡` is quasinilpotent if `T` is. The gap dimensions are given for every `F`, not only for uniserial `F(m)`: `dim U'
  − dim U` for `(m, U) ≤ (m, U')`, and infinite for different `m`. Without the statements on `Lat(T|_𝓡)` and on
  quasinilpotence this is Theorem 5.3 of T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo
  10.5281/zenodo.25516295) (`stmt_thm_functor_all`);
- from Section 9 of version 4, for gap data: **Theorem 9.8** for the functor of a gap datum with `k(0) = 0`: parts (a)
  and (b) and the last two sentences, for bounded `T`, with quasinilpotence of `T|_𝓡` when `T` is quasinilpotent
  (`Lat(T|_𝓡) ≅ L(F) ≅ L(M; k, κ)`, the gaps `(m, U) ⋖ (m, U')` are one-dimensional and all other gaps are
  infinite-dimensional, for `T` in general position; part (b), the isomorphisms `𝒴_m/𝒳_m ≅ F(m)` of `ℂ[z]`-modules,
  natural in `m`, under which `T` acts as `z`, in generator form); **Theorem 9.1**, (iii) ⇒ (i) (every assignment
  isomorphic to `L(M; k, κ)` for a gap datum is realized by a quasinilpotent operator on `ℓ²`), without premises
  (`ISP.thm_gap_iii_i_all`); with (i) ⇒ (ii) and (ii) ⇔ (iii), this gives **Theorem B** of version 4 (`δ` is realized by
  a quasinilpotent operator on `ℓ²` iff it is admissible), without premises (`ISP.thmB_v4`); the second sentence of
  Lemma 9.7(a) (existence of operators in general position for finite distributive lattices); and the realization of the
  assignments of Corollary 9.2(a), (b) and (c) and of Examples 9.3 and 9.4 by quasinilpotent operators on `ℓ²`, all
  without premises;
- the conclusion of Lemma 9.7(b) of version 4, as it is used in the proof of Theorem 9.1 (`stmt_genpos_exists`,
  `ISP.genpos_exists`), without premises: for every finite lattice `M` with at least two elements, there are a
  quasinilpotent operator on `ℓ²` and an isomorphism of `M` onto its lattice of closed invariant subspaces, with only
  infinite-dimensional gaps, for which the operator is in general position; and its consequences: **Theorem 8.4**, (i) ⇔
  (ii), for every finite poset (`ISP.thmDist_all`; not the last sentence of Theorem 8.4, on an orthogonal decomposition
  with `dim H_p = δ(p)`, which is `ISP.thmDist_suff_all`, see the next item); every finite lattice with at least two
  elements is isomorphic to `Lat T` for a quasinilpotent operator `T` on `ℓ²` with only infinite-dimensional gaps
  (`ISP.finite_lattice_realized`), in particular every finite chain with at least two elements and every finite product
  of finite chains that has at least two elements (the last sentences of Theorem 4.4 and Corollary 4.5); there is a
  quasinilpotent operator on `ℓ²` without nontrivial closed invariant subspaces
  (`ISP.exists_transitive_quasinilpotent`); and, for every functor `F` as in Theorem 9.8 on a finite lattice with at
  least two elements, `L(F)` is isomorphic to `Lat S` for a quasinilpotent operator `S` on a separable Hilbert space
  (`ISP.functor_lattice_realized`);
- the statements that collect what the proofs of this record take from the construction of [10] (`stmt_A5_exists`,
  `stmt_A5_dual_exists`), without premises (`ISP.A5_exists`, `ISP.A5_dual_exists`): for every positive sequence `ρ`
  there are data `D_n`, `T_n`, `τ_n`, `ε_n`, … as in §2.3 of the paper with (P1)–(P4), (S), (Q), the consequences of
  (P7) that are used, and the bounds for the decay of the powers, whose limit operator `A` on `ℓ²` has no nontrivial
  closed invariant subspaces, and vectors `u ∉ ran T_1` and `v ∉ ran T_1^*` with `(S_u)` and `(S^*_v)`; with them,
  without premises, the sufficiency in Theorem 8.4 with its last sentence (a quasinilpotent operator on `ℓ²` that
  realizes `P` with `dim H_p = δ(p)`; `ISP.thmDist_suff_all`), Proposition 8.5(ii) of version 4
  (`ISP.prop_nonqn_suff_all`), and, from version 3, Theorem 10.1 (countable posets with finite principal ideals;
  `ISP.thm_countable_all`), Theorem 11.1 (`ISP.thm_wellfounded_all`) and Corollary 11.2 (`ISP.cor_omega2_all`); and,
  without premises, that there is one transitive quasinilpotent operator `A` on `ℓ²` with `‖A‖ ≤ 1` for which Lemma 3.4,
  Theorem 4.4, Corollary 4.5, Propositions 5.1 and 5.6, Theorem 5.7, the second lattice of Example 5.8 (iv), the
  examples on `A ⊕ cA` and `diag(α, β) ⊕ A`, the example of Lemma 6.5, Theorem 6.7 in the form of Theorem B of versions
  1–3 (the pentagon; for some `x₁` and `U` as in Lemma 6.3, without the sentences on similarity), Theorem 7.7 (7.5 in
  version 2) and Proposition 8.5 of versions 2 and 3 hold (`ISP.operator_exists`), and Example 5.8 (i), (iii) and the
  first lattice of (iv) (`ISP.ex_K_all`, `ISP.ex_K_iter_all`);
- from Section 10 of version 4: **Theorem 10.1** (Theorem C of version 4) in full, without a premise (`ISP.allC_full`):
  for every countable poset `P` and `δ : P → {1, ∞}`, there are a quasinilpotent operator `T` on `ℓ²` and a lattice
  isomorphism `S ↦ M_S` of `𝒪(P)` onto `Lat T` with `dim (M_{S ∪ {p}} ⊖ M_S) = δ(p)` iff `δ⁻¹(1)` is a chain and either
  `P` is infinite or `δ⁻¹(∞) ≠ ∅`; and then `T` can be chosen to realize `P` with `dim H_p = δ(p)`; every countably
  infinite chain is realized by a compact quasinilpotent operator on `ℓ²` with one-dimensional spaces `H_p`
  (`ISP.chain_one_compact_all`); and Lemma 10.2 of version 4 and Lemma 11.8 of version 3, as stated in the paper (in one
  statement for every countable chain: the masses, the angles, compactness, quasinilpotence, (W1), (W2) for every convex
  set, and (W3) with prescribed `ρ_n`; `ISP.lem_runblock_all`, `ISP.lem_runblock_decay`); from Sections 7, 8 and 9 of
  version 4 also: a transitive operator with prescribed decay of its powers (Lemma 7.1, first sentence); Theorem 7.7 as
  an existence statement; the example after Proposition 8.5; that `c_1A ⊕ ⋯ ⊕ c_nA` is in general position (Lemma
  9.7(a)); the realizations of the assignments of Corollary 9.2(a), of the first one in (b), and of Examples 9.3 and 9.4
  by restrictions of `A ⊕ 2A` and `A ⊕ 2A ⊕ 3A`; and that every cover of a twisted doubling, or of `L(M; k, κ)`, that is
  not a new (vertical) one lies over a cover of `M` (Subsection 9.2).

The paper takes the description of the construction in §2.3, the facts (P1)–(P7) about it and the transitivity of its
operators ([10, Theorem 1.1]) from [10]. What the proofs of this record use of it is stated as `stmt_A5_exists` and
`stmt_A5_dual_exists`, which are proved here. The theorems on the operators of the construction (§3 and the results of
§§4–8 for these operators) have these facts as hypotheses on the operator. The unicellularity of the rank-one
canonical-system Volterra operator `𝒱` on `𝒦 ⊆ L²(0, L + 1)`, which the paper derives from results of Aleman and Bergman
(reference `[1]` in versions 3 and 4) and the Krein–de Branges formula, is not proved here; the forms that have it as a
hypothesis (`stmt_AB25_unicellular`, `stmt_AB25_unicellular_chain`) are kept, and no result depends on it. With this,
all six main theorems (A–F) and every numbered theorem, lemma, proposition, and corollary of version 3 are formalized
(omitting only the `|L| ≤ 13` computer-search clause of Theorem 9.4). Of version 4, all six main theorems (A–F) are
formalized; Theorems B and C of version 4, which cover every finite lattice and every countable poset, are `ISP.thmB_v4`
and `ISP.allC_full`. The input from Lemma 9.7(b) of version 4 used in Theorem 9.1 (iii) ⇒ (i) (operators on `ℓ²` in
general position for every finite lattice with at least two elements) is stated as `stmt_genpos_exists` and proved here
(`ISP.genpos_exists`). It is the case Σ = {0}, ℋ' = 0 of Theorem 4.1 of T. S. Tomar, "Operators with finitely many
invariant subspaces" (Zenodo 10.5281/zenodo.25516295). The construction follows Liu and Guo, whose work develops the
construction of [10]; it starts from finite-dimensional models and does not use the existence of a transitive operator.
The negative answer to the invariant subspace problem for `ℓ²` is a result of [10], and the realization of every finite
lattice with at least two elements by a quasinilpotent operator on `ℓ²` is a theorem of Liu and Guo, also proved by Yuan
and Ren (Hexagon 2612.04896, Theorem 4); neither is new here. According to their manuscript, Liu and Guo have formalized
their theorem on finite lattices in Lean 4 (`github.com/liushanshan999/invariant-subspace-lattices`, commit `503c8f7`,
`JoinTheorem.explicit` in `operator-powers/JoinTheorem.lean`): every finite lattice with at least two elements is `Lat
T` for a quasinilpotent operator `T` on `ℓ²` with infinite-dimensional gaps. As stated there, the theorem does not
contain general position, which is part of `stmt_genpos_exists`. According to the page of the repository
`github.com/CoolRmal/transitive-operators`, Y. Lin has formalized in Lean 4 that there is a quasinilpotent operator on
`ℓ²` without nontrivial closed invariant subspaces (`spectra_seqLp` for `p = 2` and the set `{0}`). We have not built
the files of either repository, and nothing in this record uses them. Not formalized are the remarks, the discussions in
§7.3 and §7.4 of version 1 (§12.3 and §12.4 of version 3), the unnumbered paragraph at the end of §8 showing that, for
`L = O(P)`, admissibility is condition (ii) of Theorem 8.4, the `|L| ≤ 13` computer-search clause of Theorem 9.4 and the
last sentence of Example 9.6 of version 3 (`H_2` is the smallest case and the only one with `14` elements), which rest
on a computer search, and, of version 4, the application of Proposition 8.5(iii) to the transitive operators with
`|σ(B)| ≥ 2` claimed in recent drafts, Lemma 9.7(b) itself (see above), and Lemmas 10.3–10.5 in their printed form (the
formal proof has its own versions). All theorems use only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no `native_decide`. The inventory is **`FORMALIZATION.md`**.

## Layout
- `lean/ISP/Spec.lean`, `Spec2.lean`, …, `Spec23.lean`, `SpecEx.lean`, `SpecEx9.lean`, `SpecGap.lean`, `SpecGapEx.lean`,
  `SpecGapChain.lean`, `SpecGenPos.lean`, `SpecStrongLim.lean`, `SpecNonQn.lean`, `SpecNonQn2.lean`, `SpecFunctor.lean`,
  `SpecFunctorPres.lean`, `SpecGenPosDist.lean`, `SpecGapReal.lean`, `SpecGapReal2.lean`, `SpecGapNec.lean`,
  `SpecCountAll.lean`, `SpecFunctorB.lean`, `SpecFunctorAll.lean`, `SpecThmFin.lean`, `SpecThmDistInf.lean`: definitions
  and the statements `stmt_*` (no proofs).
- `lean/ISP/ThmD.lean`: Lemma 2.1 and Theorem C (Lean names `thmD`, `stmt_thmD` follow its LaTeX label `thmD`).
- `lean/ISP/MatLin.lean`, `MatJordan.lean`, `MatFin.lean`, `Matrices.lean`: Proposition 2.2.
- `lean/ISP/Dichotomy.lean`: Proposition 2.3 and Corollary 2.4 (assembled in `lean/ISP/Main.lean`).
- `lean/ISP/Graph.lean`: Lemma 4.1.
- `lean/ISP/JordanAux.lean`, `JordanCoord.lean`, `Jordan.lean`: Proposition 4.3.
- `lean/ISP/Sec67.lean`: Theorem 6.2 and Propositions 7.1, 7.2.
- `lean/ISP/PropV.lean`: Proposition 5.1.
- `lean/ISP/AddTopAux.lean`, `AddTopA.lean`, `AddTopB.lean`, `AddTop.lean`: Proposition 5.2.
- `lean/ISP/DisjointAux.lean`, `Disjoint.lean`: Lemma 6.5.
- `lean/ISP/PentagonAux.lean`, `Pentagon.lean`: Theorem 6.7 (general form).
- `lean/ISP/HotelDouglas.lean`, `HotelBands.lean`, `HotelSecularReal.lean`, `HotelSecularOp.lean`,
  `HotelSecular.lean`, `HotelForm.lean`, `HotelAssembly.lean`: Lemma 6.3 (assembled in `lean/ISP/Main.lean`).
- `lean/ISP/ThmAB.lean`: Theorem A (first part), and Theorem B (assembled in `lean/ISP/Main.lean`).
- `lean/ISP/NecA.lean`, `NecB.lean`, `NecFull.lean`: Theorem 8.1 of version 2; `lean/ISP/CorNecAux.lean`,
  `CorNec.lean`, `CorNecEAux.lean`, `CorNecE.lean`: Corollary 8.2, Theorem E and the necessity part of
  Theorem 8.4 (all assembled in `lean/ISP/Main.lean`).
- `lean/ISP/SpecSepAux.lean`, `SpecSep.lean`, `ProductsTensor.lean`, `ProductsQN.lean`, `Products.lean`,
  `ProductsAttain.lean`: Corollary 4.5 (general form) and the second part of Theorem A (assembled in
  `lean/ISP/Main.lean`).
- `lean/ISP/WotCluster.lean`: Corollary 3.2 (general form); `lean/ISP/Abasic.lean`: Lemma 3.4 (general form)
  and the properties `PropsA5S` from basic ones.
- `lean/ISP/LevelEstimateAux.lean`, `LevelEstimate.lean`, `PersistentAux.lean`, `PersistentAux2.lean`,
  `Persistent.lean`, `Ratios.lean`: Lemmas 3.1 and 3.3 for the construction; `lean/ISP/Construction.lean`:
  Lemma 3.4, the properties `PropsA5S` and Theorems A and B for the construction (all assembled in
  `lean/ISP/Main.lean`).
- `lean/ISP/PentagonLast.lean`: the last sentence of Theorem 6.7 (general form).
- `lean/ISP/DisjointChainAux.lean`, `DisjointChainSplit.lean`, `DisjointChainReal.lean`, `DisjointChain.lean`:
  Proposition 5.6 (general form).
- `lean/ISP/KClassBase.lean`, `KClassChain.lean`, `KClassStep.lean`: Lemma 5.5 and Theorem 5.7 (the class `𝒦`);
  `lean/ISP/KExamplesAux.lean`, `KExamples.lean`: Example 5.8; `lean/ISP/KConstruction.lean`: the properties of
  §5.3 for the operator of the construction; `lean/ISP/ConstructionV1.lean`: Proposition 5.1 (last sentence),
  Lemma 6.5 (example) and Theorem 6.7 for that operator; `lean/ISP/ConstructionV2.lean`: Corollary 3.2 and
  Proposition 5.6 for that operator (all assembled in `lean/ISP/Main2.lean`).
- `lean/ISP/DistDecay.lean`, `LevelEstimateAdj.lean`, `HatStar.lean`, `DistTestVec.lean`, `DistW2Aux.lean`,
  `DistW2.lean`, `DistTVBase.lean`: Lemmas 7.1–7.3 and `TVBase` for the construction of [10];
  `lean/ISP/DistTransport.lean`, `DistOpAux.lean`, `DistOp.lean`, `DistLimits.lean`, `DistTriPow.lean`,
  `DistCaseOne.lean`, `DistStep1Aux.lean`, `DistStep1Bounds.lean`, `DistStep1.lean`, `DistStep2.lean`,
  `DistRealizes.lean`, `DistDataExists.lean`: sufficiency and full equivalence of Theorem 8.4 (Theorem D),
  assembled in `lean/ISP/Main3.lean`.
- `lean/ISP/DoubAdm.lean`, `DoubCore.lean`, `DoubF3.lean`, `DoubTwisted.lean`, `DoubDual.lean`, `DoubSemimod.lean`,
  `DoubQuot.lean`, `DoubQuotLift.lean`, `DoubQuotAdm.lean`, `DoubThm.lean`: §9 of version 3 (Theorems 9.1 and 9.4,
  Lemma 9.2, Propositions 9.3 and 9.5, Example 9.6 `H_2`).
- `lean/ISP/ThmHeteroAux.lean`, `ThmHetero.lean`: Theorem 7.5 (v3: Theorem 7.7); `lean/ISP/PropL7Aux.lean`,
  `PropL7Lat.lean`, `PropL7.lean`: Proposition 8.5 (`L_7`), all assembled in `lean/ISP/Main4.lean`.
- `lean/ISP/DualKer.lean`, `DualW2Aux.lean`, `DualW2.lean`: §7.3 of version 3 (Lemmas 7.5 and 7.6, dual test
  vectors and `W_2*` limits).
- `lean/ISP/Donoghue.lean`: Donoghue's theorem on weighted backward shifts on `ℓ²`; `lean/ISP/CountNec.lean`:
  necessity of Theorem 10.1 (and downset-isomorphism invariance); `lean/ISP/CountPathAux.lean`,
  `CountPathBounds.lean`, `CountPath.lean`: Lemma 10.2; `lean/ISP/CountOpAux.lean`, `CountOp.lean`,
  `CountTransport.lean`, `CountDataExists.lean`, `CountRealizesBound.lean`, `CountRealizesInf.lean`,
  `CountRealizesOne.lean`, `CountRealizesAux.lean`, `CountRealizes.lean`: sufficiency and full equivalence of
  Theorem 10.1, all assembled in `lean/ISP/Main5.lean`.
- `lean/ISP/WFNec.lean`: adjoint duality and necessity of Theorem 11.7 / Theorem F; `lean/ISP/WFDualSupply.lean`: dual
  test-vector supply; `lean/ISP/WFOpAux.lean`, `WFQn.lean`: Lemma 11.3; `lean/ISP/WFPathAux.lean`, `WFPathBounds.lean`,
  `WFPath.lean`: Lemma 11.4; `lean/ISP/WFAprime.lean`: Lemma 11.5; `lean/ISP/WFRcompAux.lean`, `WFRcompInf.lean`,
  `WFRcomp.lean`: Lemma 11.6; `lean/ISP/WFOrder.lean`, `WFFinData.lean`, `WFFinAux.lean`, `WFFinBound.lean`,
  `WFFinStep1.lean`, `WFFinStep2.lean`, `WFFinRealizes.lean`: Theorem 11.1 for finite `δ⁻¹(1)`;
  `lean/ISP/WFOmegaOrd.lean`, `WFOmegaSpec.lean`, `WFOmegaBlocks.lean`, `WFOmegaData.lean`, `WFOmegaZeta.lean`,
  `WFOmegaBound.lean`, `WFOmegaStep1.lean`, `WFOmegaSuccOne.lean`, `WFOmegaTK.lean`, `WFOmegaSuccInf.lean`,
  `WFOmegaDonoghue.lean`, `WFOmegaLimit.lean`, `WFOmegaRealizes.lean`: Theorem 11.1 in full and Corollary 11.2 (`ω +
  2`); `lean/ISP/WFThmFRun.lean`, `WFThmFBlocks.lean`, `WFThmFData.lean`, `WFThmFStep1.lean`, `WFThmFSuccInf.lean`,
  `WFThmFSucc.lean`, `WFThmFLift.lean`, `WFThmFRealizes.lean`: Theorem F relative to Lemma 11.8, all assembled in
  `lean/ISP/Main6.lean`.
- `lean/ISP/RunBlockMass.lean`, `RunBlockHS.lean`, `RunBlockElem.lean`, `RunBlockIntervals.lean`,
  `RunBlockVolterra.lean`, `RunBlockSigma.lean`, `RunBlockNest.lean`, `RunBlockLat.lean`: §11.1 of version 3 (Lemma 11.8
  from `stmt_AB25_unicellular`, and Theorem F directly from `stmt_AB25_unicellular`, assembled in
  `lean/ISP/Main7.lean`).
- `lean/ISP/ExDisj.lean`: the example after Proposition 5.6; `lean/ISP/ExIter.lean`: Example 5.8 (iv);
  `lean/ISP/ExAnti.lean`: the example after Theorem 8.4; all assembled, with their forms for the operator of the
  construction, in `lean/ISP/ExMain.lean`.
- `lean/ISP/Ex9Dbl.lean`, `Ex9AddTop.lean`: the inline example in §9 of version 3; `lean/ISP/Ex9H2.lean`: the
  statements of Example 9.6 of version 3 that `H_2` is not congruence normal (assembled in `lean/ISP/Ex9Main.lean`).
- `lean/ISP/GapCore.lean`, `GapAdm.lean`, `GapIII.lean`, `GapA4.lean`, `GapThm.lean`, `GapQuot.lean`,
  `GapClass.lean`, `GapRho.lean`, `GapII.lean`: gap data and Theorem 9.1, (ii) ⇔ (iii), of version 4;
  `lean/ISP/GapNecA.lean`, `GapNecB.lean`: Theorem 9.1, (i) ⇒ (ii) (assembled in `lean/ISP/Main11.lean`);
  `lean/ISP/GapDoub.lean`: Subsection 9.2; `lean/ISP/GapEx1.lean`: Corollary 9.2 (lattice part);
  `lean/ISP/GapIter.lean`, `GapEx2.lean`: Examples 9.3 and 9.4 (all assembled in `lean/ISP/GapMain.lean`).
- `lean/ISP/GenPosA.lean`: the display (5) of version 4; `lean/ISP/GenPosB.lean`, `GenPosD.lean`: Lemma 9.5;
  `lean/ISP/GenPosE.lean`: the theorem of Fillmore and Williams; `lean/ISP/GenPosF.lean`: Lemma 9.6;
  `lean/ISP/GenPosC.lean`: Lemma 9.7(a), first sentence; `lean/ISP/GenPosG.lean`: auxiliary lemmas toward
  Theorem 9.8 (injectivity of `T` and `T_m^*`);
  `lean/ISP/StrongLimA.lean`: the strong limit in Step 3 of the proof of Theorem 9.8.
- `lean/ISP/GapChainA.lean`, `GapChainB.lean`, `GapChainC.lean`: the lattice part of the closing paragraph of Section 9
  of version 4; `lean/ISP/ThmDistInfA.lean`, `ThmDistInfB.lean`: the deduction there of Theorem 8.4, (i) ⇔ (ii), for
  every `δ` from the case `δ ≡ ∞`; `lean/ISP/ThmFin.lean`: Theorem B of version 4, relative to `stmt_genpos_exists`
  (without this premise in `GenPosCor.lean`).
- `lean/ISP/NonQnA.lean`, `NonQnB.lean`: Proposition 8.5(i) of version 4; `lean/ISP/NonQn2A.lean`, `NonQn2B.lean`,
  `NonQn2C.lean`, `NonQn2D.lean`: Proposition 8.5(ii); `lean/ISP/NonQnVA.lean`, `NonQnVB.lean`, `NonQnVC.lean`:
  Proposition 8.5(iii).
- `lean/ISP/FunctorBase.lean`, `FunctorStep1.lean`, `FunctorStep2.lean`, `FunctorStep3.lean`, `FunctorStep3b.lean`,
  `FunctorStep3c.lean`, `FunctorStep4.lean`, `FunctorStep5.lean`, `FunctorStep5b.lean`, `FunctorStep6.lean`,
  `FunctorSynth.lean`, `FunctorMain.lean`, `FunctorGlueA.lean`, `FunctorGlueB.lean`, `FunctorGlueC.lean`: Theorem 9.8 of
  version 4 for the functor of a gap datum with `k(0) = 0`, part (a) and the last two sentences (`FunctorGlue*`: the
  presentation of Step 1, `stmt_gap_presentation`); `lean/ISP/FunctorIIIA.lean`, `FunctorIIIB.lean`, `FunctorIIIC.lean`:
  Theorem 9.1 (iii) ⇒ (i); `lean/ISP/FunctorIIID.lean`: the second sentence of Lemma 9.7(a);
  `lean/ISP/FunctorIIID2.lean`: Theorem 9.1 (iii) ⇒ (i) for distributive `M`; `lean/ISP/FunctorIIIE.lean`: the
  realizations of Corollary 9.2(a), of the first assignment of Corollary 9.2(b) and of Examples 9.3 and 9.4, relative to
  `stmt_thm_functor_gap` (`…_real_of`); `lean/ISP/FunctorFinal.lean`: `thm_functor_gap`, `thm_gap_iii_i`,
  `thm_gap_iii_i_dist` and the realizations `gapcases_a_real`, `gapcases_b_real`, `ex_H2_real` and `ex_sixteen_real`;
  `lean/ISP/FunctorIIIF.lean`: the realizations of the second assignment of Corollary 9.2(b) and of the assignment of
  Corollary 9.2(c), relative to `stmt_genpos_exists` (`gapcases_b2_real`, `gapcases_c_real`).
- `lean/ISP/FunctorB0.lean`, `FunctorB1.lean`, `FunctorB2.lean`, `FunctorB3.lean`: Theorem 9.8 of version 4 for the
  functor of a gap datum with `k(0) = 0`, including part (b) in generator form (`thm_functor_gap_b`);
  `lean/ISP/FunctorBImp.lean`: `thm_functor_gap_of_b` (`stmt_thm_functor_gap_b` implies `stmt_thm_functor_gap`).
- `lean/ISP/FunctorAllA.lean`, `FunctorAllB.lean`, `FunctorAllC.lean`, `FunctorAll.lean`: Theorem 9.8 of version 4 for
  every functor (a presentation of `F` by generators; the isomorphisms `𝒴_m/𝒳_m ≅ F(m)`, `Lat(T|_𝓡) ≅ L(F)` and the gap
  dimensions; the construction of `𝓡` applied to the presentation; the two theorems).
- `lean/ISP/Base41A.lean`, `Base41B.lean`, …, `Base41O.lean`, `GenPosExists.lean`: the proof of `stmt_genpos_exists`
  (preparations: A–C; levels: D; the joining lemma: E–G; detection: H; the step for one relation: I; one step of the
  recursion: J; isometries into `ℓ²`: K; the limit operator: L; its subspaces: M; pairs of vectors: N; the lattice and
  general position: O; the theorem: `GenPosExists`). `PROOF_GENPOS.md` is a readable account of this proof, with a table
  of the Lean names.
- `lean/ISP/GenPosCor.lean`, `GenPosUse.lean`: the consequences without premises: Theorem B of version 4, Theorem 9.1
  (iii) ⇒ (i), the realizations of Corollary 9.2 and of Examples 9.3 and 9.4, Theorem 8.4 (i) ⇔ (ii), finite lattices,
  and functors.
- `lean/ISP/A5A.lean`, …, `A5F.lean`: the proof of `stmt_A5_dual_exists` and `stmt_A5_exists` (one step with the
  multipliers `−1` and `1`: A; the data of §2.3 with (P1)–(P3) and (P7): B; the limit operator: C; that it has no
  nontrivial closed invariant subspaces: D; the recursion with all bounds: E; the remaining conditions and the two
  theorems: F). They use the modules `lean/ISP/Base41*.lean`. `PROOF_A5.md` is a readable account of this proof, with a
  table of the Lean names. `lean/ISP/A5Use.lean`: the consequences without premises, and Theorem 11.7 of version 3 in
  full, relative to `stmt_AB25_unicellular` (without it: `RunElemMain.lean`). `lean/ISP/A5Use2.lean`: one operator with
  most of the properties that the paper proves for the operator of [10] (listed above), and Example 5.8 (i), (iii) and
  the first lattice of (iv), without premises.
- `lean/ISP/SpecAllC.lean`, `AllCOp.lean`, `AllCQn.lean`, `AllCPath.lean`, `AllCEst.lean`, `AllCPow.lean`,
  `AllCTv.lean`, `AllCCapA.lean`, `AllCAbs.lean`, `AllCCapB.lean`, `AllCRun.lean`, `AllCRunB.lean`, `AllCLat.lean`,
  `AllCData.lean`, `AllCMain.lean`: Theorem 10.1 of version 4 for every countable poset from a run block of the chain
  `δ⁻¹(1)` (statements; the operator and Lemma 10.3; Lemma 10.4; Lemma 10.5; convex sets of one-dimensional blocks, and
  run blocks for finite chains, `ω` and duals; the lattice; the recursion; the theorems). `lean/ISP/SpecRunElem.lean`,
  `RunElemA.lean`, `RunElemB.lean`, `RunElemMain.lean`: a run block for every countable chain, and the theorems without
  a premise. `PROOF_RUNBLOCK.md` is a readable account of the construction and the proof used here.
  `lean/ISP/SpecRunSin.lean`, `RunSinA.lean`, `RunSinB.lean`, `RunSinMain.lean`: Lemma 10.2 of version 4 and Lemma 11.8
  of version 3 without a premise. `lean/ISP/SpecRunAll.lean`, `RunAllOp.lean`, `RunAllMain.lean`: the forms relative to
  the unicellularity of `𝒱` for every countable chain. `lean/ISP/SpecSmall4.lean`, `Small4A.lean`, `Small4B.lean`: the
  sentences of Sections 7–9 of version 4 listed above.
- `lean/ISP/CountAllNec.lean`: the necessity in Theorem 10.1 of version 4 for every countable poset.
- `lean/ISP/Main.lean`, `Main2.lean`, `Main3.lean`, `Main4.lean`, `Main5.lean`, `Main6.lean`, `Main7.lean`,
  `Main8.lean`, `Main9.lean`, `Main10.lean`, `Main11.lean`, `Main12.lean`, `Main13.lean`, `Main14.lean`: import all of
  the above (`Main14` imports `Main13`, `AllCMain`, `RunAllMain`, `RunElemMain` and `RunSinMain` and the files on the
  short sentences of version 4; `Main13` imports `Main12`, `A5Use` and `A5Use2`; `Main12` imports `Main11`,
  `ThmDistInfB`, `ThmFin`, `FunctorAll`, `GenPosExists`, `GenPosCor` and `GenPosUse`; `Main11` imports `Main10`,
  `FunctorB3`, `FunctorBImp`, `FunctorIIIF` and `GapNecB`; `Main10` imports `Main9`, `FunctorFinal`, `NonQnB`,
  `NonQnVC`, `NonQn2D` and `CountAllNec`; `Main9` imports `Main8`, `Ex9Main`, `GenPosC`–`GenPosG`, `StrongLimA`,
  `GapMain` and `GapChainC`; `Main8` imports `Main7` and `ExMain`, `Main7` imports `Main6`, …, which imports `Main`; the
  root `ISP.lean` imports `Main14`).
- `lean/audit/AxiomsISP.lean`: axioms of the 224 theorems and identity checks.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsISP.lean` (prints the axioms of each theorem).
- How this release was checked: every module (the 353 modules of `lean/ISP/` and the root `lean/ISP.lean`) was compiled
  from source with `lean` in dependency order (same toolchain, options and pinned Mathlib), and `audit/AxiomsISP.lean`
  was run; `lake` itself was not run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
