# Lean 4 formalization of part of "Attainable lattices after a counterexample to the invariant subspace problem"

**License:** Apache-2.0 (see `LICENSE`).

**Changes from version 9.** Like versions 8 and 9, this version accompanies version 4 of the paper (Zenodo
10.5281/zenodo.25511091; `main.tex` sha256 `112336d563a9a2aa82fcf937486aac4e912ed09793e299cae04078d6e2e50aa6`). It adds
part (b) of Theorem 9.8 for the functor of a gap datum with `k(0) = 0`: the isomorphisms `𝒴_m/𝒳_m ≅ F(m)` of
`ℂ[z]`-modules, natural in `m`, under which `T` acts as `z`, in generator form (`stmt_thm_functor_gap_b`,
`ISP.thm_functor_gap_b`; files `lean/ISP/SpecFunctorB.lean`, `FunctorB0.lean`–`FunctorB3.lean` and `FunctorBImp.lean`):
there are `g_m ∈ 𝒴_m` such that the classes of the `S^a g_m`, `a < k(m)`, form a basis of `𝒴_m/𝒳_m`,
`S^{k(m)} g_m ∈ 𝒳_m`, and `g_m − S^{e(m, m')} g_{m'} ∈ 𝒳_{m'}` for `m ≤ m'`, where `S = T|_𝓡` and `F(m → m')` is
multiplication by `z^{e(m, m')}`. It implies the statement without part (b), `stmt_thm_functor_gap`
(`ISP.thm_functor_gap_of_b`). This case of Theorem 9.8 contains Theorem 5.3 of T. S. Tomar, "Operators with finitely
many invariant subspaces" (Zenodo 10.5281/zenodo.25516295) for the functor of a gap datum with the single label 0 (the
statement of Theorem 5.3 is part (b)). Its proof, like that of the rest of this case of Theorem 9.8, uses neither [10]
nor Aleman–Bergman. It also adds the realization of the second assignment of Corollary 9.2(b) and of the assignment of
Corollary 9.2(c) by quasinilpotent operators on `ℓ²`, relative to `stmt_genpos_exists` (`stmt_gapcases_b2_real`,
`stmt_gapcases_c_real`, `ISP.gapcases_b2_real`, `ISP.gapcases_c_real`; files `lean/ISP/SpecGapReal2.lean` and
`FunctorIIIF.lean`): their gap data have the lattices `M = N₅` and `M = M₃`, which are not distributive, and they follow
from Theorem 9.1 (iii) ⇒ (i), which is formalized relative to `stmt_genpos_exists`. By the sentence after Corollary 9.2,
these two are the assignments of Corollary 9.2 for which the paper needs the theorem of Liu and Guo (reference [34] in
version 4). It also adds Theorem 9.1 (i) ⇒ (ii), without premises (`stmt_thm_gap_i_ii`, `ISP.thm_gap_i_ii`, and
`ISP.thm_gap_i_ii_four` for the four conditions of version 3; files `lean/ISP/SpecGapNec.lean`, `GapNecA.lean` and
`GapNecB.lean`): if an assignment is realized by a quasinilpotent operator on `ℓ²`, it is admissible; as in the paper,
this is contained in Theorem 8.1 and Corollary 8.2(a). The implications (i) ⇒ (ii) and (ii) ⇔ (iii) of Theorem 9.1 are
thus formalized without premises, while (iii) ⇒ (i) is formalized only relative to `stmt_genpos_exists` (and, for gap
data whose lattice `M` is distributive, relative to `stmt_A5_exists`). The main theorems of version 4 are
lettered differently (see `FORMALIZATION.md`, §1); below, letters
refer to versions 1–3. `lean/audit/AxiomsISP.lean` now covers one hundred and forty-nine theorems, and the root
`lean/ISP.lean` imports the new assembly `lean/ISP/Main11.lean`.

**Correction to version 9.** `FORMALIZATION.md` of version 9 (§6) said that independent reviews had checked every proof.
This overstated the reviews. Lean checks every proof; the independent reviews compared every statement with the paper,
and read some of the proofs in full, most only in part, and a few not at all. No error was found in the proofs. §6 of
`FORMALIZATION.md` now says this.

This folder contains a Lean 4 formalization of part of the paper above (titled "Finite attainable lattices after a
counterexample to the invariant subspace problem" in versions 1 and 2): results whose proofs do not use [10], the
preprint Claude (Anthropic), "A counterexample to the invariant subspace problem on ℓ²", Hexagon 2612.00240 (reference
[11] in versions 3 and 4 of the paper, [10] in version 2 and [7] in version 1; denoted [10] below); Theorems A and B for
every operator with the properties that the paper derives for the operator of [10] (the second part of Theorem A for
quasinilpotent such operators); that derivation (§3 of the paper), with the facts about the construction of [10] that
the paper takes from [10] as named premises; the results of §5.3 (the class `𝒦`) and the remaining results of version 1
for the operators of [10], on the same terms; and, from version 2 (kept in version 3), all remaining results of version
2 (§7: Lemmas 7.1–7.3 and Theorem 7.5; §8: Theorem 8.1, Corollary 8.2, Theorem 8.4 / Theorem D in full, Proposition 8.5,
and Theorem E) together with §7.3 (dual test vectors), §9 (admissible assignments and doubling, which does not use
[10]), §10 (countable posets with finite principal ideals, plus Donoghue's theorem on weighted backward shifts), and §11
(well-founded posets: Theorem 11.1, Corollary 11.2, Lemmas 11.3–11.6, Lemma 11.8 relative to Aleman–Bergman
canonical-system unicellularity, and Theorem 11.7 / Theorem F) of version 3; three inline examples of the paper (the
example after Proposition 5.6, Example 5.8 (iv), and the example after Theorem 8.4 of versions 2 and 3); the inline
example in §9 of version 3 and the statements of its Example 9.6 that `H_2` is not congruence normal; and parts of
Section 8 (Proposition 8.5), Section 9 (finite lattices) and Section 10 (the necessity in Theorem 10.1) of version 4,
listed below. The present version accompanies version 4 of the paper; version 7, which was written for version 3 of the
paper (Zenodo 10.5281/zenodo.25404283), is the one cited in version 4. Version 1 (Zenodo 10.5281/zenodo.25381451) was
released with version 2 of the paper (Zenodo 10.5281/zenodo.25381446); version 2 (Zenodo 10.5281/zenodo.25393178) added
§3, the last sentence of Theorem 6.7, §5.3 and the remaining results of version 1 (Corollary 3.2 and Proposition 5.6 in
general form); version 3 (Zenodo 10.5281/zenodo.25404282, released with version 3 of the paper) added Corollary 3.2 and
Proposition 5.6 for the operators of the construction; version 4 (Zenodo 10.5281/zenodo.25425103) added Lemmas 7.1–7.3
and Theorem 7.5 (v3: Theorem 7.7) of §7, the sufficiency part and full equivalence of Theorem 8.4 (Theorem D),
Proposition 8.5 (`L_7`), and §9 of version 3; version 5 (Zenodo 10.5281/zenodo.25440457) added §7.3 of version 3 (Lemmas
7.5 and 7.6), Donoghue's theorem on weighted backward shifts, §10 of version 3 (Theorem 10.1 in full and Lemma 10.2),
and §11 of version 3 (Theorem 11.1, Corollary 11.2, Lemmas 11.3–11.6, and Theorem 11.7 / Theorem F relative to Lemma
11.8); version 6 (Zenodo 10.5281/zenodo.25445101) added Lemma 11.8 (compact quasinilpotent run block: Hilbert–Schmidt
construction, elementary symmetric function decay, `L²` Volterra operator, maximal nest, and unitary identification,
relative to the Aleman–Bergman unicellularity input `stmt_AB25_unicellular`) and Theorem 11.7 / Theorem F directly from
`stmt_AB25_unicellular`; version 7 (Zenodo 10.5281/zenodo.25509314) added three inline examples: the example after
Proposition 5.6 (`Lat(A ⊕ cA)`), Example 5.8 (iv) (iterates), and the example after Theorem 8.4 (`diag(α, β) ⊕ A`);
version 8 (Zenodo 10.5281/zenodo.25515601), which accompanied version 4 of the paper, added, from Section 9 of version
4, the equivalence of (ii) and (iii) in Theorem 9.1 with the description of the gap datum, the facts about gap data
stated before it, the lattice part of Corollary 9.2, Subsection 9.2 (apart from one remark), Examples 9.3 and 9.4, the
display (5) and Lemmas 9.5 and 9.6, the first sentence of Lemma 9.7(a), the strong limit in Step 3 of the proof of
Theorem 9.8 and the lattice part of the closing paragraph of Section 9, and, from version 3, the inline example in §9
after the definition of doubling-generated assignments and the statements of Example 9.6 that `H_2` is not congruence
normal (the statements reworded in version 4 are covered by the existing Lean statements, see `FORMALIZATION.md`, §1);
version 9 (Zenodo 10.5281/zenodo.25533729), which also accompanied version 4 of the paper, added, from version 4,
Proposition 8.5 ((i) and (iii) without premises and (ii) relative to `stmt_A5_exists`), Theorem 9.8 for the functor of a
gap datum with `k(0) = 0` (part (a) and the last two sentences, for bounded `T`, with quasinilpotence of `T|_𝓡` when `T`
is quasinilpotent), Theorem 9.1 (iii) ⇒ (i) (relative to `stmt_genpos_exists`, and, for gap data whose lattice is
distributive, relative to `stmt_A5_exists`), the second sentence of Lemma 9.7(a) (existence, relative to
`stmt_A5_exists`), the realization of the assignments of Corollary 9.2(a), of the first assignment of Corollary 9.2(b)
and of Examples 9.3 and 9.4 by quasinilpotent operators, relative to `stmt_A5_exists`, and the necessity in Theorem 10.1
(Theorem C of version 4) for every countable poset; for the present version see "Changes from version 9" above. Numbers
refer to version 1 (Zenodo 10.5281/zenodo.25136334) unless stated otherwise; in versions 2 and 3 every formalized
statement of version 1 is unchanged and keeps its number, except Propositions 7.1, 7.2, which are numbered 9.1, 9.2 in
version 2 and 12.1, 12.2 in version 3 (Lemmas 7.1–7.3 and the §8 results new in version 2 keep their numbers in version
3); results of version 4 are cited with "version 4". The formalized results are:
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
- new in version 2 of the paper (unchanged in version 3, except Theorem 7.5 → 7.7): Lemmas 7.1–7.3 (prescribed
  decay of powers and test vectors), Theorem 7.5 (v3: Theorem 7.7, heterogeneous three-element chain), Theorem 8.1
  (one-dimensional gaps), Corollary 8.2, **Theorem 8.4 (Theorem D)** in full (both necessity and sufficiency:
  `𝒪(P)` with prescribed gap dimensions `δ : P → {1, ∞}` is attainable by a quasinilpotent operator on `ℓ²` iff
  `δ⁻¹(1)` is a chain and `δ⁻¹(∞) ≠ ∅`), Proposition 8.5 (the non-modular `7`-element lattice `L_7`), and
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
- new in version 3 of the paper (§11, well-founded posets): adjoint duality for `RealizesCountable`, necessity
  of **Theorem 11.7 / Theorem F** for both well-founded and co-well-founded countable posets (without [10] or
  Aleman–Bergman), Lemmas 11.3–11.6 (quasinilpotence, well-founded path expansion with `s_i = 12 π(i)²`,
  graph exclusion `lem:Aprime`, and `R`-component bound `lem:Rcomp`), **Theorem 11.1** in full (every countable
  well-founded poset with `δ⁻¹(1)` a chain of order type `< ω · 2` and either `P` infinite or `δ⁻¹(∞) ≠ ∅`, plus
  all-`∞` realizations for nonempty well-founded and co-well-founded countable posets — without Aleman–Bergman),
  **Corollary 11.2** (every `{1, ∞}` gap pattern on the chain `ω + 2 = 𝒪(ω + 1)`), **Lemma 11.8** (compact
  quasinilpotent run block `𝔚` with `(W1)`–`(W3)`, relative to `stmt_AB25_unicellular`, with `(W1)`,
  compactness, quasinilpotence, `(W3)`, and the `L²` Volterra operator and its adjoint proved without
  Aleman–Bergman), and **Theorem 11.7 / Theorem F** in full for well-founded and co-well-founded countable
  posets relative to `stmt_AB25_unicellular` and `stmt_A5_dual_exists` (and also relative to `stmt_runblock`);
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
- from Section 8 of version 4: **Proposition 8.5** (operators that are not quasinilpotent; `P` a finite poset,
  `δ : P → {1, ∞}`): (i), without premises: if a bounded operator on `ℓ²` has a lattice isomorphism of `𝒪(P)` onto
  `Lat T` with gap dimensions `δ`, then `δ⁻¹(∞) ≠ ∅` and every cover-connected component of `δ⁻¹(1)` is a chain (this
  condition is also sufficient by Corollary 1.2 of T. S. Tomar, "Operators with finitely many invariant subspaces"
  (Zenodo 10.5281/zenodo.25516295) and the paragraph after it; that is not formalized); (ii), relative to
  `stmt_A5_exists`: if `δ⁻¹(∞) ≠ ∅` and `δ⁻¹(1) ∩ K` is a chain for every connected component `K` of `P`, a bounded
  operator on `ℓ²` realizes `P` with `dim H_p = δ(p)`; (iii), without premises: `V = {a < p, a < q}` with gaps
  `(∞; 1, 1)`, and likewise `V^op`, is attained by a bounded operator on `ℓ²` iff some transitive operator on `ℓ²` has
  at least two points in its spectrum (neither side is asserted);
- from Section 9 of version 4 (finite lattices, no use of [10]): **Theorem 9.1**, (ii) ⇔ (iii) (an assignment of `1` or
  `∞` to the covers of a finite lattice is admissible iff it is isomorphic to `L(M; k, κ)` for a gap datum `(M; k, κ)`),
  with the description of the datum and in both forms of admissibility (the three conditions of version 4,
  `IsAdmissible3`, and the four of version 3, `IsAdmissible`, whose (A3) and (A4) are (A2) and (A3) of version 4), and
  (i) ⇒ (ii), without premises (an assignment realized by a quasinilpotent operator on `ℓ²` is admissible; contained in
  Theorem 8.1 and Corollary 8.2(a)), while (iii) ⇒ (i) is formalized only relative to `stmt_genpos_exists` (and, for gap
  data whose lattice `M` is distributive, relative to `stmt_A5_exists`), see below; the
  facts about gap data stated before it, and that `L(M; k, κ)` is a lattice; Corollary 9.2 (the lattice part: the data
  and lattices of its proof); Subsection 9.2 (gap data with `k ≤ 1` are twisted doublings; congruences generated by
  vertical covers; not its remark that the other covers of an iterated doubling lie over covers of `M`); Examples 9.3
  (`H_2`) and 9.4 (`16` elements), whose assignments are not obtained by iterating Day's doublings, and doublings and
  twisted doublings, respectively; the display (5) and Lemmas 9.5 and 9.6, for every bounded operator `T` under the
  other hypotheses of §9.4 (more general than the paper, which assumes `T` quasinilpotent), with the theorem of Fillmore
  and Williams that an operator range of finite codimension is closed; the first sentence of Lemma 9.7(a) (general
  position of a quasinilpotent realization of a finite poset with infinite-dimensional gaps); the strong limit in Step 3
  of the proof of Theorem 9.8, for every bounded operator between Hilbert spaces; and the lattice part of the closing
  paragraph of Section 9 (for a finite poset `P` whose `1`-labelled points form a chain `Ξ ≠ P`, `𝒪(P)` with its gap
  assignment is `L(𝒪(P ∖ Ξ); k, κ)`, with the down-sets described as in the paper);
- from Section 9 of version 4 (realizing functors): **Theorem 9.8** for the functor of a gap datum with `k(0) = 0`:
  parts (a) and (b) and the last two sentences, for bounded `T`, with quasinilpotence of `T|_𝓡` when `T` is
  quasinilpotent (`Lat(T|_𝓡) ≅ L(F) ≅ L(M; k, κ)`, the gaps `(m, U) ⋖ (m, U')` are one-dimensional and all other gaps
  are infinite-dimensional, for `T` in general position; part (b), the isomorphisms `𝒴_m/𝒳_m ≅ F(m)` of `ℂ[z]`-modules,
  natural in `m`, under which `T` acts as `z`, in generator form); **Theorem 9.1**, (iii) ⇒ (i) (every assignment
  isomorphic to `L(M; k, κ)` for a gap datum is realized by a quasinilpotent operator on `ℓ²`), relative to
  `stmt_genpos_exists` (the input from Lemma 9.7(b)) and, for gap data whose lattice `M` is distributive, relative to
  `stmt_A5_exists`; the second sentence of Lemma 9.7(a) (existence of operators in general position for finite
  distributive lattices, relative to `stmt_A5_exists`); and the realization of the assignments of Corollary 9.2(a), of
  the first assignment of Corollary 9.2(b), and of Examples 9.3 and 9.4 by quasinilpotent operators on `ℓ²`, relative to
  `stmt_A5_exists`, and of the second assignment of Corollary 9.2(b) and of the assignment of Corollary 9.2(c), relative
  to `stmt_genpos_exists`;
- from Section 10 of version 4: the necessity in **Theorem 10.1** (Theorem C of version 4) for every countable poset `P`
  (if a quasinilpotent operator on `ℓ²` attains `𝒪(P)` with gap dimensions `δ : P → {1, ∞}`, then `δ⁻¹(1)` is a chain
  and either `P` is infinite or `δ⁻¹(∞) ≠ ∅`), without [10] or Aleman–Bergman.

The description of the construction of [10] in §2.3, the facts (P1)–(P7) about it and the transitivity of its operators
([10, Theorem 1.1]) are taken from [10], and the unicellularity of the rank-one canonical-system Volterra operator `𝒱`
on `𝒦 ⊆ L²(0, L + 1)` in §11.1 is taken from Aleman–Bergman (reference `[1]` in version 3); the Lean statements that use
them are formalized relative to them as named premises (`stmt_A5_exists`, `stmt_A5_dual_exists`, and
`stmt_AB25_unicellular`). With this, all six main theorems (A–F) and every numbered theorem, lemma, proposition, and
corollary of version 3 are formalized (omitting only the `|L| ≤ 13` computer-search clause of Theorem 9.4). Of the main
theorems of version 4, Theorems A, D, E and F (Theorems E, A, B and C of version 3) are formalized, and Theorem C for
countable posets in which every nonempty subset has a minimal element, or every nonempty subset has a maximal element
(Theorem F of version 3), relative also to `stmt_AB25_unicellular`, and the necessity in Theorem C for every countable
poset; the two directions of Theorem B of version 4 are formalized separately (Theorem 9.1 (i) ⇒ (ii), without premises,
and (ii) ⇒ (iii) ⇒ (i), relative to `stmt_genpos_exists`), but it is not formalized as a single statement. The input
from Lemma 9.7(b) of version 4 used in Theorem 9.1 (iii) ⇒ (i) for general `M` (operators on `ℓ²` in
general position for every finite lattice with at least two elements; Lemma 9.7(b) uses the proof of a theorem of Liu
and Guo) is stated as `stmt_genpos_exists`. `stmt_genpos_exists` is the case Σ = {0}, ℋ' = 0 of Theorem 4.1 of T. S.
Tomar, Operators with finitely many invariant subspaces (Zenodo 10.5281/zenodo.25516295). The proof there constructs the
operator from finite-dimensional models and does not use the existence of a transitive operator. It is not formalized
here, so the statement remains a named premise. Not formalized are the remarks, the discussions in §7.3 and §7.4 of
version 1 (§12.3 and §12.4 of version 3), the unnumbered paragraph at the end of §8 showing that, for `L = O(P)`,
admissibility is condition (ii) of Theorem 8.4, the `|L| ≤ 13` computer-search clause of Theorem 9.4 and the last
sentence of Example 9.6 of version 3 (`H_2` is the smallest case and the only one with `14` elements), which rest on a
computer search, and, of version 4, Theorem B as a single statement (its two directions are Theorem 9.1 (i) ⇒ (ii),
without premises, and (ii) ⇒ (iii) ⇒ (i), relative to `stmt_genpos_exists`), the example after Proposition 8.5 and the
application of (iii) to the transitive operators with `|σ(B)| ≥ 2` claimed in recent drafts, the
remark in Subsection 9.2 that the other covers of an iterated doubling lie over covers of `M`, the example
`c_1A ⊕ ⋯ ⊕ c_nA` in Lemma 9.7(a), Lemma 9.7(b), Theorem 9.8 for functors other than those of gap data, the realizations
in the closing paragraph of Section 9 and its deduction of Theorem 8.4 for general `δ` from the case `δ ≡ ∞`, and
Section 10 apart from the case of Theorem C above and the necessity in Theorem 10.1. All theorems use only the standard
axioms `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry` and no `native_decide`. The inventory is
**`FORMALIZATION.md`**.

## Layout
- `lean/ISP/Spec.lean`, `Spec2.lean`, …, `Spec23.lean`, `SpecEx.lean`, `SpecEx9.lean`, `SpecGap.lean`, `SpecGapEx.lean`,
  `SpecGapChain.lean`, `SpecGenPos.lean`, `SpecStrongLim.lean`, `SpecNonQn.lean`, `SpecNonQn2.lean`, `SpecFunctor.lean`,
  `SpecFunctorPres.lean`, `SpecGenPosDist.lean`, `SpecGapReal.lean`, `SpecGapReal2.lean`, `SpecGapNec.lean`,
  `SpecCountAll.lean`, `SpecFunctorB.lean`: definitions and the statements `stmt_*` (no proofs).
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
- `lean/ISP/WFNec.lean`: adjoint duality and necessity of Theorem 11.7 / Theorem F; `lean/ISP/WFDualSupply.lean`:
  dual test-vector supply; `lean/ISP/WFOpAux.lean`, `WFQn.lean`: Lemma 11.3; `lean/ISP/WFPathAux.lean`,
  `WFPathBounds.lean`, `WFPath.lean`: Lemma 11.4; `lean/ISP/WFAprime.lean`: Lemma 11.5; `lean/ISP/WFRcompAux.lean`,
  `WFRcompInf.lean`, `WFRcomp.lean`: Lemma 11.6; `lean/ISP/WFOrder.lean`, `WFFinData.lean`, `WFFinAux.lean`,
  `WFFinBound.lean`, `WFFinStep1.lean`, `WFFinStep2.lean`, `WFFinRealizes.lean`: Theorem 11.1 for finite
  `δ⁻¹(1)`; `lean/ISP/WFOmegaOrd.lean`, `WFOmegaSpec.lean`, `WFOmegaBlocks.lean`, `WFOmegaData.lean`,
  `WFOmegaZeta.lean`, `WFOmegaBound.lean`, `WFOmegaStep1.lean`, `WFOmegaSuccOne.lean`, `WFOmegaTK.lean`,
  `WFOmegaSuccInf.lean`, `WFOmegaDonoghue.lean`, `WFOmegaLimit.lean`, `WFOmegaRealizes.lean`: Theorem 11.1 in full
  and Corollary 11.2 (`ω + 2`); `lean/ISP/WFThmFRun.lean`, `WFThmFBlocks.lean`, `WFThmFData.lean`,
  `WFThmFStep1.lean`, `WFThmFSuccInf.lean`, `WFThmFSucc.lean`, `WFThmFLift.lean`, `WFThmFRealizes.lean`:
  Theorem 11.7 / Theorem F relative to Lemma 11.8, all assembled in `lean/ISP/Main6.lean`.
- `lean/ISP/RunBlockMass.lean`, `RunBlockHS.lean`, `RunBlockElem.lean`, `RunBlockIntervals.lean`,
  `RunBlockVolterra.lean`, `RunBlockSigma.lean`, `RunBlockNest.lean`, `RunBlockLat.lean`: §11.1 of version 3
  (Lemma 11.8 from `stmt_AB25_unicellular`, and Theorem 11.7 / Theorem F directly from `stmt_AB25_unicellular`,
  assembled in `lean/ISP/Main7.lean`).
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
  of version 4.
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
- `lean/ISP/CountAllNec.lean`: the necessity in Theorem 10.1 of version 4 for every countable poset.
- `lean/ISP/Main.lean`, `Main2.lean`, `Main3.lean`, `Main4.lean`, `Main5.lean`, `Main6.lean`, `Main7.lean`,
  `Main8.lean`, `Main9.lean`, `Main10.lean`, `Main11.lean`: import all of the above (`Main11` imports `Main10`,
  `FunctorB3`, `FunctorBImp`, `FunctorIIIF` and `GapNecB`; `Main10` imports `Main9`, `FunctorFinal`,
  `NonQnB`, `NonQnVC`, `NonQn2D` and `CountAllNec`; `Main9` imports `Main8`, `Ex9Main`,
  `GenPosC`–`GenPosG`, `StrongLimA`, `GapMain` and `GapChainC`;
  `Main8` imports `Main7` and `ExMain`, `Main7` imports `Main6`, …, which imports `Main`; the root `ISP.lean` imports
  `Main11`).
- `lean/audit/AxiomsISP.lean`: axioms of the one hundred and forty-nine theorems and identity checks.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsISP.lean` (prints the axioms of each theorem).
- How this release was checked: every module (the 285 modules of `lean/ISP/` and the root `lean/ISP.lean`) was compiled
  from source with `lean` in dependency order (same toolchain, options and pinned Mathlib), and `audit/AxiomsISP.lean`
  was run; `lake` itself was not run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
