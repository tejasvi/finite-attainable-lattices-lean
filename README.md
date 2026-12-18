# Lean 4 formalization of part of "Finite attainable lattices after a counterexample to the invariant subspace problem"

**License:** Apache-2.0 (see `LICENSE`).

This folder contains a Lean 4 formalization of some of the results of the paper above whose proofs do not
use [10], the preprint Claude (Anthropic), "A counterexample to the invariant subspace problem on ℓ²",
Hexagon 2612.00240 (reference [10] in version 2 of the paper and [7] in version 1), and of Theorems A and B
for every operator with the properties that the paper derives for the operator of [10] (the second part of
Theorem A for quasinilpotent such operators). The record is released with version 2 of the paper. Numbers
refer to version 1 (Zenodo 10.5281/zenodo.25136334) unless stated otherwise; in version 2 the formalized
statements of version 1 are unchanged and Propositions 7.1, 7.2 are numbered 9.1, 9.2. The formalized results
are:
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
- new in version 2 of the paper: Theorem 8.1 (one-dimensional gaps), Corollary 8.2, Theorem E and the
  necessity part of Theorem 8.4 (Theorem D).

That the operator of [10] has the properties `PropsA5S` (§§2.3 and 3 of the paper) is not formalized, nor
are the other results whose proofs use that operator. All theorems use
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry` and no
`native_decide`. The inventory is **`FORMALIZATION.md`**.

## Layout
- `lean/ISP/Spec.lean`, `Spec2.lean`, …, `Spec8.lean`: definitions and the statements
  `stmt_*` (no proofs).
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
- `lean/ISP/Main.lean`: imports all of the above.
- `lean/audit/AxiomsISP.lean`: axioms of the twenty-eight theorems and identity checks.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsISP.lean` (prints the axioms of each theorem).
- How this release was checked: every module was compiled from source with `lean` in dependency order
  (same toolchain, options and pinned Mathlib), and `audit/AxiomsISP.lean` was run; `lake` itself was not
  run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
