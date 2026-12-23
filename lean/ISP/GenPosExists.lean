import ISP.Base41O
import ISP.SpecFunctor

/-!
# Quasinilpotent operators in general position with a prescribed finite lattice

`genpos_exists : stmt_genpos_exists` (`ISP/SpecFunctor.lean`): for every finite lattice `M` with at least two elements
there are a quasinilpotent operator `T` on `ℓ²` and an isomorphism `m ↦ H_m` of `M` onto `Lat T` with only
infinite-dimensional gaps, such that `H_c ⊄ T H + H_d` whenever `c ≰ d`.

This is Theorem 4.1 of T. S. Tomar, "Operators with finitely many invariant subspaces" (Zenodo 10.5281/zenodo.25516295),
for `Σ = {0}` and `ℋ' = 0`. The formal proof is not a transcription of the printed proof. It follows a simplified
version:
* The step that produces the join relations treats one relation `i ≤ b ∨ c` at a time (`Base41.graph_step`); in the
  paper all triples are treated at once. It also supplies the vectors for general position.
* Other invariant subspaces are excluded by a statement on pairs of vectors (`Base41.exists_pair`), together with the
  fact that a complex vector space is not a finite union of proper subspaces.
* `T` is shown to be quasinilpotent by estimates of powers of `T` instead of resolvents.

The proof is in the files `ISP/Base41A.lean` to `ISP/Base41O.lean`: preparations (A, B, C), levels (D), the joining
lemma (E, F, G), detection (H), the step for one relation (I), one step of the recursion (J), isometries into `ℓ²` (K),
the limit operator (L), its subspaces (M), pairs of vectors (N), and the lattice of the limit operator (O).
-/

namespace ISP

/-- **Theorem 4.1** (`thm:base`) for `Σ = {0}` and `ℋ' = 0`. It is the input from Lemma 9.7 of "Attainable lattices
after a counterexample to the invariant subspace problem", version 4, with no premise. -/
theorem genpos_exists : stmt_genpos_exists := by
  intro M _ _ _ hM
  classical
  obtain ⟨rel, h1, h2⟩ := Base41.exists_rel hM
  have : Nonempty (Base41.Idx M) := ⟨⟨⊤, hM.symm⟩⟩
  obtain ⟨𝒯, rfl⟩ := Base41.exists_tower rel
  obtain ⟨e⟩ := Base41.exists_emb 𝒯
  exact ⟨e.T, Base41.Hsub e, Base41.gpSetting e h1 h2 hM, Base41.inGenPos e h1 h2 hM⟩

end ISP
