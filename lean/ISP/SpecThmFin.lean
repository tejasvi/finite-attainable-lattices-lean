import ISP.SpecGapNec

/-!
# Lean statement: Theorem B (`thmFin`, version 4), finite lattices (no proofs)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 4, Theorem B
(`thmFin`, finite lattices): "Let `L` be a finite lattice and `δ` an assignment of `1` or `∞` to its covers. There are
a quasinilpotent operator `T` on `ℓ²` and an isomorphism of `L` onto `Lat T` that carries `δ` to the gap dimensions if
and only if `δ` is admissible." This is the equivalence (i) ⇔ (ii) of Theorem 9.1 (`thm:gappatterns`).

* `stmt_thmFin` (**Theorem B**): relative to `stmt_genpos_exists`, `(L, δ)` is realized by a quasinilpotent operator
  on `ℓ²` if and only if `δ` is admissible.

Encoding choices (in addition to `ISP/SpecFunctor.lean`, `ISP/SpecGap.lean` and `ISP/SpecGapNec.lean`).
* "There are a quasinilpotent operator `T` on `ℓ²` and an isomorphism of `L` onto `Lat T` that carries `δ` to the gap
  dimensions" is `GapRealizable L δ`, as in Theorem 9.1 (i).
* "Admissible" is `IsAdmissible3 L δ`, the conditions (A1)–(A3) of version 4, which are the conditions stated before
  Theorem B: every maximal chain contains a cover with value `∞`, and every cover with value `1` has the stated
  property and its dual.
* The premise `stmt_genpos_exists` is the input from Lemma 9.7 (operators in general position, `ISP/SpecFunctor.lean`).
  It is used only for "if", through Theorem 9.1 (ii) ⇒ (iii) ⇒ (i). The "only if" direction is Theorem 9.1 (i) ⇒ (ii)
  (`stmt_thm_gap_i_ii`), which needs no premise.
-/

namespace ISP

/-- **Theorem B** (`thmFin`, version 4), relative to the input `stmt_genpos_exists` from Lemma 9.7: for a finite
lattice `L` and an assignment `δ` of `1` or `∞` to its covers, there are a quasinilpotent operator `T` on `ℓ²` and a
lattice isomorphism of `L` onto `Lat T` that carries `δ` to the gap dimensions if and only if `δ` is admissible. -/
def stmt_thmFin : Prop :=
  stmt_genpos_exists → ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (δ : L → L → Bool),
    GapRealizable L δ ↔ IsAdmissible3 L δ

end ISP
