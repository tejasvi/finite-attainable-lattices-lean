import ISP.Main2
import ISP.ExIter
import ISP.ExAnti
import ISP.ExDisj

/-!
# The three inline examples: assembly

* `ex_K_iter`, `ex_K_iter_construction`: Example 5.8 (iv), from Theorem 5.7 (`thm_K`).
* `ex_lat_disjoint_construction`: the example after Proposition 5.6 for the operator of the construction.
* `ex_antichain_construction`: the example after Theorem 8.4 for the operator of the construction (which has the
  properties `IsKBase`, in particular is quasinilpotent, `isKBase_construction`).
-/

namespace ISP

/-- **Example 5.8** (iv), general form. -/
theorem ex_K_iter : stmt_ex_K_iter := ExIter.ex_K_iter_of thm_K

/-- **Example 5.8** (iv) for the operator of data satisfying (P1)–(P4), (S) and (Q), if it is transitive. -/
theorem ex_K_iter_construction : stmt_ex_K_iter_construction := ex_K_iter_construction_of ex_K_iter

/-- **The example after Proposition 5.6** for the operator of data satisfying (P1)–(P4), (S) and (Q), if it is
transitive. -/
theorem ex_lat_disjoint_construction : stmt_ex_lat_disjoint_construction :=
  ex_lat_disjoint_construction_of ex_lat_disjoint

/-- **The example after Theorem 8.4**: if `A` is built under (S) and (Q) (and is transitive) and `α ≠ β` are nonzero,
then `diag(α, β) ⊕ A` realizes the three-element antichain with gaps `(1, 1, ∞)`. -/
theorem ex_antichain_construction : stmt_ex_antichain_construction := by
  intro c hc hQ htr α β hα hβ hαβ
  obtain ⟨hfd, htr', -, hqn, -⟩ := isKBase_construction c hc hQ htr
  exact ex_antichain ell2 c.A hfd htr' hqn α β hα hβ hαβ

end ISP
