import ISP.Main3
import ISP.DoubF3
import ISP.DoubTwisted
import ISP.DoubThm
import ISP.ThmHetero
import ISP.PropL7

/-!
# Section 9 (admissible assignments and doubling), Theorem 7.5 (v3: Theorem 7.7) and Proposition 8.5, assembled

Section 9 of version 3 of the paper (`ISP/Spec18.lean`, no use of the preprint [11]):
* Day's doubling and Theorem 9.1 (`ISP.thm_F3`) and Lemma 9.2 (`ISP.lem_badpairinv`) are in `ISP/DoubAdm.lean`,
  `ISP/DoubCore.lean` and `ISP/DoubF3.lean`.
* Twisted doubling, Proposition 9.5 (`ISP.prop_twisted`) and Example 9.6 (`ISP.ex_H2`, the `14`-element lattice
  `H_2`) are in `ISP/DoubTwisted.lean`.
* Proposition 9.3 (`ISP.prop_S1semimod`) and Theorem 9.4 (`ISP.thm_doubling`, assembled below) are in
  `ISP/DoubDual.lean`, `ISP/DoubSemimod.lean`, `ISP/DoubQuot.lean`, `ISP/DoubQuotLift.lean`, `ISP/DoubQuotAdm.lean`
  and `ISP/DoubThm.lean`.

The last two numbered results of version 2 of the paper (`ISP/Spec19.lean`, unchanged in version 3):
* Theorem 7.5 (v3: Theorem 7.7, heterogeneous three-element chain, in general form and for the construction under
  `(S_u)`) is in `ISP/ThmHeteroAux.lean` and `ISP/ThmHetero.lean`.
* Proposition 8.5 (the non-modular `7`-element lattice `L_7` with prescribed gap dimensions, in general form and for
  the construction under `(S)` and `(Q)`) is in `ISP/PropL7Aux.lean`, `ISP/PropL7Lat.lean` and `ISP/PropL7.lean`.
-/

namespace ISP

/-- **Theorem 9.4** (version 3, `thm:doubling`, without the computer-search clause `|L| ≤ 13`). -/
theorem thm_doubling : stmt_thm_doubling :=
  thm_doubling_of thm_F3 lem_badpairinv ex_H2

end ISP
