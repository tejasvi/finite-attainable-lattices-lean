import ISP.Main4
import ISP.DualKer
import ISP.DualW2
import ISP.Donoghue
import ISP.CountNec
import ISP.CountOp
import ISP.CountTransport
import ISP.CountDataExists
import ISP.CountPath
import ISP.CountRealizes

/-!
# Section 7.3 (dual test vectors: Lemmas 7.5 and 7.6), Donoghue's weighted shift theorem, and Section 10
# (countable posets with finite principal ideals: Theorem 10.1 and Lemma 10.2), assembled

Section 7.3 of version 3 of the paper (`ISP/Spec20.lean`):
* Lemma 7.5 (`ISP.lem_kerTn`) and the existence/uniqueness of dual test vectors (`ISP.dual_testvectors`) are in
  `ISP/DualKer.lean`.
* Lemma 7.6 (`ISP.w2star_construction` at finite stages and `ISP.w2star_limits` in full limit and scaling form,
  assembled below) is in `ISP/DualW2Aux.lean` and `ISP/DualW2.lean`.

Donoghue's theorem and Section 10 of version 3 of the paper (`ISP/Spec21.lean`):
* Donoghue's unicellularity theorem (`ISP.donoghue`) is in `ISP/Donoghue.lean`.
* Necessity of Theorem 10.1 (`ISP.thm_countable_nec`, no use of the preprint [11]) and
  `ISP.realizesCountable_downsetIso` are in `ISP/CountNec.lean`.
* The countable block operator, its quasinilpotence (`ISP.count_qn`) and transport to `ℓ²` (`ISP.count_transport`)
  are in `ISP/CountOpAux.lean`, `ISP/CountOp.lean` and `ISP/CountTransport.lean`.
* Lemma 10.2 (`ISP.count_path`) is in `ISP/CountPathAux.lean`, `ISP/CountPathBounds.lean` and `ISP/CountPath.lean`.
* Sufficiency of Theorem 10.1 (`ISP.count_realizes`, `ISP.count_data_exists`, `ISP.thm_countable_suff_of_supply`,
  `ISP.thm_countable_of_supply`, `ISP.thm_countable_suff`, and `ISP.thm_countable`, assembled below) is in
  `ISP/CountRealizes*.lean` and `ISP/CountDataExists.lean`.
-/

namespace ISP

/-- **Lemma 7.6** (version 3, `lem:W2star`), finite-stage form under `(S^*_v)`. -/
theorem w2star_construction : stmt_W2star_construction :=
  w2star_construction_of dual_testvectors

/-- **Lemma 7.6** (version 3, `lem:W2star`), full limit and scaling form (`A = β A'`). -/
theorem w2star_limits : stmt_W2star_limits :=
  w2star_limits_of dual_testvectors w2star_construction

/-- Realization of `d.ord` by `d.op` (sufficiency step of Theorem 10.1). -/
theorem count_realizes : stmt_count_realizes :=
  count_realizes_of count_path donoghue

/-- **Theorem 10.1** (version 3, `thm:countable`), sufficiency, general form (from `stmt_tv_supply`). -/
theorem thm_countable_suff_of_supply (hsup : stmt_tv_supply) : stmt_thm_countable_suff :=
  thm_countable_suff_of hsup (thmDist_suff_of_supply hsup) count_qn count_realizes count_transport

/-- **Theorem 10.1** (version 3, `thm:countable`), full equivalence, general form (from `stmt_tv_supply`). -/
theorem thm_countable_of_supply (hsup : stmt_tv_supply) : stmt_thm_countable :=
  thm_countable_of thm_countable_nec (thm_countable_suff_of_supply hsup) realizesCountable_downsetIso

/-- **Theorem 10.1** (version 3, `thm:countable`), sufficiency, relative to `stmt_A5_exists`. -/
theorem thm_countable_suff (hA5 : stmt_A5_exists) : stmt_thm_countable_suff :=
  thm_countable_suff_of_supply (tv_supply hA5)

/-- **Theorem 10.1** (version 3, `thm:countable`), full equivalence, relative to `stmt_A5_exists`. -/
theorem thm_countable (hA5 : stmt_A5_exists) : stmt_thm_countable :=
  thm_countable_of_supply (tv_supply hA5)

end ISP
