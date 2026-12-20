import ISP.Main5
import ISP.WFNec
import ISP.WFDualSupply
import ISP.WFAprime
import ISP.WFQn
import ISP.WFPath
import ISP.WFFinData
import ISP.WFRcomp
import ISP.WFFinRealizes
import ISP.WFOmegaRealizes
import ISP.WFThmFRealizes

/-!
# Section 11 (well-founded posets: Theorems 11.1 and 11.7 / Theorem F, Corollary 11.2, Lemmas 11.3–11.6), assembled

Section 11 of version 3 of the paper (`ISP/Spec22.lean`):
* Adjoint duality (`ISP.realizesCountable_adjoint`) and necessity of Theorem 11.7 / Theorem F (`ISP.thm_wf_nec`,
  no use of the preprint [11] or Aleman–Bergman) are in `ISP/WFNec.lean`.
* The dual test-vector supply (`ISP.tv_dual_supply`) from `stmt_A5_dual_exists` is in `ISP/WFDualSupply.lean`.
* Lemma 11.3 (`ISP.wf_qn`) and Lemma 11.4 (`ISP.wf_path`) are in `ISP/WFOpAux.lean`, `ISP/WFQn.lean`, and
  `ISP/WFPath*.lean`.
* Lemma 11.5 (`ISP.wf_Aprime`) is in `ISP/WFAprime.lean`; Lemma 11.6 (`ISP.wf_Rcomp`, assembled below) is in
  `ISP/WFRcomp*.lean`.
* Theorem 11.1 (`thm:wellfounded`) for finite `δ⁻¹(1)` (`ISP.thm_wellfounded_fin_of_supply`,
  `ISP.thm_wellfounded_fin`) is in `ISP/WFOrder.lean`, `ISP/WFFinData.lean`, and `ISP/WFFin*.lean`.
* Theorem 11.1 in full (`ω + k` and all-`∞` well-founded / co-well-founded: `ISP.thm_wellfounded_of_dual`,
  `ISP.thm_wellfounded`) and Corollary 11.2 (`ω + 2`: `ISP.cor_omega2_of_dual`, `ISP.cor_omega2`) are in
  `ISP/WFOmega*.lean`.
* Theorem 11.7 / Theorem F (`thm:wfiff` / `thmWF`: `ISP.thm_wfiff_of_dual`, `ISP.thm_wfiff`), relative to
  Lemma 11.8 (`stmt_runblock`), is in `ISP/WFThmF*.lean`.
-/

namespace ISP

/-- **Lemma 11.6** (version 3, `lem:Rcomp`): `O(‖A_i^{m_n}‖)` bound on the `R`-components of `T_V^{m_n} x`. -/
theorem wf_Rcomp : stmt_wf_Rcomp :=
  wf_Rcomp_of wf_path

/-- Realization of `d.ord` by `d.op` in the finite-`Ξ` case of Theorem 11.1. -/
theorem wf_fin_realizes : stmt_wf_fin_realizes :=
  wf_fin_realizes_of wf_qn wf_path

/-- **Theorem 11.1** (version 3, `thm:wellfounded`), finite `δ⁻¹(1)` case, general form (from `stmt_tv_supply`). -/
theorem thm_wellfounded_fin_of_supply (hsup : stmt_tv_supply) : stmt_thm_wellfounded_fin :=
  thm_wellfounded_fin_of wf_fin_data_exists wf_qn wf_fin_realizes count_transport thmDist_suff_of_supply hsup

/-- **Theorem 11.1** (version 3, `thm:wellfounded`), finite `δ⁻¹(1)` case, relative to `stmt_A5_exists`. -/
theorem thm_wellfounded_fin (hA5 : stmt_A5_exists) : stmt_thm_wellfounded_fin :=
  thm_wellfounded_fin_of_supply (tv_supply hA5)

private theorem tv_supply_of_dual (h : stmt_tv_dual_supply) : stmt_tv_supply := by
  intro ρ hρ
  rcases h ρ hρ with ⟨B, u, _, β, ⟨h1, h2, h3, h4, m, ψ, _, hTV, _⟩, hβ0, hβ1, hdec⟩
  exact ⟨B, u, β, ⟨h1, h2, h3, h4, m, ψ, hTV⟩, hβ0, hβ1, hdec⟩

/-- **Theorem 11.1** (version 3, `thm:wellfounded`) in full, general form (from `stmt_tv_dual_supply`). -/
theorem thm_wellfounded_of_dual (hsup : stmt_tv_dual_supply) : stmt_thm_wellfounded :=
  thm_wellfounded_of (thm_wellfounded_fin_of_supply (tv_supply_of_dual hsup))
    realizesCountable_adjoint.{0} wf_qn wf_path wf_Aprime.{0} wf_Rcomp donoghue count_transport hsup

/-- **Theorem 11.1** (version 3, `thm:wellfounded`) in full, relative to `stmt_A5_dual_exists`. -/
theorem thm_wellfounded (hA5 : stmt_A5_dual_exists) : stmt_thm_wellfounded :=
  thm_wellfounded_of_dual (tv_dual_supply hA5)

/-- **Corollary 11.2** (version 3, `cor:omega2`, `ω + 2`), general form (from `stmt_tv_dual_supply`). -/
theorem cor_omega2_of_dual (hsup : stmt_tv_dual_supply) : stmt_cor_omega2 :=
  cor_omega2_of (thm_wellfounded_of_dual hsup)

/-- **Corollary 11.2** (version 3, `cor:omega2`, `ω + 2`), relative to `stmt_A5_dual_exists`. -/
theorem cor_omega2 (hA5 : stmt_A5_dual_exists) : stmt_cor_omega2 :=
  cor_omega2_of_dual (tv_dual_supply hA5)

/-- **Theorem 11.7 / Theorem F** (version 3, `thm:wfiff` / `thmWF`), general form (from `stmt_runblock` and
`stmt_tv_dual_supply`). -/
theorem thm_wfiff_of_dual (hRun : stmt_runblock) (hsup : stmt_tv_dual_supply) : stmt_thm_wfiff :=
  thm_wfiff_of hRun hsup (thm_wellfounded_fin_of_supply (tv_supply_of_dual hsup)) thm_wf_nec
    realizesCountable_adjoint.{0} realizesCountable_downsetIso wf_qn wf_path wf_Aprime.{0} wf_Rcomp
    count_transport

/-- **Theorem 11.7 / Theorem F** (version 3, `thm:wfiff` / `thmWF`), relative to `stmt_runblock` and
`stmt_A5_dual_exists`. -/
theorem thm_wfiff (hRun : stmt_runblock) (hA5 : stmt_A5_dual_exists) : stmt_thm_wfiff :=
  thm_wfiff_of_dual hRun (tv_dual_supply hA5)

end ISP
