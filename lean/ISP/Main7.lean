import ISP.Main6
import ISP.RunBlockElem
import ISP.RunBlockVolterra
import ISP.RunBlockLat

/-!
# Section 11.1 (Lemma 11.8: compact quasinilpotent run block from canonical-system unicellularity), assembled

Section 11.1 of version 3 of the paper (`ISP/Spec23.lean`):
* Direct construction of the compact quasinilpotent Hilbert–Schmidt run block with `(W1)` and `(W3)`
  (`ISP.runblock_op_decay`, no use of the preprint [11] or Aleman–Bergman) is in `ISP/RunBlockMass.lean`,
  `ISP/RunBlockHS.lean`, and `ISP/RunBlockElem.lean`.
* Singular-interval decomposition of `(0, L)`, closedness of `𝒦 = runKSpace m`, and the Volterra integral
  operator `𝒱` with its Fubini adjoint `𝒱^*` (`ISP.runblock_volterra`, no use of [11] or Aleman–Bergman) are
  in `ISP/RunBlockIntervals.lean` and `ISP/RunBlockVolterra.lean`.
* The maximal nest `{𝒦_s : s ∈ Σ'}` and unitary identification `ℓ²(α) ≃ₗᵢ 𝒦_L` (`ISP.runblock_lat`,
  `ISP.lem_runblock_of`) are in `ISP/RunBlockSigma.lean`, `ISP/RunBlockNest.lean`, and `ISP/RunBlockLat.lean`.
* Lemma 11.8 (`ISP.lem_runblock`) and Theorem 11.7 / Theorem F (`ISP.thm_wfiff_of_AB25_dual`,
  `ISP.thm_wfiff_of_AB25`), directly relative to `stmt_AB25_unicellular`, are assembled below.
-/

namespace ISP

/-- **Lemma 11.8** (version 3, `lem:runblock`), relative to `stmt_AB25_unicellular`. -/
theorem lem_runblock (hAB : stmt_AB25_unicellular) : stmt_runblock :=
  lem_runblock_of hAB runblock_op_decay runblock_volterra runblock_lat

/-- **Theorem 11.7 / Theorem F** (version 3, `thm:wfiff` / `thmWF`), directly relative to `stmt_AB25_unicellular`
and `stmt_tv_dual_supply`. -/
theorem thm_wfiff_of_AB25_dual (hAB : stmt_AB25_unicellular) (hsup : stmt_tv_dual_supply) : stmt_thm_wfiff :=
  thm_wfiff_of_dual (lem_runblock hAB) hsup

/-- **Theorem 11.7 / Theorem F** (version 3, `thm:wfiff` / `thmWF`), directly relative to `stmt_AB25_unicellular`
and `stmt_A5_dual_exists`. -/
theorem thm_wfiff_of_AB25 (hAB : stmt_AB25_unicellular) (hA5 : stmt_A5_dual_exists) : stmt_thm_wfiff :=
  thm_wfiff (lem_runblock hAB) hA5

end ISP
