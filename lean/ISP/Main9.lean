import ISP.Main8
import ISP.Ex9Main
import ISP.GenPosC
import ISP.GenPosD
import ISP.GenPosE
import ISP.GenPosF
import ISP.GenPosG
import ISP.StrongLimA
import ISP.GapMain
import ISP.GapChainC

/-!
# Version 3, Section 9 examples; version 4, Section 9 "Finite lattices", assembled

* The inline example of Section 9 of version 3 and the last statements of Example 9.6 that are not computer-assisted
  (`ISP.ex9_N5`, `ISP.ex9_L7`, `ISP.ex9_addtop`, `ISP.ex9_H2_day`, `ISP.ex9_H2_not_doubling`) are in
  `ISP/Ex9Dbl.lean`, `ISP/Ex9AddTop.lean` and `ISP/Ex9H2.lean` (statements in `ISP/SpecEx9.lean`).
* Version 4, Section 9: the display `eq:TinvH` and Lemmas 9.5, 9.6, 9.7(a) (`ISP.genpos_TinvH`, `ISP.lem_genposeq`,
  `ISP.fw71`, `ISP.lem_codim`, `ISP.lem_genpos_a`) are in `ISP/GenPosA.lean`–`ISP/GenPosG.lean` (statements in
  `ISP/SpecGenPos.lean`); the strong limit of Step 3 of Theorem 9.8 (`ISP.strong_lim`) is in `ISP/StrongLimA.lean`
  (statement in `ISP/SpecStrongLim.lean`); Theorem 9.1, (ii) ⇔ (iii), with the gap data, Corollary 9.2,
  Subsection 9.2 and Examples 9.3 and 9.4 are in `ISP/Gap*.lean` (statements in `ISP/SpecGap.lean` and
  `ISP/SpecGapEx.lean`).
* The paragraph of Section 9 of version 4 on down-set lattices with a chain of one-dimensional gaps, its lattice
  part (`ISP.gap_chain`), is in `ISP/GapChainA.lean`–`ISP/GapChainC.lean` (statement in `ISP/SpecGapChain.lean`).
-/
