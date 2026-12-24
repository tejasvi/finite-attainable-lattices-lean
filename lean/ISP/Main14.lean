import ISP.Main13
import ISP.AllCMain
import ISP.RunAllMain
import ISP.RunElemMain
import ISP.RunSinMain
import ISP.Small4A
import ISP.Small4B

/-!
# Countable posets (Theorem 10.1 of version 4), assembled

* `ISP.allC_full` (`ISP/RunElemMain.lean`): Theorem 10.1 (Theorem C) of version 4 in full, without a premise, with
  Theorem F and Theorem 11.7 of version 3 as special cases.
* `ISP.lem_runblock_all`, `ISP.lem_runblock_decay` (`ISP/RunSinMain.lean`): Lemma 10.2 of version 4 and Lemma 11.8 of
  version 3, without a premise.
* `ISP/AllCMain.lean`, `ISP/RunAllMain.lean`: the forms relative to a run block, and relative to the
  unicellularity of the operator `𝒱`.
* `ISP/SpecSmall4.lean`: further sentences of Sections 7 to 9 of version 4.
-/
