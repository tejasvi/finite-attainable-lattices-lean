import ISP.NonQn2C
import ISP.Main3

/-!
# `prop:nonqn`(ii) relative to the ingredients from [A5]

`prop_nonqn_suff : stmt_A5_exists → stmt_prop_nonqn_suff`, composing `NonQn2.prop_nonqn_suff_of` with Theorem 8.4
(`thmDist_suff`, relative to `stmt_A5_exists`).
-/

namespace ISP

/-- **Proposition `prop:nonqn`(ii)**, relative to `stmt_A5_exists`. -/
theorem prop_nonqn_suff (hA5 : stmt_A5_exists) : stmt_prop_nonqn_suff :=
  NonQn2.prop_nonqn_suff_of (thmDist_suff hA5)

end ISP
