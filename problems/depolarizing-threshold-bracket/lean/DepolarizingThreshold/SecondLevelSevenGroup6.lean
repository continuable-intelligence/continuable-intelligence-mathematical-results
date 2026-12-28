import DepolarizingThreshold.SecondLevelSevenBlocksA24
import DepolarizingThreshold.SecondLevelSevenBlocksB22
import DepolarizingThreshold.SecondLevelSevenBlocksC22

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [30786325577728, 35184372088832). -/
def sevenGroup6 : List SixBlock :=
  [sevenBlock47, sevenBlock48, sevenBlock49, sevenBlock50, sevenBlock51, sevenBlock52,
   sevenBlock53, sevenBlock54]

theorem sevenGroup6_ok : sevenGroup6.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup6, List.all_cons, List.all_nil, sevenBlock47_ok, sevenBlock48_ok,
    sevenBlock49_ok, sevenBlock50_ok, sevenBlock51_ok, sevenBlock52_ok, sevenBlock53_ok,
    sevenBlock54_ok, Bool.and_true]

end DepolarizingThreshold
