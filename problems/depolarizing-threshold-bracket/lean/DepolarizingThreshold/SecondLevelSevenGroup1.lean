import DepolarizingThreshold.SecondLevelSevenBlocksA1
import DepolarizingThreshold.SecondLevelSevenBlocksB1
import DepolarizingThreshold.SecondLevelSevenBlocksC1

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [0, 13194139533312). -/
def sevenGroup1 : List SixBlock :=
  [sevenBlock0, sevenBlock1, sevenBlock2, sevenBlock3, sevenBlock4, sevenBlock5, sevenBlock6,
   sevenBlock7, sevenBlock8, sevenBlock9, sevenBlock10, sevenBlock11, sevenBlock12, sevenBlock13]

theorem sevenGroup1_ok : sevenGroup1.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup1, List.all_cons, List.all_nil, sevenBlock0_ok, sevenBlock1_ok,
    sevenBlock2_ok, sevenBlock3_ok, sevenBlock4_ok, sevenBlock5_ok, sevenBlock6_ok, sevenBlock7_ok,
    sevenBlock8_ok, sevenBlock9_ok, sevenBlock10_ok, sevenBlock11_ok, sevenBlock12_ok,
    sevenBlock13_ok, Bool.and_true]

end DepolarizingThreshold
