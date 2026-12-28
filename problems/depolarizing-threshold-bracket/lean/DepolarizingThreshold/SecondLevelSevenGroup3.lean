import DepolarizingThreshold.SecondLevelSevenBlocksA2
import DepolarizingThreshold.SecondLevelSevenBlocksB2
import DepolarizingThreshold.SecondLevelSevenBlocksC2

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [17592186044416, 21990232555520). -/
def sevenGroup3 : List SixBlock :=
  [sevenBlock22, sevenBlock23, sevenBlock24, sevenBlock25, sevenBlock26, sevenBlock27,
   sevenBlock28, sevenBlock29]

theorem sevenGroup3_ok : sevenGroup3.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup3, List.all_cons, List.all_nil, sevenBlock22_ok, sevenBlock23_ok,
    sevenBlock24_ok, sevenBlock25_ok, sevenBlock26_ok, sevenBlock27_ok, sevenBlock28_ok,
    sevenBlock29_ok, Bool.and_true]

end DepolarizingThreshold
