import DepolarizingThreshold.SecondLevelSevenBlocksA1
import DepolarizingThreshold.SecondLevelSevenBlocksB1
import DepolarizingThreshold.SecondLevelSevenBlocksC1

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [13194139533312, 17592186044416). -/
def sevenGroup2 : List SixBlock :=
  [sevenBlock14, sevenBlock15, sevenBlock16, sevenBlock17, sevenBlock18, sevenBlock19,
   sevenBlock20, sevenBlock21]

theorem sevenGroup2_ok : sevenGroup2.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup2, List.all_cons, List.all_nil, sevenBlock14_ok, sevenBlock15_ok,
    sevenBlock16_ok, sevenBlock17_ok, sevenBlock18_ok, sevenBlock19_ok, sevenBlock20_ok,
    sevenBlock21_ok, Bool.and_true]

end DepolarizingThreshold
