import DepolarizingThreshold.SecondLevelSevenBlocksB22
import DepolarizingThreshold.SecondLevelSevenBlocksC22

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [48378511622144, 52776558133248). -/
def sevenGroup8 : List SixBlock :=
  [sevenBlock67, sevenBlock68, sevenBlock69, sevenBlock70, sevenBlock71, sevenBlock72]

theorem sevenGroup8_ok : sevenGroup8.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup8, List.all_cons, List.all_nil, sevenBlock67_ok, sevenBlock68_ok,
    sevenBlock69_ok, sevenBlock70_ok, sevenBlock71_ok, sevenBlock72_ok, Bool.and_true]

end DepolarizingThreshold
