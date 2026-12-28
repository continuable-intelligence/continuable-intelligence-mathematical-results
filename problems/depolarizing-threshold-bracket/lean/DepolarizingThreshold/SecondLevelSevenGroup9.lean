import DepolarizingThreshold.SecondLevelSevenBlocksB22
import DepolarizingThreshold.SecondLevelSevenBlocksC22

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [52776558133248, 57174604644352). -/
def sevenGroup9 : List SixBlock :=
  [sevenBlock73, sevenBlock74, sevenBlock75, sevenBlock76, sevenBlock77, sevenBlock78,
   sevenBlock79, sevenBlock80]

theorem sevenGroup9_ok : sevenGroup9.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup9, List.all_cons, List.all_nil, sevenBlock73_ok, sevenBlock74_ok,
    sevenBlock75_ok, sevenBlock76_ok, sevenBlock77_ok, sevenBlock78_ok, sevenBlock79_ok,
    sevenBlock80_ok, Bool.and_true]

end DepolarizingThreshold
