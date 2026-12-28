import DepolarizingThreshold.SecondLevelSevenBlocksB22
import DepolarizingThreshold.SecondLevelSevenBlocksC22

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [35184372088832, 48378511622144). -/
def sevenGroup7 : List SixBlock :=
  [sevenBlock55, sevenBlock56, sevenBlock57, sevenBlock58, sevenBlock59, sevenBlock60,
   sevenBlock61, sevenBlock62, sevenBlock63, sevenBlock64, sevenBlock65, sevenBlock66]

theorem sevenGroup7_ok : sevenGroup7.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup7, List.all_cons, List.all_nil, sevenBlock55_ok, sevenBlock56_ok,
    sevenBlock57_ok, sevenBlock58_ok, sevenBlock59_ok, sevenBlock60_ok, sevenBlock61_ok,
    sevenBlock62_ok, sevenBlock63_ok, sevenBlock64_ok, sevenBlock65_ok, sevenBlock66_ok,
    Bool.and_true]

end DepolarizingThreshold
