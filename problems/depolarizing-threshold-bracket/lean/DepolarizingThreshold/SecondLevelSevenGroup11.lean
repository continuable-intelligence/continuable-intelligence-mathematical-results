import DepolarizingThreshold.SecondLevelSevenBlocksA24
import DepolarizingThreshold.SecondLevelSevenBlocksB24
import DepolarizingThreshold.SecondLevelSevenBlocksC24

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [61572651155456, 70368744177664). -/
def sevenGroup11 : List SixBlock :=
  [sevenBlock86, sevenBlock87, sevenBlock88, sevenBlock89, sevenBlock90, sevenBlock91,
   sevenBlock92]

theorem sevenGroup11_ok : sevenGroup11.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup11, List.all_cons, List.all_nil, sevenBlock86_ok, sevenBlock87_ok,
    sevenBlock88_ok, sevenBlock89_ok, sevenBlock90_ok, sevenBlock91_ok, sevenBlock92_ok,
    Bool.and_true]

end DepolarizingThreshold
