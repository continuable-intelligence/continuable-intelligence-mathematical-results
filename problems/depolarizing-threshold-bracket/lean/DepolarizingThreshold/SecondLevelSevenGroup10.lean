import DepolarizingThreshold.SecondLevelSevenBlocksB23
import DepolarizingThreshold.SecondLevelSevenBlocksC23

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [57174604644352, 61572651155456). -/
def sevenGroup10 : List SixBlock :=
  [sevenBlock81, sevenBlock82, sevenBlock83, sevenBlock84, sevenBlock85]

theorem sevenGroup10_ok : sevenGroup10.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup10, List.all_cons, List.all_nil, sevenBlock81_ok, sevenBlock82_ok,
    sevenBlock83_ok, sevenBlock84_ok, sevenBlock85_ok, Bool.and_true]

end DepolarizingThreshold
