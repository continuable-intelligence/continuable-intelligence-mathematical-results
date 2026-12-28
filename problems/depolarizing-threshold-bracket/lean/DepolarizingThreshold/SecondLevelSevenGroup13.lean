import DepolarizingThreshold.SecondLevelSevenBlocksA25
import DepolarizingThreshold.SecondLevelSevenBlocksC24

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [87960930222080, 114349209288704). -/
def sevenGroup13 : List SixBlock :=
  [sevenBlock109, sevenBlock110, sevenBlock111, sevenBlock112, sevenBlock113, sevenBlock114,
   sevenBlock115, sevenBlock116, sevenBlock117, sevenBlock118, sevenBlock119, sevenBlock120,
   sevenBlock121, sevenBlock122]

theorem sevenGroup13_ok : sevenGroup13.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup13, List.all_cons, List.all_nil, sevenBlock109_ok, sevenBlock110_ok,
    sevenBlock111_ok, sevenBlock112_ok, sevenBlock113_ok, sevenBlock114_ok, sevenBlock115_ok,
    sevenBlock116_ok, sevenBlock117_ok, sevenBlock118_ok, sevenBlock119_ok, sevenBlock120_ok,
    sevenBlock121_ok, sevenBlock122_ok, Bool.and_true]

end DepolarizingThreshold
