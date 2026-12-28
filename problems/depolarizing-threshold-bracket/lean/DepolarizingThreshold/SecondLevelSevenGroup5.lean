import DepolarizingThreshold.SecondLevelSevenBlocksA8
import DepolarizingThreshold.SecondLevelSevenBlocksB8
import DepolarizingThreshold.SecondLevelSevenBlocksC8

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [26388279066624, 30786325577728). -/
def sevenGroup5 : List SixBlock :=
  [sevenBlock40, sevenBlock41, sevenBlock42, sevenBlock43, sevenBlock44, sevenBlock45,
   sevenBlock46]

theorem sevenGroup5_ok : sevenGroup5.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup5, List.all_cons, List.all_nil, sevenBlock40_ok, sevenBlock41_ok,
    sevenBlock42_ok, sevenBlock43_ok, sevenBlock44_ok, sevenBlock45_ok, sevenBlock46_ok,
    Bool.and_true]

end DepolarizingThreshold
