import DepolarizingThreshold.SecondLevelSevenBlocksA4
import DepolarizingThreshold.SecondLevelSevenBlocksB3
import DepolarizingThreshold.SecondLevelSevenBlocksC3

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [21990232555520, 26388279066624). -/
def sevenGroup4 : List SixBlock :=
  [sevenBlock30, sevenBlock31, sevenBlock32, sevenBlock33, sevenBlock34, sevenBlock35,
   sevenBlock36, sevenBlock37, sevenBlock38, sevenBlock39]

theorem sevenGroup4_ok : sevenGroup4.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup4, List.all_cons, List.all_nil, sevenBlock30_ok, sevenBlock31_ok,
    sevenBlock32_ok, sevenBlock33_ok, sevenBlock34_ok, sevenBlock35_ok, sevenBlock36_ok,
    sevenBlock37_ok, sevenBlock38_ok, sevenBlock39_ok, Bool.and_true]

end DepolarizingThreshold
