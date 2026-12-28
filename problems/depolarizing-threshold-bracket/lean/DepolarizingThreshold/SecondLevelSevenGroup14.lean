import DepolarizingThreshold.SecondLevelSevenBlocksA25
import DepolarizingThreshold.SecondLevelSevenBlocksC24

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [114349209288704, 281474976710656). -/
def sevenGroup14 : List SixBlock :=
  [sevenBlock123, sevenBlock124, sevenBlock125, sevenBlock126, sevenBlock127, sevenBlock128,
   sevenBlock129, sevenBlock130, sevenBlock131, sevenBlock132, sevenBlock133, sevenBlock134,
   sevenBlock135, sevenBlock136, sevenBlock137, sevenBlock138, sevenBlock139, sevenBlock140,
   sevenBlock141, sevenBlock142, sevenBlock143, sevenBlock144, sevenBlock145, sevenBlock146,
   sevenBlock147, sevenBlock148]

theorem sevenGroup14_ok : sevenGroup14.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup14, List.all_cons, List.all_nil, sevenBlock123_ok, sevenBlock124_ok,
    sevenBlock125_ok, sevenBlock126_ok, sevenBlock127_ok, sevenBlock128_ok, sevenBlock129_ok,
    sevenBlock130_ok, sevenBlock131_ok, sevenBlock132_ok, sevenBlock133_ok, sevenBlock134_ok,
    sevenBlock135_ok, sevenBlock136_ok, sevenBlock137_ok, sevenBlock138_ok, sevenBlock139_ok,
    sevenBlock140_ok, sevenBlock141_ok, sevenBlock142_ok, sevenBlock143_ok, sevenBlock144_ok,
    sevenBlock145_ok, sevenBlock146_ok, sevenBlock147_ok, sevenBlock148_ok, Bool.and_true]

end DepolarizingThreshold
