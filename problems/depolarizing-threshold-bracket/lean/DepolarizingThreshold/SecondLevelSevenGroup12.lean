import DepolarizingThreshold.SecondLevelSevenBlocksA24

/-! The blocks of the second-level law on 7 uses with keys in one range of spin patterns. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The blocks of the key range [70368744177664, 87960930222080). -/
def sevenGroup12 : List SixBlock :=
  [sevenBlock93, sevenBlock94, sevenBlock95, sevenBlock96, sevenBlock97, sevenBlock98,
   sevenBlock99, sevenBlock100, sevenBlock101, sevenBlock102, sevenBlock103, sevenBlock104,
   sevenBlock105, sevenBlock106, sevenBlock107, sevenBlock108]

theorem sevenGroup12_ok : sevenGroup12.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
  simp only [sevenGroup12, List.all_cons, List.all_nil, sevenBlock93_ok, sevenBlock94_ok,
    sevenBlock95_ok, sevenBlock96_ok, sevenBlock97_ok, sevenBlock98_ok, sevenBlock99_ok,
    sevenBlock100_ok, sevenBlock101_ok, sevenBlock102_ok, sevenBlock103_ok, sevenBlock104_ok,
    sevenBlock105_ok, sevenBlock106_ok, sevenBlock107_ok, sevenBlock108_ok, Bool.and_true]

end DepolarizingThreshold
