import DepolarizingThreshold.SecondLevelSevenGroup13
import DepolarizingThreshold.SecondLevelSevenGroup14

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B on the range of group 13. -/
theorem sevenGroup13_zeroB :
    zeroCheck (contribB sevenGroup13 ++ sevenTree.negB 87960930222080 114349209288704) = true := by
  decide +kernel

/-- The zero check of frame P on the range of group 14. -/
theorem sevenGroup14_zeroP :
    zeroCheck (contribP sevenGroup14 ++ sevenTree.negP 114349209288704 281474976710656) = true := by
  decide +kernel

/-- The zero check of frame B on the range of group 14. -/
theorem sevenGroup14_zeroB :
    zeroCheck (contribB sevenGroup14 ++ sevenTree.negB 114349209288704 281474976710656) = true := by
  decide +kernel

end DepolarizingThreshold
