import DepolarizingThreshold.SecondLevelSevenGroup12
import DepolarizingThreshold.SecondLevelSevenGroup13

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B on the range of group 12. -/
theorem sevenGroup12_zeroB :
    zeroCheck (contribB sevenGroup12 ++ sevenTree.negB 70368744177664 87960930222080) = true := by
  decide +kernel

/-- The zero check of frame P on the range of group 13. -/
theorem sevenGroup13_zeroP :
    zeroCheck (contribP sevenGroup13 ++ sevenTree.negP 87960930222080 114349209288704) = true := by
  decide +kernel

end DepolarizingThreshold
