import DepolarizingThreshold.SecondLevelSevenGroup6
import DepolarizingThreshold.SecondLevelSevenGroup7

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B of group 6 on a sub-range. -/
theorem sevenGroup6_zeroB3 :
    zeroCheck (rangeFilter 30872375926784 35184372088832 (contribB sevenGroup6) ++
      sevenTree.negB 30872375926784 35184372088832) = true := by
  decide +kernel

/-- The zero check of frame P on the range of group 7. -/
theorem sevenGroup7_zeroP :
    zeroCheck (contribP sevenGroup7 ++ sevenTree.negP 35184372088832 48378511622144) = true := by
  decide +kernel

/-- The zero check of frame B on the range of group 7. -/
theorem sevenGroup7_zeroB :
    zeroCheck (contribB sevenGroup7 ++ sevenTree.negB 35184372088832 48378511622144) = true := by
  decide +kernel

end DepolarizingThreshold
