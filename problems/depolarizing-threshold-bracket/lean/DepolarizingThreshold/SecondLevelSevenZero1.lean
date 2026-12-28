import DepolarizingThreshold.SecondLevelSevenGroup1
import DepolarizingThreshold.SecondLevelSevenGroup2

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame P on the range of group 1. -/
theorem sevenGroup1_zeroP :
    zeroCheck (contribP sevenGroup1 ++ sevenTree.negP 0 13194139533312) = true := by
  decide +kernel

/-- The zero check of frame B on the range of group 1. -/
theorem sevenGroup1_zeroB :
    zeroCheck (contribB sevenGroup1 ++ sevenTree.negB 0 13194139533312) = true := by
  decide +kernel

/-- The keys of frame P of group 2 lie in its range. -/
theorem sevenGroup2_rangeP :
    rangeOk 13194139533312 17592186044416 (contribP sevenGroup2) = true := by
  decide +kernel

end DepolarizingThreshold
