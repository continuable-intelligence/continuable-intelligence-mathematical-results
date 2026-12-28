import DepolarizingThreshold.SecondLevelSevenGroup2
import DepolarizingThreshold.SecondLevelSevenGroup3

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B of group 2 on a sub-range. -/
theorem sevenGroup2_zeroB0 :
    zeroCheck (rangeFilter 13194139533312 13203803244033 (contribB sevenGroup2) ++
      sevenTree.negB 13194139533312 13203803244033) = true := by
  decide +kernel

/-- The zero check of frame B of group 2 on a sub-range. -/
theorem sevenGroup2_zeroB1 :
    zeroCheck (rangeFilter 13203803244033 17592186044416 (contribB sevenGroup2) ++
      sevenTree.negB 13203803244033 17592186044416) = true := by
  decide +kernel

/-- The keys of frame P of group 3 lie in its range. -/
theorem sevenGroup3_rangeP :
    rangeOk 17592186044416 21990232555520 (contribP sevenGroup3) = true := by
  decide +kernel

end DepolarizingThreshold
