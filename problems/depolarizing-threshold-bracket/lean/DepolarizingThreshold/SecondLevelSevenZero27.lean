import DepolarizingThreshold.SecondLevelSevenGroup9
import DepolarizingThreshold.SecondLevelSevenGroup10

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B of group 9 on a sub-range. -/
theorem sevenGroup9_zeroB0 :
    zeroCheck (rangeFilter 52776558133248 53395050237961 (contribB sevenGroup9) ++
      sevenTree.negB 52776558133248 53395050237961) = true := by
  decide +kernel

/-- The zero check of frame B of group 9 on a sub-range. -/
theorem sevenGroup9_zeroB1 :
    zeroCheck (rangeFilter 53395050237961 57174604644352 (contribB sevenGroup9) ++
      sevenTree.negB 53395050237961 57174604644352) = true := by
  decide +kernel

/-- The keys of frame P of group 10 lie in its range. -/
theorem sevenGroup10_rangeP :
    rangeOk 57174604644352 61572651155456 (contribP sevenGroup10) = true := by
  decide +kernel

end DepolarizingThreshold
