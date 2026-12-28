import DepolarizingThreshold.SecondLevelSevenGroup5
import DepolarizingThreshold.SecondLevelSevenGroup6

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B of group 5 on a sub-range. -/
theorem sevenGroup5_zeroB4 :
    zeroCheck (rangeFilter 26465607619072 26527865540672 (contribB sevenGroup5) ++
      sevenTree.negB 26465607619072 26527865540672) = true := by
  decide +kernel

/-- The zero check of frame B of group 5 on a sub-range. -/
theorem sevenGroup5_zeroB5 :
    zeroCheck (rangeFilter 26527865540672 30786325577728 (contribB sevenGroup5) ++
      sevenTree.negB 26527865540672 30786325577728) = true := by
  decide +kernel

/-- The keys of frame P of group 6 lie in its range. -/
theorem sevenGroup6_rangeP :
    rangeOk 30786325577728 35184372088832 (contribP sevenGroup6) = true := by
  decide +kernel

end DepolarizingThreshold
