import DepolarizingThreshold.SecondLevelSevenGroup10
import DepolarizingThreshold.SecondLevelSevenGroup11

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B of group 10 on a sub-range. -/
theorem sevenGroup10_zeroB0 :
    zeroCheck (rangeFilter 57174604644352 57750264741896 (contribB sevenGroup10) ++
      sevenTree.negB 57174604644352 57750264741896) = true := by
  decide +kernel

/-- The zero check of frame B of group 10 on a sub-range. -/
theorem sevenGroup10_zeroB1 :
    zeroCheck (rangeFilter 57750264741896 61572651155456 (contribB sevenGroup10) ++
      sevenTree.negB 57750264741896 61572651155456) = true := by
  decide +kernel

/-- The keys of frame P of group 11 lie in its range. -/
theorem sevenGroup11_rangeP :
    rangeOk 61572651155456 70368744177664 (contribP sevenGroup11) = true := by
  decide +kernel

end DepolarizingThreshold
