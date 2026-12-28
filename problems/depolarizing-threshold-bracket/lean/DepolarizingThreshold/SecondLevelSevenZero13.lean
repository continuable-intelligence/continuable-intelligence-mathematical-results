import DepolarizingThreshold.SecondLevelSevenGroup4
import DepolarizingThreshold.SecondLevelSevenGroup5

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B of group 4 on a sub-range. -/
theorem sevenGroup4_zeroB4 :
    zeroCheck (rangeFilter 22067544358921 22196407767112 (contribB sevenGroup4) ++
      sevenTree.negB 22067544358921 22196407767112) = true := by
  decide +kernel

/-- The zero check of frame B of group 4 on a sub-range. -/
theorem sevenGroup4_zeroB5 :
    zeroCheck (rangeFilter 22196407767112 26388279066624 (contribB sevenGroup4) ++
      sevenTree.negB 22196407767112 26388279066624) = true := by
  decide +kernel

/-- The keys of frame P of group 5 lie in its range. -/
theorem sevenGroup5_rangeP :
    rangeOk 26388279066624 30786325577728 (contribP sevenGroup5) = true := by
  decide +kernel

end DepolarizingThreshold
