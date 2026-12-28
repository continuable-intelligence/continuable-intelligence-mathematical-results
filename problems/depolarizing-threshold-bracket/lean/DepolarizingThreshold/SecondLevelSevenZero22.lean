import DepolarizingThreshold.SecondLevelSevenGroup6

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The keys of frame B of group 6 lie in its range. -/
theorem sevenGroup6_rangeB :
    rangeOk 30786325577728 35184372088832 (contribB sevenGroup6) = true := by
  decide +kernel

/-- The zero check of frame B of group 6 on a sub-range. -/
theorem sevenGroup6_zeroB0 :
    zeroCheck (rangeFilter 30786325577728 30795184250880 (contribB sevenGroup6) ++
      sevenTree.negB 30786325577728 30795184250880) = true := by
  decide +kernel

end DepolarizingThreshold
