import DepolarizingThreshold.SecondLevelSevenGroup6

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame P of group 6 on a sub-range. -/
theorem sevenGroup6_zeroP2 :
    zeroCheck (rangeFilter 30855078912000 30872375926784 (contribP sevenGroup6) ++
      sevenTree.negP 30855078912000 30872375926784) = true := by
  decide +kernel

/-- The zero check of frame P of group 6 on a sub-range. -/
theorem sevenGroup6_zeroP3 :
    zeroCheck (rangeFilter 30872375926784 35184372088832 (contribP sevenGroup6) ++
      sevenTree.negP 30872375926784 35184372088832) = true := by
  decide +kernel

end DepolarizingThreshold
