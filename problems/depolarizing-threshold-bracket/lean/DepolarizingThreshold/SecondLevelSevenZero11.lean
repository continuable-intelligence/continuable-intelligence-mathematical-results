import DepolarizingThreshold.SecondLevelSevenGroup4

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B of group 4 on a sub-range. -/
theorem sevenGroup4_zeroB0 :
    zeroCheck (rangeFilter 21990232555520 21991442908160 (contribB sevenGroup4) ++
      sevenTree.negB 21990232555520 21991442908160) = true := by
  decide +kernel

/-- The zero check of frame B of group 4 on a sub-range. -/
theorem sevenGroup4_zeroB1 :
    zeroCheck (rangeFilter 21991442908160 21999090933776 (contribB sevenGroup4) ++
      sevenTree.negB 21991442908160 21999090933776) = true := by
  decide +kernel

end DepolarizingThreshold
