import DepolarizingThreshold.SecondLevelSevenGroup4

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame P of group 4 on a sub-range. -/
theorem sevenGroup4_zeroP0 :
    zeroCheck (rangeFilter 21990232555520 21991442908160 (contribP sevenGroup4) ++
      sevenTree.negP 21990232555520 21991442908160) = true := by
  decide +kernel

/-- The zero check of frame P of group 4 on a sub-range. -/
theorem sevenGroup4_zeroP1 :
    zeroCheck (rangeFilter 21991442908160 21999090933776 (contribP sevenGroup4) ++
      sevenTree.negP 21991442908160 21999090933776) = true := by
  decide +kernel

end DepolarizingThreshold
