import DepolarizingThreshold.SecondLevelSevenGroup3

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame P of group 3 on a sub-range. -/
theorem sevenGroup3_zeroP0 :
    zeroCheck (rangeFilter 17592186044416 17593412878409 (contribP sevenGroup3) ++
      sevenTree.negP 17592186044416 17593412878409) = true := by
  decide +kernel

/-- The zero check of frame P of group 3 on a sub-range. -/
theorem sevenGroup3_zeroP1 :
    zeroCheck (rangeFilter 17593412878409 17609502228560 (contribP sevenGroup3) ++
      sevenTree.negP 17593412878409 17609502228560) = true := by
  decide +kernel

end DepolarizingThreshold
