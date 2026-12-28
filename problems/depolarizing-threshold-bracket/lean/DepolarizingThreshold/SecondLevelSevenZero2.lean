import DepolarizingThreshold.SecondLevelSevenGroup2

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame P of group 2 on a sub-range. -/
theorem sevenGroup2_zeroP0 :
    zeroCheck (rangeFilter 13194139533312 13203803244033 (contribP sevenGroup2) ++
      sevenTree.negP 13194139533312 13203803244033) = true := by
  decide +kernel

/-- The zero check of frame P of group 2 on a sub-range. -/
theorem sevenGroup2_zeroP1 :
    zeroCheck (rangeFilter 13203803244033 17592186044416 (contribP sevenGroup2) ++
      sevenTree.negP 13203803244033 17592186044416) = true := by
  decide +kernel

/-- The keys of frame B of group 2 lie in its range. -/
theorem sevenGroup2_rangeB :
    rangeOk 13194139533312 17592186044416 (contribB sevenGroup2) = true := by
  decide +kernel

end DepolarizingThreshold
