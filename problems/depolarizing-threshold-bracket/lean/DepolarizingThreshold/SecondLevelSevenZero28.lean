import DepolarizingThreshold.SecondLevelSevenGroup10

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame P of group 10 on a sub-range. -/
theorem sevenGroup10_zeroP0 :
    zeroCheck (rangeFilter 57174604644352 57750264741896 (contribP sevenGroup10) ++
      sevenTree.negP 57174604644352 57750264741896) = true := by
  decide +kernel

/-- The zero check of frame P of group 10 on a sub-range. -/
theorem sevenGroup10_zeroP1 :
    zeroCheck (rangeFilter 57750264741896 61572651155456 (contribP sevenGroup10) ++
      sevenTree.negP 57750264741896 61572651155456) = true := by
  decide +kernel

/-- The keys of frame B of group 10 lie in its range. -/
theorem sevenGroup10_rangeB :
    rangeOk 57174604644352 61572651155456 (contribB sevenGroup10) = true := by
  decide +kernel

end DepolarizingThreshold
