import DepolarizingThreshold.SecondLevelSevenGroup11

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame P of group 11 on a sub-range. -/
theorem sevenGroup11_zeroP0 :
    zeroCheck (rangeFilter 61572651155456 62199735291904 (contribP sevenGroup11) ++
      sevenTree.negP 61572651155456 62199735291904) = true := by
  decide +kernel

/-- The zero check of frame P of group 11 on a sub-range. -/
theorem sevenGroup11_zeroP1 :
    zeroCheck (rangeFilter 62199735291904 70368744177664 (contribP sevenGroup11) ++
      sevenTree.negP 62199735291904 70368744177664) = true := by
  decide +kernel

/-- The keys of frame B of group 11 lie in its range. -/
theorem sevenGroup11_rangeB :
    rangeOk 61572651155456 70368744177664 (contribB sevenGroup11) = true := by
  decide +kernel

end DepolarizingThreshold
