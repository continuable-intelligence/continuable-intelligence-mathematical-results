import DepolarizingThreshold.SecondLevelSevenGroup11
import DepolarizingThreshold.SecondLevelSevenGroup12

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B of group 11 on a sub-range. -/
theorem sevenGroup11_zeroB0 :
    zeroCheck (rangeFilter 61572651155456 62199735291904 (contribB sevenGroup11) ++
      sevenTree.negB 61572651155456 62199735291904) = true := by
  decide +kernel

/-- The zero check of frame B of group 11 on a sub-range. -/
theorem sevenGroup11_zeroB1 :
    zeroCheck (rangeFilter 62199735291904 70368744177664 (contribB sevenGroup11) ++
      sevenTree.negB 62199735291904 70368744177664) = true := by
  decide +kernel

/-- The zero check of frame P on the range of group 12. -/
theorem sevenGroup12_zeroP :
    zeroCheck (contribP sevenGroup12 ++ sevenTree.negP 70368744177664 87960930222080) = true := by
  decide +kernel

end DepolarizingThreshold
