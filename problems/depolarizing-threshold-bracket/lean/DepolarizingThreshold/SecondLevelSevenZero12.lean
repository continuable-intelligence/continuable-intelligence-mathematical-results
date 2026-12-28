import DepolarizingThreshold.SecondLevelSevenGroup4

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B of group 4 on a sub-range. -/
theorem sevenGroup4_zeroB2 :
    zeroCheck (rangeFilter 21999090933776 22058954227784 (contribB sevenGroup4) ++
      sevenTree.negB 21999090933776 22058954227784) = true := by
  decide +kernel

/-- The zero check of frame B of group 4 on a sub-range. -/
theorem sevenGroup4_zeroB3 :
    zeroCheck (rangeFilter 22058954227784 22067544358921 (contribB sevenGroup4) ++
      sevenTree.negB 22058954227784 22067544358921) = true := by
  decide +kernel

end DepolarizingThreshold
