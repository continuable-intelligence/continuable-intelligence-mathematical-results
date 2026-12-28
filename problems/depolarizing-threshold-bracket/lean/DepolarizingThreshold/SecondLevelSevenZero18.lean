import DepolarizingThreshold.SecondLevelSevenGroup5

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B of group 5 on a sub-range. -/
theorem sevenGroup5_zeroB2 :
    zeroCheck (rangeFilter 26398077059073 26457015337472 (contribB sevenGroup5) ++
      sevenTree.negB 26398077059073 26457015337472) = true := by
  decide +kernel

/-- The zero check of frame B of group 5 on a sub-range. -/
theorem sevenGroup5_zeroB3 :
    zeroCheck (rangeFilter 26457015337472 26465607619072 (contribB sevenGroup5) ++
      sevenTree.negB 26457015337472 26465607619072) = true := by
  decide +kernel

end DepolarizingThreshold
