import DepolarizingThreshold.SecondLevelSevenGroup5

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame P of group 5 on a sub-range. -/
theorem sevenGroup5_zeroP0 :
    zeroCheck (rangeFilter 26388279066624 26390428975105 (contribP sevenGroup5) ++
      sevenTree.negP 26388279066624 26390428975105) = true := by
  decide +kernel

/-- The zero check of frame P of group 5 on a sub-range. -/
theorem sevenGroup5_zeroP1 :
    zeroCheck (rangeFilter 26390428975105 26398077059073 (contribP sevenGroup5) ++
      sevenTree.negP 26390428975105 26398077059073) = true := by
  decide +kernel

end DepolarizingThreshold
