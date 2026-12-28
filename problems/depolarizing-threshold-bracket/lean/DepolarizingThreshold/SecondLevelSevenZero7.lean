import DepolarizingThreshold.SecondLevelSevenGroup3
import DepolarizingThreshold.SecondLevelSevenGroup4

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame B of group 3 on a sub-range. -/
theorem sevenGroup3_zeroB2 :
    zeroCheck (rangeFilter 17609502228560 17729625006594 (contribB sevenGroup3) ++
      sevenTree.negB 17609502228560 17729625006594) = true := by
  decide +kernel

/-- The zero check of frame B of group 3 on a sub-range. -/
theorem sevenGroup3_zeroB3 :
    zeroCheck (rangeFilter 17729625006594 21990232555520 (contribB sevenGroup3) ++
      sevenTree.negB 17729625006594 21990232555520) = true := by
  decide +kernel

/-- The keys of frame P of group 4 lie in its range. -/
theorem sevenGroup4_rangeP :
    rangeOk 21990232555520 26388279066624 (contribP sevenGroup4) = true := by
  decide +kernel

end DepolarizingThreshold
