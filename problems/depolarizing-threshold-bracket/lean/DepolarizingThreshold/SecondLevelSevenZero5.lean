import DepolarizingThreshold.SecondLevelSevenGroup3

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame P of group 3 on a sub-range. -/
theorem sevenGroup3_zeroP2 :
    zeroCheck (rangeFilter 17609502228560 17729625006594 (contribP sevenGroup3) ++
      sevenTree.negP 17609502228560 17729625006594) = true := by
  decide +kernel

/-- The zero check of frame P of group 3 on a sub-range. -/
theorem sevenGroup3_zeroP3 :
    zeroCheck (rangeFilter 17729625006594 21990232555520 (contribP sevenGroup3) ++
      sevenTree.negP 17729625006594 21990232555520) = true := by
  decide +kernel

/-- The keys of frame B of group 3 lie in its range. -/
theorem sevenGroup3_rangeB :
    rangeOk 17592186044416 21990232555520 (contribB sevenGroup3) = true := by
  decide +kernel

end DepolarizingThreshold
