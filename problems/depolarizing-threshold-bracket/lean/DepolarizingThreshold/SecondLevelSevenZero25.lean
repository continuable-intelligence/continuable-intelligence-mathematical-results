import DepolarizingThreshold.SecondLevelSevenGroup8
import DepolarizingThreshold.SecondLevelSevenGroup9

/-! Zero checks of the second-level law on 7 uses: the sorted weighted tables of a group of
blocks minus the values of the search tree on its key range (or on a sub-range, with a check that
every key of the group lies in its range), evaluated by the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The zero check of frame P on the range of group 8. -/
theorem sevenGroup8_zeroP :
    zeroCheck (contribP sevenGroup8 ++ sevenTree.negP 48378511622144 52776558133248) = true := by
  decide +kernel

/-- The zero check of frame B on the range of group 8. -/
theorem sevenGroup8_zeroB :
    zeroCheck (contribB sevenGroup8 ++ sevenTree.negB 48378511622144 52776558133248) = true := by
  decide +kernel

/-- The keys of frame P of group 9 lie in its range. -/
theorem sevenGroup9_rangeP :
    rangeOk 52776558133248 57174604644352 (contribP sevenGroup9) = true := by
  decide +kernel

end DepolarizingThreshold
