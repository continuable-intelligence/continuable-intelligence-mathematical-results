import DepolarizingThreshold.DualSixZeroP

/-! The zero check of the weighted tables of frame B of the key range of spin pattern
`(n2, n1) = (0, 6)` against the search tree, evaluated by the kernel (decide). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

theorem dualSixGroup4_zeroB :
    zeroCheck (contribB dualSixGroup4 ++ dualSixTree.negB 4069338437094 4747561509943) = true := by
  decide +kernel

end DepolarizingThreshold
