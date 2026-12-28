import DepolarizingThreshold.DualSixBlocksD

/-! The zero check of the weighted tables of frame P of the key range of spin pattern
`(n2, n1) = (0, 6)` against the search tree, evaluated by the kernel (decide). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

theorem dualSixGroup4_zeroP :
    zeroCheck (contribP dualSixGroup4 ++ dualSixTree.negP 4069338437094 4747561509943) = true := by
  decide +kernel

end DepolarizingThreshold
