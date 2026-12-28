import DepolarizingThreshold.DualSixNodes

/-! The transposed identity of the dual certificate at the nondecreasing even-even label lists,
by first label, evaluated by the kernel (decide) with the values of the search tree. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

theorem dualSixRows0 : ((monoLists 5 0).map (0 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows1 : ((monoLists 5 1).map (1 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows2 : ((monoLists 5 2).map (2 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows3 : ((monoLists 5 3).map (3 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows4 : ((monoLists 5 4).map (4 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows5 : ((monoLists 5 5).map (5 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows6 : ((monoLists 5 6).map (6 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows7 : ((monoLists 5 7).map (7 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows8 : ((monoLists 5 8).map (8 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows9 : ((monoLists 5 9).map (9 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows10 : ((monoLists 5 10).map (10 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows11 : ((monoLists 5 11).map (11 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows12 : ((monoLists 5 12).map (12 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

theorem dualSixRows13 : ((monoLists 5 13).map (13 :: ·)).all
    (dualRowOk dualSixDenB dualSixDenP dualSixTree) = true := by
  decide +kernel

end DepolarizingThreshold
