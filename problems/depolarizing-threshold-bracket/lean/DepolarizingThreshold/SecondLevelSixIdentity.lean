import DepolarizingThreshold.SecondLevelSixTree

/-! The identity of the second-level law on six uses at the nondecreasing even-even label lists,
by first label, evaluated by the kernel with the values of the search tree. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

theorem sixRows0 :
    ((monoLists 5 0).map (0 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows1 :
    ((monoLists 5 1).map (1 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows2 :
    ((monoLists 5 2).map (2 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows3 :
    ((monoLists 5 3).map (3 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows4 :
    ((monoLists 5 4).map (4 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows5 :
    ((monoLists 5 5).map (5 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows6 :
    ((monoLists 5 6).map (6 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows7 :
    ((monoLists 5 7).map (7 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows8 :
    ((monoLists 5 8).map (8 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows9 :
    ((monoLists 5 9).map (9 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows10 :
    ((monoLists 5 10).map (10 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows11 :
    ((monoLists 5 11).map (11 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows12 :
    ((monoLists 5 12).map (12 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

theorem sixRows13 :
    ((monoLists 5 13).map (13 :: ·)).all (rowOk sixDenP sixDenB sixTree) = true := by
  decide +kernel

end DepolarizingThreshold
