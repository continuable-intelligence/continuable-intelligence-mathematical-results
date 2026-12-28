import DepolarizingThreshold.SecondLevelSevenTree

/-! The identity of the second-level law on 7 uses at the nondecreasing even-even label lists
with given first labels (and second labels), evaluated by the kernel with the values of the search
tree. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The rows with first labels 0, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows0_4 :
    ((monoLists 5 4).map fun L => [0] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 0, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows0_5 :
    ((monoLists 5 5).map fun L => [0] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 0, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows0_6 :
    ((monoLists 5 6).map fun L => [0] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 0, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows0_7 :
    ((monoLists 5 7).map fun L => [0] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 0, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows0_8 :
    ((monoLists 5 8).map fun L => [0] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 0, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows0_9 :
    ((monoLists 5 9).map fun L => [0] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 0, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows0_10 :
    ((monoLists 5 10).map fun L => [0] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 0, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows0_11 :
    ((monoLists 5 11).map fun L => [0] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 0, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows0_12 :
    ((monoLists 5 12).map fun L => [0] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 0, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows0_13 :
    ((monoLists 5 13).map fun L => [0] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 1; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_1 :
    ((monoLists 4 1).map fun L => [1, 1] ++ 1 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 2; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_2 :
    ((monoLists 4 2).map fun L => [1, 1] ++ 2 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 3, 3; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_3_3 :
    ((monoLists 3 3).map fun L => [1, 1, 3] ++ 3 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 3, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_3_4 :
    ((monoLists 3 4).map fun L => [1, 1, 3] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 3, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_3_5 :
    ((monoLists 3 5).map fun L => [1, 1, 3] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 3, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_3_6 :
    ((monoLists 3 6).map fun L => [1, 1, 3] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 3, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_3_7 :
    ((monoLists 3 7).map fun L => [1, 1, 3] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 3, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_3_8 :
    ((monoLists 3 8).map fun L => [1, 1, 3] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 3, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_3_9 :
    ((monoLists 3 9).map fun L => [1, 1, 3] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 3, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_3_10 :
    ((monoLists 3 10).map fun L => [1, 1, 3] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 3, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_3_11 :
    ((monoLists 3 11).map fun L => [1, 1, 3] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 3, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_3_12 :
    ((monoLists 3 12).map fun L => [1, 1, 3] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 3, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_3_13 :
    ((monoLists 3 13).map fun L => [1, 1, 3] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_4 :
    ((monoLists 4 4).map fun L => [1, 1] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_5 :
    ((monoLists 4 5).map fun L => [1, 1] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_6 :
    ((monoLists 4 6).map fun L => [1, 1] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_7 :
    ((monoLists 4 7).map fun L => [1, 1] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_8 :
    ((monoLists 4 8).map fun L => [1, 1] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_9 :
    ((monoLists 4 9).map fun L => [1, 1] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_10 :
    ((monoLists 4 10).map fun L => [1, 1] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_11 :
    ((monoLists 4 11).map fun L => [1, 1] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_12 :
    ((monoLists 4 12).map fun L => [1, 1] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 1, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_1_13 :
    ((monoLists 4 13).map fun L => [1, 1] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 2; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_2 :
    ((monoLists 4 2).map fun L => [1, 2] ++ 2 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 3; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_3 :
    ((monoLists 4 3).map fun L => [1, 2] ++ 3 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_4 :
    ((monoLists 4 4).map fun L => [1, 2] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_5 :
    ((monoLists 4 5).map fun L => [1, 2] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_6 :
    ((monoLists 4 6).map fun L => [1, 2] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_7 :
    ((monoLists 4 7).map fun L => [1, 2] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_8 :
    ((monoLists 4 8).map fun L => [1, 2] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_9 :
    ((monoLists 4 9).map fun L => [1, 2] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_10 :
    ((monoLists 4 10).map fun L => [1, 2] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_11 :
    ((monoLists 4 11).map fun L => [1, 2] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_12 :
    ((monoLists 4 12).map fun L => [1, 2] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 2, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_2_13 :
    ((monoLists 4 13).map fun L => [1, 2] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 3, 3; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_3_3 :
    ((monoLists 3 3).map fun L => [1, 3, 3] ++ 3 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 3, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_3_4 :
    ((monoLists 3 4).map fun L => [1, 3, 3] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 3, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_3_5 :
    ((monoLists 3 5).map fun L => [1, 3, 3] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 3, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_3_6 :
    ((monoLists 3 6).map fun L => [1, 3, 3] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 3, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_3_7 :
    ((monoLists 3 7).map fun L => [1, 3, 3] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 3, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_3_8 :
    ((monoLists 3 8).map fun L => [1, 3, 3] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 3, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_3_9 :
    ((monoLists 3 9).map fun L => [1, 3, 3] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 3, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_3_10 :
    ((monoLists 3 10).map fun L => [1, 3, 3] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 3, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_3_11 :
    ((monoLists 3 11).map fun L => [1, 3, 3] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 3, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_3_12 :
    ((monoLists 3 12).map fun L => [1, 3, 3] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 3, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_3_13 :
    ((monoLists 3 13).map fun L => [1, 3, 3] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_4 :
    ((monoLists 4 4).map fun L => [1, 3] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_5 :
    ((monoLists 4 5).map fun L => [1, 3] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_6 :
    ((monoLists 4 6).map fun L => [1, 3] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_7 :
    ((monoLists 4 7).map fun L => [1, 3] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_8 :
    ((monoLists 4 8).map fun L => [1, 3] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_9 :
    ((monoLists 4 9).map fun L => [1, 3] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_10 :
    ((monoLists 4 10).map fun L => [1, 3] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_11 :
    ((monoLists 4 11).map fun L => [1, 3] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_12 :
    ((monoLists 4 12).map fun L => [1, 3] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 1, 3, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows1_3_13 :
    ((monoLists 4 13).map fun L => [1, 3] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

end DepolarizingThreshold
