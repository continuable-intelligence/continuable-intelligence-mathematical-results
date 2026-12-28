import DepolarizingThreshold.SecondLevelSevenTree

/-! The identity of the second-level law on 7 uses at the nondecreasing even-even label lists
with given first labels (and second labels), evaluated by the kernel with the values of the search
tree. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The rows with first labels 2, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows2_7 :
    ((monoLists 5 7).map fun L => [2] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 2, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows2_8 :
    ((monoLists 5 8).map fun L => [2] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 2, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows2_9 :
    ((monoLists 5 9).map fun L => [2] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 2, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows2_10 :
    ((monoLists 5 10).map fun L => [2] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 2, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows2_11 :
    ((monoLists 5 11).map fun L => [2] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 2, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows2_12 :
    ((monoLists 5 12).map fun L => [2] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 2, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows2_13 :
    ((monoLists 5 13).map fun L => [2] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 3, 3; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_3_3 :
    ((monoLists 0 3).map fun L => [3, 3, 3, 3, 3, 3] ++ 3 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 3, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_3_4 :
    ((monoLists 0 4).map fun L => [3, 3, 3, 3, 3, 3] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 3, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_3_5 :
    ((monoLists 0 5).map fun L => [3, 3, 3, 3, 3, 3] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 3, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_3_6 :
    ((monoLists 0 6).map fun L => [3, 3, 3, 3, 3, 3] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 3, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_3_7 :
    ((monoLists 0 7).map fun L => [3, 3, 3, 3, 3, 3] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 3, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_3_8 :
    ((monoLists 0 8).map fun L => [3, 3, 3, 3, 3, 3] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 3, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_3_9 :
    ((monoLists 0 9).map fun L => [3, 3, 3, 3, 3, 3] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 3, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_3_10 :
    ((monoLists 0 10).map fun L => [3, 3, 3, 3, 3, 3] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 3, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_3_11 :
    ((monoLists 0 11).map fun L => [3, 3, 3, 3, 3, 3] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 3, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_3_12 :
    ((monoLists 0 12).map fun L => [3, 3, 3, 3, 3, 3] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 3, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_3_13 :
    ((monoLists 0 13).map fun L => [3, 3, 3, 3, 3, 3] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_4 :
    ((monoLists 1 4).map fun L => [3, 3, 3, 3, 3] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_5 :
    ((monoLists 1 5).map fun L => [3, 3, 3, 3, 3] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_6 :
    ((monoLists 1 6).map fun L => [3, 3, 3, 3, 3] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_7 :
    ((monoLists 1 7).map fun L => [3, 3, 3, 3, 3] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_8 :
    ((monoLists 1 8).map fun L => [3, 3, 3, 3, 3] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_9 :
    ((monoLists 1 9).map fun L => [3, 3, 3, 3, 3] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_10 :
    ((monoLists 1 10).map fun L => [3, 3, 3, 3, 3] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_11 :
    ((monoLists 1 11).map fun L => [3, 3, 3, 3, 3] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_12 :
    ((monoLists 1 12).map fun L => [3, 3, 3, 3, 3] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 3, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_3_13 :
    ((monoLists 1 13).map fun L => [3, 3, 3, 3, 3] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_4 :
    ((monoLists 2 4).map fun L => [3, 3, 3, 3] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_5 :
    ((monoLists 2 5).map fun L => [3, 3, 3, 3] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_6 :
    ((monoLists 2 6).map fun L => [3, 3, 3, 3] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_7 :
    ((monoLists 2 7).map fun L => [3, 3, 3, 3] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_8 :
    ((monoLists 2 8).map fun L => [3, 3, 3, 3] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_9 :
    ((monoLists 2 9).map fun L => [3, 3, 3, 3] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_10 :
    ((monoLists 2 10).map fun L => [3, 3, 3, 3] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_11 :
    ((monoLists 2 11).map fun L => [3, 3, 3, 3] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 12, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_12_12 :
    ((monoLists 1 12).map fun L => [3, 3, 3, 3, 12] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_12_13 :
    ((monoLists 1 13).map fun L => [3, 3, 3, 3, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 3, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_3_13 :
    ((monoLists 2 13).map fun L => [3, 3, 3, 3] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_4 :
    ((monoLists 3 4).map fun L => [3, 3, 3] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

end DepolarizingThreshold
