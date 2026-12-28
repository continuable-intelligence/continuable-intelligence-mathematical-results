import DepolarizingThreshold.SecondLevelSevenTree

/-! The identity of the second-level law on 7 uses at the nondecreasing even-even label lists
with given first labels (and second labels), evaluated by the kernel with the values of the search
tree. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The rows with first labels 3, 3, 8, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_8_12 :
    ((monoLists 3 12).map fun L => [3, 3, 8] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 8, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_8_13 :
    ((monoLists 3 13).map fun L => [3, 3, 8] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 9, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_9_9 :
    ((monoLists 3 9).map fun L => [3, 3, 9] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 9, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_9_10 :
    ((monoLists 3 10).map fun L => [3, 3, 9] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 9, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_9_11 :
    ((monoLists 3 11).map fun L => [3, 3, 9] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 9, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_9_12 :
    ((monoLists 3 12).map fun L => [3, 3, 9] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 9, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_9_13 :
    ((monoLists 3 13).map fun L => [3, 3, 9] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_10 :
    ((monoLists 4 10).map fun L => [3, 3] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_11 :
    ((monoLists 4 11).map fun L => [3, 3] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 12, 12, 12, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_12_12_12_12 :
    ((monoLists 1 12).map fun L => [3, 3, 12, 12, 12] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 12, 12, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_12_12_12_13 :
    ((monoLists 1 13).map fun L => [3, 3, 12, 12, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 12, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_12_12_13 :
    ((monoLists 2 13).map fun L => [3, 3, 12, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_12_13 :
    ((monoLists 3 13).map fun L => [3, 3, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_13 :
    ((monoLists 4 13).map fun L => [3, 3] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 4, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_4_4 :
    ((monoLists 4 4).map fun L => [3, 4] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 4, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_4_5 :
    ((monoLists 4 5).map fun L => [3, 4] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 4, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_4_6 :
    ((monoLists 4 6).map fun L => [3, 4] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 4, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_4_7 :
    ((monoLists 4 7).map fun L => [3, 4] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 4, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_4_8 :
    ((monoLists 4 8).map fun L => [3, 4] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 4, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_4_9 :
    ((monoLists 4 9).map fun L => [3, 4] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 4, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_4_10 :
    ((monoLists 4 10).map fun L => [3, 4] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 4, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_4_11 :
    ((monoLists 4 11).map fun L => [3, 4] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 4, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_4_12 :
    ((monoLists 4 12).map fun L => [3, 4] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 4, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_4_13 :
    ((monoLists 4 13).map fun L => [3, 4] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 5, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_5_5 :
    ((monoLists 4 5).map fun L => [3, 5] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 5, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_5_6 :
    ((monoLists 4 6).map fun L => [3, 5] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 5, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_5_7 :
    ((monoLists 4 7).map fun L => [3, 5] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 5, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_5_8 :
    ((monoLists 4 8).map fun L => [3, 5] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 5, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_5_9 :
    ((monoLists 4 9).map fun L => [3, 5] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 5, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_5_10 :
    ((monoLists 4 10).map fun L => [3, 5] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 5, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_5_11 :
    ((monoLists 4 11).map fun L => [3, 5] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 5, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_5_12 :
    ((monoLists 4 12).map fun L => [3, 5] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 5, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_5_13 :
    ((monoLists 4 13).map fun L => [3, 5] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_6 :
    ((monoLists 5 6).map fun L => [3] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 7, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_7_7 :
    ((monoLists 4 7).map fun L => [3, 7] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 7, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_7_8 :
    ((monoLists 4 8).map fun L => [3, 7] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 7, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_7_9 :
    ((monoLists 4 9).map fun L => [3, 7] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 7, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_7_10 :
    ((monoLists 4 10).map fun L => [3, 7] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 7, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_7_11 :
    ((monoLists 4 11).map fun L => [3, 7] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 7, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_7_12 :
    ((monoLists 4 12).map fun L => [3, 7] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 7, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_7_13 :
    ((monoLists 4 13).map fun L => [3, 7] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 8, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_8_8 :
    ((monoLists 4 8).map fun L => [3, 8] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

end DepolarizingThreshold
