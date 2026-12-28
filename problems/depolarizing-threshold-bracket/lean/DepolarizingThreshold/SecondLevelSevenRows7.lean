import DepolarizingThreshold.SecondLevelSevenTree

/-! The identity of the second-level law on 7 uses at the nondecreasing even-even label lists
with given first labels (and second labels), evaluated by the kernel with the values of the search
tree. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The rows with first labels 3, 8, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_8_9 :
    ((monoLists 4 9).map fun L => [3, 8] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 8, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_8_10 :
    ((monoLists 4 10).map fun L => [3, 8] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 8, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_8_11 :
    ((monoLists 4 11).map fun L => [3, 8] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 8, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_8_12 :
    ((monoLists 4 12).map fun L => [3, 8] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 8, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_8_13 :
    ((monoLists 4 13).map fun L => [3, 8] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 9, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_9_9 :
    ((monoLists 4 9).map fun L => [3, 9] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 9, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_9_10 :
    ((monoLists 4 10).map fun L => [3, 9] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 9, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_9_11 :
    ((monoLists 4 11).map fun L => [3, 9] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 9, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_9_12 :
    ((monoLists 4 12).map fun L => [3, 9] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 9, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_9_13 :
    ((monoLists 4 13).map fun L => [3, 9] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_10 :
    ((monoLists 5 10).map fun L => [3] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 11, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_11_11 :
    ((monoLists 4 11).map fun L => [3, 11] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 11, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_11_12 :
    ((monoLists 4 12).map fun L => [3, 11] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 11, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_11_13 :
    ((monoLists 4 13).map fun L => [3, 11] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 12, 12, 12, 12, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_12_12_12_12_12 :
    ((monoLists 1 12).map fun L => [3, 12, 12, 12, 12] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 12, 12, 12, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_12_12_12_12_13 :
    ((monoLists 1 13).map fun L => [3, 12, 12, 12, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 12, 12, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_12_12_12_13 :
    ((monoLists 2 13).map fun L => [3, 12, 12, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 12, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_12_12_13 :
    ((monoLists 3 13).map fun L => [3, 12, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_12_13 :
    ((monoLists 4 13).map fun L => [3, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_13 :
    ((monoLists 5 13).map fun L => [3] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 4, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows4_4 :
    ((monoLists 5 4).map fun L => [4] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 4, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows4_5 :
    ((monoLists 5 5).map fun L => [4] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 4, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows4_6 :
    ((monoLists 5 6).map fun L => [4] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 4, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows4_7 :
    ((monoLists 5 7).map fun L => [4] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 4, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows4_8 :
    ((monoLists 5 8).map fun L => [4] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 4, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows4_9 :
    ((monoLists 5 9).map fun L => [4] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 4, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows4_10 :
    ((monoLists 5 10).map fun L => [4] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 4, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows4_11 :
    ((monoLists 5 11).map fun L => [4] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 4, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows4_12 :
    ((monoLists 5 12).map fun L => [4] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 4, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows4_13 :
    ((monoLists 5 13).map fun L => [4] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 5, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows5_5 :
    ((monoLists 5 5).map fun L => [5] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

end DepolarizingThreshold
