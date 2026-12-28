import DepolarizingThreshold.SecondLevelSevenTree

/-! The identity of the second-level law on 7 uses at the nondecreasing even-even label lists
with given first labels (and second labels), evaluated by the kernel with the values of the search
tree. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The rows with first labels 3, 3, 3, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_5 :
    ((monoLists 3 5).map fun L => [3, 3, 3] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_6 :
    ((monoLists 3 6).map fun L => [3, 3, 3] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_7 :
    ((monoLists 3 7).map fun L => [3, 3, 3] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 8, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_8_8 :
    ((monoLists 2 8).map fun L => [3, 3, 3, 8] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 8, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_8_9 :
    ((monoLists 2 9).map fun L => [3, 3, 3, 8] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 8, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_8_10 :
    ((monoLists 2 10).map fun L => [3, 3, 3, 8] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 8, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_8_11 :
    ((monoLists 2 11).map fun L => [3, 3, 3, 8] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 8, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_8_12 :
    ((monoLists 2 12).map fun L => [3, 3, 3, 8] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 8, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_8_13 :
    ((monoLists 2 13).map fun L => [3, 3, 3, 8] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_9 :
    ((monoLists 3 9).map fun L => [3, 3, 3] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_10 :
    ((monoLists 3 10).map fun L => [3, 3, 3] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_11 :
    ((monoLists 3 11).map fun L => [3, 3, 3] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 12, 12, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_12_12_12 :
    ((monoLists 1 12).map fun L => [3, 3, 3, 12, 12] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 12, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_12_12_13 :
    ((monoLists 1 13).map fun L => [3, 3, 3, 12, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_12_13 :
    ((monoLists 2 13).map fun L => [3, 3, 3, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 3, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_3_13 :
    ((monoLists 3 13).map fun L => [3, 3, 3] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 4; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_4 :
    ((monoLists 4 4).map fun L => [3, 3] ++ 4 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 5; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_5 :
    ((monoLists 4 5).map fun L => [3, 3] ++ 5 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_6 :
    ((monoLists 4 6).map fun L => [3, 3] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_7 :
    ((monoLists 4 7).map fun L => [3, 3] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 8, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_8_8 :
    ((monoLists 3 8).map fun L => [3, 3, 8] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 8, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_8_9 :
    ((monoLists 3 9).map fun L => [3, 3, 8] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 8, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_8_10 :
    ((monoLists 3 10).map fun L => [3, 3, 8] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 3, 3, 8, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows3_3_8_11 :
    ((monoLists 3 11).map fun L => [3, 3, 8] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

end DepolarizingThreshold
