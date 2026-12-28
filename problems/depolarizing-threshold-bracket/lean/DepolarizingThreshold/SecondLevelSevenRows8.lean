import DepolarizingThreshold.SecondLevelSevenTree

/-! The identity of the second-level law on 7 uses at the nondecreasing even-even label lists
with given first labels (and second labels), evaluated by the kernel with the values of the search
tree. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The rows with first labels 5, 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows5_6 :
    ((monoLists 5 6).map fun L => [5] ++ 6 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 5, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows5_7 :
    ((monoLists 5 7).map fun L => [5] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 5, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows5_8 :
    ((monoLists 5 8).map fun L => [5] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 5, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows5_9 :
    ((monoLists 5 9).map fun L => [5] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 5, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows5_10 :
    ((monoLists 5 10).map fun L => [5] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 5, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows5_11 :
    ((monoLists 5 11).map fun L => [5] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 5, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows5_12 :
    ((monoLists 5 12).map fun L => [5] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 5, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows5_13 :
    ((monoLists 5 13).map fun L => [5] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 6; evaluated by the kernel on the fixed tree. -/
theorem sevenRows6 :
    ((monoLists 6 6).map (6 :: ·)).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 7, 7; evaluated by the kernel on the fixed tree. -/
theorem sevenRows7_7 :
    ((monoLists 5 7).map fun L => [7] ++ 7 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 7, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows7_8 :
    ((monoLists 5 8).map fun L => [7] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 7, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows7_9 :
    ((monoLists 5 9).map fun L => [7] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 7, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows7_10 :
    ((monoLists 5 10).map fun L => [7] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 7, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows7_11 :
    ((monoLists 5 11).map fun L => [7] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 7, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows7_12 :
    ((monoLists 5 12).map fun L => [7] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 7, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows7_13 :
    ((monoLists 5 13).map fun L => [7] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 8, 8; evaluated by the kernel on the fixed tree. -/
theorem sevenRows8_8 :
    ((monoLists 5 8).map fun L => [8] ++ 8 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 8, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows8_9 :
    ((monoLists 5 9).map fun L => [8] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 8, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows8_10 :
    ((monoLists 5 10).map fun L => [8] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 8, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows8_11 :
    ((monoLists 5 11).map fun L => [8] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 8, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows8_12 :
    ((monoLists 5 12).map fun L => [8] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 8, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows8_13 :
    ((monoLists 5 13).map fun L => [8] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 9, 9; evaluated by the kernel on the fixed tree. -/
theorem sevenRows9_9 :
    ((monoLists 5 9).map fun L => [9] ++ 9 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 9, 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows9_10 :
    ((monoLists 5 10).map fun L => [9] ++ 10 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 9, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows9_11 :
    ((monoLists 5 11).map fun L => [9] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 9, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows9_12 :
    ((monoLists 5 12).map fun L => [9] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 9, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows9_13 :
    ((monoLists 5 13).map fun L => [9] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 10; evaluated by the kernel on the fixed tree. -/
theorem sevenRows10 :
    ((monoLists 6 10).map (10 :: ·)).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 11, 11; evaluated by the kernel on the fixed tree. -/
theorem sevenRows11_11 :
    ((monoLists 5 11).map fun L => [11] ++ 11 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 11, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows11_12 :
    ((monoLists 5 12).map fun L => [11] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 11, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows11_13 :
    ((monoLists 5 13).map fun L => [11] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 12, 12, 12, 12, 12, 12; evaluated by the kernel on the fixed tree. -/
theorem sevenRows12_12_12_12_12_12 :
    ((monoLists 1 12).map fun L => [12, 12, 12, 12, 12] ++ 12 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 12, 12, 12, 12, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows12_12_12_12_12_13 :
    ((monoLists 1 13).map fun L => [12, 12, 12, 12, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

end DepolarizingThreshold
