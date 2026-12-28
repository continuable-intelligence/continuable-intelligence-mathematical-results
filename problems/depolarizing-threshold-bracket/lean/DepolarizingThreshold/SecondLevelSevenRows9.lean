import DepolarizingThreshold.SecondLevelSevenTree

/-! The identity of the second-level law on 7 uses at the nondecreasing even-even label lists
with given first labels (and second labels), evaluated by the kernel with the values of the search
tree. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace DepolarizingThreshold

/-- The rows with first labels 12, 12, 12, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows12_12_12_12_13 :
    ((monoLists 2 13).map fun L => [12, 12, 12, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 12, 12, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows12_12_12_13 :
    ((monoLists 3 13).map fun L => [12, 12, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 12, 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows12_12_13 :
    ((monoLists 4 13).map fun L => [12, 12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 12, 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows12_13 :
    ((monoLists 5 13).map fun L => [12] ++ 13 :: L).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

/-- The rows with first labels 13; evaluated by the kernel on the fixed tree. -/
theorem sevenRows13 :
    ((monoLists 6 13).map (13 :: ·)).all
      (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  decide +kernel

end DepolarizingThreshold
