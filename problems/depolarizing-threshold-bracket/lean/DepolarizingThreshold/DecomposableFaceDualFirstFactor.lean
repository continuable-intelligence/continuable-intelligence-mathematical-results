import DepolarizingThreshold.DecomposableFaceDualData

/-! The exact factorizations of the first family of the six-site dual pair.

Each block of `faceDualGramFirst` equals `L D Lᵀ` with the fixed rational tables, and every
pivot is nonnegative.

Tactic marks: `decide +kernel` on one fixed block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The factorization of block 0 of the first family. -/
theorem faceDualFirst_ldl_0 : (∀ l, 0 ≤ faceDualPivotFirst 0 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 0 l * faceDualLowerFirst 0 a l *
      faceDualLowerFirst 0 a' l = faceDualGramFirst 0 a a' := by
  decide +kernel

/-- The factorization of block 1 of the first family. -/
theorem faceDualFirst_ldl_1 : (∀ l, 0 ≤ faceDualPivotFirst 1 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 1 l * faceDualLowerFirst 1 a l *
      faceDualLowerFirst 1 a' l = faceDualGramFirst 1 a a' := by
  decide +kernel

/-- The factorization of block 2 of the first family. -/
theorem faceDualFirst_ldl_2 : (∀ l, 0 ≤ faceDualPivotFirst 2 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 2 l * faceDualLowerFirst 2 a l *
      faceDualLowerFirst 2 a' l = faceDualGramFirst 2 a a' := by
  decide +kernel

/-- The factorization of block 3 of the first family. -/
theorem faceDualFirst_ldl_3 : (∀ l, 0 ≤ faceDualPivotFirst 3 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 3 l * faceDualLowerFirst 3 a l *
      faceDualLowerFirst 3 a' l = faceDualGramFirst 3 a a' := by
  decide +kernel

/-- The factorization of block 4 of the first family. -/
theorem faceDualFirst_ldl_4 : (∀ l, 0 ≤ faceDualPivotFirst 4 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 4 l * faceDualLowerFirst 4 a l *
      faceDualLowerFirst 4 a' l = faceDualGramFirst 4 a a' := by
  decide +kernel

/-- The factorization of block 5 of the first family. -/
theorem faceDualFirst_ldl_5 : (∀ l, 0 ≤ faceDualPivotFirst 5 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 5 l * faceDualLowerFirst 5 a l *
      faceDualLowerFirst 5 a' l = faceDualGramFirst 5 a a' := by
  decide +kernel

/-- The factorization of block 6 of the first family. -/
theorem faceDualFirst_ldl_6 : (∀ l, 0 ≤ faceDualPivotFirst 6 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 6 l * faceDualLowerFirst 6 a l *
      faceDualLowerFirst 6 a' l = faceDualGramFirst 6 a a' := by
  decide +kernel

/-- The factorization of block 7 of the first family. -/
theorem faceDualFirst_ldl_7 : (∀ l, 0 ≤ faceDualPivotFirst 7 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 7 l * faceDualLowerFirst 7 a l *
      faceDualLowerFirst 7 a' l = faceDualGramFirst 7 a a' := by
  decide +kernel

/-- The factorization of block 8 of the first family. -/
theorem faceDualFirst_ldl_8 : (∀ l, 0 ≤ faceDualPivotFirst 8 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 8 l * faceDualLowerFirst 8 a l *
      faceDualLowerFirst 8 a' l = faceDualGramFirst 8 a a' := by
  decide +kernel

/-- The factorization of block 9 of the first family. -/
theorem faceDualFirst_ldl_9 : (∀ l, 0 ≤ faceDualPivotFirst 9 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 9 l * faceDualLowerFirst 9 a l *
      faceDualLowerFirst 9 a' l = faceDualGramFirst 9 a a' := by
  decide +kernel

/-- The factorization of block 10 of the first family. -/
theorem faceDualFirst_ldl_10 : (∀ l, 0 ≤ faceDualPivotFirst 10 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 10 l * faceDualLowerFirst 10 a l *
      faceDualLowerFirst 10 a' l = faceDualGramFirst 10 a a' := by
  decide +kernel

/-- The factorization of block 11 of the first family. -/
theorem faceDualFirst_ldl_11 : (∀ l, 0 ≤ faceDualPivotFirst 11 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 11 l * faceDualLowerFirst 11 a l *
      faceDualLowerFirst 11 a' l = faceDualGramFirst 11 a a' := by
  decide +kernel

/-- The factorization of block 12 of the first family. -/
theorem faceDualFirst_ldl_12 : (∀ l, 0 ≤ faceDualPivotFirst 12 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 12 l * faceDualLowerFirst 12 a l *
      faceDualLowerFirst 12 a' l = faceDualGramFirst 12 a a' := by
  decide +kernel

/-- The factorization of block 13 of the first family. -/
theorem faceDualFirst_ldl_13 : (∀ l, 0 ≤ faceDualPivotFirst 13 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 13 l * faceDualLowerFirst 13 a l *
      faceDualLowerFirst 13 a' l = faceDualGramFirst 13 a a' := by
  decide +kernel

/-- The factorization of block 14 of the first family. -/
theorem faceDualFirst_ldl_14 : (∀ l, 0 ≤ faceDualPivotFirst 14 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 14 l * faceDualLowerFirst 14 a l *
      faceDualLowerFirst 14 a' l = faceDualGramFirst 14 a a' := by
  decide +kernel

/-- The factorization of block 15 of the first family. -/
theorem faceDualFirst_ldl_15 : (∀ l, 0 ≤ faceDualPivotFirst 15 l) ∧
    ∀ a a', ∑ l, faceDualPivotFirst 15 l * faceDualLowerFirst 15 a l *
      faceDualLowerFirst 15 a' l = faceDualGramFirst 15 a a' := by
  decide +kernel

/-- The pivots of the first family are nonnegative. -/
theorem faceDualPivotFirst_nonneg : ∀ b l, 0 ≤ faceDualPivotFirst b l := by
  intro b
  fin_cases b
  exacts [faceDualFirst_ldl_0.1, faceDualFirst_ldl_1.1, faceDualFirst_ldl_2.1,
  faceDualFirst_ldl_3.1, faceDualFirst_ldl_4.1, faceDualFirst_ldl_5.1, faceDualFirst_ldl_6.1,
  faceDualFirst_ldl_7.1, faceDualFirst_ldl_8.1, faceDualFirst_ldl_9.1, faceDualFirst_ldl_10.1,
  faceDualFirst_ldl_11.1, faceDualFirst_ldl_12.1, faceDualFirst_ldl_13.1, faceDualFirst_ldl_14.1,
  faceDualFirst_ldl_15.1]

/-- The factorizations of the first family are exact. -/
theorem faceDualFirst_ldl :
    ∀ b a a', ∑ l, faceDualPivotFirst b l * faceDualLowerFirst b a l *
      faceDualLowerFirst b a' l = faceDualGramFirst b a a' := by
  intro b
  fin_cases b
  exacts [faceDualFirst_ldl_0.2, faceDualFirst_ldl_1.2, faceDualFirst_ldl_2.2,
  faceDualFirst_ldl_3.2, faceDualFirst_ldl_4.2, faceDualFirst_ldl_5.2, faceDualFirst_ldl_6.2,
  faceDualFirst_ldl_7.2, faceDualFirst_ldl_8.2, faceDualFirst_ldl_9.2, faceDualFirst_ldl_10.2,
  faceDualFirst_ldl_11.2, faceDualFirst_ldl_12.2, faceDualFirst_ldl_13.2, faceDualFirst_ldl_14.2,
  faceDualFirst_ldl_15.2]

end DepolarizingThreshold
