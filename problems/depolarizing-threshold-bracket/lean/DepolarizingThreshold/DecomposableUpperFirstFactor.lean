import DepolarizingThreshold.DecomposableUpperData

/-! The exact factorizations of the first family at p = 2367/10000.

Each block of `upperGramFirst` equals `L D Lᵀ` with the fixed rational tables, and every pivot
is nonnegative.

Tactic marks: `decide +kernel` on one fixed block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The factorization of block 0 of the first family. -/
theorem upperFirst_ldl_0 : (∀ l, 0 ≤ upperPivotFirst 0 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 0 l * upperLowerFirst 0 a l * upperLowerFirst 0 a' l =
      upperGramFirst 0 a a' := by
  decide +kernel

/-- The factorization of block 1 of the first family. -/
theorem upperFirst_ldl_1 : (∀ l, 0 ≤ upperPivotFirst 1 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 1 l * upperLowerFirst 1 a l * upperLowerFirst 1 a' l =
      upperGramFirst 1 a a' := by
  decide +kernel

/-- The factorization of block 2 of the first family. -/
theorem upperFirst_ldl_2 : (∀ l, 0 ≤ upperPivotFirst 2 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 2 l * upperLowerFirst 2 a l * upperLowerFirst 2 a' l =
      upperGramFirst 2 a a' := by
  decide +kernel

/-- The factorization of block 3 of the first family. -/
theorem upperFirst_ldl_3 : (∀ l, 0 ≤ upperPivotFirst 3 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 3 l * upperLowerFirst 3 a l * upperLowerFirst 3 a' l =
      upperGramFirst 3 a a' := by
  decide +kernel

/-- The factorization of block 4 of the first family. -/
theorem upperFirst_ldl_4 : (∀ l, 0 ≤ upperPivotFirst 4 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 4 l * upperLowerFirst 4 a l * upperLowerFirst 4 a' l =
      upperGramFirst 4 a a' := by
  decide +kernel

/-- The factorization of block 5 of the first family. -/
theorem upperFirst_ldl_5 : (∀ l, 0 ≤ upperPivotFirst 5 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 5 l * upperLowerFirst 5 a l * upperLowerFirst 5 a' l =
      upperGramFirst 5 a a' := by
  decide +kernel

/-- The factorization of block 6 of the first family. -/
theorem upperFirst_ldl_6 : (∀ l, 0 ≤ upperPivotFirst 6 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 6 l * upperLowerFirst 6 a l * upperLowerFirst 6 a' l =
      upperGramFirst 6 a a' := by
  decide +kernel

/-- The factorization of block 7 of the first family. -/
theorem upperFirst_ldl_7 : (∀ l, 0 ≤ upperPivotFirst 7 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 7 l * upperLowerFirst 7 a l * upperLowerFirst 7 a' l =
      upperGramFirst 7 a a' := by
  decide +kernel

/-- The factorization of block 8 of the first family. -/
theorem upperFirst_ldl_8 : (∀ l, 0 ≤ upperPivotFirst 8 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 8 l * upperLowerFirst 8 a l * upperLowerFirst 8 a' l =
      upperGramFirst 8 a a' := by
  decide +kernel

/-- The factorization of block 9 of the first family. -/
theorem upperFirst_ldl_9 : (∀ l, 0 ≤ upperPivotFirst 9 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 9 l * upperLowerFirst 9 a l * upperLowerFirst 9 a' l =
      upperGramFirst 9 a a' := by
  decide +kernel

/-- The factorization of block 10 of the first family. -/
theorem upperFirst_ldl_10 : (∀ l, 0 ≤ upperPivotFirst 10 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 10 l * upperLowerFirst 10 a l * upperLowerFirst 10 a' l =
      upperGramFirst 10 a a' := by
  decide +kernel

/-- The factorization of block 11 of the first family. -/
theorem upperFirst_ldl_11 : (∀ l, 0 ≤ upperPivotFirst 11 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 11 l * upperLowerFirst 11 a l * upperLowerFirst 11 a' l =
      upperGramFirst 11 a a' := by
  decide +kernel

/-- The factorization of block 12 of the first family. -/
theorem upperFirst_ldl_12 : (∀ l, 0 ≤ upperPivotFirst 12 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 12 l * upperLowerFirst 12 a l * upperLowerFirst 12 a' l =
      upperGramFirst 12 a a' := by
  decide +kernel

/-- The factorization of block 13 of the first family. -/
theorem upperFirst_ldl_13 : (∀ l, 0 ≤ upperPivotFirst 13 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 13 l * upperLowerFirst 13 a l * upperLowerFirst 13 a' l =
      upperGramFirst 13 a a' := by
  decide +kernel

/-- The factorization of block 14 of the first family. -/
theorem upperFirst_ldl_14 : (∀ l, 0 ≤ upperPivotFirst 14 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 14 l * upperLowerFirst 14 a l * upperLowerFirst 14 a' l =
      upperGramFirst 14 a a' := by
  decide +kernel

/-- The factorization of block 15 of the first family. -/
theorem upperFirst_ldl_15 : (∀ l, 0 ≤ upperPivotFirst 15 l) ∧
    ∀ a a', ∑ l, upperPivotFirst 15 l * upperLowerFirst 15 a l * upperLowerFirst 15 a' l =
      upperGramFirst 15 a a' := by
  decide +kernel

/-- The pivots of the first family are nonnegative. -/
theorem upperPivotFirst_nonneg : ∀ b l, 0 ≤ upperPivotFirst b l := by
  intro b
  fin_cases b
  exacts [upperFirst_ldl_0.1, upperFirst_ldl_1.1, upperFirst_ldl_2.1, upperFirst_ldl_3.1,
  upperFirst_ldl_4.1, upperFirst_ldl_5.1, upperFirst_ldl_6.1, upperFirst_ldl_7.1,
  upperFirst_ldl_8.1, upperFirst_ldl_9.1, upperFirst_ldl_10.1, upperFirst_ldl_11.1,
  upperFirst_ldl_12.1, upperFirst_ldl_13.1, upperFirst_ldl_14.1, upperFirst_ldl_15.1]

/-- The factorizations of the first family are exact. -/
theorem upperFirst_ldl :
    ∀ b a a', ∑ l, upperPivotFirst b l * upperLowerFirst b a l * upperLowerFirst b a' l =
      upperGramFirst b a a' := by
  intro b
  fin_cases b
  exacts [upperFirst_ldl_0.2, upperFirst_ldl_1.2, upperFirst_ldl_2.2, upperFirst_ldl_3.2,
  upperFirst_ldl_4.2, upperFirst_ldl_5.2, upperFirst_ldl_6.2, upperFirst_ldl_7.2,
  upperFirst_ldl_8.2, upperFirst_ldl_9.2, upperFirst_ldl_10.2, upperFirst_ldl_11.2,
  upperFirst_ldl_12.2, upperFirst_ldl_13.2, upperFirst_ldl_14.2, upperFirst_ldl_15.2]

end DepolarizingThreshold
