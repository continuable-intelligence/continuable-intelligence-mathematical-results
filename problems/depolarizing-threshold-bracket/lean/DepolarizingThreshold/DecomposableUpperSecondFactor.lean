import DepolarizingThreshold.DecomposableUpperData

/-! The exact factorizations of the second family at p = 2367/10000.

Each block of `upperGramSecond` equals `L D Lᵀ` with the fixed rational tables, and every pivot
is nonnegative.

Tactic marks: `decide +kernel` on one fixed block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The factorization of block 0 of the second family. -/
theorem upperSecond_ldl_0 : (∀ l, 0 ≤ upperPivotSecond 0 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 0 l * upperLowerSecond 0 a l * upperLowerSecond 0 a' l =
      upperGramSecond 0 a a' := by
  decide +kernel

/-- The factorization of block 1 of the second family. -/
theorem upperSecond_ldl_1 : (∀ l, 0 ≤ upperPivotSecond 1 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 1 l * upperLowerSecond 1 a l * upperLowerSecond 1 a' l =
      upperGramSecond 1 a a' := by
  decide +kernel

/-- The factorization of block 2 of the second family. -/
theorem upperSecond_ldl_2 : (∀ l, 0 ≤ upperPivotSecond 2 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 2 l * upperLowerSecond 2 a l * upperLowerSecond 2 a' l =
      upperGramSecond 2 a a' := by
  decide +kernel

/-- The factorization of block 3 of the second family. -/
theorem upperSecond_ldl_3 : (∀ l, 0 ≤ upperPivotSecond 3 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 3 l * upperLowerSecond 3 a l * upperLowerSecond 3 a' l =
      upperGramSecond 3 a a' := by
  decide +kernel

/-- The factorization of block 4 of the second family. -/
theorem upperSecond_ldl_4 : (∀ l, 0 ≤ upperPivotSecond 4 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 4 l * upperLowerSecond 4 a l * upperLowerSecond 4 a' l =
      upperGramSecond 4 a a' := by
  decide +kernel

/-- The factorization of block 5 of the second family. -/
theorem upperSecond_ldl_5 : (∀ l, 0 ≤ upperPivotSecond 5 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 5 l * upperLowerSecond 5 a l * upperLowerSecond 5 a' l =
      upperGramSecond 5 a a' := by
  decide +kernel

/-- The factorization of block 6 of the second family. -/
theorem upperSecond_ldl_6 : (∀ l, 0 ≤ upperPivotSecond 6 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 6 l * upperLowerSecond 6 a l * upperLowerSecond 6 a' l =
      upperGramSecond 6 a a' := by
  decide +kernel

/-- The factorization of block 7 of the second family. -/
theorem upperSecond_ldl_7 : (∀ l, 0 ≤ upperPivotSecond 7 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 7 l * upperLowerSecond 7 a l * upperLowerSecond 7 a' l =
      upperGramSecond 7 a a' := by
  decide +kernel

/-- The factorization of block 8 of the second family. -/
theorem upperSecond_ldl_8 : (∀ l, 0 ≤ upperPivotSecond 8 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 8 l * upperLowerSecond 8 a l * upperLowerSecond 8 a' l =
      upperGramSecond 8 a a' := by
  decide +kernel

/-- The factorization of block 9 of the second family. -/
theorem upperSecond_ldl_9 : (∀ l, 0 ≤ upperPivotSecond 9 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 9 l * upperLowerSecond 9 a l * upperLowerSecond 9 a' l =
      upperGramSecond 9 a a' := by
  decide +kernel

/-- The factorization of block 10 of the second family. -/
theorem upperSecond_ldl_10 : (∀ l, 0 ≤ upperPivotSecond 10 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 10 l * upperLowerSecond 10 a l * upperLowerSecond 10 a' l =
      upperGramSecond 10 a a' := by
  decide +kernel

/-- The factorization of block 11 of the second family. -/
theorem upperSecond_ldl_11 : (∀ l, 0 ≤ upperPivotSecond 11 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 11 l * upperLowerSecond 11 a l * upperLowerSecond 11 a' l =
      upperGramSecond 11 a a' := by
  decide +kernel

/-- The factorization of block 12 of the second family. -/
theorem upperSecond_ldl_12 : (∀ l, 0 ≤ upperPivotSecond 12 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 12 l * upperLowerSecond 12 a l * upperLowerSecond 12 a' l =
      upperGramSecond 12 a a' := by
  decide +kernel

/-- The factorization of block 13 of the second family. -/
theorem upperSecond_ldl_13 : (∀ l, 0 ≤ upperPivotSecond 13 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 13 l * upperLowerSecond 13 a l * upperLowerSecond 13 a' l =
      upperGramSecond 13 a a' := by
  decide +kernel

/-- The factorization of block 14 of the second family. -/
theorem upperSecond_ldl_14 : (∀ l, 0 ≤ upperPivotSecond 14 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 14 l * upperLowerSecond 14 a l * upperLowerSecond 14 a' l =
      upperGramSecond 14 a a' := by
  decide +kernel

/-- The factorization of block 15 of the second family. -/
theorem upperSecond_ldl_15 : (∀ l, 0 ≤ upperPivotSecond 15 l) ∧
    ∀ a a', ∑ l, upperPivotSecond 15 l * upperLowerSecond 15 a l * upperLowerSecond 15 a' l =
      upperGramSecond 15 a a' := by
  decide +kernel

/-- The pivots of the second family are nonnegative. -/
theorem upperPivotSecond_nonneg : ∀ b l, 0 ≤ upperPivotSecond b l := by
  intro b
  fin_cases b
  exacts [upperSecond_ldl_0.1, upperSecond_ldl_1.1, upperSecond_ldl_2.1, upperSecond_ldl_3.1,
  upperSecond_ldl_4.1, upperSecond_ldl_5.1, upperSecond_ldl_6.1, upperSecond_ldl_7.1,
  upperSecond_ldl_8.1, upperSecond_ldl_9.1, upperSecond_ldl_10.1, upperSecond_ldl_11.1,
  upperSecond_ldl_12.1, upperSecond_ldl_13.1, upperSecond_ldl_14.1, upperSecond_ldl_15.1]

/-- The factorizations of the second family are exact. -/
theorem upperSecond_ldl :
    ∀ b a a', ∑ l, upperPivotSecond b l * upperLowerSecond b a l * upperLowerSecond b a' l =
      upperGramSecond b a a' := by
  intro b
  fin_cases b
  exacts [upperSecond_ldl_0.2, upperSecond_ldl_1.2, upperSecond_ldl_2.2, upperSecond_ldl_3.2,
  upperSecond_ldl_4.2, upperSecond_ldl_5.2, upperSecond_ldl_6.2, upperSecond_ldl_7.2,
  upperSecond_ldl_8.2, upperSecond_ldl_9.2, upperSecond_ldl_10.2, upperSecond_ldl_11.2,
  upperSecond_ldl_12.2, upperSecond_ldl_13.2, upperSecond_ldl_14.2, upperSecond_ldl_15.2]

end DepolarizingThreshold
