import DepolarizingThreshold.DecomposableFaceDualFirstFactor

/-! The exact factorizations of the second family of the six-site dual pair.

Each block of `faceDualGramSecond` equals `L D Lᵀ` with the fixed rational tables, and every
pivot is nonnegative.

Tactic marks: `decide +kernel` on one fixed block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The factorization of block 0 of the second family. -/
theorem faceDualSecond_ldl_0 : (∀ l, 0 ≤ faceDualPivotSecond 0 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 0 l * faceDualLowerSecond 0 a l *
      faceDualLowerSecond 0 a' l = faceDualGramSecond 0 a a' := by
  decide +kernel

/-- The factorization of block 1 of the second family. -/
theorem faceDualSecond_ldl_1 : (∀ l, 0 ≤ faceDualPivotSecond 1 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 1 l * faceDualLowerSecond 1 a l *
      faceDualLowerSecond 1 a' l = faceDualGramSecond 1 a a' := by
  decide +kernel

/-- The factorization of block 2 of the second family. -/
theorem faceDualSecond_ldl_2 : (∀ l, 0 ≤ faceDualPivotSecond 2 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 2 l * faceDualLowerSecond 2 a l *
      faceDualLowerSecond 2 a' l = faceDualGramSecond 2 a a' := by
  decide +kernel

/-- The factorization of block 3 of the second family. -/
theorem faceDualSecond_ldl_3 : (∀ l, 0 ≤ faceDualPivotSecond 3 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 3 l * faceDualLowerSecond 3 a l *
      faceDualLowerSecond 3 a' l = faceDualGramSecond 3 a a' := by
  decide +kernel

/-- The factorization of block 4 of the second family. -/
theorem faceDualSecond_ldl_4 : (∀ l, 0 ≤ faceDualPivotSecond 4 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 4 l * faceDualLowerSecond 4 a l *
      faceDualLowerSecond 4 a' l = faceDualGramSecond 4 a a' := by
  decide +kernel

/-- The factorization of block 5 of the second family. -/
theorem faceDualSecond_ldl_5 : (∀ l, 0 ≤ faceDualPivotSecond 5 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 5 l * faceDualLowerSecond 5 a l *
      faceDualLowerSecond 5 a' l = faceDualGramSecond 5 a a' := by
  decide +kernel

/-- The factorization of block 6 of the second family. -/
theorem faceDualSecond_ldl_6 : (∀ l, 0 ≤ faceDualPivotSecond 6 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 6 l * faceDualLowerSecond 6 a l *
      faceDualLowerSecond 6 a' l = faceDualGramSecond 6 a a' := by
  decide +kernel

/-- The factorization of block 7 of the second family. -/
theorem faceDualSecond_ldl_7 : (∀ l, 0 ≤ faceDualPivotSecond 7 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 7 l * faceDualLowerSecond 7 a l *
      faceDualLowerSecond 7 a' l = faceDualGramSecond 7 a a' := by
  decide +kernel

/-- The factorization of block 8 of the second family. -/
theorem faceDualSecond_ldl_8 : (∀ l, 0 ≤ faceDualPivotSecond 8 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 8 l * faceDualLowerSecond 8 a l *
      faceDualLowerSecond 8 a' l = faceDualGramSecond 8 a a' := by
  decide +kernel

/-- The factorization of block 9 of the second family. -/
theorem faceDualSecond_ldl_9 : (∀ l, 0 ≤ faceDualPivotSecond 9 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 9 l * faceDualLowerSecond 9 a l *
      faceDualLowerSecond 9 a' l = faceDualGramSecond 9 a a' := by
  decide +kernel

/-- The factorization of block 10 of the second family. -/
theorem faceDualSecond_ldl_10 : (∀ l, 0 ≤ faceDualPivotSecond 10 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 10 l * faceDualLowerSecond 10 a l *
      faceDualLowerSecond 10 a' l = faceDualGramSecond 10 a a' := by
  decide +kernel

/-- The factorization of block 11 of the second family. -/
theorem faceDualSecond_ldl_11 : (∀ l, 0 ≤ faceDualPivotSecond 11 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 11 l * faceDualLowerSecond 11 a l *
      faceDualLowerSecond 11 a' l = faceDualGramSecond 11 a a' := by
  decide +kernel

/-- The factorization of block 12 of the second family. -/
theorem faceDualSecond_ldl_12 : (∀ l, 0 ≤ faceDualPivotSecond 12 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 12 l * faceDualLowerSecond 12 a l *
      faceDualLowerSecond 12 a' l = faceDualGramSecond 12 a a' := by
  decide +kernel

/-- The factorization of block 13 of the second family. -/
theorem faceDualSecond_ldl_13 : (∀ l, 0 ≤ faceDualPivotSecond 13 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 13 l * faceDualLowerSecond 13 a l *
      faceDualLowerSecond 13 a' l = faceDualGramSecond 13 a a' := by
  decide +kernel

/-- The factorization of block 14 of the second family. -/
theorem faceDualSecond_ldl_14 : (∀ l, 0 ≤ faceDualPivotSecond 14 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 14 l * faceDualLowerSecond 14 a l *
      faceDualLowerSecond 14 a' l = faceDualGramSecond 14 a a' := by
  decide +kernel

/-- The factorization of block 15 of the second family. -/
theorem faceDualSecond_ldl_15 : (∀ l, 0 ≤ faceDualPivotSecond 15 l) ∧
    ∀ a a', ∑ l, faceDualPivotSecond 15 l * faceDualLowerSecond 15 a l *
      faceDualLowerSecond 15 a' l = faceDualGramSecond 15 a a' := by
  decide +kernel

/-- The pivots of the second family are nonnegative. -/
theorem faceDualPivotSecond_nonneg : ∀ b l, 0 ≤ faceDualPivotSecond b l := by
  intro b
  fin_cases b
  exacts [faceDualSecond_ldl_0.1, faceDualSecond_ldl_1.1, faceDualSecond_ldl_2.1,
  faceDualSecond_ldl_3.1, faceDualSecond_ldl_4.1, faceDualSecond_ldl_5.1, faceDualSecond_ldl_6.1,
  faceDualSecond_ldl_7.1, faceDualSecond_ldl_8.1, faceDualSecond_ldl_9.1, faceDualSecond_ldl_10.1,
  faceDualSecond_ldl_11.1, faceDualSecond_ldl_12.1, faceDualSecond_ldl_13.1,
  faceDualSecond_ldl_14.1, faceDualSecond_ldl_15.1]

/-- The factorizations of the second family are exact. -/
theorem faceDualSecond_ldl :
    ∀ b a a', ∑ l, faceDualPivotSecond b l * faceDualLowerSecond b a l *
      faceDualLowerSecond b a' l = faceDualGramSecond b a a' := by
  intro b
  fin_cases b
  exacts [faceDualSecond_ldl_0.2, faceDualSecond_ldl_1.2, faceDualSecond_ldl_2.2,
  faceDualSecond_ldl_3.2, faceDualSecond_ldl_4.2, faceDualSecond_ldl_5.2, faceDualSecond_ldl_6.2,
  faceDualSecond_ldl_7.2, faceDualSecond_ldl_8.2, faceDualSecond_ldl_9.2, faceDualSecond_ldl_10.2,
  faceDualSecond_ldl_11.2, faceDualSecond_ldl_12.2, faceDualSecond_ldl_13.2,
  faceDualSecond_ldl_14.2, faceDualSecond_ldl_15.2]

end DepolarizingThreshold
