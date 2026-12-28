import DepolarizingThreshold.DecomposableElevenFactorSecondA

/-! The exact `L D Lᵀ` factorizations of the Gram tables of the second family on eleven sites
at `p = 10/41`, blocks `21, …, 41` (`elevenSecond_ldl_b`), and all blocks together
(`elevenSecond_ldl`). Tactic marks: `decide +kernel` on fixed tables, one block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem elevenSecond_ldl_21 : (∀ l, 0 ≤ elevenSecondPivot 21 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 21 l * elevenSecondLower 21 a l * elevenSecondLower 21 a' l =
      elevenGramSecond 21 a a' := by
  decide +kernel

theorem elevenSecond_ldl_22 : (∀ l, 0 ≤ elevenSecondPivot 22 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 22 l * elevenSecondLower 22 a l * elevenSecondLower 22 a' l =
      elevenGramSecond 22 a a' := by
  decide +kernel

theorem elevenSecond_ldl_23 : (∀ l, 0 ≤ elevenSecondPivot 23 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 23 l * elevenSecondLower 23 a l * elevenSecondLower 23 a' l =
      elevenGramSecond 23 a a' := by
  decide +kernel

theorem elevenSecond_ldl_24 : (∀ l, 0 ≤ elevenSecondPivot 24 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 24 l * elevenSecondLower 24 a l * elevenSecondLower 24 a' l =
      elevenGramSecond 24 a a' := by
  decide +kernel

theorem elevenSecond_ldl_25 : (∀ l, 0 ≤ elevenSecondPivot 25 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 25 l * elevenSecondLower 25 a l * elevenSecondLower 25 a' l =
      elevenGramSecond 25 a a' := by
  decide +kernel

theorem elevenSecond_ldl_26 : (∀ l, 0 ≤ elevenSecondPivot 26 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 26 l * elevenSecondLower 26 a l * elevenSecondLower 26 a' l =
      elevenGramSecond 26 a a' := by
  decide +kernel

theorem elevenSecond_ldl_27 : (∀ l, 0 ≤ elevenSecondPivot 27 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 27 l * elevenSecondLower 27 a l * elevenSecondLower 27 a' l =
      elevenGramSecond 27 a a' := by
  decide +kernel

theorem elevenSecond_ldl_28 : (∀ l, 0 ≤ elevenSecondPivot 28 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 28 l * elevenSecondLower 28 a l * elevenSecondLower 28 a' l =
      elevenGramSecond 28 a a' := by
  decide +kernel

theorem elevenSecond_ldl_29 : (∀ l, 0 ≤ elevenSecondPivot 29 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 29 l * elevenSecondLower 29 a l * elevenSecondLower 29 a' l =
      elevenGramSecond 29 a a' := by
  decide +kernel

theorem elevenSecond_ldl_30 : (∀ l, 0 ≤ elevenSecondPivot 30 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 30 l * elevenSecondLower 30 a l * elevenSecondLower 30 a' l =
      elevenGramSecond 30 a a' := by
  decide +kernel

theorem elevenSecond_ldl_31 : (∀ l, 0 ≤ elevenSecondPivot 31 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 31 l * elevenSecondLower 31 a l * elevenSecondLower 31 a' l =
      elevenGramSecond 31 a a' := by
  decide +kernel

theorem elevenSecond_ldl_32 : (∀ l, 0 ≤ elevenSecondPivot 32 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 32 l * elevenSecondLower 32 a l * elevenSecondLower 32 a' l =
      elevenGramSecond 32 a a' := by
  decide +kernel

theorem elevenSecond_ldl_33 : (∀ l, 0 ≤ elevenSecondPivot 33 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 33 l * elevenSecondLower 33 a l * elevenSecondLower 33 a' l =
      elevenGramSecond 33 a a' := by
  decide +kernel

theorem elevenSecond_ldl_34 : (∀ l, 0 ≤ elevenSecondPivot 34 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 34 l * elevenSecondLower 34 a l * elevenSecondLower 34 a' l =
      elevenGramSecond 34 a a' := by
  decide +kernel

theorem elevenSecond_ldl_35 : (∀ l, 0 ≤ elevenSecondPivot 35 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 35 l * elevenSecondLower 35 a l * elevenSecondLower 35 a' l =
      elevenGramSecond 35 a a' := by
  decide +kernel

theorem elevenSecond_ldl_36 : (∀ l, 0 ≤ elevenSecondPivot 36 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 36 l * elevenSecondLower 36 a l * elevenSecondLower 36 a' l =
      elevenGramSecond 36 a a' := by
  decide +kernel

theorem elevenSecond_ldl_37 : (∀ l, 0 ≤ elevenSecondPivot 37 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 37 l * elevenSecondLower 37 a l * elevenSecondLower 37 a' l =
      elevenGramSecond 37 a a' := by
  decide +kernel

theorem elevenSecond_ldl_38 : (∀ l, 0 ≤ elevenSecondPivot 38 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 38 l * elevenSecondLower 38 a l * elevenSecondLower 38 a' l =
      elevenGramSecond 38 a a' := by
  decide +kernel

theorem elevenSecond_ldl_39 : (∀ l, 0 ≤ elevenSecondPivot 39 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 39 l * elevenSecondLower 39 a l * elevenSecondLower 39 a' l =
      elevenGramSecond 39 a a' := by
  decide +kernel

theorem elevenSecond_ldl_40 : (∀ l, 0 ≤ elevenSecondPivot 40 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 40 l * elevenSecondLower 40 a l * elevenSecondLower 40 a' l =
      elevenGramSecond 40 a a' := by
  decide +kernel

theorem elevenSecond_ldl_41 : (∀ l, 0 ≤ elevenSecondPivot 41 l) ∧
    ∀ a a', ∑ l, elevenSecondPivot 41 l * elevenSecondLower 41 a l * elevenSecondLower 41 a' l =
      elevenGramSecond 41 a a' := by
  decide +kernel

theorem elevenSecond_ldl : ∀ b, (∀ l, 0 ≤ elevenSecondPivot b l) ∧
    ∀ a a', ∑ l, elevenSecondPivot b l * elevenSecondLower b a l * elevenSecondLower b a' l =
      elevenGramSecond b a a' := by
  intro b
  fin_cases b
  exacts [elevenSecond_ldl_0, elevenSecond_ldl_1, elevenSecond_ldl_2, elevenSecond_ldl_3,
    elevenSecond_ldl_4, elevenSecond_ldl_5, elevenSecond_ldl_6, elevenSecond_ldl_7,
    elevenSecond_ldl_8, elevenSecond_ldl_9, elevenSecond_ldl_10, elevenSecond_ldl_11,
    elevenSecond_ldl_12, elevenSecond_ldl_13, elevenSecond_ldl_14, elevenSecond_ldl_15,
    elevenSecond_ldl_16, elevenSecond_ldl_17, elevenSecond_ldl_18, elevenSecond_ldl_19,
    elevenSecond_ldl_20, elevenSecond_ldl_21, elevenSecond_ldl_22, elevenSecond_ldl_23,
    elevenSecond_ldl_24, elevenSecond_ldl_25, elevenSecond_ldl_26, elevenSecond_ldl_27,
    elevenSecond_ldl_28, elevenSecond_ldl_29, elevenSecond_ldl_30, elevenSecond_ldl_31,
    elevenSecond_ldl_32, elevenSecond_ldl_33, elevenSecond_ldl_34, elevenSecond_ldl_35,
    elevenSecond_ldl_36, elevenSecond_ldl_37, elevenSecond_ldl_38, elevenSecond_ldl_39,
    elevenSecond_ldl_40, elevenSecond_ldl_41]

end DepolarizingThreshold
