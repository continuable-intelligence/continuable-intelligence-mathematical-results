import DepolarizingThreshold.DecomposableElevenFactorFirstA

/-! The exact `L D Lᵀ` factorizations of the Gram tables of the first family on eleven sites
at `p = 10/41`, blocks `21, …, 41` (`elevenFirst_ldl_b`), and all blocks together
(`elevenFirst_ldl`). Tactic marks: `decide +kernel` on fixed tables, one block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem elevenFirst_ldl_21 : (∀ l, 0 ≤ elevenFirstPivot 21 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 21 l * elevenFirstLower 21 a l * elevenFirstLower 21 a' l =
      elevenGramFirst 21 a a' := by
  decide +kernel

theorem elevenFirst_ldl_22 : (∀ l, 0 ≤ elevenFirstPivot 22 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 22 l * elevenFirstLower 22 a l * elevenFirstLower 22 a' l =
      elevenGramFirst 22 a a' := by
  decide +kernel

theorem elevenFirst_ldl_23 : (∀ l, 0 ≤ elevenFirstPivot 23 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 23 l * elevenFirstLower 23 a l * elevenFirstLower 23 a' l =
      elevenGramFirst 23 a a' := by
  decide +kernel

theorem elevenFirst_ldl_24 : (∀ l, 0 ≤ elevenFirstPivot 24 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 24 l * elevenFirstLower 24 a l * elevenFirstLower 24 a' l =
      elevenGramFirst 24 a a' := by
  decide +kernel

theorem elevenFirst_ldl_25 : (∀ l, 0 ≤ elevenFirstPivot 25 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 25 l * elevenFirstLower 25 a l * elevenFirstLower 25 a' l =
      elevenGramFirst 25 a a' := by
  decide +kernel

theorem elevenFirst_ldl_26 : (∀ l, 0 ≤ elevenFirstPivot 26 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 26 l * elevenFirstLower 26 a l * elevenFirstLower 26 a' l =
      elevenGramFirst 26 a a' := by
  decide +kernel

theorem elevenFirst_ldl_27 : (∀ l, 0 ≤ elevenFirstPivot 27 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 27 l * elevenFirstLower 27 a l * elevenFirstLower 27 a' l =
      elevenGramFirst 27 a a' := by
  decide +kernel

theorem elevenFirst_ldl_28 : (∀ l, 0 ≤ elevenFirstPivot 28 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 28 l * elevenFirstLower 28 a l * elevenFirstLower 28 a' l =
      elevenGramFirst 28 a a' := by
  decide +kernel

theorem elevenFirst_ldl_29 : (∀ l, 0 ≤ elevenFirstPivot 29 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 29 l * elevenFirstLower 29 a l * elevenFirstLower 29 a' l =
      elevenGramFirst 29 a a' := by
  decide +kernel

theorem elevenFirst_ldl_30 : (∀ l, 0 ≤ elevenFirstPivot 30 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 30 l * elevenFirstLower 30 a l * elevenFirstLower 30 a' l =
      elevenGramFirst 30 a a' := by
  decide +kernel

theorem elevenFirst_ldl_31 : (∀ l, 0 ≤ elevenFirstPivot 31 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 31 l * elevenFirstLower 31 a l * elevenFirstLower 31 a' l =
      elevenGramFirst 31 a a' := by
  decide +kernel

theorem elevenFirst_ldl_32 : (∀ l, 0 ≤ elevenFirstPivot 32 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 32 l * elevenFirstLower 32 a l * elevenFirstLower 32 a' l =
      elevenGramFirst 32 a a' := by
  decide +kernel

theorem elevenFirst_ldl_33 : (∀ l, 0 ≤ elevenFirstPivot 33 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 33 l * elevenFirstLower 33 a l * elevenFirstLower 33 a' l =
      elevenGramFirst 33 a a' := by
  decide +kernel

theorem elevenFirst_ldl_34 : (∀ l, 0 ≤ elevenFirstPivot 34 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 34 l * elevenFirstLower 34 a l * elevenFirstLower 34 a' l =
      elevenGramFirst 34 a a' := by
  decide +kernel

theorem elevenFirst_ldl_35 : (∀ l, 0 ≤ elevenFirstPivot 35 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 35 l * elevenFirstLower 35 a l * elevenFirstLower 35 a' l =
      elevenGramFirst 35 a a' := by
  decide +kernel

theorem elevenFirst_ldl_36 : (∀ l, 0 ≤ elevenFirstPivot 36 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 36 l * elevenFirstLower 36 a l * elevenFirstLower 36 a' l =
      elevenGramFirst 36 a a' := by
  decide +kernel

theorem elevenFirst_ldl_37 : (∀ l, 0 ≤ elevenFirstPivot 37 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 37 l * elevenFirstLower 37 a l * elevenFirstLower 37 a' l =
      elevenGramFirst 37 a a' := by
  decide +kernel

theorem elevenFirst_ldl_38 : (∀ l, 0 ≤ elevenFirstPivot 38 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 38 l * elevenFirstLower 38 a l * elevenFirstLower 38 a' l =
      elevenGramFirst 38 a a' := by
  decide +kernel

theorem elevenFirst_ldl_39 : (∀ l, 0 ≤ elevenFirstPivot 39 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 39 l * elevenFirstLower 39 a l * elevenFirstLower 39 a' l =
      elevenGramFirst 39 a a' := by
  decide +kernel

theorem elevenFirst_ldl_40 : (∀ l, 0 ≤ elevenFirstPivot 40 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 40 l * elevenFirstLower 40 a l * elevenFirstLower 40 a' l =
      elevenGramFirst 40 a a' := by
  decide +kernel

theorem elevenFirst_ldl_41 : (∀ l, 0 ≤ elevenFirstPivot 41 l) ∧
    ∀ a a', ∑ l, elevenFirstPivot 41 l * elevenFirstLower 41 a l * elevenFirstLower 41 a' l =
      elevenGramFirst 41 a a' := by
  decide +kernel

theorem elevenFirst_ldl : ∀ b, (∀ l, 0 ≤ elevenFirstPivot b l) ∧
    ∀ a a', ∑ l, elevenFirstPivot b l * elevenFirstLower b a l * elevenFirstLower b a' l =
      elevenGramFirst b a a' := by
  intro b
  fin_cases b
  exacts [elevenFirst_ldl_0, elevenFirst_ldl_1, elevenFirst_ldl_2, elevenFirst_ldl_3,
    elevenFirst_ldl_4, elevenFirst_ldl_5, elevenFirst_ldl_6, elevenFirst_ldl_7, elevenFirst_ldl_8,
    elevenFirst_ldl_9, elevenFirst_ldl_10, elevenFirst_ldl_11, elevenFirst_ldl_12,
    elevenFirst_ldl_13, elevenFirst_ldl_14, elevenFirst_ldl_15, elevenFirst_ldl_16,
    elevenFirst_ldl_17, elevenFirst_ldl_18, elevenFirst_ldl_19, elevenFirst_ldl_20,
    elevenFirst_ldl_21, elevenFirst_ldl_22, elevenFirst_ldl_23, elevenFirst_ldl_24,
    elevenFirst_ldl_25, elevenFirst_ldl_26, elevenFirst_ldl_27, elevenFirst_ldl_28,
    elevenFirst_ldl_29, elevenFirst_ldl_30, elevenFirst_ldl_31, elevenFirst_ldl_32,
    elevenFirst_ldl_33, elevenFirst_ldl_34, elevenFirst_ldl_35, elevenFirst_ldl_36,
    elevenFirst_ldl_37, elevenFirst_ldl_38, elevenFirst_ldl_39, elevenFirst_ldl_40,
    elevenFirst_ldl_41]

end DepolarizingThreshold
