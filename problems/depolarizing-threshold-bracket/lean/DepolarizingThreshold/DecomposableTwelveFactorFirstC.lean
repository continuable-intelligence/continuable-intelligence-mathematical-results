import DepolarizingThreshold.DecomposableTwelveFactorFirstB

/-! The exact `L D Lᵀ` factorizations of the Gram tables of the first family on twelve sites
at `p = 10/41`, blocks `33, …, 48` (`twelveFirst_ldl_b`), and all blocks together
(`twelveFirst_ldl`). Tactic marks: `decide +kernel` on fixed tables, one block per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelveFirst_ldl_33 : (∀ l, 0 ≤ twelveFirstPivot 33 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 33 l * twelveFirstLower 33 a l * twelveFirstLower 33 a' l =
      twelveGramFirst 33 a a' := by
  decide +kernel

theorem twelveFirst_ldl_34 : (∀ l, 0 ≤ twelveFirstPivot 34 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 34 l * twelveFirstLower 34 a l * twelveFirstLower 34 a' l =
      twelveGramFirst 34 a a' := by
  decide +kernel

theorem twelveFirst_ldl_35 : (∀ l, 0 ≤ twelveFirstPivot 35 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 35 l * twelveFirstLower 35 a l * twelveFirstLower 35 a' l =
      twelveGramFirst 35 a a' := by
  decide +kernel

theorem twelveFirst_ldl_36 : (∀ l, 0 ≤ twelveFirstPivot 36 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 36 l * twelveFirstLower 36 a l * twelveFirstLower 36 a' l =
      twelveGramFirst 36 a a' := by
  decide +kernel

theorem twelveFirst_ldl_37 : (∀ l, 0 ≤ twelveFirstPivot 37 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 37 l * twelveFirstLower 37 a l * twelveFirstLower 37 a' l =
      twelveGramFirst 37 a a' := by
  decide +kernel

theorem twelveFirst_ldl_38 : (∀ l, 0 ≤ twelveFirstPivot 38 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 38 l * twelveFirstLower 38 a l * twelveFirstLower 38 a' l =
      twelveGramFirst 38 a a' := by
  decide +kernel

theorem twelveFirst_ldl_39 : (∀ l, 0 ≤ twelveFirstPivot 39 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 39 l * twelveFirstLower 39 a l * twelveFirstLower 39 a' l =
      twelveGramFirst 39 a a' := by
  decide +kernel

theorem twelveFirst_ldl_40 : (∀ l, 0 ≤ twelveFirstPivot 40 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 40 l * twelveFirstLower 40 a l * twelveFirstLower 40 a' l =
      twelveGramFirst 40 a a' := by
  decide +kernel

theorem twelveFirst_ldl_41 : (∀ l, 0 ≤ twelveFirstPivot 41 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 41 l * twelveFirstLower 41 a l * twelveFirstLower 41 a' l =
      twelveGramFirst 41 a a' := by
  decide +kernel

theorem twelveFirst_ldl_42 : (∀ l, 0 ≤ twelveFirstPivot 42 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 42 l * twelveFirstLower 42 a l * twelveFirstLower 42 a' l =
      twelveGramFirst 42 a a' := by
  decide +kernel

theorem twelveFirst_ldl_43 : (∀ l, 0 ≤ twelveFirstPivot 43 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 43 l * twelveFirstLower 43 a l * twelveFirstLower 43 a' l =
      twelveGramFirst 43 a a' := by
  decide +kernel

theorem twelveFirst_ldl_44 : (∀ l, 0 ≤ twelveFirstPivot 44 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 44 l * twelveFirstLower 44 a l * twelveFirstLower 44 a' l =
      twelveGramFirst 44 a a' := by
  decide +kernel

theorem twelveFirst_ldl_45 : (∀ l, 0 ≤ twelveFirstPivot 45 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 45 l * twelveFirstLower 45 a l * twelveFirstLower 45 a' l =
      twelveGramFirst 45 a a' := by
  decide +kernel

theorem twelveFirst_ldl_46 : (∀ l, 0 ≤ twelveFirstPivot 46 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 46 l * twelveFirstLower 46 a l * twelveFirstLower 46 a' l =
      twelveGramFirst 46 a a' := by
  decide +kernel

theorem twelveFirst_ldl_47 : (∀ l, 0 ≤ twelveFirstPivot 47 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 47 l * twelveFirstLower 47 a l * twelveFirstLower 47 a' l =
      twelveGramFirst 47 a a' := by
  decide +kernel

theorem twelveFirst_ldl_48 : (∀ l, 0 ≤ twelveFirstPivot 48 l) ∧
    ∀ a a', ∑ l, twelveFirstPivot 48 l * twelveFirstLower 48 a l * twelveFirstLower 48 a' l =
      twelveGramFirst 48 a a' := by
  decide +kernel

theorem twelveFirst_ldl : ∀ b, (∀ l, 0 ≤ twelveFirstPivot b l) ∧
    ∀ a a', ∑ l, twelveFirstPivot b l * twelveFirstLower b a l * twelveFirstLower b a' l =
      twelveGramFirst b a a' := by
  intro b
  fin_cases b
  exacts [twelveFirst_ldl_0, twelveFirst_ldl_1, twelveFirst_ldl_2, twelveFirst_ldl_3,
    twelveFirst_ldl_4, twelveFirst_ldl_5, twelveFirst_ldl_6, twelveFirst_ldl_7, twelveFirst_ldl_8,
    twelveFirst_ldl_9, twelveFirst_ldl_10, twelveFirst_ldl_11, twelveFirst_ldl_12,
    twelveFirst_ldl_13, twelveFirst_ldl_14, twelveFirst_ldl_15, twelveFirst_ldl_16,
    twelveFirst_ldl_17, twelveFirst_ldl_18, twelveFirst_ldl_19, twelveFirst_ldl_20,
    twelveFirst_ldl_21, twelveFirst_ldl_22, twelveFirst_ldl_23, twelveFirst_ldl_24,
    twelveFirst_ldl_25, twelveFirst_ldl_26, twelveFirst_ldl_27, twelveFirst_ldl_28,
    twelveFirst_ldl_29, twelveFirst_ldl_30, twelveFirst_ldl_31, twelveFirst_ldl_32,
    twelveFirst_ldl_33, twelveFirst_ldl_34, twelveFirst_ldl_35, twelveFirst_ldl_36,
    twelveFirst_ldl_37, twelveFirst_ldl_38, twelveFirst_ldl_39, twelveFirst_ldl_40,
    twelveFirst_ldl_41, twelveFirst_ldl_42, twelveFirst_ldl_43, twelveFirst_ldl_44,
    twelveFirst_ldl_45, twelveFirst_ldl_46, twelveFirst_ldl_47, twelveFirst_ldl_48]

end DepolarizingThreshold
