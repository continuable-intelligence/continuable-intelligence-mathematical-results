import DepolarizingThreshold.DecomposableTwelveDefect

/-! The twelve-site defect vanishes at the points `(a, b, c, d, 1)` of the simplex of sum at most
`12` named by the lemmas of this module (`twelvePoint_a_b_c_d`), from `(1, 4, 2, 1)` to
`(1, 6, 3, 1)` in lexicographic order: one kernel evaluation per point on the fixed tables.
Tactic marks: `decide +kernel` on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelvePoint_1_4_2_1 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_2_2 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_2_3 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_2_4 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_2_5 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_3_0 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_3_1 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_3_2 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_3_3 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_3_4 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_4_0 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_4_1 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_4_2 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_4_3 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_5_0 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_5_1 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_5_2 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_6_0 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_6_1 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_4_7_0 :
    twelveDefectList (1 : ℕ) (4 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_0_0 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_0_1 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_0_2 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_0_3 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_0_4 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_0_5 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_0_6 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_1_0 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_1_1 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_1_2 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_1_3 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_1_4 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_1_5 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_2_0 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_2_1 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_2_2 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_2_3 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_2_4 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_3_0 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_3_1 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_3_2 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_3_3 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_4_0 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_4_1 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_4_2 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_5_0 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_5_1 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_5_6_0 :
    twelveDefectList (1 : ℕ) (5 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_0_0 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_0_1 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_0_2 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_0_3 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_0_4 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_0_5 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_1_0 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_1_1 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_1_2 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_1_3 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_1_4 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_2_0 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_2_1 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_2_2 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_2_3 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_3_0 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_3_1 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

end DepolarizingThreshold
