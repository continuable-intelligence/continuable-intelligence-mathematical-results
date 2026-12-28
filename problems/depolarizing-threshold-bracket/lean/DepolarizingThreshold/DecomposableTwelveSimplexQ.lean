import DepolarizingThreshold.DecomposableTwelveDefect

/-! The twelve-site defect vanishes at the points `(a, b, c, d, 1)` of the simplex of sum at most
`12` named by the lemmas of this module (`twelvePoint_a_b_c_d`), from `(2, 4, 3, 1)` to
`(2, 10, 0, 0)` in lexicographic order: one kernel evaluation per point on the fixed tables.
Tactic marks: `decide +kernel` on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelvePoint_2_4_3_1 :
    twelveDefectList (2 : ℕ) (4 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_4_3_2 :
    twelveDefectList (2 : ℕ) (4 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_4_3_3 :
    twelveDefectList (2 : ℕ) (4 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_4_4_0 :
    twelveDefectList (2 : ℕ) (4 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_4_4_1 :
    twelveDefectList (2 : ℕ) (4 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_4_4_2 :
    twelveDefectList (2 : ℕ) (4 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_4_5_0 :
    twelveDefectList (2 : ℕ) (4 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_4_5_1 :
    twelveDefectList (2 : ℕ) (4 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_4_6_0 :
    twelveDefectList (2 : ℕ) (4 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_0_0 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_0_1 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_0_2 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_0_3 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_0_4 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_0_5 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_1_0 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_1_1 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_1_2 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_1_3 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_1_4 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_2_0 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_2_1 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_2_2 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_2_3 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_3_0 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_3_1 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_3_2 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_4_0 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_4_1 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_5_5_0 :
    twelveDefectList (2 : ℕ) (5 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_0_0 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_0_1 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_0_2 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_0_3 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_0_4 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_1_0 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_1_1 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_1_2 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_1_3 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_2_0 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_2_1 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_2_2 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_3_0 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_3_1 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_6_4_0 :
    twelveDefectList (2 : ℕ) (6 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_7_0_0 :
    twelveDefectList (2 : ℕ) (7 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_7_0_1 :
    twelveDefectList (2 : ℕ) (7 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_7_0_2 :
    twelveDefectList (2 : ℕ) (7 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_7_0_3 :
    twelveDefectList (2 : ℕ) (7 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_7_1_0 :
    twelveDefectList (2 : ℕ) (7 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_7_1_1 :
    twelveDefectList (2 : ℕ) (7 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_7_1_2 :
    twelveDefectList (2 : ℕ) (7 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_7_2_0 :
    twelveDefectList (2 : ℕ) (7 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_7_2_1 :
    twelveDefectList (2 : ℕ) (7 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_7_3_0 :
    twelveDefectList (2 : ℕ) (7 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_8_0_0 :
    twelveDefectList (2 : ℕ) (8 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_8_0_1 :
    twelveDefectList (2 : ℕ) (8 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_8_0_2 :
    twelveDefectList (2 : ℕ) (8 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_8_1_0 :
    twelveDefectList (2 : ℕ) (8 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_8_1_1 :
    twelveDefectList (2 : ℕ) (8 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_8_2_0 :
    twelveDefectList (2 : ℕ) (8 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_9_0_0 :
    twelveDefectList (2 : ℕ) (9 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_9_0_1 :
    twelveDefectList (2 : ℕ) (9 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_9_1_0 :
    twelveDefectList (2 : ℕ) (9 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_10_0_0 :
    twelveDefectList (2 : ℕ) (10 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

end DepolarizingThreshold
