import DepolarizingThreshold.DecomposableTwelveDefect

/-! The twelve-site defect vanishes at the points `(a, b, c, d, 1)` of the simplex of sum at most
`12` named by the lemmas of this module (`twelvePoint_a_b_c_d`), from `(0, 1, 3, 6)` to
`(0, 2, 2, 4)` in lexicographic order: one kernel evaluation per point on the fixed tables.
Tactic marks: `decide +kernel` on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelvePoint_0_1_3_6 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_3_7 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_3_8 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_4_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_4_1 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_4_2 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_4_3 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_4_4 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_4_5 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_4_6 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_4_7 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_5_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_5_1 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_5_2 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_5_3 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_5_4 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_5_5 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_5_6 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_6_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_6_1 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_6_2 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_6_3 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (6 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_6_4 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (6 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_6_5 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (6 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_7_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_7_1 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_7_2 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (7 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_7_3 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (7 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_7_4 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (7 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_8_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_8_1 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (8 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_8_2 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (8 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_8_3 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (8 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_9_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (9 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_9_1 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (9 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_9_2 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (9 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_10_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (10 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_10_1 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (10 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_11_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (11 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_0_0 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_0_1 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_0_2 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_0_3 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_0_4 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_0_5 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_0_6 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_0_7 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_0_8 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_0_9 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_0_10 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (10 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_1_0 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_1_1 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_1_2 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_1_3 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_1_4 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_1_5 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_1_6 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_1_7 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_1_8 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_1_9 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_2_0 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_2_1 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_2_2 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_2_3 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_2_2_4 :
    twelveDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

end DepolarizingThreshold
