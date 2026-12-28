import DepolarizingThreshold.DecomposableTwelveDefect

/-! The twelve-site defect vanishes at the points `(a, b, c, d, 1)` of the simplex of sum at most
`12` named by the lemmas of this module (`twelvePoint_a_b_c_d`), from `(1, 6, 3, 2)` to
`(2, 0, 2, 4)` in lexicographic order: one kernel evaluation per point on the fixed tables.
Tactic marks: `decide +kernel` on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelvePoint_1_6_3_2 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_4_0 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_4_1 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_6_5_0 :
    twelveDefectList (1 : ℕ) (6 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_0_0 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_0_1 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_0_2 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_0_3 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_0_4 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_1_0 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_1_1 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_1_2 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_1_3 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_2_0 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_2_1 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_2_2 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_3_0 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_3_1 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_7_4_0 :
    twelveDefectList (1 : ℕ) (7 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_8_0_0 :
    twelveDefectList (1 : ℕ) (8 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_8_0_1 :
    twelveDefectList (1 : ℕ) (8 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_8_0_2 :
    twelveDefectList (1 : ℕ) (8 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_8_0_3 :
    twelveDefectList (1 : ℕ) (8 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_8_1_0 :
    twelveDefectList (1 : ℕ) (8 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_8_1_1 :
    twelveDefectList (1 : ℕ) (8 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_8_1_2 :
    twelveDefectList (1 : ℕ) (8 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_8_2_0 :
    twelveDefectList (1 : ℕ) (8 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_8_2_1 :
    twelveDefectList (1 : ℕ) (8 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_8_3_0 :
    twelveDefectList (1 : ℕ) (8 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_9_0_0 :
    twelveDefectList (1 : ℕ) (9 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_9_0_1 :
    twelveDefectList (1 : ℕ) (9 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_9_0_2 :
    twelveDefectList (1 : ℕ) (9 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_9_1_0 :
    twelveDefectList (1 : ℕ) (9 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_9_1_1 :
    twelveDefectList (1 : ℕ) (9 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_9_2_0 :
    twelveDefectList (1 : ℕ) (9 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_10_0_0 :
    twelveDefectList (1 : ℕ) (10 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_10_0_1 :
    twelveDefectList (1 : ℕ) (10 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_10_1_0 :
    twelveDefectList (1 : ℕ) (10 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_1_11_0_0 :
    twelveDefectList (1 : ℕ) (11 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_0_0 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_0_1 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_0_2 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_0_3 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_0_4 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_0_5 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_0_6 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_0_7 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_0_8 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_0_9 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (0 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_0_10 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (0 : ℕ) (10 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_1_0 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_1_1 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_1_2 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_1_3 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_1_4 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_1_5 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_1_6 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_1_7 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_1_8 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (1 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_1_9 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (1 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_2_0 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_2_1 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_2_2 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_2_3 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_2_0_2_4 :
    twelveDefectList (2 : ℕ) (0 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

end DepolarizingThreshold
