import DepolarizingThreshold.DecomposableTwelveDefect

/-! The twelve-site defect vanishes at the points `(a, b, c, d, 1)` of the simplex of sum at most
`12` named by the lemmas of this module (`twelvePoint_a_b_c_d`), from `(0, 0, 6, 2)` to
`(0, 1, 3, 5)` in lexicographic order: one kernel evaluation per point on the fixed tables.
Tactic marks: `decide +kernel` on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem twelvePoint_0_0_6_2 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_6_3 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_6_4 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_6_5 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_6_6 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_7_0 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_7_1 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_7_2 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_7_3 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_7_4 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_7_5 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_8_0 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_8_1 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_8_2 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_8_3 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_8_4 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_9_0 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (9 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_9_1 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (9 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_9_2 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (9 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_9_3 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (9 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_10_0 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (10 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_10_1 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (10 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_10_2 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (10 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_11_0 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (11 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_11_1 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (11 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_0_12_0 :
    twelveDefectList (0 : ℕ) (0 : ℕ) (12 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_1 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_2 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_3 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_4 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_5 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_6 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_7 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_8 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_9 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_10 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (10 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_0_11 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (11 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_1_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_1_1 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_1_2 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_1_3 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_1_4 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_1_5 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_1_6 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_1_7 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_1_8 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_1_9 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_1_10 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (10 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_2_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_2_1 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_2_2 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_2_3 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_2_4 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_2_5 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_2_6 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_2_7 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_2_8 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_2_9 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_3_0 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_3_1 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_3_2 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_3_3 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_3_4 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem twelvePoint_0_1_3_5 :
    twelveDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

end DepolarizingThreshold
