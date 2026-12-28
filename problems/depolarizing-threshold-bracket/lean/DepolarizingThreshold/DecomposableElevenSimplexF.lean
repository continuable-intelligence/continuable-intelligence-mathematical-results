import DepolarizingThreshold.DecomposableElevenDefect
import Mathlib.Tactic.IntervalCases

/-! The eleven-site defect vanishes on the slices `(a, b)` of the simplex of sum at most `11`
named by the lemmas of this module: one kernel evaluation per point on the fixed tables
(`elevenPoint_a_b_c_d`), assembled per slice (`elevenSlice_a_b`). Tactic marks: `decide +kernel`
on fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem elevenPoint_1_1_0_0 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_0_1 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_0_2 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_0_3 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_0_4 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_0_5 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_0_6 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_0_7 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_0_8 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_0_9 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (0 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_1_0 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_1_1 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_1_2 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_1_3 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_1_4 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_1_5 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_1_6 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_1_7 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_1_8 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (1 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_2_0 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_2_1 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_2_2 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_2_3 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_2_4 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_2_5 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_2_6 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (2 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_2_7 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (2 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_3_0 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_3_1 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_3_2 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_3_3 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_3_4 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_3_5 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (3 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_3_6 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (3 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_4_0 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_4_1 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_4_2 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_4_3 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_4_4 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (4 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_4_5 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (4 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_5_0 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_5_1 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_5_2 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_5_3 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (5 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_5_4 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (5 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_6_0 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_6_1 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_6_2 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_6_3 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (6 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_7_0 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_7_1 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_7_2 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (7 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_8_0 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_8_1 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (8 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_1_9_0 :
    elevenDefectList (1 : ℕ) (1 : ℕ) (9 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_1_1 :
    ∀ c d : ℕ, c + d ≤ 9 → elevenDefectList (1 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 9 := by omega
  interval_cases c
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact elevenPoint_1_1_0_0
    · exact elevenPoint_1_1_0_1
    · exact elevenPoint_1_1_0_2
    · exact elevenPoint_1_1_0_3
    · exact elevenPoint_1_1_0_4
    · exact elevenPoint_1_1_0_5
    · exact elevenPoint_1_1_0_6
    · exact elevenPoint_1_1_0_7
    · exact elevenPoint_1_1_0_8
    · exact elevenPoint_1_1_0_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact elevenPoint_1_1_1_0
    · exact elevenPoint_1_1_1_1
    · exact elevenPoint_1_1_1_2
    · exact elevenPoint_1_1_1_3
    · exact elevenPoint_1_1_1_4
    · exact elevenPoint_1_1_1_5
    · exact elevenPoint_1_1_1_6
    · exact elevenPoint_1_1_1_7
    · exact elevenPoint_1_1_1_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact elevenPoint_1_1_2_0
    · exact elevenPoint_1_1_2_1
    · exact elevenPoint_1_1_2_2
    · exact elevenPoint_1_1_2_3
    · exact elevenPoint_1_1_2_4
    · exact elevenPoint_1_1_2_5
    · exact elevenPoint_1_1_2_6
    · exact elevenPoint_1_1_2_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact elevenPoint_1_1_3_0
    · exact elevenPoint_1_1_3_1
    · exact elevenPoint_1_1_3_2
    · exact elevenPoint_1_1_3_3
    · exact elevenPoint_1_1_3_4
    · exact elevenPoint_1_1_3_5
    · exact elevenPoint_1_1_3_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact elevenPoint_1_1_4_0
    · exact elevenPoint_1_1_4_1
    · exact elevenPoint_1_1_4_2
    · exact elevenPoint_1_1_4_3
    · exact elevenPoint_1_1_4_4
    · exact elevenPoint_1_1_4_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact elevenPoint_1_1_5_0
    · exact elevenPoint_1_1_5_1
    · exact elevenPoint_1_1_5_2
    · exact elevenPoint_1_1_5_3
    · exact elevenPoint_1_1_5_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact elevenPoint_1_1_6_0
    · exact elevenPoint_1_1_6_1
    · exact elevenPoint_1_1_6_2
    · exact elevenPoint_1_1_6_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_1_1_7_0
    · exact elevenPoint_1_1_7_1
    · exact elevenPoint_1_1_7_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_1_1_8_0
    · exact elevenPoint_1_1_8_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_1_1_9_0

theorem elevenPoint_1_2_0_0 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_0_1 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_0_2 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_0_3 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_0_4 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_0_5 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_0_6 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_0_7 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_0_8 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_1_0 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_1_1 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_1_2 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_1_3 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_1_4 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_1_5 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_1_6 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_1_7 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_2_0 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_2_1 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_2_2 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_2_3 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_2_4 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_2_5 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_2_6 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_3_0 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_3_1 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_3_2 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_3_3 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_3_4 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_3_5 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_4_0 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_4_1 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_4_2 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_4_3 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_4_4 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_5_0 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_5_1 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_5_2 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_5_3 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_6_0 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_6_1 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_6_2 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_7_0 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_7_1 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenPoint_1_2_8_0 :
    elevenDefectList (1 : ℕ) (2 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem elevenSlice_1_2 :
    ∀ c d : ℕ, c + d ≤ 8 → elevenDefectList (1 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 8 := by omega
  interval_cases c
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact elevenPoint_1_2_0_0
    · exact elevenPoint_1_2_0_1
    · exact elevenPoint_1_2_0_2
    · exact elevenPoint_1_2_0_3
    · exact elevenPoint_1_2_0_4
    · exact elevenPoint_1_2_0_5
    · exact elevenPoint_1_2_0_6
    · exact elevenPoint_1_2_0_7
    · exact elevenPoint_1_2_0_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact elevenPoint_1_2_1_0
    · exact elevenPoint_1_2_1_1
    · exact elevenPoint_1_2_1_2
    · exact elevenPoint_1_2_1_3
    · exact elevenPoint_1_2_1_4
    · exact elevenPoint_1_2_1_5
    · exact elevenPoint_1_2_1_6
    · exact elevenPoint_1_2_1_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact elevenPoint_1_2_2_0
    · exact elevenPoint_1_2_2_1
    · exact elevenPoint_1_2_2_2
    · exact elevenPoint_1_2_2_3
    · exact elevenPoint_1_2_2_4
    · exact elevenPoint_1_2_2_5
    · exact elevenPoint_1_2_2_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact elevenPoint_1_2_3_0
    · exact elevenPoint_1_2_3_1
    · exact elevenPoint_1_2_3_2
    · exact elevenPoint_1_2_3_3
    · exact elevenPoint_1_2_3_4
    · exact elevenPoint_1_2_3_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact elevenPoint_1_2_4_0
    · exact elevenPoint_1_2_4_1
    · exact elevenPoint_1_2_4_2
    · exact elevenPoint_1_2_4_3
    · exact elevenPoint_1_2_4_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact elevenPoint_1_2_5_0
    · exact elevenPoint_1_2_5_1
    · exact elevenPoint_1_2_5_2
    · exact elevenPoint_1_2_5_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact elevenPoint_1_2_6_0
    · exact elevenPoint_1_2_6_1
    · exact elevenPoint_1_2_6_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact elevenPoint_1_2_7_0
    · exact elevenPoint_1_2_7_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact elevenPoint_1_2_8_0

end DepolarizingThreshold
