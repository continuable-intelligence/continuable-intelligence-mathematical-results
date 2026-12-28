import DepolarizingThreshold.DecomposableTenDefect
import Mathlib.Tactic.IntervalCases

/-! The ten-site defect vanishes on the slices `(a, b)` of the simplex of sum at most `10` named
by the lemmas of this module: one kernel evaluation per point on the fixed tables
(`tenPoint_a_b_c_d`), assembled per slice (`tenSlice_a_b`). Tactic marks: `decide +kernel` on
fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem tenPoint_0_0_0_0 :
    tenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_0_1 :
    tenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_0_2 :
    tenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_0_3 :
    tenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_0_4 :
    tenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_0_5 :
    tenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_0_6 :
    tenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_0_7 :
    tenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_0_8 :
    tenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_0_9 :
    tenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_0_10 :
    tenDefectList (0 : ℕ) (0 : ℕ) (0 : ℕ) (10 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_1_0 :
    tenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_1_1 :
    tenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_1_2 :
    tenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_1_3 :
    tenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_1_4 :
    tenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_1_5 :
    tenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_1_6 :
    tenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_1_7 :
    tenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_1_8 :
    tenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_1_9 :
    tenDefectList (0 : ℕ) (0 : ℕ) (1 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_2_0 :
    tenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_2_1 :
    tenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_2_2 :
    tenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_2_3 :
    tenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_2_4 :
    tenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_2_5 :
    tenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_2_6 :
    tenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_2_7 :
    tenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_2_8 :
    tenDefectList (0 : ℕ) (0 : ℕ) (2 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_3_0 :
    tenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_3_1 :
    tenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_3_2 :
    tenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_3_3 :
    tenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_3_4 :
    tenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_3_5 :
    tenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_3_6 :
    tenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_3_7 :
    tenDefectList (0 : ℕ) (0 : ℕ) (3 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_4_0 :
    tenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_4_1 :
    tenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_4_2 :
    tenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_4_3 :
    tenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_4_4 :
    tenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_4_5 :
    tenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_4_6 :
    tenDefectList (0 : ℕ) (0 : ℕ) (4 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_5_0 :
    tenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_5_1 :
    tenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_5_2 :
    tenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_5_3 :
    tenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_5_4 :
    tenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_5_5 :
    tenDefectList (0 : ℕ) (0 : ℕ) (5 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_6_0 :
    tenDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_6_1 :
    tenDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_6_2 :
    tenDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_6_3 :
    tenDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_6_4 :
    tenDefectList (0 : ℕ) (0 : ℕ) (6 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_7_0 :
    tenDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_7_1 :
    tenDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_7_2 :
    tenDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_7_3 :
    tenDefectList (0 : ℕ) (0 : ℕ) (7 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_8_0 :
    tenDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_8_1 :
    tenDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_8_2 :
    tenDefectList (0 : ℕ) (0 : ℕ) (8 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_9_0 :
    tenDefectList (0 : ℕ) (0 : ℕ) (9 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_9_1 :
    tenDefectList (0 : ℕ) (0 : ℕ) (9 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_0_10_0 :
    tenDefectList (0 : ℕ) (0 : ℕ) (10 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_0_0 :
    ∀ c d : ℕ, c + d ≤ 10 → tenDefectList (0 : ℕ) (0 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 10 := by omega
  interval_cases c
  · have hd : d ≤ 10 := by omega
    interval_cases d
    · exact tenPoint_0_0_0_0
    · exact tenPoint_0_0_0_1
    · exact tenPoint_0_0_0_2
    · exact tenPoint_0_0_0_3
    · exact tenPoint_0_0_0_4
    · exact tenPoint_0_0_0_5
    · exact tenPoint_0_0_0_6
    · exact tenPoint_0_0_0_7
    · exact tenPoint_0_0_0_8
    · exact tenPoint_0_0_0_9
    · exact tenPoint_0_0_0_10
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact tenPoint_0_0_1_0
    · exact tenPoint_0_0_1_1
    · exact tenPoint_0_0_1_2
    · exact tenPoint_0_0_1_3
    · exact tenPoint_0_0_1_4
    · exact tenPoint_0_0_1_5
    · exact tenPoint_0_0_1_6
    · exact tenPoint_0_0_1_7
    · exact tenPoint_0_0_1_8
    · exact tenPoint_0_0_1_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact tenPoint_0_0_2_0
    · exact tenPoint_0_0_2_1
    · exact tenPoint_0_0_2_2
    · exact tenPoint_0_0_2_3
    · exact tenPoint_0_0_2_4
    · exact tenPoint_0_0_2_5
    · exact tenPoint_0_0_2_6
    · exact tenPoint_0_0_2_7
    · exact tenPoint_0_0_2_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact tenPoint_0_0_3_0
    · exact tenPoint_0_0_3_1
    · exact tenPoint_0_0_3_2
    · exact tenPoint_0_0_3_3
    · exact tenPoint_0_0_3_4
    · exact tenPoint_0_0_3_5
    · exact tenPoint_0_0_3_6
    · exact tenPoint_0_0_3_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact tenPoint_0_0_4_0
    · exact tenPoint_0_0_4_1
    · exact tenPoint_0_0_4_2
    · exact tenPoint_0_0_4_3
    · exact tenPoint_0_0_4_4
    · exact tenPoint_0_0_4_5
    · exact tenPoint_0_0_4_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact tenPoint_0_0_5_0
    · exact tenPoint_0_0_5_1
    · exact tenPoint_0_0_5_2
    · exact tenPoint_0_0_5_3
    · exact tenPoint_0_0_5_4
    · exact tenPoint_0_0_5_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_0_0_6_0
    · exact tenPoint_0_0_6_1
    · exact tenPoint_0_0_6_2
    · exact tenPoint_0_0_6_3
    · exact tenPoint_0_0_6_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_0_0_7_0
    · exact tenPoint_0_0_7_1
    · exact tenPoint_0_0_7_2
    · exact tenPoint_0_0_7_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_0_0_8_0
    · exact tenPoint_0_0_8_1
    · exact tenPoint_0_0_8_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_0_0_9_0
    · exact tenPoint_0_0_9_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_0_0_10_0

theorem tenPoint_0_1_0_0 :
    tenDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_0_1 :
    tenDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_0_2 :
    tenDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_0_3 :
    tenDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_0_4 :
    tenDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_0_5 :
    tenDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_0_6 :
    tenDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_0_7 :
    tenDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_0_8 :
    tenDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_0_9 :
    tenDefectList (0 : ℕ) (1 : ℕ) (0 : ℕ) (9 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_1_0 :
    tenDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_1_1 :
    tenDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_1_2 :
    tenDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_1_3 :
    tenDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_1_4 :
    tenDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_1_5 :
    tenDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_1_6 :
    tenDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_1_7 :
    tenDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_1_8 :
    tenDefectList (0 : ℕ) (1 : ℕ) (1 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_2_0 :
    tenDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_2_1 :
    tenDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_2_2 :
    tenDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_2_3 :
    tenDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_2_4 :
    tenDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_2_5 :
    tenDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_2_6 :
    tenDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_2_7 :
    tenDefectList (0 : ℕ) (1 : ℕ) (2 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_3_0 :
    tenDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_3_1 :
    tenDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_3_2 :
    tenDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_3_3 :
    tenDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_3_4 :
    tenDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_3_5 :
    tenDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_3_6 :
    tenDefectList (0 : ℕ) (1 : ℕ) (3 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_4_0 :
    tenDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_4_1 :
    tenDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_4_2 :
    tenDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_4_3 :
    tenDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_4_4 :
    tenDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_4_5 :
    tenDefectList (0 : ℕ) (1 : ℕ) (4 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_5_0 :
    tenDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_5_1 :
    tenDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_5_2 :
    tenDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_5_3 :
    tenDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_5_4 :
    tenDefectList (0 : ℕ) (1 : ℕ) (5 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_6_0 :
    tenDefectList (0 : ℕ) (1 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_6_1 :
    tenDefectList (0 : ℕ) (1 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_6_2 :
    tenDefectList (0 : ℕ) (1 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_6_3 :
    tenDefectList (0 : ℕ) (1 : ℕ) (6 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_7_0 :
    tenDefectList (0 : ℕ) (1 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_7_1 :
    tenDefectList (0 : ℕ) (1 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_7_2 :
    tenDefectList (0 : ℕ) (1 : ℕ) (7 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_8_0 :
    tenDefectList (0 : ℕ) (1 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_8_1 :
    tenDefectList (0 : ℕ) (1 : ℕ) (8 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_1_9_0 :
    tenDefectList (0 : ℕ) (1 : ℕ) (9 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_0_1 :
    ∀ c d : ℕ, c + d ≤ 9 → tenDefectList (0 : ℕ) (1 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 9 := by omega
  interval_cases c
  · have hd : d ≤ 9 := by omega
    interval_cases d
    · exact tenPoint_0_1_0_0
    · exact tenPoint_0_1_0_1
    · exact tenPoint_0_1_0_2
    · exact tenPoint_0_1_0_3
    · exact tenPoint_0_1_0_4
    · exact tenPoint_0_1_0_5
    · exact tenPoint_0_1_0_6
    · exact tenPoint_0_1_0_7
    · exact tenPoint_0_1_0_8
    · exact tenPoint_0_1_0_9
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact tenPoint_0_1_1_0
    · exact tenPoint_0_1_1_1
    · exact tenPoint_0_1_1_2
    · exact tenPoint_0_1_1_3
    · exact tenPoint_0_1_1_4
    · exact tenPoint_0_1_1_5
    · exact tenPoint_0_1_1_6
    · exact tenPoint_0_1_1_7
    · exact tenPoint_0_1_1_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact tenPoint_0_1_2_0
    · exact tenPoint_0_1_2_1
    · exact tenPoint_0_1_2_2
    · exact tenPoint_0_1_2_3
    · exact tenPoint_0_1_2_4
    · exact tenPoint_0_1_2_5
    · exact tenPoint_0_1_2_6
    · exact tenPoint_0_1_2_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact tenPoint_0_1_3_0
    · exact tenPoint_0_1_3_1
    · exact tenPoint_0_1_3_2
    · exact tenPoint_0_1_3_3
    · exact tenPoint_0_1_3_4
    · exact tenPoint_0_1_3_5
    · exact tenPoint_0_1_3_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact tenPoint_0_1_4_0
    · exact tenPoint_0_1_4_1
    · exact tenPoint_0_1_4_2
    · exact tenPoint_0_1_4_3
    · exact tenPoint_0_1_4_4
    · exact tenPoint_0_1_4_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_0_1_5_0
    · exact tenPoint_0_1_5_1
    · exact tenPoint_0_1_5_2
    · exact tenPoint_0_1_5_3
    · exact tenPoint_0_1_5_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_0_1_6_0
    · exact tenPoint_0_1_6_1
    · exact tenPoint_0_1_6_2
    · exact tenPoint_0_1_6_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_0_1_7_0
    · exact tenPoint_0_1_7_1
    · exact tenPoint_0_1_7_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_0_1_8_0
    · exact tenPoint_0_1_8_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_0_1_9_0

end DepolarizingThreshold
