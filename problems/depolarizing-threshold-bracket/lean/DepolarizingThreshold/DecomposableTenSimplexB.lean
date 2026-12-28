import DepolarizingThreshold.DecomposableTenDefect
import Mathlib.Tactic.IntervalCases

/-! The ten-site defect vanishes on the slices `(a, b)` of the simplex of sum at most `10` named
by the lemmas of this module: one kernel evaluation per point on the fixed tables
(`tenPoint_a_b_c_d`), assembled per slice (`tenSlice_a_b`). Tactic marks: `decide +kernel` on
fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem tenPoint_0_2_0_0 :
    tenDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_0_1 :
    tenDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_0_2 :
    tenDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_0_3 :
    tenDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_0_4 :
    tenDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_0_5 :
    tenDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_0_6 :
    tenDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_0_7 :
    tenDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_0_8 :
    tenDefectList (0 : ℕ) (2 : ℕ) (0 : ℕ) (8 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_1_0 :
    tenDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_1_1 :
    tenDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_1_2 :
    tenDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_1_3 :
    tenDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_1_4 :
    tenDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_1_5 :
    tenDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_1_6 :
    tenDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_1_7 :
    tenDefectList (0 : ℕ) (2 : ℕ) (1 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_2_0 :
    tenDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_2_1 :
    tenDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_2_2 :
    tenDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_2_3 :
    tenDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_2_4 :
    tenDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_2_5 :
    tenDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_2_6 :
    tenDefectList (0 : ℕ) (2 : ℕ) (2 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_3_0 :
    tenDefectList (0 : ℕ) (2 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_3_1 :
    tenDefectList (0 : ℕ) (2 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_3_2 :
    tenDefectList (0 : ℕ) (2 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_3_3 :
    tenDefectList (0 : ℕ) (2 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_3_4 :
    tenDefectList (0 : ℕ) (2 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_3_5 :
    tenDefectList (0 : ℕ) (2 : ℕ) (3 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_4_0 :
    tenDefectList (0 : ℕ) (2 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_4_1 :
    tenDefectList (0 : ℕ) (2 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_4_2 :
    tenDefectList (0 : ℕ) (2 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_4_3 :
    tenDefectList (0 : ℕ) (2 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_4_4 :
    tenDefectList (0 : ℕ) (2 : ℕ) (4 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_5_0 :
    tenDefectList (0 : ℕ) (2 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_5_1 :
    tenDefectList (0 : ℕ) (2 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_5_2 :
    tenDefectList (0 : ℕ) (2 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_5_3 :
    tenDefectList (0 : ℕ) (2 : ℕ) (5 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_6_0 :
    tenDefectList (0 : ℕ) (2 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_6_1 :
    tenDefectList (0 : ℕ) (2 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_6_2 :
    tenDefectList (0 : ℕ) (2 : ℕ) (6 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_7_0 :
    tenDefectList (0 : ℕ) (2 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_7_1 :
    tenDefectList (0 : ℕ) (2 : ℕ) (7 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_2_8_0 :
    tenDefectList (0 : ℕ) (2 : ℕ) (8 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_0_2 :
    ∀ c d : ℕ, c + d ≤ 8 → tenDefectList (0 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 8 := by omega
  interval_cases c
  · have hd : d ≤ 8 := by omega
    interval_cases d
    · exact tenPoint_0_2_0_0
    · exact tenPoint_0_2_0_1
    · exact tenPoint_0_2_0_2
    · exact tenPoint_0_2_0_3
    · exact tenPoint_0_2_0_4
    · exact tenPoint_0_2_0_5
    · exact tenPoint_0_2_0_6
    · exact tenPoint_0_2_0_7
    · exact tenPoint_0_2_0_8
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact tenPoint_0_2_1_0
    · exact tenPoint_0_2_1_1
    · exact tenPoint_0_2_1_2
    · exact tenPoint_0_2_1_3
    · exact tenPoint_0_2_1_4
    · exact tenPoint_0_2_1_5
    · exact tenPoint_0_2_1_6
    · exact tenPoint_0_2_1_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact tenPoint_0_2_2_0
    · exact tenPoint_0_2_2_1
    · exact tenPoint_0_2_2_2
    · exact tenPoint_0_2_2_3
    · exact tenPoint_0_2_2_4
    · exact tenPoint_0_2_2_5
    · exact tenPoint_0_2_2_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact tenPoint_0_2_3_0
    · exact tenPoint_0_2_3_1
    · exact tenPoint_0_2_3_2
    · exact tenPoint_0_2_3_3
    · exact tenPoint_0_2_3_4
    · exact tenPoint_0_2_3_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_0_2_4_0
    · exact tenPoint_0_2_4_1
    · exact tenPoint_0_2_4_2
    · exact tenPoint_0_2_4_3
    · exact tenPoint_0_2_4_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_0_2_5_0
    · exact tenPoint_0_2_5_1
    · exact tenPoint_0_2_5_2
    · exact tenPoint_0_2_5_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_0_2_6_0
    · exact tenPoint_0_2_6_1
    · exact tenPoint_0_2_6_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_0_2_7_0
    · exact tenPoint_0_2_7_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_0_2_8_0

theorem tenPoint_0_3_0_0 :
    tenDefectList (0 : ℕ) (3 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_0_1 :
    tenDefectList (0 : ℕ) (3 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_0_2 :
    tenDefectList (0 : ℕ) (3 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_0_3 :
    tenDefectList (0 : ℕ) (3 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_0_4 :
    tenDefectList (0 : ℕ) (3 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_0_5 :
    tenDefectList (0 : ℕ) (3 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_0_6 :
    tenDefectList (0 : ℕ) (3 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_0_7 :
    tenDefectList (0 : ℕ) (3 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_1_0 :
    tenDefectList (0 : ℕ) (3 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_1_1 :
    tenDefectList (0 : ℕ) (3 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_1_2 :
    tenDefectList (0 : ℕ) (3 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_1_3 :
    tenDefectList (0 : ℕ) (3 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_1_4 :
    tenDefectList (0 : ℕ) (3 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_1_5 :
    tenDefectList (0 : ℕ) (3 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_1_6 :
    tenDefectList (0 : ℕ) (3 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_2_0 :
    tenDefectList (0 : ℕ) (3 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_2_1 :
    tenDefectList (0 : ℕ) (3 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_2_2 :
    tenDefectList (0 : ℕ) (3 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_2_3 :
    tenDefectList (0 : ℕ) (3 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_2_4 :
    tenDefectList (0 : ℕ) (3 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_2_5 :
    tenDefectList (0 : ℕ) (3 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_3_0 :
    tenDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_3_1 :
    tenDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_3_2 :
    tenDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_3_3 :
    tenDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_3_4 :
    tenDefectList (0 : ℕ) (3 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_4_0 :
    tenDefectList (0 : ℕ) (3 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_4_1 :
    tenDefectList (0 : ℕ) (3 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_4_2 :
    tenDefectList (0 : ℕ) (3 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_4_3 :
    tenDefectList (0 : ℕ) (3 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_5_0 :
    tenDefectList (0 : ℕ) (3 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_5_1 :
    tenDefectList (0 : ℕ) (3 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_5_2 :
    tenDefectList (0 : ℕ) (3 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_6_0 :
    tenDefectList (0 : ℕ) (3 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_6_1 :
    tenDefectList (0 : ℕ) (3 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_3_7_0 :
    tenDefectList (0 : ℕ) (3 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_0_3 :
    ∀ c d : ℕ, c + d ≤ 7 → tenDefectList (0 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 7 := by omega
  interval_cases c
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact tenPoint_0_3_0_0
    · exact tenPoint_0_3_0_1
    · exact tenPoint_0_3_0_2
    · exact tenPoint_0_3_0_3
    · exact tenPoint_0_3_0_4
    · exact tenPoint_0_3_0_5
    · exact tenPoint_0_3_0_6
    · exact tenPoint_0_3_0_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact tenPoint_0_3_1_0
    · exact tenPoint_0_3_1_1
    · exact tenPoint_0_3_1_2
    · exact tenPoint_0_3_1_3
    · exact tenPoint_0_3_1_4
    · exact tenPoint_0_3_1_5
    · exact tenPoint_0_3_1_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact tenPoint_0_3_2_0
    · exact tenPoint_0_3_2_1
    · exact tenPoint_0_3_2_2
    · exact tenPoint_0_3_2_3
    · exact tenPoint_0_3_2_4
    · exact tenPoint_0_3_2_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_0_3_3_0
    · exact tenPoint_0_3_3_1
    · exact tenPoint_0_3_3_2
    · exact tenPoint_0_3_3_3
    · exact tenPoint_0_3_3_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_0_3_4_0
    · exact tenPoint_0_3_4_1
    · exact tenPoint_0_3_4_2
    · exact tenPoint_0_3_4_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_0_3_5_0
    · exact tenPoint_0_3_5_1
    · exact tenPoint_0_3_5_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_0_3_6_0
    · exact tenPoint_0_3_6_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_0_3_7_0

theorem tenPoint_0_4_0_0 :
    tenDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_0_1 :
    tenDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_0_2 :
    tenDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_0_3 :
    tenDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_0_4 :
    tenDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_0_5 :
    tenDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_0_6 :
    tenDefectList (0 : ℕ) (4 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_1_0 :
    tenDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_1_1 :
    tenDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_1_2 :
    tenDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_1_3 :
    tenDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_1_4 :
    tenDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_1_5 :
    tenDefectList (0 : ℕ) (4 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_2_0 :
    tenDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_2_1 :
    tenDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_2_2 :
    tenDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_2_3 :
    tenDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_2_4 :
    tenDefectList (0 : ℕ) (4 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_3_0 :
    tenDefectList (0 : ℕ) (4 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_3_1 :
    tenDefectList (0 : ℕ) (4 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_3_2 :
    tenDefectList (0 : ℕ) (4 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_3_3 :
    tenDefectList (0 : ℕ) (4 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_4_0 :
    tenDefectList (0 : ℕ) (4 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_4_1 :
    tenDefectList (0 : ℕ) (4 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_4_2 :
    tenDefectList (0 : ℕ) (4 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_5_0 :
    tenDefectList (0 : ℕ) (4 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_5_1 :
    tenDefectList (0 : ℕ) (4 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_4_6_0 :
    tenDefectList (0 : ℕ) (4 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_0_4 :
    ∀ c d : ℕ, c + d ≤ 6 → tenDefectList (0 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 6 := by omega
  interval_cases c
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact tenPoint_0_4_0_0
    · exact tenPoint_0_4_0_1
    · exact tenPoint_0_4_0_2
    · exact tenPoint_0_4_0_3
    · exact tenPoint_0_4_0_4
    · exact tenPoint_0_4_0_5
    · exact tenPoint_0_4_0_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact tenPoint_0_4_1_0
    · exact tenPoint_0_4_1_1
    · exact tenPoint_0_4_1_2
    · exact tenPoint_0_4_1_3
    · exact tenPoint_0_4_1_4
    · exact tenPoint_0_4_1_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_0_4_2_0
    · exact tenPoint_0_4_2_1
    · exact tenPoint_0_4_2_2
    · exact tenPoint_0_4_2_3
    · exact tenPoint_0_4_2_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_0_4_3_0
    · exact tenPoint_0_4_3_1
    · exact tenPoint_0_4_3_2
    · exact tenPoint_0_4_3_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_0_4_4_0
    · exact tenPoint_0_4_4_1
    · exact tenPoint_0_4_4_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_0_4_5_0
    · exact tenPoint_0_4_5_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_0_4_6_0

theorem tenPoint_0_5_0_0 :
    tenDefectList (0 : ℕ) (5 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_0_1 :
    tenDefectList (0 : ℕ) (5 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_0_2 :
    tenDefectList (0 : ℕ) (5 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_0_3 :
    tenDefectList (0 : ℕ) (5 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_0_4 :
    tenDefectList (0 : ℕ) (5 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_0_5 :
    tenDefectList (0 : ℕ) (5 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_1_0 :
    tenDefectList (0 : ℕ) (5 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_1_1 :
    tenDefectList (0 : ℕ) (5 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_1_2 :
    tenDefectList (0 : ℕ) (5 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_1_3 :
    tenDefectList (0 : ℕ) (5 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_1_4 :
    tenDefectList (0 : ℕ) (5 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_2_0 :
    tenDefectList (0 : ℕ) (5 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_2_1 :
    tenDefectList (0 : ℕ) (5 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_2_2 :
    tenDefectList (0 : ℕ) (5 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_2_3 :
    tenDefectList (0 : ℕ) (5 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_3_0 :
    tenDefectList (0 : ℕ) (5 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_3_1 :
    tenDefectList (0 : ℕ) (5 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_3_2 :
    tenDefectList (0 : ℕ) (5 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_4_0 :
    tenDefectList (0 : ℕ) (5 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_4_1 :
    tenDefectList (0 : ℕ) (5 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_5_5_0 :
    tenDefectList (0 : ℕ) (5 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_0_5 :
    ∀ c d : ℕ, c + d ≤ 5 → tenDefectList (0 : ℕ) (5 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact tenPoint_0_5_0_0
    · exact tenPoint_0_5_0_1
    · exact tenPoint_0_5_0_2
    · exact tenPoint_0_5_0_3
    · exact tenPoint_0_5_0_4
    · exact tenPoint_0_5_0_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_0_5_1_0
    · exact tenPoint_0_5_1_1
    · exact tenPoint_0_5_1_2
    · exact tenPoint_0_5_1_3
    · exact tenPoint_0_5_1_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_0_5_2_0
    · exact tenPoint_0_5_2_1
    · exact tenPoint_0_5_2_2
    · exact tenPoint_0_5_2_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_0_5_3_0
    · exact tenPoint_0_5_3_1
    · exact tenPoint_0_5_3_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_0_5_4_0
    · exact tenPoint_0_5_4_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_0_5_5_0

theorem tenPoint_0_6_0_0 :
    tenDefectList (0 : ℕ) (6 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_0_1 :
    tenDefectList (0 : ℕ) (6 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_0_2 :
    tenDefectList (0 : ℕ) (6 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_0_3 :
    tenDefectList (0 : ℕ) (6 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_0_4 :
    tenDefectList (0 : ℕ) (6 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_1_0 :
    tenDefectList (0 : ℕ) (6 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_1_1 :
    tenDefectList (0 : ℕ) (6 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_1_2 :
    tenDefectList (0 : ℕ) (6 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_1_3 :
    tenDefectList (0 : ℕ) (6 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_2_0 :
    tenDefectList (0 : ℕ) (6 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_2_1 :
    tenDefectList (0 : ℕ) (6 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_2_2 :
    tenDefectList (0 : ℕ) (6 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_3_0 :
    tenDefectList (0 : ℕ) (6 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_3_1 :
    tenDefectList (0 : ℕ) (6 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_6_4_0 :
    tenDefectList (0 : ℕ) (6 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_0_6 :
    ∀ c d : ℕ, c + d ≤ 4 → tenDefectList (0 : ℕ) (6 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_0_6_0_0
    · exact tenPoint_0_6_0_1
    · exact tenPoint_0_6_0_2
    · exact tenPoint_0_6_0_3
    · exact tenPoint_0_6_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_0_6_1_0
    · exact tenPoint_0_6_1_1
    · exact tenPoint_0_6_1_2
    · exact tenPoint_0_6_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_0_6_2_0
    · exact tenPoint_0_6_2_1
    · exact tenPoint_0_6_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_0_6_3_0
    · exact tenPoint_0_6_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_0_6_4_0

theorem tenPoint_0_7_0_0 :
    tenDefectList (0 : ℕ) (7 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_7_0_1 :
    tenDefectList (0 : ℕ) (7 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_7_0_2 :
    tenDefectList (0 : ℕ) (7 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_7_0_3 :
    tenDefectList (0 : ℕ) (7 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_7_1_0 :
    tenDefectList (0 : ℕ) (7 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_7_1_1 :
    tenDefectList (0 : ℕ) (7 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_7_1_2 :
    tenDefectList (0 : ℕ) (7 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_7_2_0 :
    tenDefectList (0 : ℕ) (7 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_7_2_1 :
    tenDefectList (0 : ℕ) (7 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_7_3_0 :
    tenDefectList (0 : ℕ) (7 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_0_7 :
    ∀ c d : ℕ, c + d ≤ 3 → tenDefectList (0 : ℕ) (7 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_0_7_0_0
    · exact tenPoint_0_7_0_1
    · exact tenPoint_0_7_0_2
    · exact tenPoint_0_7_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_0_7_1_0
    · exact tenPoint_0_7_1_1
    · exact tenPoint_0_7_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_0_7_2_0
    · exact tenPoint_0_7_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_0_7_3_0

theorem tenPoint_0_8_0_0 :
    tenDefectList (0 : ℕ) (8 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_8_0_1 :
    tenDefectList (0 : ℕ) (8 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_8_0_2 :
    tenDefectList (0 : ℕ) (8 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_8_1_0 :
    tenDefectList (0 : ℕ) (8 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_8_1_1 :
    tenDefectList (0 : ℕ) (8 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_8_2_0 :
    tenDefectList (0 : ℕ) (8 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_0_8 :
    ∀ c d : ℕ, c + d ≤ 2 → tenDefectList (0 : ℕ) (8 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_0_8_0_0
    · exact tenPoint_0_8_0_1
    · exact tenPoint_0_8_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_0_8_1_0
    · exact tenPoint_0_8_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_0_8_2_0

theorem tenPoint_0_9_0_0 :
    tenDefectList (0 : ℕ) (9 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_9_0_1 :
    tenDefectList (0 : ℕ) (9 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_0_9_1_0 :
    tenDefectList (0 : ℕ) (9 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_0_9 :
    ∀ c d : ℕ, c + d ≤ 1 → tenDefectList (0 : ℕ) (9 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_0_9_0_0
    · exact tenPoint_0_9_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_0_9_1_0

theorem tenPoint_0_10_0_0 :
    tenDefectList (0 : ℕ) (10 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_0_10 :
    ∀ c d : ℕ, c + d ≤ 0 → tenDefectList (0 : ℕ) (10 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_0_10_0_0

end DepolarizingThreshold
