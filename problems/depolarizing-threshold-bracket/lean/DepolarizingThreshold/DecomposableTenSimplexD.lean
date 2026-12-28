import DepolarizingThreshold.DecomposableTenDefect
import Mathlib.Tactic.IntervalCases

/-! The ten-site defect vanishes on the slices `(a, b)` of the simplex of sum at most `10` named
by the lemmas of this module: one kernel evaluation per point on the fixed tables
(`tenPoint_a_b_c_d`), assembled per slice (`tenSlice_a_b`). Tactic marks: `decide +kernel` on
fixed tables, one point per lemma. -/

set_option autoImplicit false

namespace DepolarizingThreshold

theorem tenPoint_1_2_0_0 :
    tenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_0_1 :
    tenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_0_2 :
    tenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_0_3 :
    tenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_0_4 :
    tenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_0_5 :
    tenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_0_6 :
    tenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_0_7 :
    tenDefectList (1 : ℕ) (2 : ℕ) (0 : ℕ) (7 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_1_0 :
    tenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_1_1 :
    tenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_1_2 :
    tenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_1_3 :
    tenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_1_4 :
    tenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_1_5 :
    tenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_1_6 :
    tenDefectList (1 : ℕ) (2 : ℕ) (1 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_2_0 :
    tenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_2_1 :
    tenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_2_2 :
    tenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_2_3 :
    tenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_2_4 :
    tenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_2_5 :
    tenDefectList (1 : ℕ) (2 : ℕ) (2 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_3_0 :
    tenDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_3_1 :
    tenDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_3_2 :
    tenDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_3_3 :
    tenDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_3_4 :
    tenDefectList (1 : ℕ) (2 : ℕ) (3 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_4_0 :
    tenDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_4_1 :
    tenDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_4_2 :
    tenDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_4_3 :
    tenDefectList (1 : ℕ) (2 : ℕ) (4 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_5_0 :
    tenDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_5_1 :
    tenDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_5_2 :
    tenDefectList (1 : ℕ) (2 : ℕ) (5 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_6_0 :
    tenDefectList (1 : ℕ) (2 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_6_1 :
    tenDefectList (1 : ℕ) (2 : ℕ) (6 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_2_7_0 :
    tenDefectList (1 : ℕ) (2 : ℕ) (7 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_1_2 :
    ∀ c d : ℕ, c + d ≤ 7 → tenDefectList (1 : ℕ) (2 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 7 := by omega
  interval_cases c
  · have hd : d ≤ 7 := by omega
    interval_cases d
    · exact tenPoint_1_2_0_0
    · exact tenPoint_1_2_0_1
    · exact tenPoint_1_2_0_2
    · exact tenPoint_1_2_0_3
    · exact tenPoint_1_2_0_4
    · exact tenPoint_1_2_0_5
    · exact tenPoint_1_2_0_6
    · exact tenPoint_1_2_0_7
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact tenPoint_1_2_1_0
    · exact tenPoint_1_2_1_1
    · exact tenPoint_1_2_1_2
    · exact tenPoint_1_2_1_3
    · exact tenPoint_1_2_1_4
    · exact tenPoint_1_2_1_5
    · exact tenPoint_1_2_1_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact tenPoint_1_2_2_0
    · exact tenPoint_1_2_2_1
    · exact tenPoint_1_2_2_2
    · exact tenPoint_1_2_2_3
    · exact tenPoint_1_2_2_4
    · exact tenPoint_1_2_2_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_1_2_3_0
    · exact tenPoint_1_2_3_1
    · exact tenPoint_1_2_3_2
    · exact tenPoint_1_2_3_3
    · exact tenPoint_1_2_3_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_1_2_4_0
    · exact tenPoint_1_2_4_1
    · exact tenPoint_1_2_4_2
    · exact tenPoint_1_2_4_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_1_2_5_0
    · exact tenPoint_1_2_5_1
    · exact tenPoint_1_2_5_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_1_2_6_0
    · exact tenPoint_1_2_6_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_1_2_7_0

theorem tenPoint_1_3_0_0 :
    tenDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_0_1 :
    tenDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_0_2 :
    tenDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_0_3 :
    tenDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_0_4 :
    tenDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_0_5 :
    tenDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_0_6 :
    tenDefectList (1 : ℕ) (3 : ℕ) (0 : ℕ) (6 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_1_0 :
    tenDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_1_1 :
    tenDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_1_2 :
    tenDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_1_3 :
    tenDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_1_4 :
    tenDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_1_5 :
    tenDefectList (1 : ℕ) (3 : ℕ) (1 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_2_0 :
    tenDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_2_1 :
    tenDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_2_2 :
    tenDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_2_3 :
    tenDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_2_4 :
    tenDefectList (1 : ℕ) (3 : ℕ) (2 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_3_0 :
    tenDefectList (1 : ℕ) (3 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_3_1 :
    tenDefectList (1 : ℕ) (3 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_3_2 :
    tenDefectList (1 : ℕ) (3 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_3_3 :
    tenDefectList (1 : ℕ) (3 : ℕ) (3 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_4_0 :
    tenDefectList (1 : ℕ) (3 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_4_1 :
    tenDefectList (1 : ℕ) (3 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_4_2 :
    tenDefectList (1 : ℕ) (3 : ℕ) (4 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_5_0 :
    tenDefectList (1 : ℕ) (3 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_5_1 :
    tenDefectList (1 : ℕ) (3 : ℕ) (5 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_3_6_0 :
    tenDefectList (1 : ℕ) (3 : ℕ) (6 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_1_3 :
    ∀ c d : ℕ, c + d ≤ 6 → tenDefectList (1 : ℕ) (3 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 6 := by omega
  interval_cases c
  · have hd : d ≤ 6 := by omega
    interval_cases d
    · exact tenPoint_1_3_0_0
    · exact tenPoint_1_3_0_1
    · exact tenPoint_1_3_0_2
    · exact tenPoint_1_3_0_3
    · exact tenPoint_1_3_0_4
    · exact tenPoint_1_3_0_5
    · exact tenPoint_1_3_0_6
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact tenPoint_1_3_1_0
    · exact tenPoint_1_3_1_1
    · exact tenPoint_1_3_1_2
    · exact tenPoint_1_3_1_3
    · exact tenPoint_1_3_1_4
    · exact tenPoint_1_3_1_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_1_3_2_0
    · exact tenPoint_1_3_2_1
    · exact tenPoint_1_3_2_2
    · exact tenPoint_1_3_2_3
    · exact tenPoint_1_3_2_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_1_3_3_0
    · exact tenPoint_1_3_3_1
    · exact tenPoint_1_3_3_2
    · exact tenPoint_1_3_3_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_1_3_4_0
    · exact tenPoint_1_3_4_1
    · exact tenPoint_1_3_4_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_1_3_5_0
    · exact tenPoint_1_3_5_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_1_3_6_0

theorem tenPoint_1_4_0_0 :
    tenDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_0_1 :
    tenDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_0_2 :
    tenDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_0_3 :
    tenDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_0_4 :
    tenDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_0_5 :
    tenDefectList (1 : ℕ) (4 : ℕ) (0 : ℕ) (5 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_1_0 :
    tenDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_1_1 :
    tenDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_1_2 :
    tenDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_1_3 :
    tenDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_1_4 :
    tenDefectList (1 : ℕ) (4 : ℕ) (1 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_2_0 :
    tenDefectList (1 : ℕ) (4 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_2_1 :
    tenDefectList (1 : ℕ) (4 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_2_2 :
    tenDefectList (1 : ℕ) (4 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_2_3 :
    tenDefectList (1 : ℕ) (4 : ℕ) (2 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_3_0 :
    tenDefectList (1 : ℕ) (4 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_3_1 :
    tenDefectList (1 : ℕ) (4 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_3_2 :
    tenDefectList (1 : ℕ) (4 : ℕ) (3 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_4_0 :
    tenDefectList (1 : ℕ) (4 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_4_1 :
    tenDefectList (1 : ℕ) (4 : ℕ) (4 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_4_5_0 :
    tenDefectList (1 : ℕ) (4 : ℕ) (5 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_1_4 :
    ∀ c d : ℕ, c + d ≤ 5 → tenDefectList (1 : ℕ) (4 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 5 := by omega
  interval_cases c
  · have hd : d ≤ 5 := by omega
    interval_cases d
    · exact tenPoint_1_4_0_0
    · exact tenPoint_1_4_0_1
    · exact tenPoint_1_4_0_2
    · exact tenPoint_1_4_0_3
    · exact tenPoint_1_4_0_4
    · exact tenPoint_1_4_0_5
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_1_4_1_0
    · exact tenPoint_1_4_1_1
    · exact tenPoint_1_4_1_2
    · exact tenPoint_1_4_1_3
    · exact tenPoint_1_4_1_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_1_4_2_0
    · exact tenPoint_1_4_2_1
    · exact tenPoint_1_4_2_2
    · exact tenPoint_1_4_2_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_1_4_3_0
    · exact tenPoint_1_4_3_1
    · exact tenPoint_1_4_3_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_1_4_4_0
    · exact tenPoint_1_4_4_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_1_4_5_0

theorem tenPoint_1_5_0_0 :
    tenDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_0_1 :
    tenDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_0_2 :
    tenDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_0_3 :
    tenDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_0_4 :
    tenDefectList (1 : ℕ) (5 : ℕ) (0 : ℕ) (4 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_1_0 :
    tenDefectList (1 : ℕ) (5 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_1_1 :
    tenDefectList (1 : ℕ) (5 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_1_2 :
    tenDefectList (1 : ℕ) (5 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_1_3 :
    tenDefectList (1 : ℕ) (5 : ℕ) (1 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_2_0 :
    tenDefectList (1 : ℕ) (5 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_2_1 :
    tenDefectList (1 : ℕ) (5 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_2_2 :
    tenDefectList (1 : ℕ) (5 : ℕ) (2 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_3_0 :
    tenDefectList (1 : ℕ) (5 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_3_1 :
    tenDefectList (1 : ℕ) (5 : ℕ) (3 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_5_4_0 :
    tenDefectList (1 : ℕ) (5 : ℕ) (4 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_1_5 :
    ∀ c d : ℕ, c + d ≤ 4 → tenDefectList (1 : ℕ) (5 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 4 := by omega
  interval_cases c
  · have hd : d ≤ 4 := by omega
    interval_cases d
    · exact tenPoint_1_5_0_0
    · exact tenPoint_1_5_0_1
    · exact tenPoint_1_5_0_2
    · exact tenPoint_1_5_0_3
    · exact tenPoint_1_5_0_4
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_1_5_1_0
    · exact tenPoint_1_5_1_1
    · exact tenPoint_1_5_1_2
    · exact tenPoint_1_5_1_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_1_5_2_0
    · exact tenPoint_1_5_2_1
    · exact tenPoint_1_5_2_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_1_5_3_0
    · exact tenPoint_1_5_3_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_1_5_4_0

theorem tenPoint_1_6_0_0 :
    tenDefectList (1 : ℕ) (6 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_6_0_1 :
    tenDefectList (1 : ℕ) (6 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_6_0_2 :
    tenDefectList (1 : ℕ) (6 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_6_0_3 :
    tenDefectList (1 : ℕ) (6 : ℕ) (0 : ℕ) (3 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_6_1_0 :
    tenDefectList (1 : ℕ) (6 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_6_1_1 :
    tenDefectList (1 : ℕ) (6 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_6_1_2 :
    tenDefectList (1 : ℕ) (6 : ℕ) (1 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_6_2_0 :
    tenDefectList (1 : ℕ) (6 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_6_2_1 :
    tenDefectList (1 : ℕ) (6 : ℕ) (2 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_6_3_0 :
    tenDefectList (1 : ℕ) (6 : ℕ) (3 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_1_6 :
    ∀ c d : ℕ, c + d ≤ 3 → tenDefectList (1 : ℕ) (6 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 3 := by omega
  interval_cases c
  · have hd : d ≤ 3 := by omega
    interval_cases d
    · exact tenPoint_1_6_0_0
    · exact tenPoint_1_6_0_1
    · exact tenPoint_1_6_0_2
    · exact tenPoint_1_6_0_3
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_1_6_1_0
    · exact tenPoint_1_6_1_1
    · exact tenPoint_1_6_1_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_1_6_2_0
    · exact tenPoint_1_6_2_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_1_6_3_0

theorem tenPoint_1_7_0_0 :
    tenDefectList (1 : ℕ) (7 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_7_0_1 :
    tenDefectList (1 : ℕ) (7 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_7_0_2 :
    tenDefectList (1 : ℕ) (7 : ℕ) (0 : ℕ) (2 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_7_1_0 :
    tenDefectList (1 : ℕ) (7 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_7_1_1 :
    tenDefectList (1 : ℕ) (7 : ℕ) (1 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_7_2_0 :
    tenDefectList (1 : ℕ) (7 : ℕ) (2 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_1_7 :
    ∀ c d : ℕ, c + d ≤ 2 → tenDefectList (1 : ℕ) (7 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 2 := by omega
  interval_cases c
  · have hd : d ≤ 2 := by omega
    interval_cases d
    · exact tenPoint_1_7_0_0
    · exact tenPoint_1_7_0_1
    · exact tenPoint_1_7_0_2
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_1_7_1_0
    · exact tenPoint_1_7_1_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_1_7_2_0

theorem tenPoint_1_8_0_0 :
    tenDefectList (1 : ℕ) (8 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_8_0_1 :
    tenDefectList (1 : ℕ) (8 : ℕ) (0 : ℕ) (1 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenPoint_1_8_1_0 :
    tenDefectList (1 : ℕ) (8 : ℕ) (1 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_1_8 :
    ∀ c d : ℕ, c + d ≤ 1 → tenDefectList (1 : ℕ) (8 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 1 := by omega
  interval_cases c
  · have hd : d ≤ 1 := by omega
    interval_cases d
    · exact tenPoint_1_8_0_0
    · exact tenPoint_1_8_0_1
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_1_8_1_0

theorem tenPoint_1_9_0_0 :
    tenDefectList (1 : ℕ) (9 : ℕ) (0 : ℕ) (0 : ℕ) 1 = 0 := by
  decide +kernel

theorem tenSlice_1_9 :
    ∀ c d : ℕ, c + d ≤ 0 → tenDefectList (1 : ℕ) (9 : ℕ) c d 1 = 0 := by
  intro c d h
  have hc : c ≤ 0 := by omega
  interval_cases c
  · have hd : d ≤ 0 := by omega
    interval_cases d
    · exact tenPoint_1_9_0_0

end DepolarizingThreshold
