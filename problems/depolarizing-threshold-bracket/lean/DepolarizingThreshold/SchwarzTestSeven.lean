import DepolarizingThreshold.SecondLevelSevenZero1
import DepolarizingThreshold.SecondLevelSevenZero2
import DepolarizingThreshold.SecondLevelSevenZero3
import DepolarizingThreshold.SecondLevelSevenZero4
import DepolarizingThreshold.SecondLevelSevenZero5
import DepolarizingThreshold.SecondLevelSevenZero6
import DepolarizingThreshold.SecondLevelSevenZero7
import DepolarizingThreshold.SecondLevelSevenZero8
import DepolarizingThreshold.SecondLevelSevenZero9
import DepolarizingThreshold.SecondLevelSevenZero10
import DepolarizingThreshold.SecondLevelSevenZero11
import DepolarizingThreshold.SecondLevelSevenZero12
import DepolarizingThreshold.SecondLevelSevenZero13
import DepolarizingThreshold.SecondLevelSevenZero14
import DepolarizingThreshold.SecondLevelSevenZero15
import DepolarizingThreshold.SecondLevelSevenZero16
import DepolarizingThreshold.SecondLevelSevenZero17
import DepolarizingThreshold.SecondLevelSevenZero18
import DepolarizingThreshold.SecondLevelSevenZero19
import DepolarizingThreshold.SecondLevelSevenZero20
import DepolarizingThreshold.SecondLevelSevenZero21
import DepolarizingThreshold.SecondLevelSevenZero22
import DepolarizingThreshold.SecondLevelSevenZero23
import DepolarizingThreshold.SecondLevelSevenZero24
import DepolarizingThreshold.SecondLevelSevenZero25
import DepolarizingThreshold.SecondLevelSevenZero26
import DepolarizingThreshold.SecondLevelSevenZero27
import DepolarizingThreshold.SecondLevelSevenZero28
import DepolarizingThreshold.SecondLevelSevenZero29
import DepolarizingThreshold.SecondLevelSevenZero30
import DepolarizingThreshold.SecondLevelSevenZero31
import DepolarizingThreshold.SecondLevelSevenZero32
import DepolarizingThreshold.SecondLevelSevenZero33
import DepolarizingThreshold.SecondLevelSevenRows1
import DepolarizingThreshold.SecondLevelSevenRows2
import DepolarizingThreshold.SecondLevelSevenRows3
import DepolarizingThreshold.SecondLevelSevenRows4
import DepolarizingThreshold.SecondLevelSevenRows5
import DepolarizingThreshold.SecondLevelSevenRows6
import DepolarizingThreshold.SecondLevelSevenRows7
import DepolarizingThreshold.SecondLevelSevenRows8
import DepolarizingThreshold.SecondLevelSevenRows9
import DepolarizingThreshold.SecondLevelBaseLaw
import DepolarizingThreshold.SchwarzTestSix
import Mathlib.Tactic.IntervalCases

/-! The Schwarz test of 7 uses of `D_{47/200}`.

The key weights of the table are those of base 8, the blocks of the key ranges pass their
checks, their weighted tables agree with the search tree on every key below `8 ^ 16`, and the
identity holds at the nondecreasing label lists of length 7; the second-level law in base 8
gives the test (`schwarzTest_seven`). By the monotonicity of the test in the noise on `[0, 3/4]`
and in the number of uses, the test holds on `m ≤ 7` uses for every noise in
`[47/200, 3/4]` (`schwarzTest_of_seven`), and the Schwarz threshold on 7 uses is at most
`47/200` (`schwarzThreshold_seven_le`).
-/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The table of key weights is the key weight in base 8 on the labels; evaluated on the
fourteen labels. -/
theorem weightEight_eq : ∀ l : Fin 14, weightEight l = baseWeight 8 l := by
  decide

theorem weightEight_le : ∀ l : Fin 14, weightEight l ≤ 35734127902720 := by
  decide

/-- The blocks of the 7 uses. -/
def sevenBlocks : List SixBlock :=
  sevenGroup1 ++ sevenGroup2 ++ sevenGroup3 ++ sevenGroup4 ++ sevenGroup5 ++ sevenGroup6 ++
  sevenGroup7 ++ sevenGroup8 ++ sevenGroup9 ++ sevenGroup10 ++ sevenGroup11 ++ sevenGroup12 ++
  sevenGroup13 ++ sevenGroup14

theorem sevenBlocks_ok :
    ∀ B ∈ sevenBlocks, blockOkW weightEight 7 sevenDenP sevenDenB B = true := by
  have h : sevenBlocks.all (blockOkW weightEight 7 sevenDenP sevenDenB) = true := by
    simp only [sevenBlocks, List.all_append, sevenGroup1_ok, sevenGroup2_ok, sevenGroup3_ok,
      sevenGroup4_ok, sevenGroup5_ok, sevenGroup6_ok, sevenGroup7_ok, sevenGroup8_ok,
      sevenGroup9_ok, sevenGroup10_ok, sevenGroup11_ok, sevenGroup12_ok, sevenGroup13_ok,
      sevenGroup14_ok, Bool.and_self]
  exact List.all_eq_true.mp h

theorem sevenGroup1_P (k : ℕ) : sumKey k (contribP sevenGroup1) =
    if 0 ≤ k ∧ k < 13194139533312 then sevenTree.findP k else 0 :=
  contribP_of_zeroCheckB sevenTree_ok sevenGroup1_zeroP k

theorem sevenGroup2_P (k : ℕ) : sumKey k (contribP sevenGroup2) =
    if 13194139533312 ≤ k ∧ k < 17592186044416 then sevenTree.findP k else 0 := by
  refine contribP_of_ranges sevenGroup2_rangeP ?_ k
  have h0 := sumKey_of_rangeCheckP sevenTree_ok sevenGroup2_zeroP0
  have h1 := range_append h0
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup2_zeroP1)
  exact h1

theorem sevenGroup3_P (k : ℕ) : sumKey k (contribP sevenGroup3) =
    if 17592186044416 ≤ k ∧ k < 21990232555520 then sevenTree.findP k else 0 := by
  refine contribP_of_ranges sevenGroup3_rangeP ?_ k
  have h0 := sumKey_of_rangeCheckP sevenTree_ok sevenGroup3_zeroP0
  have h1 := range_append h0
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup3_zeroP1)
  have h2 := range_append h1
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup3_zeroP2)
  have h3 := range_append h2
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup3_zeroP3)
  exact h3

theorem sevenGroup4_P (k : ℕ) : sumKey k (contribP sevenGroup4) =
    if 21990232555520 ≤ k ∧ k < 26388279066624 then sevenTree.findP k else 0 := by
  refine contribP_of_ranges sevenGroup4_rangeP ?_ k
  have h0 := sumKey_of_rangeCheckP sevenTree_ok sevenGroup4_zeroP0
  have h1 := range_append h0
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup4_zeroP1)
  have h2 := range_append h1
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup4_zeroP2)
  have h3 := range_append h2
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup4_zeroP3)
  have h4 := range_append h3
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup4_zeroP4)
  have h5 := range_append h4
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup4_zeroP5)
  exact h5

theorem sevenGroup5_P (k : ℕ) : sumKey k (contribP sevenGroup5) =
    if 26388279066624 ≤ k ∧ k < 30786325577728 then sevenTree.findP k else 0 := by
  refine contribP_of_ranges sevenGroup5_rangeP ?_ k
  have h0 := sumKey_of_rangeCheckP sevenTree_ok sevenGroup5_zeroP0
  have h1 := range_append h0
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup5_zeroP1)
  have h2 := range_append h1
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup5_zeroP2)
  have h3 := range_append h2
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup5_zeroP3)
  have h4 := range_append h3
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup5_zeroP4)
  have h5 := range_append h4
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup5_zeroP5)
  exact h5

theorem sevenGroup6_P (k : ℕ) : sumKey k (contribP sevenGroup6) =
    if 30786325577728 ≤ k ∧ k < 35184372088832 then sevenTree.findP k else 0 := by
  refine contribP_of_ranges sevenGroup6_rangeP ?_ k
  have h0 := sumKey_of_rangeCheckP sevenTree_ok sevenGroup6_zeroP0
  have h1 := range_append h0
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup6_zeroP1)
  have h2 := range_append h1
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup6_zeroP2)
  have h3 := range_append h2
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup6_zeroP3)
  exact h3

theorem sevenGroup7_P (k : ℕ) : sumKey k (contribP sevenGroup7) =
    if 35184372088832 ≤ k ∧ k < 48378511622144 then sevenTree.findP k else 0 :=
  contribP_of_zeroCheckB sevenTree_ok sevenGroup7_zeroP k

theorem sevenGroup8_P (k : ℕ) : sumKey k (contribP sevenGroup8) =
    if 48378511622144 ≤ k ∧ k < 52776558133248 then sevenTree.findP k else 0 :=
  contribP_of_zeroCheckB sevenTree_ok sevenGroup8_zeroP k

theorem sevenGroup9_P (k : ℕ) : sumKey k (contribP sevenGroup9) =
    if 52776558133248 ≤ k ∧ k < 57174604644352 then sevenTree.findP k else 0 := by
  refine contribP_of_ranges sevenGroup9_rangeP ?_ k
  have h0 := sumKey_of_rangeCheckP sevenTree_ok sevenGroup9_zeroP0
  have h1 := range_append h0
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup9_zeroP1)
  exact h1

theorem sevenGroup10_P (k : ℕ) : sumKey k (contribP sevenGroup10) =
    if 57174604644352 ≤ k ∧ k < 61572651155456 then sevenTree.findP k else 0 := by
  refine contribP_of_ranges sevenGroup10_rangeP ?_ k
  have h0 := sumKey_of_rangeCheckP sevenTree_ok sevenGroup10_zeroP0
  have h1 := range_append h0
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup10_zeroP1)
  exact h1

theorem sevenGroup11_P (k : ℕ) : sumKey k (contribP sevenGroup11) =
    if 61572651155456 ≤ k ∧ k < 70368744177664 then sevenTree.findP k else 0 := by
  refine contribP_of_ranges sevenGroup11_rangeP ?_ k
  have h0 := sumKey_of_rangeCheckP sevenTree_ok sevenGroup11_zeroP0
  have h1 := range_append h0
    (sumKey_of_rangeCheckP sevenTree_ok sevenGroup11_zeroP1)
  exact h1

theorem sevenGroup12_P (k : ℕ) : sumKey k (contribP sevenGroup12) =
    if 70368744177664 ≤ k ∧ k < 87960930222080 then sevenTree.findP k else 0 :=
  contribP_of_zeroCheckB sevenTree_ok sevenGroup12_zeroP k

theorem sevenGroup13_P (k : ℕ) : sumKey k (contribP sevenGroup13) =
    if 87960930222080 ≤ k ∧ k < 114349209288704 then sevenTree.findP k else 0 :=
  contribP_of_zeroCheckB sevenTree_ok sevenGroup13_zeroP k

theorem sevenGroup14_P (k : ℕ) : sumKey k (contribP sevenGroup14) =
    if 114349209288704 ≤ k ∧ k < 281474976710656 then sevenTree.findP k else 0 :=
  contribP_of_zeroCheckB sevenTree_ok sevenGroup14_zeroP k

theorem sevenBlocks_P (k : ℕ) (hk : k < 281474976710656) :
    sumKey k (contribP sevenBlocks) = sevenTree.findP k := by
  have h1 := sevenGroup1_P
  have h2 := contribP_append (by norm_num) (by norm_num) h1 sevenGroup2_P
  have h3 := contribP_append (by norm_num) (by norm_num) h2 sevenGroup3_P
  have h4 := contribP_append (by norm_num) (by norm_num) h3 sevenGroup4_P
  have h5 := contribP_append (by norm_num) (by norm_num) h4 sevenGroup5_P
  have h6 := contribP_append (by norm_num) (by norm_num) h5 sevenGroup6_P
  have h7 := contribP_append (by norm_num) (by norm_num) h6 sevenGroup7_P
  have h8 := contribP_append (by norm_num) (by norm_num) h7 sevenGroup8_P
  have h9 := contribP_append (by norm_num) (by norm_num) h8 sevenGroup9_P
  have h10 := contribP_append (by norm_num) (by norm_num) h9 sevenGroup10_P
  have h11 := contribP_append (by norm_num) (by norm_num) h10 sevenGroup11_P
  have h12 := contribP_append (by norm_num) (by norm_num) h11 sevenGroup12_P
  have h13 := contribP_append (by norm_num) (by norm_num) h12 sevenGroup13_P
  have h14 := contribP_append (by norm_num) (by norm_num) h13 sevenGroup14_P
  have h := h14 k
  rw [if_pos ⟨Nat.zero_le k, hk⟩] at h
  exact h

theorem sevenGroup1_B (k : ℕ) : sumKey k (contribB sevenGroup1) =
    if 0 ≤ k ∧ k < 13194139533312 then sevenTree.findB k else 0 :=
  contribB_of_zeroCheckB sevenTree_ok sevenGroup1_zeroB k

theorem sevenGroup2_B (k : ℕ) : sumKey k (contribB sevenGroup2) =
    if 13194139533312 ≤ k ∧ k < 17592186044416 then sevenTree.findB k else 0 := by
  refine contribB_of_ranges sevenGroup2_rangeB ?_ k
  have h0 := sumKey_of_rangeCheckB sevenTree_ok sevenGroup2_zeroB0
  have h1 := range_append h0
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup2_zeroB1)
  exact h1

theorem sevenGroup3_B (k : ℕ) : sumKey k (contribB sevenGroup3) =
    if 17592186044416 ≤ k ∧ k < 21990232555520 then sevenTree.findB k else 0 := by
  refine contribB_of_ranges sevenGroup3_rangeB ?_ k
  have h0 := sumKey_of_rangeCheckB sevenTree_ok sevenGroup3_zeroB0
  have h1 := range_append h0
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup3_zeroB1)
  have h2 := range_append h1
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup3_zeroB2)
  have h3 := range_append h2
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup3_zeroB3)
  exact h3

theorem sevenGroup4_B (k : ℕ) : sumKey k (contribB sevenGroup4) =
    if 21990232555520 ≤ k ∧ k < 26388279066624 then sevenTree.findB k else 0 := by
  refine contribB_of_ranges sevenGroup4_rangeB ?_ k
  have h0 := sumKey_of_rangeCheckB sevenTree_ok sevenGroup4_zeroB0
  have h1 := range_append h0
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup4_zeroB1)
  have h2 := range_append h1
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup4_zeroB2)
  have h3 := range_append h2
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup4_zeroB3)
  have h4 := range_append h3
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup4_zeroB4)
  have h5 := range_append h4
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup4_zeroB5)
  exact h5

theorem sevenGroup5_B (k : ℕ) : sumKey k (contribB sevenGroup5) =
    if 26388279066624 ≤ k ∧ k < 30786325577728 then sevenTree.findB k else 0 := by
  refine contribB_of_ranges sevenGroup5_rangeB ?_ k
  have h0 := sumKey_of_rangeCheckB sevenTree_ok sevenGroup5_zeroB0
  have h1 := range_append h0
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup5_zeroB1)
  have h2 := range_append h1
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup5_zeroB2)
  have h3 := range_append h2
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup5_zeroB3)
  have h4 := range_append h3
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup5_zeroB4)
  have h5 := range_append h4
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup5_zeroB5)
  exact h5

theorem sevenGroup6_B (k : ℕ) : sumKey k (contribB sevenGroup6) =
    if 30786325577728 ≤ k ∧ k < 35184372088832 then sevenTree.findB k else 0 := by
  refine contribB_of_ranges sevenGroup6_rangeB ?_ k
  have h0 := sumKey_of_rangeCheckB sevenTree_ok sevenGroup6_zeroB0
  have h1 := range_append h0
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup6_zeroB1)
  have h2 := range_append h1
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup6_zeroB2)
  have h3 := range_append h2
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup6_zeroB3)
  exact h3

theorem sevenGroup7_B (k : ℕ) : sumKey k (contribB sevenGroup7) =
    if 35184372088832 ≤ k ∧ k < 48378511622144 then sevenTree.findB k else 0 :=
  contribB_of_zeroCheckB sevenTree_ok sevenGroup7_zeroB k

theorem sevenGroup8_B (k : ℕ) : sumKey k (contribB sevenGroup8) =
    if 48378511622144 ≤ k ∧ k < 52776558133248 then sevenTree.findB k else 0 :=
  contribB_of_zeroCheckB sevenTree_ok sevenGroup8_zeroB k

theorem sevenGroup9_B (k : ℕ) : sumKey k (contribB sevenGroup9) =
    if 52776558133248 ≤ k ∧ k < 57174604644352 then sevenTree.findB k else 0 := by
  refine contribB_of_ranges sevenGroup9_rangeB ?_ k
  have h0 := sumKey_of_rangeCheckB sevenTree_ok sevenGroup9_zeroB0
  have h1 := range_append h0
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup9_zeroB1)
  exact h1

theorem sevenGroup10_B (k : ℕ) : sumKey k (contribB sevenGroup10) =
    if 57174604644352 ≤ k ∧ k < 61572651155456 then sevenTree.findB k else 0 := by
  refine contribB_of_ranges sevenGroup10_rangeB ?_ k
  have h0 := sumKey_of_rangeCheckB sevenTree_ok sevenGroup10_zeroB0
  have h1 := range_append h0
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup10_zeroB1)
  exact h1

theorem sevenGroup11_B (k : ℕ) : sumKey k (contribB sevenGroup11) =
    if 61572651155456 ≤ k ∧ k < 70368744177664 then sevenTree.findB k else 0 := by
  refine contribB_of_ranges sevenGroup11_rangeB ?_ k
  have h0 := sumKey_of_rangeCheckB sevenTree_ok sevenGroup11_zeroB0
  have h1 := range_append h0
    (sumKey_of_rangeCheckB sevenTree_ok sevenGroup11_zeroB1)
  exact h1

theorem sevenGroup12_B (k : ℕ) : sumKey k (contribB sevenGroup12) =
    if 70368744177664 ≤ k ∧ k < 87960930222080 then sevenTree.findB k else 0 :=
  contribB_of_zeroCheckB sevenTree_ok sevenGroup12_zeroB k

theorem sevenGroup13_B (k : ℕ) : sumKey k (contribB sevenGroup13) =
    if 87960930222080 ≤ k ∧ k < 114349209288704 then sevenTree.findB k else 0 :=
  contribB_of_zeroCheckB sevenTree_ok sevenGroup13_zeroB k

theorem sevenGroup14_B (k : ℕ) : sumKey k (contribB sevenGroup14) =
    if 114349209288704 ≤ k ∧ k < 281474976710656 then sevenTree.findB k else 0 :=
  contribB_of_zeroCheckB sevenTree_ok sevenGroup14_zeroB k

theorem sevenBlocks_B (k : ℕ) (hk : k < 281474976710656) :
    sumKey k (contribB sevenBlocks) = sevenTree.findB k := by
  have h1 := sevenGroup1_B
  have h2 := contribB_append (by norm_num) (by norm_num) h1 sevenGroup2_B
  have h3 := contribB_append (by norm_num) (by norm_num) h2 sevenGroup3_B
  have h4 := contribB_append (by norm_num) (by norm_num) h3 sevenGroup4_B
  have h5 := contribB_append (by norm_num) (by norm_num) h4 sevenGroup5_B
  have h6 := contribB_append (by norm_num) (by norm_num) h5 sevenGroup6_B
  have h7 := contribB_append (by norm_num) (by norm_num) h6 sevenGroup7_B
  have h8 := contribB_append (by norm_num) (by norm_num) h7 sevenGroup8_B
  have h9 := contribB_append (by norm_num) (by norm_num) h8 sevenGroup9_B
  have h10 := contribB_append (by norm_num) (by norm_num) h9 sevenGroup10_B
  have h11 := contribB_append (by norm_num) (by norm_num) h10 sevenGroup11_B
  have h12 := contribB_append (by norm_num) (by norm_num) h11 sevenGroup12_B
  have h13 := contribB_append (by norm_num) (by norm_num) h12 sevenGroup13_B
  have h14 := contribB_append (by norm_num) (by norm_num) h13 sevenGroup14_B
  have h := h14 k
  rw [if_pos ⟨Nat.zero_le k, hk⟩] at h
  exact h

theorem sevenRows :
    (monoLists 7 0).all (rowOkW weightEight 8 sevenDenP sevenDenB sevenTree) = true := by
  apply monoLists_all_of_first_succ
  intro a ha
  interval_cases a
  · refine monoLists_all_of_next 5 0 [0] _ fun c1 hc1 hc1' => ?_
    interval_cases c1
    · refine monoLists_all_of_next 4 0 [0, 0] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows0_0_0
      · exact sevenRows0_0_1
      · exact sevenRows0_0_2
      · refine monoLists_all_of_next 3 3 [0, 0, 3] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · exact sevenRows0_0_3_3
        · exact sevenRows0_0_3_4
        · exact sevenRows0_0_3_5
        · exact sevenRows0_0_3_6
        · exact sevenRows0_0_3_7
        · exact sevenRows0_0_3_8
        · exact sevenRows0_0_3_9
        · exact sevenRows0_0_3_10
        · exact sevenRows0_0_3_11
        · exact sevenRows0_0_3_12
        · exact sevenRows0_0_3_13
      · exact sevenRows0_0_4
      · exact sevenRows0_0_5
      · exact sevenRows0_0_6
      · exact sevenRows0_0_7
      · exact sevenRows0_0_8
      · exact sevenRows0_0_9
      · exact sevenRows0_0_10
      · exact sevenRows0_0_11
      · exact sevenRows0_0_12
      · exact sevenRows0_0_13
    · refine monoLists_all_of_next 4 1 [0, 1] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows0_1_1
      · exact sevenRows0_1_2
      · exact sevenRows0_1_3
      · exact sevenRows0_1_4
      · exact sevenRows0_1_5
      · exact sevenRows0_1_6
      · exact sevenRows0_1_7
      · exact sevenRows0_1_8
      · exact sevenRows0_1_9
      · exact sevenRows0_1_10
      · exact sevenRows0_1_11
      · exact sevenRows0_1_12
      · exact sevenRows0_1_13
    · refine monoLists_all_of_next 4 2 [0, 2] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows0_2_2
      · exact sevenRows0_2_3
      · exact sevenRows0_2_4
      · exact sevenRows0_2_5
      · exact sevenRows0_2_6
      · exact sevenRows0_2_7
      · exact sevenRows0_2_8
      · exact sevenRows0_2_9
      · exact sevenRows0_2_10
      · exact sevenRows0_2_11
      · exact sevenRows0_2_12
      · exact sevenRows0_2_13
    · refine monoLists_all_of_next 4 3 [0, 3] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · refine monoLists_all_of_next 3 3 [0, 3, 3] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · exact sevenRows0_3_3_3
        · exact sevenRows0_3_3_4
        · exact sevenRows0_3_3_5
        · exact sevenRows0_3_3_6
        · exact sevenRows0_3_3_7
        · exact sevenRows0_3_3_8
        · exact sevenRows0_3_3_9
        · exact sevenRows0_3_3_10
        · exact sevenRows0_3_3_11
        · exact sevenRows0_3_3_12
        · exact sevenRows0_3_3_13
      · exact sevenRows0_3_4
      · exact sevenRows0_3_5
      · exact sevenRows0_3_6
      · exact sevenRows0_3_7
      · exact sevenRows0_3_8
      · exact sevenRows0_3_9
      · exact sevenRows0_3_10
      · exact sevenRows0_3_11
      · exact sevenRows0_3_12
      · exact sevenRows0_3_13
    · exact sevenRows0_4
    · exact sevenRows0_5
    · exact sevenRows0_6
    · exact sevenRows0_7
    · exact sevenRows0_8
    · exact sevenRows0_9
    · exact sevenRows0_10
    · exact sevenRows0_11
    · exact sevenRows0_12
    · exact sevenRows0_13
  · refine monoLists_all_of_next 5 1 [1] _ fun c1 hc1 hc1' => ?_
    interval_cases c1
    · refine monoLists_all_of_next 4 1 [1, 1] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows1_1_1
      · exact sevenRows1_1_2
      · refine monoLists_all_of_next 3 3 [1, 1, 3] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · exact sevenRows1_1_3_3
        · exact sevenRows1_1_3_4
        · exact sevenRows1_1_3_5
        · exact sevenRows1_1_3_6
        · exact sevenRows1_1_3_7
        · exact sevenRows1_1_3_8
        · exact sevenRows1_1_3_9
        · exact sevenRows1_1_3_10
        · exact sevenRows1_1_3_11
        · exact sevenRows1_1_3_12
        · exact sevenRows1_1_3_13
      · exact sevenRows1_1_4
      · exact sevenRows1_1_5
      · exact sevenRows1_1_6
      · exact sevenRows1_1_7
      · exact sevenRows1_1_8
      · exact sevenRows1_1_9
      · exact sevenRows1_1_10
      · exact sevenRows1_1_11
      · exact sevenRows1_1_12
      · exact sevenRows1_1_13
    · refine monoLists_all_of_next 4 2 [1, 2] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows1_2_2
      · exact sevenRows1_2_3
      · exact sevenRows1_2_4
      · exact sevenRows1_2_5
      · exact sevenRows1_2_6
      · exact sevenRows1_2_7
      · exact sevenRows1_2_8
      · exact sevenRows1_2_9
      · exact sevenRows1_2_10
      · exact sevenRows1_2_11
      · exact sevenRows1_2_12
      · exact sevenRows1_2_13
    · refine monoLists_all_of_next 4 3 [1, 3] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · refine monoLists_all_of_next 3 3 [1, 3, 3] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · exact sevenRows1_3_3_3
        · exact sevenRows1_3_3_4
        · exact sevenRows1_3_3_5
        · exact sevenRows1_3_3_6
        · exact sevenRows1_3_3_7
        · exact sevenRows1_3_3_8
        · exact sevenRows1_3_3_9
        · exact sevenRows1_3_3_10
        · exact sevenRows1_3_3_11
        · exact sevenRows1_3_3_12
        · exact sevenRows1_3_3_13
      · exact sevenRows1_3_4
      · exact sevenRows1_3_5
      · exact sevenRows1_3_6
      · exact sevenRows1_3_7
      · exact sevenRows1_3_8
      · exact sevenRows1_3_9
      · exact sevenRows1_3_10
      · exact sevenRows1_3_11
      · exact sevenRows1_3_12
      · exact sevenRows1_3_13
    · exact sevenRows1_4
    · exact sevenRows1_5
    · exact sevenRows1_6
    · exact sevenRows1_7
    · exact sevenRows1_8
    · exact sevenRows1_9
    · exact sevenRows1_10
    · exact sevenRows1_11
    · exact sevenRows1_12
    · exact sevenRows1_13
  · refine monoLists_all_of_next 5 2 [2] _ fun c1 hc1 hc1' => ?_
    interval_cases c1
    · refine monoLists_all_of_next 4 2 [2, 2] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows2_2_2
      · refine monoLists_all_of_next 3 3 [2, 2, 3] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · exact sevenRows2_2_3_3
        · exact sevenRows2_2_3_4
        · exact sevenRows2_2_3_5
        · exact sevenRows2_2_3_6
        · exact sevenRows2_2_3_7
        · exact sevenRows2_2_3_8
        · exact sevenRows2_2_3_9
        · exact sevenRows2_2_3_10
        · exact sevenRows2_2_3_11
        · exact sevenRows2_2_3_12
        · exact sevenRows2_2_3_13
      · exact sevenRows2_2_4
      · exact sevenRows2_2_5
      · exact sevenRows2_2_6
      · exact sevenRows2_2_7
      · exact sevenRows2_2_8
      · exact sevenRows2_2_9
      · exact sevenRows2_2_10
      · exact sevenRows2_2_11
      · exact sevenRows2_2_12
      · exact sevenRows2_2_13
    · refine monoLists_all_of_next 4 3 [2, 3] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · refine monoLists_all_of_next 3 3 [2, 3, 3] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · exact sevenRows2_3_3_3
        · exact sevenRows2_3_3_4
        · exact sevenRows2_3_3_5
        · exact sevenRows2_3_3_6
        · exact sevenRows2_3_3_7
        · exact sevenRows2_3_3_8
        · exact sevenRows2_3_3_9
        · exact sevenRows2_3_3_10
        · exact sevenRows2_3_3_11
        · exact sevenRows2_3_3_12
        · exact sevenRows2_3_3_13
      · exact sevenRows2_3_4
      · exact sevenRows2_3_5
      · exact sevenRows2_3_6
      · exact sevenRows2_3_7
      · exact sevenRows2_3_8
      · exact sevenRows2_3_9
      · exact sevenRows2_3_10
      · exact sevenRows2_3_11
      · exact sevenRows2_3_12
      · exact sevenRows2_3_13
    · exact sevenRows2_4
    · exact sevenRows2_5
    · exact sevenRows2_6
    · exact sevenRows2_7
    · exact sevenRows2_8
    · exact sevenRows2_9
    · exact sevenRows2_10
    · exact sevenRows2_11
    · exact sevenRows2_12
    · exact sevenRows2_13
  · refine monoLists_all_of_next 5 3 [3] _ fun c1 hc1 hc1' => ?_
    interval_cases c1
    · refine monoLists_all_of_next 4 3 [3, 3] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · refine monoLists_all_of_next 3 3 [3, 3, 3] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · refine monoLists_all_of_next 2 3 [3, 3, 3, 3] _ fun c4 hc4 hc4' => ?_
          interval_cases c4
          · refine monoLists_all_of_next 1 3 [3, 3, 3, 3, 3] _ fun c5 hc5 hc5' => ?_
            interval_cases c5
            · refine monoLists_all_of_next 0 3 [3, 3, 3, 3, 3, 3] _ fun c6 hc6 hc6' => ?_
              interval_cases c6
              · exact sevenRows3_3_3_3_3_3_3
              · exact sevenRows3_3_3_3_3_3_4
              · exact sevenRows3_3_3_3_3_3_5
              · exact sevenRows3_3_3_3_3_3_6
              · exact sevenRows3_3_3_3_3_3_7
              · exact sevenRows3_3_3_3_3_3_8
              · exact sevenRows3_3_3_3_3_3_9
              · exact sevenRows3_3_3_3_3_3_10
              · exact sevenRows3_3_3_3_3_3_11
              · exact sevenRows3_3_3_3_3_3_12
              · exact sevenRows3_3_3_3_3_3_13
            · exact sevenRows3_3_3_3_3_4
            · exact sevenRows3_3_3_3_3_5
            · exact sevenRows3_3_3_3_3_6
            · exact sevenRows3_3_3_3_3_7
            · exact sevenRows3_3_3_3_3_8
            · exact sevenRows3_3_3_3_3_9
            · exact sevenRows3_3_3_3_3_10
            · exact sevenRows3_3_3_3_3_11
            · exact sevenRows3_3_3_3_3_12
            · exact sevenRows3_3_3_3_3_13
          · exact sevenRows3_3_3_3_4
          · exact sevenRows3_3_3_3_5
          · exact sevenRows3_3_3_3_6
          · exact sevenRows3_3_3_3_7
          · exact sevenRows3_3_3_3_8
          · exact sevenRows3_3_3_3_9
          · exact sevenRows3_3_3_3_10
          · exact sevenRows3_3_3_3_11
          · refine monoLists_all_of_next 1 12 [3, 3, 3, 3, 12] _ fun c5 hc5 hc5' => ?_
            interval_cases c5
            · exact sevenRows3_3_3_3_12_12
            · exact sevenRows3_3_3_3_12_13
          · exact sevenRows3_3_3_3_13
        · exact sevenRows3_3_3_4
        · exact sevenRows3_3_3_5
        · exact sevenRows3_3_3_6
        · exact sevenRows3_3_3_7
        · refine monoLists_all_of_next 2 8 [3, 3, 3, 8] _ fun c4 hc4 hc4' => ?_
          interval_cases c4
          · exact sevenRows3_3_3_8_8
          · exact sevenRows3_3_3_8_9
          · exact sevenRows3_3_3_8_10
          · exact sevenRows3_3_3_8_11
          · exact sevenRows3_3_3_8_12
          · exact sevenRows3_3_3_8_13
        · exact sevenRows3_3_3_9
        · exact sevenRows3_3_3_10
        · exact sevenRows3_3_3_11
        · refine monoLists_all_of_next 2 12 [3, 3, 3, 12] _ fun c4 hc4 hc4' => ?_
          interval_cases c4
          · refine monoLists_all_of_next 1 12 [3, 3, 3, 12, 12] _ fun c5 hc5 hc5' => ?_
            interval_cases c5
            · exact sevenRows3_3_3_12_12_12
            · exact sevenRows3_3_3_12_12_13
          · exact sevenRows3_3_3_12_13
        · exact sevenRows3_3_3_13
      · exact sevenRows3_3_4
      · exact sevenRows3_3_5
      · exact sevenRows3_3_6
      · exact sevenRows3_3_7
      · refine monoLists_all_of_next 3 8 [3, 3, 8] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · exact sevenRows3_3_8_8
        · exact sevenRows3_3_8_9
        · exact sevenRows3_3_8_10
        · exact sevenRows3_3_8_11
        · exact sevenRows3_3_8_12
        · exact sevenRows3_3_8_13
      · refine monoLists_all_of_next 3 9 [3, 3, 9] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · exact sevenRows3_3_9_9
        · exact sevenRows3_3_9_10
        · exact sevenRows3_3_9_11
        · exact sevenRows3_3_9_12
        · exact sevenRows3_3_9_13
      · exact sevenRows3_3_10
      · exact sevenRows3_3_11
      · refine monoLists_all_of_next 3 12 [3, 3, 12] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · refine monoLists_all_of_next 2 12 [3, 3, 12, 12] _ fun c4 hc4 hc4' => ?_
          interval_cases c4
          · refine monoLists_all_of_next 1 12 [3, 3, 12, 12, 12] _ fun c5 hc5 hc5' => ?_
            interval_cases c5
            · exact sevenRows3_3_12_12_12_12
            · exact sevenRows3_3_12_12_12_13
          · exact sevenRows3_3_12_12_13
        · exact sevenRows3_3_12_13
      · exact sevenRows3_3_13
    · refine monoLists_all_of_next 4 4 [3, 4] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows3_4_4
      · exact sevenRows3_4_5
      · exact sevenRows3_4_6
      · exact sevenRows3_4_7
      · exact sevenRows3_4_8
      · exact sevenRows3_4_9
      · exact sevenRows3_4_10
      · exact sevenRows3_4_11
      · exact sevenRows3_4_12
      · exact sevenRows3_4_13
    · refine monoLists_all_of_next 4 5 [3, 5] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows3_5_5
      · exact sevenRows3_5_6
      · exact sevenRows3_5_7
      · exact sevenRows3_5_8
      · exact sevenRows3_5_9
      · exact sevenRows3_5_10
      · exact sevenRows3_5_11
      · exact sevenRows3_5_12
      · exact sevenRows3_5_13
    · exact sevenRows3_6
    · refine monoLists_all_of_next 4 7 [3, 7] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows3_7_7
      · exact sevenRows3_7_8
      · exact sevenRows3_7_9
      · exact sevenRows3_7_10
      · exact sevenRows3_7_11
      · exact sevenRows3_7_12
      · exact sevenRows3_7_13
    · refine monoLists_all_of_next 4 8 [3, 8] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows3_8_8
      · exact sevenRows3_8_9
      · exact sevenRows3_8_10
      · exact sevenRows3_8_11
      · exact sevenRows3_8_12
      · exact sevenRows3_8_13
    · refine monoLists_all_of_next 4 9 [3, 9] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows3_9_9
      · exact sevenRows3_9_10
      · exact sevenRows3_9_11
      · exact sevenRows3_9_12
      · exact sevenRows3_9_13
    · exact sevenRows3_10
    · refine monoLists_all_of_next 4 11 [3, 11] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · exact sevenRows3_11_11
      · exact sevenRows3_11_12
      · exact sevenRows3_11_13
    · refine monoLists_all_of_next 4 12 [3, 12] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · refine monoLists_all_of_next 3 12 [3, 12, 12] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · refine monoLists_all_of_next 2 12 [3, 12, 12, 12] _ fun c4 hc4 hc4' => ?_
          interval_cases c4
          · refine monoLists_all_of_next 1 12 [3, 12, 12, 12, 12] _ fun c5 hc5 hc5' => ?_
            interval_cases c5
            · exact sevenRows3_12_12_12_12_12
            · exact sevenRows3_12_12_12_12_13
          · exact sevenRows3_12_12_12_13
        · exact sevenRows3_12_12_13
      · exact sevenRows3_12_13
    · exact sevenRows3_13
  · refine monoLists_all_of_next 5 4 [4] _ fun c1 hc1 hc1' => ?_
    interval_cases c1
    · exact sevenRows4_4
    · exact sevenRows4_5
    · exact sevenRows4_6
    · exact sevenRows4_7
    · exact sevenRows4_8
    · exact sevenRows4_9
    · exact sevenRows4_10
    · exact sevenRows4_11
    · exact sevenRows4_12
    · exact sevenRows4_13
  · refine monoLists_all_of_next 5 5 [5] _ fun c1 hc1 hc1' => ?_
    interval_cases c1
    · exact sevenRows5_5
    · exact sevenRows5_6
    · exact sevenRows5_7
    · exact sevenRows5_8
    · exact sevenRows5_9
    · exact sevenRows5_10
    · exact sevenRows5_11
    · exact sevenRows5_12
    · exact sevenRows5_13
  · exact sevenRows6
  · refine monoLists_all_of_next 5 7 [7] _ fun c1 hc1 hc1' => ?_
    interval_cases c1
    · exact sevenRows7_7
    · exact sevenRows7_8
    · exact sevenRows7_9
    · exact sevenRows7_10
    · exact sevenRows7_11
    · exact sevenRows7_12
    · exact sevenRows7_13
  · refine monoLists_all_of_next 5 8 [8] _ fun c1 hc1 hc1' => ?_
    interval_cases c1
    · exact sevenRows8_8
    · exact sevenRows8_9
    · exact sevenRows8_10
    · exact sevenRows8_11
    · exact sevenRows8_12
    · exact sevenRows8_13
  · refine monoLists_all_of_next 5 9 [9] _ fun c1 hc1 hc1' => ?_
    interval_cases c1
    · exact sevenRows9_9
    · exact sevenRows9_10
    · exact sevenRows9_11
    · exact sevenRows9_12
    · exact sevenRows9_13
  · exact sevenRows10
  · refine monoLists_all_of_next 5 11 [11] _ fun c1 hc1 hc1' => ?_
    interval_cases c1
    · exact sevenRows11_11
    · exact sevenRows11_12
    · exact sevenRows11_13
  · refine monoLists_all_of_next 5 12 [12] _ fun c1 hc1 hc1' => ?_
    interval_cases c1
    · refine monoLists_all_of_next 4 12 [12, 12] _ fun c2 hc2 hc2' => ?_
      interval_cases c2
      · refine monoLists_all_of_next 3 12 [12, 12, 12] _ fun c3 hc3 hc3' => ?_
        interval_cases c3
        · refine monoLists_all_of_next 2 12 [12, 12, 12, 12] _ fun c4 hc4 hc4' => ?_
          interval_cases c4
          · refine monoLists_all_of_next 1 12 [12, 12, 12, 12, 12] _ fun c5 hc5 hc5' => ?_
            interval_cases c5
            · exact sevenRows12_12_12_12_12_12
            · exact sevenRows12_12_12_12_12_13
          · exact sevenRows12_12_12_12_13
        · exact sevenRows12_12_12_13
      · exact sevenRows12_12_13
    · exact sevenRows12_13
  · exact sevenRows13

/-- The Schwarz test of 7 uses of `D_{47/200}`. -/
theorem schwarzTest_seven : SchwarzTest (krausPow (depolarizing (47 / 200)) 7) :=
  schwarzTest_of_baseChecks (m := 7) (b := 8) (by norm_num) weightEight weightEight_eq
    35734127902720 281474976710656 weightEight_le (by norm_num)
    sevenBlocks sevenTree sevenDenP sevenDenB (by decide) (by decide) sevenBlocks_ok
    sevenTree_ok sevenBlocks_P sevenBlocks_B sevenRows

/-- The test on `m ≤ 7` uses holds for every noise in `[47/200, 3/4]`. -/
theorem schwarzTest_of_seven {m : ℕ} {p : ℝ} (hm : m ≤ 7) (hp : 47 / 200 ≤ p) (hp' : p ≤ 3 / 4) :
    SchwarzTest (krausPow (depolarizing p) m) :=
  schwarzTest_krausPow_mono (depolarizing_isTracePreserving (by linarith) (by linarith)) hm
    (schwarzTest_depolarizing_mono (by norm_num) hp hp' schwarzTest_seven)

/-- The Schwarz threshold on 7 uses is at most `47/200`. -/
theorem schwarzThreshold_seven_le : schwarzThreshold 7 ≤ 47 / 200 :=
  csInf_le ⟨0, fun _ hq => hq.1.1⟩ ⟨⟨by norm_num, by norm_num⟩, schwarzTest_seven⟩

end DepolarizingThreshold
