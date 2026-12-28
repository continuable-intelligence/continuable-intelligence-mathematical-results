import DepolarizingThreshold.SecondLevelSixLaw
import DepolarizingThreshold.SecondLevelSixBlocksA
import DepolarizingThreshold.SecondLevelSixBlocksB
import DepolarizingThreshold.SecondLevelSixBlocksD
import DepolarizingThreshold.SecondLevelSixBlocksE
import DepolarizingThreshold.SecondLevelSixIdentity
import DepolarizingThreshold.Sanity
import Mathlib.Tactic.IntervalCases

/-! The Schwarz test of six uses of `D_{47/200}`.

The blocks of the six key ranges pass their checks, their weighted tables agree with the search tree
on every key, and the identity holds at the nondecreasing label lists; the second-level law on six
uses gives the test (`schwarzTest_six`). By the monotonicity of the test in the noise on
`[0, 3/4]` and in the number of uses, the test holds on `m ≤ 6` uses for every noise in
`[47/200, 3/4]` (`schwarzTest_of_six`), and the Schwarz threshold on six uses is at most
`47/200` (`schwarzThreshold_six_le`).
-/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The blocks of the six uses. -/
def sixBlocks : List SixBlock :=
  sixGroup1 ++ sixGroup2 ++ sixGroup3 ++ sixGroup4 ++ sixGroup5 ++ sixGroup6

theorem sixBlocks_ok : ∀ B ∈ sixBlocks, blockOk sixDenP sixDenB B = true := by
  have h : sixBlocks.all (blockOk sixDenP sixDenB) = true := by
    simp only [sixBlocks, List.all_append, sixGroup1_ok, sixGroup2_ok, sixGroup3_ok, sixGroup4_ok,
      sixGroup5_ok, sixGroup6_ok, Bool.and_self]
  exact List.all_eq_true.mp h

theorem sixBlocks_P (k : ℕ) (hk : k < 70368744177664) :
    sumKey k (contribP sixBlocks) = sixTree.findP k := by
  have h1 := contribP_of_zeroCheck sixTree_ok sixGroup1_zeroP
  have h2 := contribP_of_zeroCheck sixTree_ok sixGroup2_zeroP
  have h3 := contribP_of_zeroCheck sixTree_ok sixGroup3_zeroP
  have h4 := contribP_of_zeroCheck sixTree_ok sixGroup4_zeroP
  have h5 := contribP_of_zeroCheck sixTree_ok sixGroup5_zeroP
  have h6 := contribP_of_zeroCheck sixTree_ok sixGroup6_zeroP
  have h12 := contribP_append (by norm_num) (by norm_num) h1 h2
  have h13 := contribP_append (by norm_num) (by norm_num) h12 h3
  have h14 := contribP_append (by norm_num) (by norm_num) h13 h4
  have h15 := contribP_append (by norm_num) (by norm_num) h14 h5
  have h16 := contribP_append (by norm_num) (by norm_num) h15 h6
  have h := h16 k
  rw [if_pos ⟨Nat.zero_le k, hk⟩] at h
  exact h

theorem sixBlocks_B (k : ℕ) (hk : k < 70368744177664) :
    sumKey k (contribB sixBlocks) = sixTree.findB k := by
  have h1 := contribB_of_zeroCheck sixTree_ok sixGroup1_zeroB
  have h2 := contribB_of_zeroCheck sixTree_ok sixGroup2_zeroB
  have h3 := contribB_of_zeroCheck sixTree_ok sixGroup3_zeroB
  have h4 := contribB_of_zeroCheck sixTree_ok sixGroup4_zeroB
  have h5 := contribB_of_zeroCheck sixTree_ok sixGroup5_zeroB
  have h6 := contribB_of_zeroCheck sixTree_ok sixGroup6_zeroB
  have h12 := contribB_append (by norm_num) (by norm_num) h1 h2
  have h13 := contribB_append (by norm_num) (by norm_num) h12 h3
  have h14 := contribB_append (by norm_num) (by norm_num) h13 h4
  have h15 := contribB_append (by norm_num) (by norm_num) h14 h5
  have h16 := contribB_append (by norm_num) (by norm_num) h15 h6
  have h := h16 k
  rw [if_pos ⟨Nat.zero_le k, hk⟩] at h
  exact h

theorem sixRows : (monoLists 6 0).all (rowOk sixDenP sixDenB sixTree) = true := by
  apply monoLists_all_of_first
  intro a ha
  interval_cases a
  exacts [sixRows0, sixRows1, sixRows2, sixRows3, sixRows4, sixRows5, sixRows6, sixRows7,
    sixRows8, sixRows9, sixRows10, sixRows11, sixRows12, sixRows13]

/-- The Schwarz test of six uses of `D_{47/200}`. -/
theorem schwarzTest_six : SchwarzTest (krausPow (depolarizing (47 / 200)) 6) :=
  schwarzTest_six_of_checks sixBlocks sixTree sixDenP sixDenB (by decide) (by decide) sixBlocks_ok
    sixTree_ok sixBlocks_P sixBlocks_B sixRows

/-- The test on `m ≤ 6` uses holds for every noise in `[47/200, 3/4]`. -/
theorem schwarzTest_of_six {m : ℕ} {p : ℝ} (hm : m ≤ 6) (hp : 47 / 200 ≤ p) (hp' : p ≤ 3 / 4) :
    SchwarzTest (krausPow (depolarizing p) m) :=
  schwarzTest_krausPow_mono (depolarizing_isTracePreserving (by linarith) (by linarith)) hm
    (schwarzTest_depolarizing_mono (by norm_num) hp hp' schwarzTest_six)

/-- The Schwarz threshold on `m` uses: the infimum of the noises in `[0, 3/4]` at which the test
on `m` uses holds. -/
noncomputable def schwarzThreshold (m : ℕ) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) (3 / 4) ∧ SchwarzTest (krausPow (depolarizing p) m)}

/-- The Schwarz threshold on six uses is at most `47/200`. -/
theorem schwarzThreshold_six_le : schwarzThreshold 6 ≤ 47 / 200 :=
  csInf_le ⟨0, fun _ hq => hq.1.1⟩ ⟨⟨by norm_num, by norm_num⟩, schwarzTest_six⟩

end DepolarizingThreshold
