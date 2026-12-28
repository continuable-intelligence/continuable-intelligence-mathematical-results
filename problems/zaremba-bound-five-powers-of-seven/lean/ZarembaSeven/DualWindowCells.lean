import ZarembaSeven.CutCells
import ZarembaSeven.InsertionPairFirstLetters

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The duality windows on the open cells of the convergent descent of a letter pair.

A word with letters at most five, other than `[1]`, has `1 / 6 ≤ a / q ≤ 6 / 7` and
`1 / 6 ≤ b / q ≤ 6 / 7` for its matrix `[[q, b], [a, s]]` (`dualWindow_mat`); with `det = ± 1` the
entry `a` is the inverse class `a ≡ -det b⁻¹ (mod q)` of `b`, so the two windows are one condition
on the pair `(a, b)`.

* `DualWindow`: the four inequalities `q ≤ 6 a`, `7 a ≤ 6 q`, `q ≤ 6 b`, `7 b ≤ 6 q`.
* `dualWindow_mat`: every word with letters at most five other than `[]` and `[1]` meets them.
* `LeftWindowPoint`, `RightWindowPoint`: a point of `LeftCutPoint` or `RightCutPoint` whose
  matrices `U`, `V`, `W` and the factor `W₁ = ⟨S' 7 ^ 4, b_{W₁}, p', s_{W₁}⟩` of
  `W = W₁ ++ k :: W₃` meet their duality windows, with `det W₁ = d_{W₁}`, the descent row
  `7 ^ 5 = S' (k K' 7 ^ 4 + a_{W₃}) + K' b_{W₁}`, the window of `a_{W₃}` for `q_{W₃} = K' 7 ^ 4` and
  the column `a_W = p' (k K' 7 ^ 4 + a_{W₃}) + s_{W₁} K' 7 ^ 4`.
* `left_window_points`, `right_window_points`: one such point in each of the seven open cells, so
  the duality windows together with the size part of the cut identity empty no open cell. -/

/-- The duality windows of `[[q, b], [a, s]]`: `q ≤ 6 a`, `7 a ≤ 6 q`, `q ≤ 6 b`,
`7 b ≤ 6 q`. -/
def DualWindow (X : Mat) : Prop :=
  X.q ≤ 6 * X.a ∧ 7 * X.a ≤ 6 * X.q ∧ X.q ≤ 6 * X.b ∧ 7 * X.b ≤ 6 * X.q

/-- A word with letters at most five, other than `[]` and `[1]`, meets the duality windows. -/
theorem dualWindow_mat (w : List ℕ) (hw0 : w ≠ []) (hw : Letters w) (h1 : w ≠ [1]) :
    DualWindow (mat w) := by
  refine ⟨col_le_six w hw0 hw, ?_, den_le_six w hw0 hw, ?_⟩
  · rcases col_seven_six w hw0 hw with h | h
    · exact h
    · exact absurd h h1
  · rcases row_seven_six w hw0 hw with h | h
    · exact h
    · exact absurd h h1

/-- A point of a left cell `(s, g)` (`LeftCutPoint`) with the duality windows of
`U = ⟨g S' 7 ^ 4, b_U, a_U, s_U⟩`, `V = ⟨σ_v 7 ^ 4, b_V, a_V, s_V⟩`, `W = ⟨7 ^ 9, b_W, a_W, s_W⟩`
and of the factor `W₁ = ⟨S' 7 ^ 4, b_{W₁}, p', s_{W₁}⟩` with `det W₁ = d_{W₁}`, the descent row,
the window of `a_{W₃}` and the column `a_W = p' q_{k :: W₃} + s_{W₁} a_{k :: W₃}`. -/
def LeftWindowPoint (s g S' K' η sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v k aW3 bW1
    sW1 dW1 : ℤ) : Prop :=
  LeftCutPoint s g S' K' η sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v ∧
    DualWindow ⟨g * S' * 7 ^ 4, bU, aU, sU⟩ ∧ DualWindow ⟨sv * 7 ^ 4, bV, aV, sV⟩ ∧
    DualWindow ⟨7 ^ 9, bW, aW, sW⟩ ∧ det ⟨S' * 7 ^ 4, bW1, p', sW1⟩ = dW1 ∧
    DualWindow ⟨S' * 7 ^ 4, bW1, p', sW1⟩ ∧ 7 ^ 5 = S' * (k * (K' * 7 ^ 4) + aW3) + K' * bW1 ∧
    K' * 7 ^ 4 ≤ 6 * aW3 ∧ 7 * aW3 ≤ 6 * (K' * 7 ^ 4) ∧
    aW = p' * (k * (K' * 7 ^ 4) + aW3) + sW1 * (K' * 7 ^ 4)

/-- A point of a right cell `(s, g)` (`RightCutPoint`) with the duality windows of
`U = ⟨g N 7 ^ 4, b_U, a_U, s_U⟩`, `V`, `W` and of the factor `W₁ = ⟨S' 7 ^ 4, b_{W₁}, p', s_{W₁}⟩`
with `det W₁ = d_{W₁}`, the descent row, the window of `a_{W₃}` and the column of `W`. -/
def RightWindowPoint (s g S' K' η sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW p' u v k aW3 bW1
    sW1 dW1 : ℤ) : Prop :=
  RightCutPoint s g S' K' η sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW p' u v ∧
    DualWindow ⟨g * (7 ^ 9 * K' + η * S') * 7 ^ 4, bU, aU, sU⟩ ∧
    DualWindow ⟨sv * 7 ^ 4, bV, aV, sV⟩ ∧ DualWindow ⟨7 ^ 9, bW, aW, sW⟩ ∧
    det ⟨S' * 7 ^ 4, bW1, p', sW1⟩ = dW1 ∧ DualWindow ⟨S' * 7 ^ 4, bW1, p', sW1⟩ ∧
    7 ^ 5 = S' * (k * (K' * 7 ^ 4) + aW3) + K' * bW1 ∧
    K' * 7 ^ 4 ≤ 6 * aW3 ∧ 7 * aW3 ≤ 6 * (K' * 7 ^ 4) ∧
    aW = p' * (k * (K' * 7 ^ 4) + aW3) + sW1 * (K' * 7 ^ 4)

/-- One window point in each open left cell `(2, 2)` (`η = -1`, `k = 1`), `(2, 4)` (`k = 2`),
`(3, 3)` (`η = 1`, `k = 2`), `(4, 8)` (`η = 1`, `k = 1`). -/
theorem left_window_points :
    LeftWindowPoint 2 2 1 3 (-1) 121060820 3 (-1) 1 1 1 (-1) 901 1439 270 248315913021
      203079547159 173490207587 8016942 26011634 5167661 954 477 (-149) 750 1 4651 1651 328 1 ∧
    LeftWindowPoint 2 4 1 2 1 161414430 1 (-1) (-1) 1 1 1 4321 4203 1891 222812448013 97090798853
      55819122863 30286216 7571553 5682607 7208 1802 (-361) 481 2 3363 1920 1441 1 ∧
    LeftWindowPoint 3 3 1 2 1 80707215 4 (-1) 1 1 1 1 2411 2641 884 161750718466 122701878809
      102421919293 12101042 23202063 6957721 2160 720 (-239) 797 2 3995 1604 481 1 ∧
    LeftWindowPoint 4 8 1 3 1 242121644 1 (-1) (-1) 1 1 1 6001 15207 4751 423844029025
      242545400095 176837081104 26924817 16442848 10971031 12816 1602 (-401) 601 1 4204 1800 1201
      1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [LeftWindowPoint, LeftCutPoint, DualWindow, junctionMat, junction, Mat.mul, Mat.tr,
      Mat.det]

/-- One window point in each open right cell `(2, 4)` (`k = 2`), `(3, 3)` (`k = 1`),
`(4, 8)` (`k = 3`). -/
theorem right_window_points :
    RightWindowPoint 2 4 1 2 1 2 1 (-1) (-1) 1 1 1 161212653559 523224865241 108823574952 1599 961
      320 28252565 17151544 12008223 1681 558 (-797) 2 3995 1604 1123 (-1) ∧
    RightWindowPoint 3 3 3 1 1 3 1 1 (-1) 1 1 (-1) 147290626079 76245903961 38636325724 5954 2203
      1821 25793143 9983361 6381146 4604 2271 (-3553) 1 2017 3553 2271 1 ∧
    RightWindowPoint 4 8 2 1 1 4 1 (-1) 1 1 1 1 355152079195 402698752013 184514336788 5601 5403
      3151 12613653 10101009 3157354 1501 (-251) 803 3 799 803 251 (-1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [RightWindowPoint, RightCutPoint, DualWindow, junctionMat, junction, Mat.mul, Mat.tr,
      Mat.det]

end ZarembaSeven
