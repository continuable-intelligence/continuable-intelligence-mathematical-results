import ZarembaSeven.HalfRow

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The eight configurations of the rows seven and nine are empty.

The reversed list of a shaped list is shaped (`shaped_reverse`), so the forward value `a / q` of a
shaped list lies in `[1/5, 4/5]` as well (`shaped_forward_window`). For an even fold
`F = (L, x, R)` with `q_L = s_L Q`, `q_R = s_R Q`, `q_F = s_X Q ^ 2` the right entry law
`s_R b_F = s_X Q a_R - s_L det R` (`fold_right_entry`) and the twin law
`s_R det L a_R - s_L det R a_L = Q (s_L s_R (d_L a_R - d_R a_L) + (x s_L s_R - s_X) a_L a_R)`
(`fold_twin`) hold. With the rows of the two odd folds, the windows of their pure halves, the
lower left row of the halves and `det R_B = det R_D`, the configurations of `HalfRow` die: in the
row nine an odd multiple of `Q` lies strictly between `-Q` and `Q` (`odd_multiple_core`); in the
row seven, with `s_LB = 1` or `s_LB = 4`, a multiple `2 Q` of `Q` forces
`Q (15 a_RB - 7 Q) ∈ {± 5, ± 20}` (`row_seven_core`); with `(s_LB, s_RB) = (2, 1)` the left
window and the twin law of `B` put a multiple of `Q` strictly between two consecutive multiples
(`left_two_core`). So for `k ≥ 4` the halves `B` and `D` of a translate pair of folds at the level
`2 k` are never both folds of shaped lists at the level `k` (`halves_not_folds`), and at the level
`18` never both folds at the level `9` (`halves_not_folds_nine`). -/

/-- The reversed list of a shaped list is shaped: the start shapes are the reversed end shapes. -/
theorem shaped_reverse {w : List ℕ} (h : oddOrb_shapedList w) : oddOrb_shapedList w.reverse := by
  obtain ⟨t, hs, he, lw⟩ := h
  have lw' : Letters w.reverse := letters_reverse.2 lw
  rcases hs with ⟨k', l, hk1, hk2, rfl⟩ | ⟨c', l, hc1, hc2, rfl⟩ <;>
    rcases he with ⟨k, hk1', hk3', rfl⟩ | ⟨c, hc1', hc3', rfl⟩
  · refine ⟨(k + 1) :: l.reverse, Or.inl ⟨k + 1, l.reverse, by omega, by omega, rfl⟩,
      Or.inl ⟨k' - 1, by omega, by omega, ?_⟩, lw'⟩
    rw [show k' - 1 + 1 = k' by omega]
    simp
  · refine ⟨1 :: c :: l.reverse, Or.inr ⟨c, l.reverse, hc1', hc3', rfl⟩,
      Or.inl ⟨k' - 1, by omega, by omega, ?_⟩, lw'⟩
    rw [show k' - 1 + 1 = k' by omega]
    simp
  · refine ⟨(k + 1) :: l.reverse, Or.inl ⟨k + 1, l.reverse, by omega, by omega, rfl⟩,
      Or.inr ⟨c', hc1, hc2, ?_⟩, lw'⟩
    simp
  · refine ⟨1 :: c :: l.reverse, Or.inr ⟨c, l.reverse, hc1', hc3', rfl⟩,
      Or.inr ⟨c', hc1, hc2, ?_⟩, lw'⟩
    simp

/-- The forward value of a shaped list lies in `[1/5, 4/5]`: `q ≤ 5 a` and `5 a ≤ 4 q`. -/
theorem shaped_forward_window {w : List ℕ} (h : oddOrb_shapedList w) :
    (mat w).q ≤ 5 * (mat w).a ∧ 5 * (mat w).a ≤ 4 * (mat w).q := by
  have h' := shaped_reverse_window (shaped_reverse h)
  rw [mat_reverse] at h'
  exact h'

/-- The right entry law of an even fold: `s_R b_F = s_X Q a_R - s_L det R`. -/
theorem fold_right_entry (Q sL sR sX x : ℤ) (L R : Mat) (hQ : 0 < Q) (hL : L.q = sL * Q)
    (hR : R.q = sR * Q) (hF : (junctionMat L x (-1) R).q = sX * Q ^ 2) :
    sR * (junctionMat L x (-1) R).b = sX * Q * R.a - sL * det R := by
  have h := fold_cross L R x
  rw [hR, hF, hL] at h
  have key : Q * (sR * (junctionMat L x (-1) R).b - (sX * Q * R.a - sL * det R)) = 0 := by
    linear_combination h
  have h0 := (mul_eq_zero.1 key).resolve_left hQ.ne'
  linarith

/-- The twin law of an even fold: the two determinants and the even row give
`s_R det L a_R - s_L det R a_L = Q (s_L s_R (d_L a_R - d_R a_L) + (x s_L s_R - s_X) a_L a_R)`. -/
theorem fold_twin (Q sL sR sX x : ℤ) (L R : Mat) (hL : L.q = sL * Q) (hR : R.q = sR * Q)
    (hE : x * sL * sR * Q + L.b * sR - sL * R.b = sX * Q) :
    sR * det L * R.a - sL * det R * L.a =
      Q * (sL * sR * (L.s * R.a - R.s * L.a) + (x * sL * sR - sX) * L.a * R.a) := by
  simp only [det]
  rw [hL, hR]
  linear_combination (-(L.a * R.a)) * hE

/-- An odd multiple `κ (V - 2 U) = Q (2 M + u)`, `κ, u = ± 1`, against the windows
`9 Q ^ 2 - 5 ≤ 20 Q U`, `5 U ≤ 4 Q`, `9 Q ^ 2 - 5 ≤ 10 Q V`, `5 V ≤ 8 Q`. -/
theorem odd_multiple_core (Q κ M u U V : ℤ) (hQ : 2 ≤ Q) (hκ : κ = 1 ∨ κ = -1)
    (hu : u = 1 ∨ u = -1) (hZ : κ * (V - 2 * U) = Q * (2 * M + u))
    (hU1 : 9 * Q ^ 2 - 5 ≤ 20 * (Q * U)) (hU2 : 5 * U ≤ 4 * Q)
    (hV1 : 9 * Q ^ 2 - 5 ≤ 10 * (Q * V)) (hV2 : 5 * V ≤ 8 * Q) : False := by
  have hQ0 : (0 : ℤ) ≤ Q := by omega
  have hQQ : 4 ≤ Q * Q := by nlinarith
  have hUQ : Q * (5 * U) ≤ Q * (4 * Q) := mul_le_mul_of_nonneg_left hU2 hQ0
  have hVQ : Q * (5 * V) ≤ Q * (8 * Q) := mul_le_mul_of_nonneg_left hV2 hQ0
  have hw : 1 ≤ 2 * M + u ∨ 2 * M + u ≤ -1 := by omega
  have hZ' : V - 2 * U = Q * (2 * M + u) ∨ V - 2 * U = -(Q * (2 * M + u)) := by
    rcases hκ with rfl | rfl
    · left
      linarith
    · right
      linarith
  rcases hw with hw | hw
  · have h1 : Q * 1 ≤ Q * (2 * M + u) := mul_le_mul_of_nonneg_left hw hQ0
    rcases hZ' with h | h
    · have h2 : Q * Q ≤ Q * (V - 2 * U) := mul_le_mul_of_nonneg_left (by linarith) hQ0
      nlinarith
    · have h2 : Q * (V - 2 * U) ≤ Q * (-Q) := mul_le_mul_of_nonneg_left (by linarith) hQ0
      nlinarith
  · have h1 : Q * (2 * M + u) ≤ Q * (-1) := mul_le_mul_of_nonneg_left hw hQ0
    rcases hZ' with h | h
    · have h2 : Q * (V - 2 * U) ≤ Q * (-Q) := mul_le_mul_of_nonneg_left (by linarith) hQ0
      nlinarith
    · have h2 : Q * Q ≤ Q * (V - 2 * U) := mul_le_mul_of_nonneg_left (by linarith) hQ0
      nlinarith

/-- A multiple `Z - U` of `Q > 20` with `15 Q U ≤ 7 Q ^ 2 + e`, `37 Q ^ 2 + e ≤ 15 Q Z`,
`Q < 5 U`, `5 Z ≤ 16 Q` and `0 < |e| ≤ 20` does not exist: the windows force `Z - U = 2 Q` and
then `Q (15 U - 7 Q) = e`. -/
theorem row_seven_core (Q e U Z : ℤ) (hQ : 20 < Q) (he1 : -20 ≤ e) (he2 : e ≤ 20) (he0 : e ≠ 0)
    (hdiv : Q ∣ Z - U) (h1 : 15 * (Q * U) ≤ 7 * Q ^ 2 + e) (h2 : 37 * Q ^ 2 + e ≤ 15 * (Q * Z))
    (h3 : Q < 5 * U) (h4 : 5 * Z ≤ 16 * Q) : False := by
  obtain ⟨n, hn⟩ := hdiv
  have hQ0 : (0 : ℤ) ≤ Q := by omega
  have hQQ : 400 < Q * Q := by nlinarith
  have hn2 : 2 ≤ n := by
    by_contra hc
    have hn1 : n ≤ 1 := by omega
    have h5 : Q * n ≤ Q * 1 := mul_le_mul_of_nonneg_left hn1 hQ0
    have h6 : Q * Z ≤ Q * U + Q * Q := by
      have h7 : Z ≤ U + Q := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h7 hQ0]
    nlinarith
  have hn3 : n ≤ 2 := by
    by_contra hc
    have hn1 : 3 ≤ n := by omega
    have h5 : Q * 3 ≤ Q * n := mul_le_mul_of_nonneg_left hn1 hQ0
    linarith
  have hn4 : n = 2 := by omega
  subst hn4
  have hZQ : Q * Z = Q * U + 2 * Q ^ 2 := by
    rw [show Z = U + Q * 2 by linarith]
    ring
  have h7 : Q * (15 * U - 7 * Q) = e := by linarith
  rcases lt_trichotomy (15 * U - 7 * Q) 0 with hm | hm | hm
  · have h8 : Q * (15 * U - 7 * Q) ≤ Q * (-1) := mul_le_mul_of_nonneg_left (by omega) hQ0
    linarith
  · rw [hm, mul_zero] at h7
    exact he0 h7.symm
  · have h8 : Q * 1 ≤ Q * (15 * U - 7 * Q) := mul_le_mul_of_nonneg_left (by omega) hQ0
    linarith

/-- No multiple of `Q > 0` lies strictly between `c Q` and `(c + 1) Q`. -/
theorem no_multiple_between (Q T c : ℤ) (hQ : 0 < Q) (h1 : c * Q < Q * T)
    (h2 : Q * T < (c + 1) * Q) : False := by
  rcases (show T ≤ c ∨ c + 1 ≤ T by omega) with h | h
  · have h3 := mul_le_mul_of_nonneg_left h hQ.le
    linarith
  · have h3 := mul_le_mul_of_nonneg_left h hQ.le
    linarith

/-- The left window `2 Q ≤ 5 a_LB ≤ 3 Q` or `7 Q ≤ 5 a_LB ≤ 8 Q`, the twin law
`κ a_RB - 2 ρ a_LB = Q T` and the window `Q ≤ 5 a_RB ≤ 4 Q` with `5 ∤ Q` are incompatible. -/
theorem left_two_core (Q κ ρ T aLB aRB : ℤ) (hQ : 0 < Q) (h5 : ¬ (5 : ℤ) ∣ Q)
    (hκ : κ = 1 ∨ κ = -1) (hρ : ρ = 1 ∨ ρ = -1) (htwin : κ * aRB - 2 * ρ * aLB = Q * T)
    (hL : (2 * Q ≤ 5 * aLB ∧ 5 * aLB ≤ 3 * Q) ∨ (7 * Q ≤ 5 * aLB ∧ 5 * aLB ≤ 8 * Q))
    (hR1 : Q ≤ 5 * aRB) (hR2 : 5 * aRB ≤ 4 * Q) : False := by
  have s1 : Q < 5 * aRB := by omega
  have s2 : 5 * aRB < 4 * Q := by omega
  rcases hκ with rfl | rfl <;> rcases hρ with rfl | rfl <;> rcases hL with ⟨l1, l2⟩ | ⟨l1, l2⟩
  · exact no_multiple_between Q T (-1) hQ (by linarith) (by linarith)
  · exact no_multiple_between Q T (-3) hQ (by linarith) (by linarith)
  · exact no_multiple_between Q T 1 hQ (by linarith) (by linarith)
  · exact no_multiple_between Q T 3 hQ (by linarith) (by linarith)
  · exact no_multiple_between Q T (-2) hQ (by linarith) (by linarith)
  · exact no_multiple_between Q T (-4) hQ (by linarith) (by linarith)
  · exact no_multiple_between Q T 0 hQ (by linarith) (by linarith)
  · exact no_multiple_between Q T 2 hQ (by linarith) (by linarith)

/-- The eight configurations of `HalfRow` are empty under the integer laws of a translate pair:
the rows of the two odd folds, the windows of their pure halves, the right entry and twin laws of
the halves, the lower left row, the forward windows and `det R_B = det R_D = ρ`. -/
theorem half_row_empty_core (Q ε κ ρ sA sB sC sD s y y' xB sLB sRB xD sLD sRD
    bA bB bC bD aLB aRB aLD aRD dLB dRB dLD dRD : ℤ)
    (hQ : 20 < Q) (h5 : ¬ (5 : ℤ) ∣ Q) (hc2 : IsCoprime Q 2) (hc4 : IsCoprime Q 4)
    (hε : ε = 1 ∨ ε = -1) (hκ : κ = 1 ∨ κ = -1) (hρ : ρ = 1 ∨ ρ = -1)
    (hrow : HalfRow sB sD s xB sLB sRB xD sLD sRD)
    (hsel : (sB = 4 ∧ sD = 4 ∧ s = 2 ∧ sA = 1 ∧ sC = 2 ∧ y = 2 ∧ y' = 2) ∨
      (sB = 3 ∧ sD = 6 ∧ s = 2 ∧ sA = 1 ∧ sC = 4 ∧ y = 2 ∧ y' = 1))
    (hp : y * sA * sB * Q ^ 2 + bA * sB - sA * bB = 7 * Q ^ 2)
    (hr : y' * sC * sD * Q ^ 2 + bC * sD - sC * bD = 7 * s * Q ^ 2)
    (wA1 : sA * Q ^ 2 ≤ 5 * bA) (wA2 : 5 * bA ≤ 4 * (sA * Q ^ 2)) (wC1 : sC * Q ^ 2 ≤ 5 * bC)
    (eB : sRB * bB = sB * Q * aRB - sLB * ρ) (eD : sRD * bD = sD * Q * aRD - sLD * ρ)
    (tB : sRB * κ * aRB - sLB * ρ * aLB =
      Q * (sLB * sRB * (dLB * aRB - dRB * aLB) + (xB * sLB * sRB - sB) * aLB * aRB))
    (tD : sRD * κ * aRD - sLD * ρ * aLD =
      Q * (sLD * sRD * (dLD * aRD - dRD * aLD) + (xD * sLD * sRD - sD) * aLD * aRD))
    (hI2 : s * (sLB * aLD - sLD * aLB) = ε * sLB * sLD * Q)
    (fLB1 : sLB * Q ≤ 5 * aLB) (fLB2 : 5 * aLB ≤ 4 * (sLB * Q))
    (fRB1 : sRB * Q ≤ 5 * aRB) (fRB2 : 5 * aRB ≤ 4 * (sRB * Q))
    (fLD1 : sLD * Q ≤ 5 * aLD) (fLD2 : 5 * aLD ≤ 4 * (sLD * Q))
    (fRD2 : 5 * aRD ≤ 4 * (sRD * Q)) : False := by
  have hQ0 : (0 : ℤ) < Q := by omega
  have hρl : -1 ≤ ρ := by omega
  have hρu : ρ ≤ 1 := by omega
  have hρε : ρ * ε = 1 ∨ ρ * ε = -1 := by
    rcases hρ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  have hρε' : -(ρ * ε) = 1 ∨ -(ρ * ε) = -1 := by
    rcases hρε with h | h <;> rw [h] <;> norm_num
  unfold HalfRow at hrow
  rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := hsel.resolve_right (by norm_num)
    exact odd_multiple_core Q κ ((dLD * aRD - dRD * aLD) - (dLB * aRB - dRB * aLB)) (ρ * ε) aRB
      aRD (by omega) hκ hρε
      (mul_left_cancel₀ two_ne_zero (by linear_combination tD - 4 * tB + ρ * hI2))
      (by linarith) (by linarith) (by linarith) (by linarith)
  · obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := hsel.resolve_right (by norm_num)
    exact odd_multiple_core Q κ ((dLB * aRB - dRB * aLB) - (dLD * aRD - dRD * aLD)) (-(ρ * ε))
      aRD aRB (by omega) hκ hρε'
      (mul_left_cancel₀ two_ne_zero (by linear_combination tB - 4 * tD - ρ * hI2))
      (by linarith) (by linarith) (by linarith) (by linarith)
  · obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := hsel.resolve_left (by norm_num)
    have hdv : Q ∣ 4 * (κ * (aRD - aRB)) :=
      ⟨(2 * 4 * (dLD * aRD - dRD * aLD) + (1 * 2 * 4 - 6) * aLD * aRD) -
        4 * (1 * 1 * (dLB * aRB - dRB * aLB) + (3 * 1 * 1 - 3) * aLB * aRB) + 2 * ρ * ε,
        by linear_combination tD - 4 * tB + ρ * hI2⟩
    have hdv' : Q ∣ aRD - aRB := by
      have h := hc4.dvd_of_dvd_mul_left hdv
      have e : aRD - aRB = κ * (κ * (aRD - aRB)) := by rcases hκ with rfl | rfl <;> ring
      rw [e]
      exact h.mul_left κ
    exact row_seven_core Q (5 * ρ) aRB aRD hQ (by omega) (by omega) (by omega) hdv'
      (by linarith) (by linarith) (by omega) (by linarith)
  · obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := hsel.resolve_left (by norm_num)
    exact left_two_core Q κ ρ (2 * 1 * (dLB * aRB - dRB * aLB) + (1 * 2 * 1 - 3) * aLB * aRB)
      aLB aRB hQ0 h5 hκ hρ (by linear_combination tB)
      (by
        rcases hε with rfl | rfl
        · left
          constructor <;> linarith
        · right
          constructor <;> linarith)
      (by linarith) (by linarith)
  · obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := hsel.resolve_left (by norm_num)
    exact left_two_core Q κ ρ (2 * 1 * (dLB * aRB - dRB * aLB) + (2 * 2 * 1 - 3) * aLB * aRB)
      aLB aRB hQ0 h5 hκ hρ (by linear_combination tB)
      (by
        rcases hε with rfl | rfl
        · left
          constructor <;> linarith
        · right
          constructor <;> linarith)
      (by linarith) (by linarith)
  · obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := hsel.resolve_left (by norm_num)
    have hdv : Q ∣ 2 * (κ * (2 * aRD - aRB)) :=
      ⟨2 * ((4 * 2 * (dLD * aRD - dRD * aLD) + (1 * 4 * 2 - 6) * aLD * aRD) -
        (4 * 1 * (dLB * aRB - dRB * aLB) + (1 * 4 * 1 - 3) * aLB * aRB) + 8 * ρ * ε),
        by linear_combination 2 * tD - 2 * tB + ρ * hI2⟩
    have hdv' : Q ∣ 2 * aRD - aRB := by
      have h := hc2.dvd_of_dvd_mul_left hdv
      have e : 2 * aRD - aRB = κ * (κ * (2 * aRD - aRB)) := by rcases hκ with rfl | rfl <;> ring
      rw [e]
      exact h.mul_left κ
    exact row_seven_core Q (20 * ρ) aRB (2 * aRD) hQ (by omega) (by omega) (by omega) hdv'
      (by linarith) (by linarith) (by omega) (by linarith)
  · obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := hsel.resolve_left (by norm_num)
    exact left_two_core Q κ ρ (2 * 1 * (dLB * aRB - dRB * aLB) + (1 * 2 * 1 - 3) * aLB * aRB)
      aLB aRB hQ0 h5 hκ hρ (by linear_combination tB)
      (by
        rcases hε with rfl | rfl
        · left
          constructor <;> linarith
        · right
          constructor <;> linarith)
      (by linarith) (by linarith)
  · obtain ⟨-, -, -, rfl, rfl, rfl, rfl⟩ := hsel.resolve_left (by norm_num)
    exact left_two_core Q κ ρ (2 * 1 * (dLB * aRB - dRB * aLB) + (2 * 2 * 1 - 3) * aLB * aRB)
      aLB aRB hQ0 h5 hκ hρ (by linear_combination tB)
      (by
        rcases hε with rfl | rfl
        · left
          constructor <;> linarith
        · right
          constructor <;> linarith)
      (by linarith) (by linarith)

/-- For `k ≥ 4` the halves `B` and `D` of a translate pair of folds at the level `2 k` are never
both folds of shaped lists at the level `k`: rows one to six and eight of `DescentRow` are empty
by the cofactor laws, and the eight configurations of the rows seven and nine are empty by
`half_row_empty_core`. -/
theorem halves_not_folds (k : ℕ) (hk : 4 ≤ k) {A B C D LB RB LD RD : List ℕ}
    (sA sB sC sD s y y' sLB sRB sLD sRD xB xD : ℕ) (ε : ℤ)
    (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B) (hCl : oddOrb_shapedList C)
    (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ (2 * k)) (hB : den B = sB * 7 ^ (2 * k))
    (hC : den C = sC * 7 ^ (2 * k)) (hD : den D = sD * 7 ^ (2 * k))
    (hy2 : 2 ≤ y) (hy5 : y ≤ 5) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) (y : ℤ) (-1) (mat B)).q = 7 ^ (2 * (2 * k) + 1))
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ (2 * (2 * k) + 1))
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) (y : ℤ) (-1) (mat B)).b + ε * 7 ^ (2 * (2 * k) + 1))
    (hLBl : oddOrb_shapedList LB) (hRBl : oddOrb_shapedList RB) (hLDl : oddOrb_shapedList LD)
    (hRDl : oddOrb_shapedList RD)
    (hLB : den LB = sLB * 7 ^ k) (hRB : den RB = sRB * 7 ^ k) (hLD : den LD = sLD * 7 ^ k)
    (hRD : den RD = sRD * 7 ^ k) (hxB : 1 ≤ xB) (hxD : 1 ≤ xD)
    (hmB : mat B = junctionMat (mat LB) (xB : ℤ) (-1) (mat RB))
    (hmD : mat D = junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)) : False := by
  have hrow := half_row k hk sA sB sC sD s y y' sLB sRB sLD sRD xB xD ε hAl hBl hCl hDl hA hB hC hD
    hy2 hy5 hy'1 hy'5 hs2 hs4 hε hP hR hT hLBl hRBl hLDl hRDl hLB hRB hLD hRD hxB hxD hmB hmD
  obtain ⟨hDR, hdet, -, hI2k, -⟩ := even_descent_left k hk sA sB sC sD s y y' sLB sRB sLD sRD xB xD
    ε hAl hBl hCl hDl hA hB hC hD hy2 hy5 hy'1 hy'5 hs2 hs4 hε hP hR hT hLBl hRBl hLDl hRDl hLB hRB
    hLD hRD hxB hxD hmB hmD
  have hsd : (((sB : ℤ) = 4 ∧ (sD : ℤ) = 4) ∨ ((sB : ℤ) = 3 ∧ (sD : ℤ) = 6)) ∧ (s : ℤ) = 2 := by
    unfold HalfRow at hrow
    rcases hrow with ⟨h1, h2, h3, -⟩ |
      ⟨h1, h2, h3, -⟩ |
      ⟨h1, h2, h3, -⟩ |
      ⟨h1, h2, h3, -⟩ |
      ⟨h1, h2, h3, -⟩ |
      ⟨h1, h2, h3, -⟩ |
      ⟨h1, h2, h3, -⟩ |
      ⟨h1, h2, h3, -⟩ <;>
      simp [h1, h2, h3]
  have hsel : ((sB : ℤ) = 4 ∧ (sD : ℤ) = 4 ∧ (s : ℤ) = 2 ∧ (sA : ℤ) = 1 ∧ (sC : ℤ) = 2 ∧
      (y : ℤ) = 2 ∧ (y' : ℤ) = 2) ∨ ((sB : ℤ) = 3 ∧ (sD : ℤ) = 6 ∧ (s : ℤ) = 2 ∧
      (sA : ℤ) = 1 ∧ (sC : ℤ) = 4 ∧ (y : ℤ) = 2 ∧ (y' : ℤ) = 1) := by
    unfold DescentRow at hDR
    rcases hDR with ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ <;>
      first | (exfalso; omega) | simp [h1, h2, h3, h4, h5, h6, h7]
  have hQ0 : (0 : ℤ) < 7 ^ k := by positivity
  have h2401 : (7 : ℤ) ^ 4 ≤ 7 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hQ : (20 : ℤ) < 7 ^ k := by
    norm_num at h2401
    linarith
  have h5 : ¬ (5 : ℤ) ∣ 7 ^ k :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) k
  have hc2 : IsCoprime ((7 : ℤ) ^ k) 2 :=
    IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
  have hc4 : IsCoprime ((7 : ℤ) ^ k) 4 :=
    IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
  have hsq : (7 : ℤ) ^ (2 * k) = (7 ^ k) ^ 2 := by ring
  have hqA := mat_q_of_den hA
  have hqB := mat_q_of_den hB
  have hqC := mat_q_of_den hC
  have hqD := mat_q_of_den hD
  have hqLB := mat_q_of_den hLB
  have hqRB := mat_q_of_den hRB
  have hqLD := mat_q_of_den hLD
  have hqRD := mat_q_of_den hRD
  obtain ⟨wA1, wA2⟩ := shaped_reverse_window hAl
  obtain ⟨wC1, -⟩ := shaped_reverse_window hCl
  rw [hqA, hsq] at wA1 wA2
  rw [hqC, hsq] at wC1
  obtain ⟨fLB1, fLB2⟩ := shaped_forward_window hLBl
  obtain ⟨fRB1, fRB2⟩ := shaped_forward_window hRBl
  obtain ⟨fLD1, fLD2⟩ := shaped_forward_window hLDl
  obtain ⟨-, fRD2⟩ := shaped_forward_window hRDl
  rw [hqLB] at fLB1 fLB2
  rw [hqRB] at fRB1 fRB2
  rw [hqLD] at fLD1 fLD2
  rw [hqRD] at fRD2
  have hp := even_fold_row (2 * k) sA sB 7 (y : ℤ) hA hB (by rw [hP]; push_cast; ring)
  have hr := even_fold_row (2 * k) sC sD (7 * s) (y' : ℤ) hC hD (by rw [hR]; push_cast; ring)
  rw [hsq] at hp hr
  push_cast at hp hr
  have hqBk : (junctionMat (mat LB) (xB : ℤ) (-1) (mat RB)).q = sB * 7 ^ (2 * k) := by
    rw [← hmB]
    exact hqB
  have hqDk : (junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)).q = sD * 7 ^ (2 * k) := by
    rw [← hmD]
    exact hqD
  have hqB' : (junctionMat (mat LB) (xB : ℤ) (-1) (mat RB)).q = sB * (7 ^ k) ^ 2 := by
    rw [hqBk, hsq]
  have hqD' : (junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)).q = sD * (7 ^ k) ^ 2 := by
    rw [hqDk, hsq]
  have eB := fold_right_entry (7 ^ k) sLB sRB sB xB (mat LB) (mat RB) hQ0 hqLB hqRB hqB'
  have eD := fold_right_entry (7 ^ k) sLD sRD sD xD (mat LD) (mat RD) hQ0 hqLD hqRD hqD'
  rw [← hmB] at eB
  rw [← hmD] at eD
  obtain ⟨-, -, -, -, -, -, rowB, -⟩ :=
    even_fold_facts k (by omega) sLB sRB sB xB hLBl hRBl hLB hRB hqBk
  obtain ⟨-, -, -, -, -, -, rowD, -⟩ :=
    even_fold_facts k (by omega) sLD sRD sD xD hLDl hRDl hLD hRD hqDk
  have tB := fold_twin (7 ^ k) sLB sRB sB xB (mat LB) (mat RB) hqLB hqRB rowB
  have tD := fold_twin (7 ^ k) sLD sRD sD xD (mat LD) (mat RD) hqLD hqRD rowD
  have hsB0 : 0 < sB := by omega
  have hsD0 : 0 < sD := by omega
  have hval : (sC : ℤ) * sB = s * sA * sD ∧ (sC : ℤ) * sB + s * sA * sD < 7 ^ (2 * k + 1) ∧
      (0 : ℤ) < sC * sB := by
    have h49 : (49 : ℤ) ≤ 7 ^ (2 * k + 1) := by
      calc (49 : ℤ) = 7 ^ 2 := by norm_num
        _ ≤ 7 ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rcases hsel with ⟨e1, e2, e3, e4, e5, -, -⟩ | ⟨e1, e2, e3, e4, e5, -, -⟩ <;>
      rw [e1, e2, e3, e4, e5] <;> refine ⟨by norm_num, by linarith, by norm_num⟩
  have htf := (translate_of_folds (2 * k) sA sB sC sD s (y : ℤ) (y' : ℤ) ε hA hB hC hD hsB0 hsD0
    hP hR hval.2.1).1 hT
  have hdetBD : det (mat D) = det (mat B) := by
    have h0 : (det (mat D) - det (mat B)) * ((sC : ℤ) * sB) = 0 := by
      linear_combination htf.1 - det (mat B) * hval.1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hval.2.2.ne')
  have hρD : det (mat RD) = det (mat RB) := by
    have h1 : det (mat B) = det (mat LB) * det (mat RB) := by rw [hmB, det_junctionMat]
    have h2 : det (mat D) = det (mat LD) * det (mat RD) := by rw [hmD, det_junctionMat]
    rw [hdetBD, h1, ← hdet] at h2
    rcases det_mat_unit LB with h | h <;> rw [h] at h2 <;> linarith
  rw [← hdet, hρD] at tD
  rw [hρD] at eD
  exact half_row_empty_core (7 ^ k) ε (det (mat LB)) (det (mat RB)) sA sB sC sD s y y' xB sLB sRB
    xD sLD sRD (mat A).b (mat B).b (mat C).b (mat D).b (mat LB).a (mat RB).a (mat LD).a
    (mat RD).a (mat LB).s (mat RB).s (mat LD).s (mat RD).s hQ h5 hc2 hc4 hε (det_mat_unit LB)
    (det_mat_unit RB) hrow hsel hp hr wA1 wA2 wC1 eB eD tB tD hI2k fLB1 fLB2 fRB1 fRB2 fLD1 fLD2
    fRD2

/-- The case of the level `18`: in a translate pair of folds of `7 ^ 37` and
`s 7 ^ 37`, the halves `B` and `D` of denominators `s_B 7 ^ 18` and `s_D 7 ^ 18` are never both
folds of shaped lists at the level `9`. -/
theorem halves_not_folds_nine {A B C D LB RB LD RD : List ℕ}
    (sA sB sC sD s y y' sLB sRB sLD sRD xB xD : ℕ) (ε : ℤ)
    (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B) (hCl : oddOrb_shapedList C)
    (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ 18) (hB : den B = sB * 7 ^ 18)
    (hC : den C = sC * 7 ^ 18) (hD : den D = sD * 7 ^ 18)
    (hy2 : 2 ≤ y) (hy5 : y ≤ 5) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) (y : ℤ) (-1) (mat B)).q = 7 ^ 37)
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ 37)
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) (y : ℤ) (-1) (mat B)).b + ε * 7 ^ 37)
    (hLBl : oddOrb_shapedList LB) (hRBl : oddOrb_shapedList RB) (hLDl : oddOrb_shapedList LD)
    (hRDl : oddOrb_shapedList RD)
    (hLB : den LB = sLB * 7 ^ 9) (hRB : den RB = sRB * 7 ^ 9) (hLD : den LD = sLD * 7 ^ 9)
    (hRD : den RD = sRD * 7 ^ 9) (hxB : 1 ≤ xB) (hxD : 1 ≤ xD)
    (hmB : mat B = junctionMat (mat LB) (xB : ℤ) (-1) (mat RB))
    (hmD : mat D = junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)) : False := by
  have e1 : 2 * 9 = 18 := by norm_num
  have e2 : 2 * (2 * 9) + 1 = 37 := by norm_num
  exact halves_not_folds 9 (by norm_num) sA sB sC sD s y y' sLB sRB sLD sRD xB xD ε hAl hBl hCl hDl
    (by rw [e1]; exact hA) (by rw [e1]; exact hB) (by rw [e1]; exact hC) (by rw [e1]; exact hD) hy2
    hy5 hy'1 hy'5 hs2 hs4 hε (by rw [e2]; exact hP) (by rw [e2]; exact hR) (by rw [e2]; exact hT)
    hLBl hRBl hLDl hRDl hLB hRB hLD hRD hxB hxD hmB hmD

end ZarembaSeven
