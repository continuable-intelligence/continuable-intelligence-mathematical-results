import ZarembaSeven.EvenFoldTables

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Translate pairs whose pure member is a fold with the connector one.

A fold `p = A [[1, -1], [1, 0]] Bᵀ` of two shaped lists with denominators `s_A Q` and `s_B Q`,
`Q = 7 ^ a`, has the denominator `7 Q ^ 2` exactly when `s_A s_B Q + b_A s_B - s_A b_B = 7 Q`.
The windows give `2 s_A s_B ≤ 35 ≤ 8 s_A s_B`, and the residues modulo two, three and seven leave
thirty ordered pairs of cofactors (`ConnectorOnePair`, `connector_one_pair_core`). For a translate
pair with `r = C [[y', -1], [1, 0]] Dᵀ` of the denominator `s 7 Q ^ 2` and
`b_r = s b_p ± 7 Q ^ 2` the two rows of `translate_of_folds`, the divisibilities
`s_D ∣ s s_B`, `s_B ∣ s s_D`, the window of `r` and the residues modulo two and three leave
twenty-three rows of cofactors (`ConnectorOneRow`, `connector_one_rows`). -/

/-- The thirty ordered pairs `(s_A, s_B)` of cofactors of a fold with the connector one into
`7 Q ^ 2`. -/
def ConnectorOnePair (sA sB : ℤ) : Prop :=
  (sA = 1 ∧ (sB = 5 ∨ sB = 6 ∨ sB = 8 ∨ sB = 9 ∨ sB = 10 ∨ sB = 11 ∨ sB = 12 ∨ sB = 13 ∨ sB = 15 ∨
      sB = 16 ∨ sB = 17)) ∨
    (sB = 1 ∧ (sA = 5 ∨ sA = 6 ∨ sA = 8 ∨ sA = 9 ∨ sA = 10 ∨ sA = 11 ∨ sA = 12 ∨ sA = 13 ∨ sA = 15 ∨
      sA = 16 ∨ sA = 17)) ∨
    ((sA = 2 ∧ sB = 3) ∨ (sA = 3 ∧ sB = 2) ∨ (sA = 2 ∧ sB = 5) ∨ (sA = 5 ∧ sB = 2) ∨
      (sA = 3 ∧ sB = 4) ∨ (sA = 4 ∧ sB = 3) ∨ (sA = 3 ∧ sB = 5) ∨ (sA = 5 ∧ sB = 3))

/-- The twenty-three rows `(s_A, s_B, s_C, s_D, s, y')` of a translate pair of folds at one level
whose pure member has the connector one. -/
def ConnectorOneRow (sA sB sC sD s y' : ℤ) : Prop :=
  (sA = 1 ∧ sB = 6 ∧ sC = 1 ∧ sD = 3 ∧ s = 2 ∧ y' = 5) ∨
  (sA = 1 ∧ sB = 6 ∧ sC = 3 ∧ sD = 6 ∧ s = 3 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 8 ∧ sC = 2 ∧ sD = 8 ∧ s = 2 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 8 ∧ sC = 4 ∧ sD = 8 ∧ s = 4 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 9 ∧ sC = 3 ∧ sD = 9 ∧ s = 3 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 10 ∧ sC = 1 ∧ sD = 5 ∧ s = 2 ∧ y' = 3) ∨
  (sA = 1 ∧ sB = 12 ∧ sC = 2 ∧ sD = 12 ∧ s = 2 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 12 ∧ sC = 1 ∧ sD = 4 ∧ s = 3 ∧ y' = 5) ∨
  (sA = 1 ∧ sB = 12 ∧ sC = 3 ∧ sD = 12 ∧ s = 3 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 12 ∧ sC = 2 ∧ sD = 6 ∧ s = 4 ∧ y' = 2) ∨
  (sA = 1 ∧ sB = 15 ∧ sC = 1 ∧ sD = 5 ∧ s = 3 ∧ y' = 4) ∨
  (sA = 1 ∧ sB = 15 ∧ sC = 3 ∧ sD = 15 ∧ s = 3 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 16 ∧ sC = 2 ∧ sD = 16 ∧ s = 2 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 16 ∧ sC = 4 ∧ sD = 16 ∧ s = 4 ∧ y' = 1) ∨
  (sA = 2 ∧ sB = 3 ∧ sC = 6 ∧ sD = 3 ∧ s = 3 ∧ y' = 1) ∨
  (sA = 3 ∧ sB = 2 ∧ sC = 3 ∧ sD = 1 ∧ s = 2 ∧ y' = 5) ∨
  (sA = 3 ∧ sB = 4 ∧ sC = 6 ∧ sD = 4 ∧ s = 2 ∧ y' = 1) ∨
  (sA = 3 ∧ sB = 4 ∧ sC = 6 ∧ sD = 2 ∧ s = 4 ∧ y' = 2) ∨
  (sA = 4 ∧ sB = 3 ∧ sC = 4 ∧ sD = 1 ∧ s = 3 ∧ y' = 5) ∨
  (sA = 4 ∧ sB = 3 ∧ sC = 12 ∧ sD = 3 ∧ s = 3 ∧ y' = 1) ∨
  (sA = 5 ∧ sB = 2 ∧ sC = 5 ∧ sD = 1 ∧ s = 2 ∧ y' = 3) ∨
  (sA = 5 ∧ sB = 3 ∧ sC = 5 ∧ sD = 1 ∧ s = 3 ∧ y' = 4) ∨
  (sA = 5 ∧ sB = 3 ∧ sC = 15 ∧ sD = 3 ∧ s = 3 ∧ y' = 1)

/-- The integer form of the row law of a fold with the connector one: the windows
`s Q ≤ 5 b ≤ 4 s Q` on both halves, `Q` prime to two and three, the upper right entries prime to
seven and to the factors two and three of their cofactors, and the row
`s_A s_B Q + b_A s_B - s_A b_B = 7 Q` give one of the thirty pairs. The case split runs over the
bounds `5 ≤ s_A s_B ≤ 17`, which do not depend on `Q`. -/
theorem connector_one_pair_core (Q bA bB sA sB : ℤ) (hQ : 0 < Q) (hQ2 : ¬ (2 : ℤ) ∣ Q)
    (hQ3 : ¬ (3 : ℤ) ∣ Q) (hsA : 0 ≤ sA) (hsB : 0 ≤ sB)
    (wA1 : sA * Q ≤ 5 * bA) (wA2 : 5 * bA ≤ 4 * (sA * Q))
    (wB1 : sB * Q ≤ 5 * bB) (wB2 : 5 * bB ≤ 4 * (sB * Q))
    (hE : sA * sB * Q + bA * sB - sA * bB = 7 * Q)
    (pA : ¬ (2 : ℤ) ∣ sA ∨ ¬ (2 : ℤ) ∣ bA) (pB : ¬ (2 : ℤ) ∣ sB ∨ ¬ (2 : ℤ) ∣ bB)
    (tA : ¬ (3 : ℤ) ∣ sA ∨ ¬ (3 : ℤ) ∣ bA) (tB : ¬ (3 : ℤ) ∣ sB ∨ ¬ (3 : ℤ) ∣ bB)
    (hA7 : ¬ (7 : ℤ) ∣ bA) (hB7 : ¬ (7 : ℤ) ∣ bB) : ConnectorOnePair sA sB := by
  have a1 := mul_le_mul_of_nonneg_right wA1 hsB
  have a2 := mul_le_mul_of_nonneg_left wB2 hsA
  have a3 := mul_le_mul_of_nonneg_right wA2 hsB
  have a4 := mul_le_mul_of_nonneg_left wB1 hsA
  have hlow : 2 * (sA * sB) * Q ≤ 35 * Q := by linarith
  have hupp : 35 * Q ≤ 8 * (sA * sB) * Q := by linarith
  have hl := le_of_mul_le_mul_right hlow hQ
  have hu := le_of_mul_le_mul_right hupp hQ
  have hP0 : 0 ≤ sA * sB := mul_nonneg hsA hsB
  have hsA1 : 1 ≤ sA := by
    by_contra h
    have h0 : sA = 0 := by omega
    rw [h0, zero_mul] at hu
    omega
  have hsB1 : 1 ≤ sB := by
    by_contra h
    have h0 : sB = 0 := by omega
    rw [h0, mul_zero] at hu
    omega
  have hsA17 : sA ≤ 17 := by nlinarith
  have hsB17 : sB ≤ 17 := by nlinarith
  clear a1 a2 a3 a4 hlow hupp hP0 wA1 wA2 wB1 wB2
  interval_cases sA <;> interval_cases sB <;> norm_num [ConnectorOnePair] <;> omega

/-- The bound `s_D ≤ 17` from `2 s_A s_D ^ 2 ≤ 35 s_B` and `s_A s_B ≤ 17`. -/
theorem connector_one_halves_bound (s sA sB sD X : ℤ) (hs : 0 < s) (hA : 1 ≤ sA)
    (hB : 0 < sB) (hP : sA * sB ≤ 17) (hX : 2 * X ≤ 35 * s)
    (hkey : sB * X = s * sA * (sD * sD)) : sD ≤ 17 := by
  by_contra h
  have h' : 18 ≤ sD := by omega
  have h1 : (18 : ℤ) * 18 ≤ sD * sD := by nlinarith
  have h2 : sB * (2 * X) ≤ sB * (35 * s) := mul_le_mul_of_nonneg_left hX hB.le
  have h3 : s * sA * (18 * 18) ≤ s * sA * (sD * sD) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : s * (648 * sA) ≤ s * (35 * sB) := by nlinarith
  have h5 : 648 * sA ≤ 35 * sB := le_of_mul_le_mul_left h4 hs
  have h6 : sB ≤ 17 := by nlinarith
  linarith

/-- The rows with the pure half on the left of `p` (`s_A = 1`): fourteen of the twenty-three. -/
theorem connector_one_left_rows (Q s E sA sB sC sD y' Z bC bD aB aD : ℤ)
    (hQ2 : ¬ (2 : ℤ) ∣ Q) (hQ3 : ¬ (3 : ℤ) ∣ Q) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hE : E = Q ∨ E = -Q)
    (hpair : sA = 1 ∧ (sB = 5 ∨ sB = 6 ∨ sB = 8 ∨ sB = 9 ∨ sB = 10 ∨ sB = 11 ∨ sB = 12 ∨
      sB = 13 ∨ sB = 15 ∨ sB = 16 ∨ sB = 17))
    (hsC : 0 < sC) (hsD : 0 < sD)
    (hy1 : 1 ≤ y') (hy5 : y' ≤ 5) (hw1 : (5 * y' - 3) * (sC * sD) ≤ 35 * s)
    (hw2 : 35 * s ≤ (5 * y' + 3) * (sC * sD))
    (hEr : sC * sD * Z + bC * sD - sC * bD = 7 * s * Q)
    (hI1 : sC * sB = s * sA * sD) (hI2 : s * (aD * sB - aB * sD) = sB * sD * E)
    (hdD : sD ∣ s * sB) (hdB : sB ∣ s * sD)
    (pD : ¬ (2 : ℤ) ∣ sD ∨ ¬ (2 : ℤ) ∣ aD) (pB : ¬ (2 : ℤ) ∣ sB ∨ ¬ (2 : ℤ) ∣ aB)
    (tD : ¬ (3 : ℤ) ∣ sD ∨ ¬ (3 : ℤ) ∣ aD) (tB : ¬ (3 : ℤ) ∣ sB ∨ ¬ (3 : ℤ) ∣ aB)
    (qC : ¬ (2 : ℤ) ∣ sC ∨ ¬ (2 : ℤ) ∣ bC) (qD : ¬ (2 : ℤ) ∣ sD ∨ ¬ (2 : ℤ) ∣ bD)
    (rC : ¬ (3 : ℤ) ∣ sC ∨ ¬ (3 : ℤ) ∣ bC) (rD : ¬ (3 : ℤ) ∣ sD ∨ ¬ (3 : ℤ) ∣ bD) :
    ConnectorOneRow sA sB sC sD s y' := by
  have hPb : 1 ≤ sA ∧ 0 < sB ∧ sA * sB ≤ 17 := by
    obtain ⟨rfl, h⟩ := hpair
    omega
  have hX0 : 0 ≤ sC * sD := (mul_pos hsC hsD).le
  have hX2 : 2 * (sC * sD) ≤ (5 * y' - 3) * (sC * sD) :=
    mul_le_mul_of_nonneg_right (by omega) hX0
  have hX : 2 * (sC * sD) ≤ 35 * s := le_trans hX2 hw1
  have hkey : sB * (sC * sD) = s * sA * (sD * sD) := by linear_combination sD * hI1
  have hD17 : sD ≤ 17 :=
    connector_one_halves_bound s sA sB sD (sC * sD) (by omega) hPb.1 hPb.2.1 hPb.2.2 hX hkey
  have hC : sC = s * sA * sD / sB := by
    rw [← hI1, Int.mul_ediv_cancel _ hPb.2.1.ne']
  clear hX2 hX hkey hX0 hPb
  obtain ⟨rfl, h⟩ := hpair
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    interval_cases s <;> interval_cases sD <;> norm_num at hdD <;> norm_num at hdB <;>
    norm_num at hC <;> subst hC <;> norm_num at pD <;> norm_num at pB <;> norm_num at tD <;>
    norm_num at tB <;> norm_num at qC <;> norm_num at qD <;> norm_num at rC <;> norm_num at rD <;>
    norm_num [ConnectorOneRow] <;> omega

/-- With the pure half on the right of `p` (`s_B = 1`) no row survives: `s_D` divides `s` and the
second row has no solution modulo two or three. -/
theorem connector_one_right_empty (Q s E sA sB sC sD y' Z bC bD aB aD : ℤ)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hpair : sB = 1 ∧ (sA = 5 ∨ sA = 6 ∨ sA = 8 ∨ sA = 9 ∨ sA = 10 ∨ sA = 11 ∨ sA = 12 ∨
      sA = 13 ∨ sA = 15 ∨ sA = 16 ∨ sA = 17))
    (hsC : 0 < sC) (hsD : 0 < sD)
    (hy1 : 1 ≤ y') (hy5 : y' ≤ 5) (hw1 : (5 * y' - 3) * (sC * sD) ≤ 35 * s)
    (hw2 : 35 * s ≤ (5 * y' + 3) * (sC * sD))
    (hEr : sC * sD * Z + bC * sD - sC * bD = 7 * s * Q)
    (hI1 : sC * sB = s * sA * sD) (hI2 : s * (aD * sB - aB * sD) = sB * sD * E)
    (hdD : sD ∣ s * sB) (hdB : sB ∣ s * sD)
    (pD : ¬ (2 : ℤ) ∣ sD ∨ ¬ (2 : ℤ) ∣ aD) (pB : ¬ (2 : ℤ) ∣ sB ∨ ¬ (2 : ℤ) ∣ aB)
    (tD : ¬ (3 : ℤ) ∣ sD ∨ ¬ (3 : ℤ) ∣ aD) (tB : ¬ (3 : ℤ) ∣ sB ∨ ¬ (3 : ℤ) ∣ aB)
    (qC : ¬ (2 : ℤ) ∣ sC ∨ ¬ (2 : ℤ) ∣ bC) (qD : ¬ (2 : ℤ) ∣ sD ∨ ¬ (2 : ℤ) ∣ bD)
    (rC : ¬ (3 : ℤ) ∣ sC ∨ ¬ (3 : ℤ) ∣ bC) (rD : ¬ (3 : ℤ) ∣ sD ∨ ¬ (3 : ℤ) ∣ bD) : False := by
  obtain ⟨rfl, h⟩ := hpair
  have hD4 : sD ≤ 4 := le_trans (Int.le_of_dvd (by omega) hdD) (by omega)
  have hC : sC = s * sA * sD := by linarith
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    interval_cases s <;> interval_cases sD <;> norm_num at hdD <;> norm_num at hdB <;>
    norm_num at hC <;> subst hC <;> norm_num at pD <;> norm_num at pB <;> norm_num at tD <;>
    norm_num at tB <;> norm_num at qC <;> norm_num at qD <;> norm_num at rC <;> norm_num at rD <;>
    omega

/-- The rows with two impure halves of `p`: nine of the twenty-three. -/
theorem connector_one_mixed_rows (Q s E sA sB sC sD y' Z bC bD aB aD : ℤ)
    (hQ2 : ¬ (2 : ℤ) ∣ Q) (hQ3 : ¬ (3 : ℤ) ∣ Q) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hE : E = Q ∨ E = -Q)
    (hpair : (sA = 2 ∧ sB = 3) ∨ (sA = 3 ∧ sB = 2) ∨ (sA = 2 ∧ sB = 5) ∨ (sA = 5 ∧ sB = 2) ∨
      (sA = 3 ∧ sB = 4) ∨ (sA = 4 ∧ sB = 3) ∨ (sA = 3 ∧ sB = 5) ∨ (sA = 5 ∧ sB = 3))
    (hsC : 0 < sC) (hsD : 0 < sD)
    (hy1 : 1 ≤ y') (hy5 : y' ≤ 5) (hw1 : (5 * y' - 3) * (sC * sD) ≤ 35 * s)
    (hw2 : 35 * s ≤ (5 * y' + 3) * (sC * sD))
    (hEr : sC * sD * Z + bC * sD - sC * bD = 7 * s * Q)
    (hI1 : sC * sB = s * sA * sD) (hI2 : s * (aD * sB - aB * sD) = sB * sD * E)
    (hdD : sD ∣ s * sB) (hdB : sB ∣ s * sD)
    (pD : ¬ (2 : ℤ) ∣ sD ∨ ¬ (2 : ℤ) ∣ aD) (pB : ¬ (2 : ℤ) ∣ sB ∨ ¬ (2 : ℤ) ∣ aB)
    (tD : ¬ (3 : ℤ) ∣ sD ∨ ¬ (3 : ℤ) ∣ aD) (tB : ¬ (3 : ℤ) ∣ sB ∨ ¬ (3 : ℤ) ∣ aB)
    (qC : ¬ (2 : ℤ) ∣ sC ∨ ¬ (2 : ℤ) ∣ bC) (qD : ¬ (2 : ℤ) ∣ sD ∨ ¬ (2 : ℤ) ∣ bD)
    (rC : ¬ (3 : ℤ) ∣ sC ∨ ¬ (3 : ℤ) ∣ bC) (rD : ¬ (3 : ℤ) ∣ sD ∨ ¬ (3 : ℤ) ∣ bD) :
    ConnectorOneRow sA sB sC sD s y' := by
  have hPb : 1 ≤ sA ∧ 0 < sB ∧ sA * sB ≤ 17 := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hX0 : 0 ≤ sC * sD := (mul_pos hsC hsD).le
  have hX2 : 2 * (sC * sD) ≤ (5 * y' - 3) * (sC * sD) :=
    mul_le_mul_of_nonneg_right (by omega) hX0
  have hX : 2 * (sC * sD) ≤ 35 * s := le_trans hX2 hw1
  have hkey : sB * (sC * sD) = s * sA * (sD * sD) := by linear_combination sD * hI1
  have hD17 : sD ≤ 17 :=
    connector_one_halves_bound s sA sB sD (sC * sD) (by omega) hPb.1 hPb.2.1 hPb.2.2 hX hkey
  have hC : sC = s * sA * sD / sB := by
    rw [← hI1, Int.mul_ediv_cancel _ hPb.2.1.ne']
  clear hX2 hX hkey hX0 hPb
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    interval_cases s <;> interval_cases sD <;> norm_num at hdD <;> norm_num at hdB <;>
    norm_num at hC <;> subst hC <;> norm_num at pD <;> norm_num at pB <;> norm_num at tD <;>
    norm_num at tB <;> norm_num at qC <;> norm_num at qD <;> norm_num at rC <;> norm_num at rD <;>
    norm_num [ConnectorOneRow] <;> omega

/-- The integer case split of the rows of a translate pair with the connector one at `p`: the
thirty pairs, `s ∈ {2, 3, 4}`, `s_D ≤ 17`, the divisibilities of the cofactors,
`s_C = s s_A s_D / s_B`, the window of `r` and the residues modulo two and three of the row of
`r` (here `Z` stands for `y' Q`) and of the row `s (a_D s_B - a_B s_D) = s_B s_D E`,
`E = ± Q`, decide each of the fixed cases, which do not depend on `Q`. -/
theorem connector_one_row_core (Q s E sA sB sC sD y' Z bC bD aB aD : ℤ)
    (hQ2 : ¬ (2 : ℤ) ∣ Q) (hQ3 : ¬ (3 : ℤ) ∣ Q) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hE : E = Q ∨ E = -Q) (hpair : ConnectorOnePair sA sB)
    (hsC : 0 < sC) (hsD : 0 < sD)
    (hy1 : 1 ≤ y') (hy5 : y' ≤ 5) (hw1 : (5 * y' - 3) * (sC * sD) ≤ 35 * s)
    (hw2 : 35 * s ≤ (5 * y' + 3) * (sC * sD))
    (hEr : sC * sD * Z + bC * sD - sC * bD = 7 * s * Q)
    (hI1 : sC * sB = s * sA * sD) (hI2 : s * (aD * sB - aB * sD) = sB * sD * E)
    (hdD : sD ∣ s * sB) (hdB : sB ∣ s * sD)
    (pD : ¬ (2 : ℤ) ∣ sD ∨ ¬ (2 : ℤ) ∣ aD) (pB : ¬ (2 : ℤ) ∣ sB ∨ ¬ (2 : ℤ) ∣ aB)
    (tD : ¬ (3 : ℤ) ∣ sD ∨ ¬ (3 : ℤ) ∣ aD) (tB : ¬ (3 : ℤ) ∣ sB ∨ ¬ (3 : ℤ) ∣ aB)
    (qC : ¬ (2 : ℤ) ∣ sC ∨ ¬ (2 : ℤ) ∣ bC) (qD : ¬ (2 : ℤ) ∣ sD ∨ ¬ (2 : ℤ) ∣ bD)
    (rC : ¬ (3 : ℤ) ∣ sC ∨ ¬ (3 : ℤ) ∣ bC) (rD : ¬ (3 : ℤ) ∣ sD ∨ ¬ (3 : ℤ) ∣ bD) :
    ConnectorOneRow sA sB sC sD s y' := by
  unfold ConnectorOnePair at hpair
  rcases hpair with h | h | h
  · exact connector_one_left_rows Q s E sA sB sC sD y' Z bC bD aB aD hQ2 hQ3 hs2 hs4 hE h hsC
      hsD hy1 hy5 hw1 hw2 hEr hI1 hI2 hdD hdB pD pB tD tB qC qD rC rD
  · exact (connector_one_right_empty Q s E sA sB sC sD y' Z bC bD aB aD hs2 hs4 h hsC hsD hy1
      hy5 hw1 hw2 hEr hI1 hI2 hdD hdB pD pB tD tB qC qD rC rD).elim
  · exact connector_one_mixed_rows Q s E sA sB sC sD y' Z bC bD aB aD hQ2 hQ3 hs2 hs4 hE h hsC
      hsD hy1 hy5 hw1 hw2 hEr hI1 hI2 hdD hdB pD pB tD tB qC qD rC rD

/-- The cofactor rows of a translate pair of folds at the level `a`, `a ≥ 4`, whose pure member
has the connector one: shaped lists `A, B, C, D` with denominators `s_X 7 ^ a`, a fold
`p = (A, 1, B)` of the denominator `7 ^ (2 a + 1)`, a fold `r = (C, y', D)` of the denominator
`s 7 ^ (2 a + 1)` with `1 ≤ y' ≤ 5`, `s ∈ {2, 3, 4}` and `b_r = s b_p ± 7 ^ (2 a + 1)`. The
cofactors form one of the twenty-three rows `ConnectorOneRow`, and
`s (a_D s_B - a_B s_D) = ε s_B s_D 7 ^ a`. -/
theorem connector_one_rows (a : ℕ) (ha : 4 ≤ a) {A B C D : List ℕ} (sA sB sC sD s y' : ℕ)
    (ε : ℤ) (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B)
    (hCl : oddOrb_shapedList C) (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ a) (hB : den B = sB * 7 ^ a) (hC : den C = sC * 7 ^ a)
    (hD : den D = sD * 7 ^ a) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) 1 (-1) (mat B)).q = 7 ^ (2 * a + 1))
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ (2 * a + 1))
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) 1 (-1) (mat B)).b + ε * 7 ^ (2 * a + 1)) :
    ConnectorOneRow sA sB sC sD s y' ∧
      s * ((mat D).a * sB - (mat B).a * sD) = ε * sB * sD * 7 ^ a := by
  have hQ : (0 : ℤ) < 7 ^ a := by positivity
  have hqA := mat_q_of_den hA
  have hqB := mat_q_of_den hB
  have hqC := mat_q_of_den hC
  have hqD := mat_q_of_den hD
  obtain ⟨wA1, wA2⟩ := shaped_reverse_window hAl
  obtain ⟨wB1, wB2⟩ := shaped_reverse_window hBl
  obtain ⟨wC1, wC2⟩ := shaped_reverse_window hCl
  obtain ⟨wD1, wD2⟩ := shaped_reverse_window hDl
  rw [hqA] at wA1 wA2
  rw [hqB] at wB1 wB2
  rw [hqC] at wC1 wC2
  rw [hqD] at wD1 wD2
  have pos : ∀ {w : List ℕ} {c : ℕ}, oddOrb_shapedList w → den w = c * 7 ^ a →
      (0 : ℤ) < c := by
    intro w c hw hc
    have h := shaped_q_pos hw
    rw [mat_q_of_den hc] at h
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at h
      simp at h
    · exact_mod_cast h0
  have hsB0 := pos hBl hB
  have hsC0 := pos hCl hC
  have hsD0 := pos hDl hD
  have hnu : ∀ p : ℤ, 2 ≤ p → ¬ IsUnit p := by
    intro p hp hu
    rcases Int.isUnit_iff.1 hu with h | h <;> omega
  have copb : ∀ {w : List ℕ} {c : ℕ}, den w = c * 7 ^ a → IsCoprime (mat w).b (c : ℤ) := by
    intro w c hc
    have h := b_coprime_q w
    rw [mat_q_of_den hc] at h
    exact h.of_mul_right_left
  have copa : ∀ {w : List ℕ} {c : ℕ}, den w = c * 7 ^ a → IsCoprime (mat w).a (c : ℤ) := by
    intro w c hc
    have h := a_coprime_q w
    rw [mat_q_of_den hc] at h
    exact h.of_mul_right_left
  have seven : ∀ {w : List ℕ} {c : ℕ}, den w = c * 7 ^ a → ¬ (7 : ℤ) ∣ (mat w).b := by
    intro w c hc
    have h := b_coprime_q w
    rw [mat_q_of_den hc] at h
    rcases not_dvd_both_of_coprime h (hnu 7 (by norm_num)) with h1 | h1
    · exact absurd (Dvd.dvd.mul_left (dvd_pow_self 7 (by omega)) _) h1
    · exact h1
  have hEp : (sA : ℤ) * sB * 7 ^ a + (mat A).b * sB - sA * (mat B).b = 7 * 7 ^ a := by
    have hP' := hP
    rw [junctionMat_q, hqA, hqB] at hP'
    have key : (7 : ℤ) ^ a *
        ((sA : ℤ) * sB * 7 ^ a + (mat A).b * sB - sA * (mat B).b - 7 * 7 ^ a) = 0 := by
      linear_combination hP'
    have := (mul_eq_zero.1 key).resolve_left hQ.ne'
    linarith
  have hQ2 : ¬ (2 : ℤ) ∣ 7 ^ a :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) a
  have hQ3 : ¬ (3 : ℤ) ∣ 7 ^ a :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) a
  have hpair := connector_one_pair_core (7 ^ a) (mat A).b (mat B).b sA sB hQ hQ2 hQ3
    (by positivity) (by positivity) wA1 wA2 wB1 wB2 hEp
    (not_dvd_both_of_coprime (copb hA) (hnu 2 le_rfl))
    (not_dvd_both_of_coprime (copb hB) (hnu 2 le_rfl))
    (not_dvd_both_of_coprime (copb hA) (hnu 3 (by norm_num)))
    (not_dvd_both_of_coprime (copb hB) (hnu 3 (by norm_num))) (seven hA) (seven hB)
  have hAB : (sA : ℤ) ≤ 17 ∧ (sB : ℤ) ≤ 17 := by
    unfold ConnectorOnePair at hpair
    omega
  have hEr0 : (y' : ℤ) * sC * sD * 7 ^ a + (mat C).b * sD - sC * (mat D).b = 7 * s * 7 ^ a := by
    have hR' := hR
    rw [junctionMat_q, hqC, hqD] at hR'
    have key : (7 : ℤ) ^ a *
        ((y' : ℤ) * sC * sD * 7 ^ a + (mat C).b * sD - sC * (mat D).b - 7 * s * 7 ^ a) = 0 := by
      linear_combination hR'
    have := (mul_eq_zero.1 key).resolve_left hQ.ne'
    linarith
  have hC0 : (0 : ℤ) ≤ sC := hsC0.le
  have hD0 : (0 : ℤ) ≤ sD := hsD0.le
  have a1 := mul_le_mul_of_nonneg_right wC1 hD0
  have a2 := mul_le_mul_of_nonneg_left wD2 hC0
  have a3 := mul_le_mul_of_nonneg_right wC2 hD0
  have a4 := mul_le_mul_of_nonneg_left wD1 hC0
  have hlow : (5 * (y' : ℤ) - 3) * (sC * sD) * 7 ^ a ≤ 35 * s * 7 ^ a := by linarith
  have hupp : 35 * (s : ℤ) * 7 ^ a ≤ (5 * (y' : ℤ) + 3) * (sC * sD) * 7 ^ a := by linarith
  have hw1 := le_of_mul_le_mul_right hlow hQ
  have hw2 := le_of_mul_le_mul_right hupp hQ
  have hP2 : 2 * ((sC : ℤ) * sD) ≤ (5 * (y' : ℤ) - 3) * (sC * sD) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hs4' : (s : ℤ) ≤ 4 := by exact_mod_cast hs4
  have hCD : (sC : ℤ) * sD ≤ 70 := by omega
  have hC70 : (sC : ℤ) ≤ 70 := le_trans (le_mul_of_one_le_right hC0 (by omega)) hCD
  have hD70 : (sD : ℤ) ≤ 70 := le_trans (le_mul_of_one_le_left hD0 (by omega)) hCD
  have b1 : (sC : ℤ) * sB ≤ 70 * 17 := mul_le_mul hC70 hAB.2 (by positivity) (by norm_num)
  have b2 : (s : ℤ) * sA ≤ 4 * 17 := mul_le_mul hs4' hAB.1 (by positivity) (by norm_num)
  have b3 : (s : ℤ) * sA * sD ≤ 4 * 17 * 70 := mul_le_mul b2 hD70 (by positivity) (by norm_num)
  have b4 : (7 : ℤ) ^ 5 ≤ 7 ^ (a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have b5 : (7 : ℤ) ^ 5 = 16807 := by norm_num
  have hsmall : (sC : ℤ) * sB + s * sA * sD < 7 ^ (a + 1) := by linarith
  obtain ⟨hI1, hI2⟩ :=
    (translate_of_folds a sA sB sC sD s (1 : ℤ) (y' : ℤ) ε hA hB hC hD
      (by exact_mod_cast hsB0) (by exact_mod_cast hsD0) hP hR hsmall).1 hT
  have hpos1 : (0 : ℤ) < sC * sB := mul_pos hsC0 hsB0
  have hpos2 : (0 : ℤ) ≤ s * sA * sD := by positivity
  have hI1' : (sC : ℤ) * sB = s * sA * sD := by
    rcases det_mat_unit B with h | h <;> rcases det_mat_unit D with h' | h' <;>
      rw [h, h'] at hI1 <;> linarith
  have hdD : (sD : ℤ) ∣ s * sB :=
    (copa hD).symm.dvd_of_dvd_mul_right
      ⟨s * (mat B).a + ε * sB * 7 ^ a, by linear_combination hI2⟩
  have hdB : (sB : ℤ) ∣ s * sD :=
    (copa hB).symm.dvd_of_dvd_mul_right
      ⟨s * (mat D).a - ε * sD * 7 ^ a, by linear_combination (-1 : ℤ) * hI2⟩
  refine ⟨connector_one_row_core (7 ^ a) s (ε * 7 ^ a) sA sB sC sD y' ((y' : ℤ) * 7 ^ a)
    (mat C).b (mat D).b (mat B).a (mat D).a hQ2 hQ3 (by exact_mod_cast hs2) hs4'
    (by rcases hε with rfl | rfl <;> simp) hpair hsC0 hsD0 (by exact_mod_cast hy'1)
    (by exact_mod_cast hy'5) hw1 hw2 (by linear_combination hEr0) hI1'
    (by linear_combination hI2) hdD hdB
    (not_dvd_both_of_coprime (copa hD) (hnu 2 le_rfl))
    (not_dvd_both_of_coprime (copa hB) (hnu 2 le_rfl))
    (not_dvd_both_of_coprime (copa hD) (hnu 3 (by norm_num)))
    (not_dvd_both_of_coprime (copa hB) (hnu 3 (by norm_num)))
    (not_dvd_both_of_coprime (copb hC) (hnu 2 le_rfl))
    (not_dvd_both_of_coprime (copb hD) (hnu 2 le_rfl))
    (not_dvd_both_of_coprime (copb hC) (hnu 3 (by norm_num)))
    (not_dvd_both_of_coprime (copb hD) (hnu 3 (by norm_num))), hI2⟩

/-- The case of the level `18`: a translate pair of folds of `7 ^ 37` and
`s 7 ^ 37` whose pure member has the connector one has one of the twenty-three rows. -/
theorem connector_one_rows_eighteen {A B C D : List ℕ} (sA sB sC sD s y' : ℕ) (ε : ℤ)
    (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B) (hCl : oddOrb_shapedList C)
    (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ 18) (hB : den B = sB * 7 ^ 18) (hC : den C = sC * 7 ^ 18)
    (hD : den D = sD * 7 ^ 18) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) 1 (-1) (mat B)).q = 7 ^ 37)
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ 37)
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) 1 (-1) (mat B)).b + ε * 7 ^ 37) :
    ConnectorOneRow sA sB sC sD s y' :=
  (connector_one_rows 18 (by norm_num) sA sB sC sD s y' ε hAl hBl hCl hDl hA hB hC hD hy'1
    hy'5 hs2 hs4 hε hP hR hT).1

end ZarembaSeven
