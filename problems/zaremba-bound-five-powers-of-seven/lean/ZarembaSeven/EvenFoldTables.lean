import ZarembaSeven.EvenFoldDescent

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Tables of even rows and the rows five, six and eight of the descent.

An even fold `F = L [[x, -1], [1, 0]] Rᵀ` of two words with denominators `s_L Q` and `s_R Q` into
`s_X Q ^ 2` has the row `x s_L s_R Q + b_L s_R - s_L b_R = s_X Q`. With the windows of the
reversed values, `b` prime to the denominator and `Q` odd, prime to three and divisible by seven,
the triples `(x, s_L, s_R)` lie in fixed tables for `s_X = 2, 3, 4` (`even_table_two`,
`even_table_three`, `even_table_four`). The lower left row of a translate pair gives
`s ∣ s_LB s_LD` (`left_cofactor_dvd`). In the rows of `DescentRow` with `s_B = 2` or `s = 3` the
tables and this law leave nothing: the halves `B` and `D` are never both folds of shaped lists one
level down (`rows_five_six_eight_not_folds`, `rows_five_six_eight_not_folds_nine`). -/

/-- The even rows into `2 Q ^ 2`: triples `(x, s_L, s_R)`. -/
def EvenTable2 (x sL sR : ℤ) : Prop :=
  (x = 2 ∧ sL = 1 ∧ sR = 1) ∨ (x = 1 ∧ sL = 1 ∧ sR = 3) ∨ (x = 1 ∧ sL = 3 ∧ sR = 1)

/-- The even rows into `3 Q ^ 2`: triples `(x, s_L, s_R)`. -/
def EvenTable3 (x sL sR : ℤ) : Prop :=
  (x = 3 ∧ sL = 1 ∧ sR = 1) ∨ (x = 1 ∧ sL = 1 ∧ sR = 2) ∨ (x = 2 ∧ sL = 1 ∧ sR = 2) ∨
    (x = 1 ∧ sL = 2 ∧ sR = 1) ∨ (x = 2 ∧ sL = 2 ∧ sR = 1) ∨ (x = 1 ∧ sL = 1 ∧ sR = 4) ∨
    (x = 1 ∧ sL = 4 ∧ sR = 1) ∨ (x = 1 ∧ sL = 1 ∧ sR = 5) ∨ (x = 1 ∧ sL = 5 ∧ sR = 1)

/-- The even rows into `4 Q ^ 2`: triples `(x, s_L, s_R)`. -/
def EvenTable4 (x sL sR : ℤ) : Prop :=
  (x = 4 ∧ sL = 1 ∧ sR = 1) ∨ (x = 1 ∧ sL = 1 ∧ sR = 3) ∨ (x = 1 ∧ sL = 3 ∧ sR = 1) ∨
    (x = 1 ∧ sL = 2 ∧ sR = 2) ∨ (x = 1 ∧ sL = 1 ∧ sR = 5) ∨ (x = 1 ∧ sL = 5 ∧ sR = 1) ∨
    (x = 1 ∧ sL = 1 ∧ sR = 9) ∨ (x = 1 ∧ sL = 9 ∧ sR = 1)

/-- The bounds of an even row from its lower window: `2 s_L s_R ≤ 5 s_X`, `5 x - 3 ≤ 5 s_X`,
`s_L ≤ s_L s_R` and `s_R ≤ s_L s_R`. -/
theorem even_row_bounds (x sL sR sX : ℤ) (hsL : 1 ≤ sL) (hsR : 1 ≤ sR) (hx : 1 ≤ x)
    (h1 : (5 * x - 3) * (sL * sR) ≤ 5 * sX) :
    2 * (sL * sR) ≤ 5 * sX ∧ 5 * x - 3 ≤ 5 * sX ∧ sL ≤ sL * sR ∧ sR ≤ sL * sR := by
  have hP : 1 ≤ sL * sR := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 5 * x - 5) (by linarith : (0 : ℤ) ≤ sL * sR)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 5 * x - 3) (by linarith : (0 : ℤ) ≤ sL * sR - 1)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ sL) (by linarith : (0 : ℤ) ≤ sR - 1)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ sR) (by linarith : (0 : ℤ) ≤ sL - 1)]

/-- The table of the even rows into `2 Q ^ 2`. -/
theorem even_table_two (Q x sL sR sX bL bR : ℤ) (hsX : sX = 2) (hQ : 0 < Q)
    (hQ2 : ¬ (2 : ℤ) ∣ Q) (hQ7 : (7 : ℤ) ∣ Q) (hsL : 1 ≤ sL) (hsR : 1 ≤ sR) (hx : 1 ≤ x)
    (wL1 : sL * Q ≤ 5 * bL) (wL2 : 5 * bL ≤ 4 * (sL * Q))
    (wR1 : sR * Q ≤ 5 * bR) (wR2 : 5 * bR ≤ 4 * (sR * Q))
    (hE : x * sL * sR * Q + bL * sR - sL * bR = sX * Q)
    (p2L : ¬ (2 : ℤ) ∣ sL ∨ ¬ (2 : ℤ) ∣ bL) (p2R : ¬ (2 : ℤ) ∣ sR ∨ ¬ (2 : ℤ) ∣ bR)
    (p7L : ¬ (7 : ℤ) ∣ bL) (p7R : ¬ (7 : ℤ) ∣ bR) : EvenTable2 x sL sR := by
  subst hsX
  obtain ⟨h1, -⟩ := even_fold_window Q x sL sR 2 bL bR hQ (by omega) (by omega)
    wL1 wL2 wR1 wR2 hE
  obtain ⟨b1, b2, b3, b4⟩ := even_row_bounds x sL sR 2 hsL hsR hx h1
  have hx2 : x ≤ 2 := by omega
  have hsL5 : sL ≤ 5 := by omega
  have hsR5 : sR ≤ 5 := by omega
  unfold EvenTable2
  interval_cases sL <;> interval_cases sR <;> (try (exfalso; omega)) <;>
    interval_cases x <;> first | (exfalso; omega) | simp

/-- The table of the even rows into `3 Q ^ 2`. -/
theorem even_table_three (Q x sL sR sX bL bR : ℤ) (hsX : sX = 3) (hQ : 0 < Q)
    (hQ2 : ¬ (2 : ℤ) ∣ Q) (hQ3 : ¬ (3 : ℤ) ∣ Q) (hQ7 : (7 : ℤ) ∣ Q) (hsL : 1 ≤ sL)
    (hsR : 1 ≤ sR) (hx : 1 ≤ x)
    (wL1 : sL * Q ≤ 5 * bL) (wL2 : 5 * bL ≤ 4 * (sL * Q))
    (wR1 : sR * Q ≤ 5 * bR) (wR2 : 5 * bR ≤ 4 * (sR * Q))
    (hE : x * sL * sR * Q + bL * sR - sL * bR = sX * Q)
    (p2L : ¬ (2 : ℤ) ∣ sL ∨ ¬ (2 : ℤ) ∣ bL) (p2R : ¬ (2 : ℤ) ∣ sR ∨ ¬ (2 : ℤ) ∣ bR)
    (p3L : ¬ (3 : ℤ) ∣ sL ∨ ¬ (3 : ℤ) ∣ bL) (p3R : ¬ (3 : ℤ) ∣ sR ∨ ¬ (3 : ℤ) ∣ bR)
    (p7L : ¬ (7 : ℤ) ∣ bL) (p7R : ¬ (7 : ℤ) ∣ bR) : EvenTable3 x sL sR := by
  subst hsX
  obtain ⟨h1, -⟩ := even_fold_window Q x sL sR 3 bL bR hQ (by omega) (by omega)
    wL1 wL2 wR1 wR2 hE
  obtain ⟨b1, b2, b3, b4⟩ := even_row_bounds x sL sR 3 hsL hsR hx h1
  have hx3 : x ≤ 3 := by omega
  have hsL7 : sL ≤ 7 := by omega
  have hsR7 : sR ≤ 7 := by omega
  unfold EvenTable3
  interval_cases sL <;> interval_cases sR <;> (try (exfalso; omega)) <;>
    interval_cases x <;> first | (exfalso; omega) | simp

/-- The table of the even rows into `4 Q ^ 2`. -/
theorem even_table_four (Q x sL sR sX bL bR : ℤ) (hsX : sX = 4) (hQ : 0 < Q)
    (hQ3 : ¬ (3 : ℤ) ∣ Q) (hQ7 : (7 : ℤ) ∣ Q) (hsL : 1 ≤ sL)
    (hsR : 1 ≤ sR) (hx : 1 ≤ x)
    (wL1 : sL * Q ≤ 5 * bL) (wL2 : 5 * bL ≤ 4 * (sL * Q))
    (wR1 : sR * Q ≤ 5 * bR) (wR2 : 5 * bR ≤ 4 * (sR * Q))
    (hE : x * sL * sR * Q + bL * sR - sL * bR = sX * Q)
    (p2L : ¬ (2 : ℤ) ∣ sL ∨ ¬ (2 : ℤ) ∣ bL) (p2R : ¬ (2 : ℤ) ∣ sR ∨ ¬ (2 : ℤ) ∣ bR)
    (p3L : ¬ (3 : ℤ) ∣ sL ∨ ¬ (3 : ℤ) ∣ bL) (p3R : ¬ (3 : ℤ) ∣ sR ∨ ¬ (3 : ℤ) ∣ bR)
    (p7L : ¬ (7 : ℤ) ∣ bL) (p7R : ¬ (7 : ℤ) ∣ bR) : EvenTable4 x sL sR := by
  subst hsX
  obtain ⟨h1, -⟩ := even_fold_window Q x sL sR 4 bL bR hQ (by omega) (by omega)
    wL1 wL2 wR1 wR2 hE
  obtain ⟨b1, b2, b3, b4⟩ := even_row_bounds x sL sR 4 hsL hsR hx h1
  have hx4 : x ≤ 4 := by omega
  have hsL10 : sL ≤ 10 := by omega
  have hsR10 : sR ≤ 10 := by omega
  unfold EvenTable4
  interval_cases sL <;> interval_cases sR <;> (try (exfalso; linarith)) <;>
    norm_num at p2L p2R p3L p3R ⊢ <;> interval_cases x <;> first | (exfalso; omega) | simp

/-- Two coprime integers share no divisor that is not a unit. -/
theorem not_dvd_both_of_coprime {x y p : ℤ} (h : IsCoprime x y) (hp : ¬ IsUnit p) :
    ¬ p ∣ y ∨ ¬ p ∣ x := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  exact hp (h.isUnit_of_dvd' hc.2 hc.1)

/-- The integer facts of an even fold of shaped lists at the level `k ≥ 1`: positive cofactors,
the windows of the reversed values of the halves, the even row, and the upper right entries of
the halves prime to two, three and seven where the cofactor asks it. -/
theorem even_fold_facts (k : ℕ) (hk : 1 ≤ k) {L R : List ℕ} (sL sR sX x : ℕ)
    (hLl : oddOrb_shapedList L) (hRl : oddOrb_shapedList R)
    (hL : den L = sL * 7 ^ k) (hR : den R = sR * 7 ^ k)
    (hF : (junctionMat (mat L) (x : ℤ) (-1) (mat R)).q = sX * 7 ^ (2 * k)) :
    (1 : ℤ) ≤ sL ∧ (1 : ℤ) ≤ sR ∧
      (sL : ℤ) * 7 ^ k ≤ 5 * (mat L).b ∧ 5 * (mat L).b ≤ 4 * ((sL : ℤ) * 7 ^ k) ∧
      (sR : ℤ) * 7 ^ k ≤ 5 * (mat R).b ∧ 5 * (mat R).b ≤ 4 * ((sR : ℤ) * 7 ^ k) ∧
      (x : ℤ) * sL * sR * 7 ^ k + (mat L).b * sR - sL * (mat R).b = sX * 7 ^ k ∧
      (¬ (2 : ℤ) ∣ sL ∨ ¬ (2 : ℤ) ∣ (mat L).b) ∧ (¬ (2 : ℤ) ∣ sR ∨ ¬ (2 : ℤ) ∣ (mat R).b) ∧
      (¬ (3 : ℤ) ∣ sL ∨ ¬ (3 : ℤ) ∣ (mat L).b) ∧ (¬ (3 : ℤ) ∣ sR ∨ ¬ (3 : ℤ) ∣ (mat R).b) ∧
      ¬ (7 : ℤ) ∣ (mat L).b ∧ ¬ (7 : ℤ) ∣ (mat R).b := by
  have hqL := mat_q_of_den hL
  have hqR := mat_q_of_den hR
  obtain ⟨wL1, wL2⟩ := shaped_reverse_window hLl
  obtain ⟨wR1, wR2⟩ := shaped_reverse_window hRl
  rw [hqL] at wL1 wL2
  rw [hqR] at wR1 wR2
  have pos : ∀ {w : List ℕ} {c : ℕ}, oddOrb_shapedList w → den w = c * 7 ^ k →
      (1 : ℤ) ≤ c := by
    intro w c hw hc
    have h := shaped_q_pos hw
    rw [mat_q_of_den hc] at h
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at h
      simp at h
    · exact_mod_cast h0
  have hE := even_fold_row k sL sR sX (x : ℤ) hL hR hF
  have cL := b_coprime_q L
  have cR := b_coprime_q R
  rw [hqL] at cL
  rw [hqR] at cR
  have h3 : ¬ IsUnit (3 : ℤ) := by
    rw [Int.isUnit_iff]
    norm_num
  have h7 : ¬ IsUnit (7 : ℤ) := by
    rw [Int.isUnit_iff]
    norm_num
  have d7 : (7 : ℤ) ∣ 7 ^ k := dvd_pow_self 7 (by omega)
  refine ⟨pos hLl hL, pos hRl hR, wL1, wL2, wR1, wR2, hE,
    not_two_dvd_both cL.of_mul_right_left, not_two_dvd_both cR.of_mul_right_left,
    not_dvd_both_of_coprime cL.of_mul_right_left h3,
    not_dvd_both_of_coprime cR.of_mul_right_left h3, fun h => ?_, fun h => ?_⟩
  · exact h7 (cL.of_mul_right_right.isUnit_of_dvd' h d7)
  · exact h7 (cR.of_mul_right_right.isUnit_of_dvd' h d7)

/-- The lower left row of a translate pair forces `s ∣ s_LB s_LD` when `s` is prime to `Q`. -/
theorem left_cofactor_dvd (Q s ε sLB sLD aLB aLD : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hcop : IsCoprime s Q) (hI2 : s * (sLB * aLD - sLD * aLB) = ε * sLB * sLD * Q) :
    s ∣ sLB * sLD := by
  apply hcop.dvd_of_dvd_mul_right
  refine ⟨ε * (sLB * aLD - sLD * aLB), ?_⟩
  rcases hε with rfl | rfl
  · linear_combination (-1 : ℤ) * hI2
  · linear_combination hI2

/-- The cofactor bound of the left rows: in the five cofactor triples `(s_B, s_D, s)` of
`DescentRow`, with `2 s_LB s_RB ≤ 5 s_B` and `2 s_LD s_RD ≤ 5 s_D`,
`s (s_D s_LD s_RB + s_B s_LB s_RD) ≤ 2025`. -/
theorem descent_left_small (s sB sD sLB sRB sLD sRD : ℤ)
    (hrow : (sB = 1 ∧ sD = 2 ∧ s = 2) ∨ (sB = 2 ∧ sD = 4 ∧ s = 4) ∨
      (sB = 3 ∧ sD = 6 ∧ s = 2) ∨ (sB = 3 ∧ sD = 3 ∧ s = 3) ∨ (sB = 4 ∧ sD = 4 ∧ s = 2))
    (hsLB : 1 ≤ sLB) (hsRB : 1 ≤ sRB) (hsLD : 1 ≤ sLD) (hsRD : 1 ≤ sRD)
    (hPB : 2 * (sLB * sRB) ≤ 5 * sB) (hPD : 2 * (sLD * sRD) ≤ 5 * sD) :
    s * (sD * sLD * sRB + sB * sLB * sRD) ≤ 2025 := by
  have q1 : 1 ≤ sLB * sRD := by nlinarith
  have q2 : 1 ≤ sLD * sRB := by nlinarith
  have c1 : sLD * sRB ≤ (sLB * sRB) * (sLD * sRD) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ sLD) (by linarith : (0 : ℤ) ≤ sRB))
      (by linarith : (0 : ℤ) ≤ sLB * sRD - 1)]
  have c2 : sLB * sRD ≤ (sLB * sRB) * (sLD * sRD) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℤ) ≤ sLB) (by linarith : (0 : ℤ) ≤ sRD))
      (by linarith : (0 : ℤ) ≤ sLD * sRB - 1)]
  have hB0 : 0 ≤ sLB * sRB := by nlinarith
  have hD0 : 0 ≤ sLD * sRD := by nlinarith
  rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;>
  · have hM := mul_le_mul hPB hPD (by linarith) (by norm_num)
    linarith

/-- The left rows of a translate pair at the level `2 k`, `k ≥ 4`, whose halves `B` and `D` are
folds of shaped lists at the level `k`: the row of `DescentRow`, `det L_B = det L_D`,
`s_D s_LD s_RB = s_B s_LB s_RD`, `s (s_LB a_LD - s_LD a_LB) = ε s_LB s_LD 7 ^ k` and
`s ∣ s_LB s_LD`. -/
theorem even_descent_left (k : ℕ) (hk : 4 ≤ k) {A B C D LB RB LD RD : List ℕ}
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
    (hmD : mat D = junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)) :
    DescentRow sA sB sC sD s y y' ∧ det (mat LB) = det (mat LD) ∧
      (sD : ℤ) * sLD * sRB = sB * sLB * sRD ∧
      (s : ℤ) * (sLB * (mat LD).a - sLD * (mat LB).a) = ε * sLB * sLD * 7 ^ k ∧
      (s : ℤ) ∣ sLB * sLD := by
  obtain ⟨hrow, hI2⟩ := descent_rows (2 * k) (by omega) sA sB sC sD s y y' ε hAl hBl hCl hDl
    hA hB hC hD hy2 hy5 hy'1 hy'5 hs2 hs4 hε hP hR hT
  have hQ : (0 : ℤ) < 7 ^ k := by positivity
  have hqB := mat_q_of_den hB
  have hqD := mat_q_of_den hD
  rw [hmB] at hqB hI2
  rw [hmD] at hqD hI2
  obtain ⟨fB1, fB2, fB3, fB4, fB5, fB6, fB7, -⟩ :=
    even_fold_facts k (by omega) sLB sRB sB xB hLBl hRBl hLB hRB hqB
  obtain ⟨fD1, fD2, fD3, fD4, fD5, fD6, fD7, -⟩ :=
    even_fold_facts k (by omega) sLD sRD sD xD hLDl hRDl hLD hRD hqD
  have hxB' : (1 : ℤ) ≤ xB := by exact_mod_cast hxB
  have hxD' : (1 : ℤ) ≤ xD := by exact_mod_cast hxD
  obtain ⟨wB, -⟩ := even_fold_window (7 ^ k) xB sLB sRB sB (mat LB).b (mat RB).b hQ
    (by positivity) (by positivity) fB3 fB4 fB5 fB6 fB7
  obtain ⟨wD, -⟩ := even_fold_window (7 ^ k) xD sLD sRD sD (mat LD).b (mat RD).b hQ
    (by positivity) (by positivity) fD3 fD4 fD5 fD6 fD7
  obtain ⟨pB, -, -, -⟩ := even_row_bounds xB sLB sRB sB fB1 fB2 hxB' wB
  obtain ⟨pD, -, -, -⟩ := even_row_bounds xD sLD sRD sD fD1 fD2 hxD' wD
  have hrow' : ((sB : ℤ) = 1 ∧ (sD : ℤ) = 2 ∧ (s : ℤ) = 2) ∨
      ((sB : ℤ) = 2 ∧ (sD : ℤ) = 4 ∧ (s : ℤ) = 4) ∨ ((sB : ℤ) = 3 ∧ (sD : ℤ) = 6 ∧ (s : ℤ) = 2) ∨
      ((sB : ℤ) = 3 ∧ (sD : ℤ) = 3 ∧ (s : ℤ) = 3) ∨
      ((sB : ℤ) = 4 ∧ (sD : ℤ) = 4 ∧ (s : ℤ) = 2) := by
    unfold DescentRow at hrow
    rcases hrow with ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ |
      ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ |
      ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ |
      ⟨-, h2, -, h4, h5, -, -⟩ <;>
      simp [h2, h4, h5]
  have hsm := descent_left_small s sB sD sLB sRB sLD sRD hrow' fB1 fB2 fD1 fD2 pB pD
  have h2401 : (7 : ℤ) ^ 4 ≤ 7 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hsmall : (s : ℤ) * (sD * sLD * sRB + sB * sLB * sRD) < 7 ^ k := by
    norm_num at h2401
    linarith
  have hsB0 : (0 : ℤ) < sB := by omega
  have hsD0 : (0 : ℤ) < sD := by omega
  have hs0 : (0 : ℤ) < s := by omega
  obtain ⟨hI1, hI2k⟩ := even_left_rows (7 ^ k) s ε sB sD sLB sRB sLD sRD xB xD (mat LB)
    (mat RB) (mat LD) (mat RD) hQ (mat_q_of_den hLB) (mat_q_of_den hRB) (mat_q_of_den hLD)
    (mat_q_of_den hRD) (by rw [hqB]; ring) (by rw [hqD]; ring) (det_mat_unit LB)
    (det_mat_unit LD) hs0 hsB0 hsD0 (by positivity) (by positivity) (by positivity)
    (by positivity) hsmall (by rw [hI2]; ring)
  have hP1 : (0 : ℤ) < sD * sLD * sRB := by positivity
  have hP2 : (0 : ℤ) < sB * sLB * sRD := by positivity
  have hdet : det (mat LB) = det (mat LD) := by
    rcases det_mat_unit LB with h | h <;> rcases det_mat_unit LD with h' | h' <;>
      rw [h, h'] at hI1 <;> rw [h, h'] <;> (exfalso; linarith)
  have hI1' : (sD : ℤ) * sLD * sRB = sB * sLB * sRD := by
    rcases det_mat_unit LD with h | h <;> rw [hdet, h] at hI1 <;> linarith
  have hcop : IsCoprime (s : ℤ) (7 ^ k) := by
    have h7 : IsCoprime (s : ℤ) 7 := by
      have hs : s = 2 ∨ s = 3 ∨ s = 4 := by omega
      rcases hs with rfl | rfl | rfl <;> exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
    exact h7.pow_right
  exact ⟨hrow, hdet, hI1', hI2k, left_cofactor_dvd (7 ^ k) s ε sLB sLD (mat LB).a (mat LD).a hε
    hcop hI2k⟩

/-- No pair of rows of the tables into `2 Q ^ 2` and `4 Q ^ 2` has `4 ∣ s_L s_L'`. -/
theorem rows_five_six_core (x1 sL1 sR1 x2 sL2 sR2 : ℤ) (t1 : EvenTable2 x1 sL1 sR1)
    (t2 : EvenTable4 x2 sL2 sR2) (hdv : (4 : ℤ) ∣ sL1 * sL2) : False := by
  unfold EvenTable2 at t1
  unfold EvenTable4 at t2
  rcases t1 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;>
    rcases t2 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ |
      ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega

/-- No two rows of the table into `3 Q ^ 2` have `3 ∣ s_L s_L'`. -/
theorem row_eight_core (x1 sL1 sR1 x2 sL2 sR2 : ℤ) (t1 : EvenTable3 x1 sL1 sR1)
    (t2 : EvenTable3 x2 sL2 sR2) (hdv : (3 : ℤ) ∣ sL1 * sL2) : False := by
  unfold EvenTable3 at t1 t2
  rcases t1 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ |
      ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;>
    rcases t2 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ |
      ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> omega

/-- In the rows of `DescentRow` with `s_B = 2` (rows five and six) or `s = 3` (row eight), at the
level `2 k`, `k ≥ 4`, the halves `B` and `D` of a translate pair of folds are never both folds of
shaped lists at the level `k`. -/
theorem rows_five_six_eight_not_folds (k : ℕ) (hk : 4 ≤ k) {A B C D LB RB LD RD : List ℕ}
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
    (hsel : sB = 2 ∨ s = 3)
    (hLBl : oddOrb_shapedList LB) (hRBl : oddOrb_shapedList RB) (hLDl : oddOrb_shapedList LD)
    (hRDl : oddOrb_shapedList RD)
    (hLB : den LB = sLB * 7 ^ k) (hRB : den RB = sRB * 7 ^ k) (hLD : den LD = sLD * 7 ^ k)
    (hRD : den RD = sRD * 7 ^ k) (hxB : 1 ≤ xB) (hxD : 1 ≤ xD)
    (hmB : mat B = junctionMat (mat LB) (xB : ℤ) (-1) (mat RB))
    (hmD : mat D = junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)) : False := by
  obtain ⟨hrow, -, -, -, hdv⟩ := even_descent_left k hk sA sB sC sD s y y' sLB sRB sLD sRD xB xD ε
    hAl hBl hCl hDl hA hB hC hD hy2 hy5 hy'1 hy'5 hs2 hs4 hε hP hR hT hLBl hRBl hLDl hRDl hLB hRB
    hLD hRD hxB hxD hmB hmD
  have hr : ((sB : ℤ) = 2 ∧ (sD : ℤ) = 4 ∧ (s : ℤ) = 4) ∨
      ((sB : ℤ) = 3 ∧ (sD : ℤ) = 3 ∧ (s : ℤ) = 3) := by
    unfold DescentRow at hrow
    rcases hrow with ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ |
      ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ |
      ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ |
      ⟨-, h2, -, h4, h5, -, -⟩ <;>
      first | (exfalso; omega) | simp [h2, h4, h5]
  have hQ : (0 : ℤ) < 7 ^ k := by positivity
  have hQ2 : ¬ (2 : ℤ) ∣ 7 ^ k :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) k
  have hQ3 : ¬ (3 : ℤ) ∣ 7 ^ k :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) k
  have hQ7 : (7 : ℤ) ∣ 7 ^ k := dvd_pow_self 7 (by omega)
  have hqB := mat_q_of_den hB
  have hqD := mat_q_of_den hD
  rw [hmB] at hqB
  rw [hmD] at hqD
  obtain ⟨fB1, fB2, fB3, fB4, fB5, fB6, fB7, fB8, fB9, fB10, fB11, fB12, fB13⟩ :=
    even_fold_facts k (by omega) sLB sRB sB xB hLBl hRBl hLB hRB hqB
  obtain ⟨fD1, fD2, fD3, fD4, fD5, fD6, fD7, fD8, fD9, fD10, fD11, fD12, fD13⟩ :=
    even_fold_facts k (by omega) sLD sRD sD xD hLDl hRDl hLD hRD hqD
  have hxB' : (1 : ℤ) ≤ xB := by exact_mod_cast hxB
  have hxD' : (1 : ℤ) ≤ xD := by exact_mod_cast hxD
  rcases hr with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · exact rows_five_six_core xB sLB sRB xD sLD sRD
      (even_table_two (7 ^ k) xB sLB sRB sB (mat LB).b (mat RB).b e1 hQ hQ2 hQ7 fB1 fB2 hxB'
        fB3 fB4 fB5 fB6 fB7 fB8 fB9 fB12 fB13)
      (even_table_four (7 ^ k) xD sLD sRD sD (mat LD).b (mat RD).b e2 hQ hQ3 hQ7 fD1 fD2 hxD'
        fD3 fD4 fD5 fD6 fD7 fD8 fD9 fD10 fD11 fD12 fD13)
      (by rw [← e3]; exact hdv)
  · exact row_eight_core xB sLB sRB xD sLD sRD
      (even_table_three (7 ^ k) xB sLB sRB sB (mat LB).b (mat RB).b e1 hQ hQ2 hQ3 hQ7 fB1 fB2
        hxB' fB3 fB4 fB5 fB6 fB7 fB8 fB9 fB10 fB11 fB12 fB13)
      (even_table_three (7 ^ k) xD sLD sRD sD (mat LD).b (mat RD).b e2 hQ hQ2 hQ3 hQ7 fD1 fD2
        hxD' fD3 fD4 fD5 fD6 fD7 fD8 fD9 fD10 fD11 fD12 fD13)
      (by rw [← e3]; exact hdv)

/-- The case of the level `18`: in the rows five, six and eight of `DescentRow` of a
translate pair of folds of `7 ^ 37` and `s 7 ^ 37`, the halves `B` and `D` of denominators
`s_B 7 ^ 18` and `s_D 7 ^ 18` are never both folds of shaped lists at the level `9`. -/
theorem rows_five_six_eight_not_folds_nine {A B C D LB RB LD RD : List ℕ}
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
    (hsel : sB = 2 ∨ s = 3)
    (hLBl : oddOrb_shapedList LB) (hRBl : oddOrb_shapedList RB) (hLDl : oddOrb_shapedList LD)
    (hRDl : oddOrb_shapedList RD)
    (hLB : den LB = sLB * 7 ^ 9) (hRB : den RB = sRB * 7 ^ 9) (hLD : den LD = sLD * 7 ^ 9)
    (hRD : den RD = sRD * 7 ^ 9) (hxB : 1 ≤ xB) (hxD : 1 ≤ xD)
    (hmB : mat B = junctionMat (mat LB) (xB : ℤ) (-1) (mat RB))
    (hmD : mat D = junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)) : False := by
  have e1 : 2 * 9 = 18 := by norm_num
  have e2 : 2 * (2 * 9) + 1 = 37 := by norm_num
  exact rows_five_six_eight_not_folds 9 (by norm_num) sA sB sC sD s y y' sLB sRB sLD sRD xB xD ε hAl
    hBl hCl hDl (by rw [e1]; exact hA) (by rw [e1]; exact hB) (by rw [e1]; exact hC)
    (by rw [e1]; exact hD) hy2 hy5 hy'1 hy'5 hs2 hs4 hε (by rw [e2]; exact hP)
    (by rw [e2]; exact hR) (by rw [e2]; exact hT) hsel hLBl hRBl hLDl hRDl hLB hRB hLD hRD hxB hxD
    hmB hmD

end ZarembaSeven
