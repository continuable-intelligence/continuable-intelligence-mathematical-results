import ZarembaSeven.ConnectorOneUnitTranslate

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The lift of a translate pair through the connector one.

Let `A, B, C, D` have the upper left entries `s_A Q`, `s Q`, `s_A Q`, `Q` and put
`H₁ = s b_A - (7 - s_A s) Q - s_A b_B`, `H₂ = b_C - (7 s - y s_A) Q - s_A b_D` and
`H = a_B - s a_D + ε Q`. The folds `p = A [[1, -1], [1, 0]] Bᵀ` and `r = C [[y, -1], [1, 0]] Dᵀ`
satisfy `q_p - 7 Q ^ 2 = Q H₁`, `q_r - 7 s Q ^ 2 = Q H₂` and
`b_r - s b_p - 7 ε Q ^ 2 = a_D H₂ - a_B H₁ - 7 Q H + s_A (det B - det D)`. So a pair `(B, D)`
with `a_B = s a_D - ε Q` and `det B = det D` lifts to a translate pair of folds of `7 Q ^ 2` and
`s 7 Q ^ 2`, and the halves `A`, `C` are fixed by `H₁ = H₂ = 0` (`connector_one_lift`,
`connector_one_lift_thirty_seven`).

Conversely, in the four rows of `ConnectorOneRow` with `s_D = 1` the pair `(B, D)` has
`det B = det D`, `7 ^ a` divides `s b_B - b_D`, and the windows of the four shaped halves fix the
quotient: it is `1` in the row `(3, 2, 3, 1, 2, 5)`, `6` in the row `(4, 3, 4, 1, 3, 5)`, `2` in
the row `(5, 2, 5, 1, 2, 3)`, and the row `(5, 3, 5, 1, 3, 4)` is empty
(`connector_one_lift_row_core`, `connector_one_unit_lift_rows`); in the row
`(4, 3, 4, 1, 3, 5)` the determinant of `B` is `-ε` (`connector_one_lift_sign`). At the level
`18` these are the rows of a translate pair of `7 ^ 37` (`connector_one_unit_lift_thirty_seven`).

Decide sites: none. -/

/-- Every power of seven is one more than a multiple of three. -/
theorem seven_pow_eq_one_add_three_mul (a : ℕ) : ∃ k : ℤ, (7 : ℤ) ^ a = 1 + 3 * k := by
  induction a with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨2 + 7 * k, by rw [pow_succ, hk]; ring⟩

/-- A pair `(B, D)` with `a_B = s a_D - ε Q` and `det B = det D`, and halves `A`, `C` with
`s b_A = (7 - s_A s) Q + s_A b_B` and `b_C = (7 s - y s_A) Q + s_A b_D`, give the folds
`p = A [[1, -1], [1, 0]] Bᵀ` of the denominator `7 Q ^ 2` and `r = C [[y, -1], [1, 0]] Dᵀ` of the
denominator `s 7 Q ^ 2` with `b_r = s b_p + ε 7 Q ^ 2`. -/
theorem connector_one_lift (Q s sA y ε : ℤ) (A B C D : Mat) (hqA : A.q = sA * Q)
    (hqB : B.q = s * Q) (hqC : C.q = sA * Q) (hqD : D.q = Q)
    (h1 : s * A.b = (7 - sA * s) * Q + sA * B.b)
    (h2 : C.b = (7 * s - y * sA) * Q + sA * D.b)
    (hp : B.a = s * D.a - ε * Q) (hd : det B = det D) :
    (junctionMat A 1 (-1) B).q = 7 * Q ^ 2 ∧
      (junctionMat C y (-1) D).q = s * (7 * Q ^ 2) ∧
      (junctionMat C y (-1) D).b = s * (junctionMat A 1 (-1) B).b + ε * (7 * Q ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [junctionMat_q, hqA, hqB]
    linear_combination Q * h1
  · rw [junctionMat_q, hqC, hqD]
    linear_combination Q * h2
  · rw [junctionMat_b, junctionMat_b, hqA, hqC]
    simp only [det] at hd
    rw [hqB, hqD] at hd
    linear_combination D.a * h2 - B.a * h1 - 7 * Q * hp + sA * hd

/-- The lift at the level `18`: a pair `(B, D)` of `s 7 ^ 18` and `7 ^ 18` with
`a_B = s a_D - ε 7 ^ 18` and `det B = det D`, and halves `A`, `C` of `s_A 7 ^ 18` with the upper
right entries fixed by the two rows, give folds of `7 ^ 37` and `s 7 ^ 37` with
`b_r = s b_p + ε 7 ^ 37`. -/
theorem connector_one_lift_thirty_seven {A B C D : List ℕ} (sA s y : ℕ) (ε : ℤ)
    (hA : den A = sA * 7 ^ 18) (hB : den B = s * 7 ^ 18) (hC : den C = sA * 7 ^ 18)
    (hD : den D = 7 ^ 18)
    (h1 : (s : ℤ) * (mat A).b = (7 - (sA : ℤ) * s) * 7 ^ 18 + sA * (mat B).b)
    (h2 : (mat C).b = (7 * (s : ℤ) - y * sA) * 7 ^ 18 + sA * (mat D).b)
    (hp : (mat B).a = s * (mat D).a - ε * 7 ^ 18) (hd : det (mat B) = det (mat D)) :
    (junctionMat (mat A) 1 (-1) (mat B)).q = 7 ^ 37 ∧
      (junctionMat (mat C) (y : ℤ) (-1) (mat D)).q = s * 7 ^ 37 ∧
      (junctionMat (mat C) (y : ℤ) (-1) (mat D)).b =
        s * (junctionMat (mat A) 1 (-1) (mat B)).b + ε * 7 ^ 37 := by
  have e : (7 : ℤ) ^ 37 = 7 * (7 ^ 18) ^ 2 := by norm_num
  have hqD : (mat D).q = 7 ^ 18 := by
    rw [(mat_den D).1, hD]
    push_cast
  rw [e]
  exact connector_one_lift (7 ^ 18) s sA y ε (mat A) (mat B) (mat C) (mat D)
    (mat_q_of_den hA) (mat_q_of_den hB) (mat_q_of_den hC) hqD h1 h2 hp hd

/-- The windows `s_X Q ≤ 5 b_X ≤ 4 s_X Q` of the four halves fix `j = (s b_B - b_D) / Q` in the
four rows of the connector one with `s_D = 1`, `5` not dividing `Q`; the row `(5, 3, 4)` is
empty. -/
theorem connector_one_lift_row_core (Q bA bB bC bD j sA s y : ℤ) (hQ : 0 < Q)
    (h5 : ¬ (5 : ℤ) ∣ Q)
    (wA1 : sA * Q ≤ 5 * bA) (wA2 : 5 * bA ≤ 4 * (sA * Q))
    (wB1 : s * Q ≤ 5 * bB) (wB2 : 5 * bB ≤ 4 * (s * Q))
    (wC1 : sA * Q ≤ 5 * bC) (wC2 : 5 * bC ≤ 4 * (sA * Q))
    (wD1 : Q ≤ 5 * bD) (wD2 : 5 * bD ≤ 4 * Q)
    (hrow : (sA = 3 ∧ s = 2 ∧ y = 5) ∨ (sA = 4 ∧ s = 3 ∧ y = 5) ∨ (sA = 5 ∧ s = 2 ∧ y = 3) ∨
      (sA = 5 ∧ s = 3 ∧ y = 4))
    (h1 : sA * s * Q + bA * s - sA * bB = 7 * Q)
    (h2 : y * sA * Q + bC - sA * bD = 7 * s * Q)
    (hj : s * bB - bD = Q * j) :
    (sA = 3 ∧ s = 2 ∧ y = 5 ∧ j = 1) ∨ (sA = 4 ∧ s = 3 ∧ y = 5 ∧ j = 6) ∨
      (sA = 5 ∧ s = 2 ∧ y = 3 ∧ j = 2) := by
  rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have sD : 5 * bD < 4 * Q :=
      lt_of_le_of_ne wD2 (fun h => h5 ⟨4 * bD - 3 * Q, by linarith⟩)
    have sC : 3 * Q < 5 * bC :=
      lt_of_le_of_ne wC1 (fun h => h5 ⟨2 * bC - Q, by linarith⟩)
    have l1 := lt_of_mul_lt_mul_left (show Q * 0 < Q * j by linarith) hQ.le
    have l2 := lt_of_mul_lt_mul_left (show Q * j < Q * 2 by linarith) hQ.le
    left
    exact ⟨rfl, rfl, rfl, by omega⟩
  · have sA : 4 * Q < 5 * bA :=
      lt_of_le_of_ne wA1 (fun h => h5 ⟨4 * bA - 3 * Q, by linarith⟩)
    have sD : Q < 5 * bD := lt_of_le_of_ne wD1 (fun h => h5 ⟨bD, by linarith⟩)
    have l1 := lt_of_mul_lt_mul_left (show Q * 5 < Q * j by linarith) hQ.le
    have l2 := lt_of_mul_lt_mul_left (show Q * j < Q * 7 by linarith) hQ.le
    right
    left
    exact ⟨rfl, rfl, rfl, by omega⟩
  · have l1 := lt_of_mul_lt_mul_left (show Q * 1 < Q * j by linarith) hQ.le
    have l2 := lt_of_mul_lt_mul_left (show Q * j < Q * 3 by linarith) hQ.le
    right
    right
    exact ⟨rfl, rfl, rfl, by omega⟩
  · have wD3 : 5 * bD ≤ 3 * Q := by linarith
    have sD3 : 5 * bD < 3 * Q :=
      lt_of_le_of_ne wD3 (fun h => h5 ⟨2 * bD - Q, by linarith⟩)
    have sD : Q < 5 * bD := lt_of_le_of_ne wD1 (fun h => h5 ⟨bD, by linarith⟩)
    have l1 := lt_of_mul_lt_mul_left (show Q * 6 < Q * j by linarith) hQ.le
    have l2 := lt_of_mul_lt_mul_left (show Q * j < Q * 7 by linarith) hQ.le
    omega

/-- The sign of the row `(4, 3, 4, 1, 3, 5)`: a matrix `X` of determinant `± 1` with `q_X = 3 Q`,
`Q ≡ 1 (mod 3)`, `a_X = 3 a_Y - ε Q` and `3 b = 4 b_X - 5 Q` for an integer `b` has
`det X = -ε`. -/
theorem connector_one_lift_sign (Q : ℤ) (X Y : Mat) (bA ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hk : ∃ k : ℤ, Q = 1 + 3 * k) (hdX : det X = 1 ∨ det X = -1)
    (hq : X.q = 3 * Q) (hpair : X.a = 3 * Y.a - ε * Q) (h1 : 3 * bA = 4 * X.b - 5 * Q) :
    det X = -ε := by
  obtain ⟨k, hk⟩ := hk
  have h3 : (3 : ℤ) ∣ det X + ε := by
    refine ⟨Q * X.s - Y.a * X.b + ε * (bA - X.b + 5 * k + 2 + k * X.b), ?_⟩
    have hd : det X = 3 * Q * X.s - X.a * X.b := by
      simp only [det]
      rw [hq]
    linear_combination hd - X.b * hpair + (ε * X.b + 5 * ε) * hk - ε * h1
  rcases hdX with h | h <;> rcases hε with h' | h' <;> omega

/-- The rows of the lift: in the four rows of `ConnectorOneRow` with `s_D = 1` a translate pair of
folds of `7 ^ (2 a + 1)` and `s 7 ^ (2 a + 1)` whose pure member has the connector one has
`a_B = s a_D - ε 7 ^ a`, `det B = det D`, upper right entries of `A` and `C` fixed by `B` and
`D`, and `s b_B - b_D = j 7 ^ a` with `j = 1`, `6` or `2` in the three rows that are not empty;
in the row with `s = 3` also `det B = -ε`. -/
theorem connector_one_unit_lift_rows (a : ℕ) (ha : 4 ≤ a) {A B C D : List ℕ}
    (sA sB sC sD s y' : ℕ) (ε : ℤ) (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B)
    (hCl : oddOrb_shapedList C) (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ a) (hB : den B = sB * 7 ^ a) (hC : den C = sC * 7 ^ a)
    (hD : den D = sD * 7 ^ a) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) 1 (-1) (mat B)).q = 7 ^ (2 * a + 1))
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ (2 * a + 1))
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) 1 (-1) (mat B)).b + ε * 7 ^ (2 * a + 1)) (hD1 : sD = 1) :
    sC = sA ∧ sB = s ∧ (mat B).a = s * (mat D).a - ε * 7 ^ a ∧ det (mat B) = det (mat D) ∧
      ((sA = 3 ∧ s = 2 ∧ y' = 5 ∧ 2 * (mat A).b = 3 * (mat B).b + 7 ^ a ∧
          (mat C).b = 3 * (mat D).b - 7 ^ a ∧ 2 * (mat B).b - (mat D).b = 7 ^ a) ∨
        (sA = 4 ∧ s = 3 ∧ y' = 5 ∧ 3 * (mat A).b = 4 * (mat B).b - 5 * 7 ^ a ∧
          (mat C).b = 4 * (mat D).b + 7 ^ a ∧ 3 * (mat B).b - (mat D).b = 6 * 7 ^ a ∧
          det (mat B) = -ε) ∨
        (sA = 5 ∧ s = 2 ∧ y' = 3 ∧ 2 * (mat A).b = 5 * (mat B).b - 3 * 7 ^ a ∧
          (mat C).b = 5 * (mat D).b - 7 ^ a ∧ 2 * (mat B).b - (mat D).b = 2 * 7 ^ a)) := by
  obtain ⟨hrow, hI2⟩ := connector_one_rows a ha sA sB sC sD s y' ε hAl hBl hCl hDl hA hB hC hD
    hy'1 hy'5 hs2 hs4 hε hP hR hT
  subst hD1
  have hcase : sC = sA ∧ sB = s ∧ ((sA = 3 ∧ s = 2 ∧ y' = 5) ∨ (sA = 4 ∧ s = 3 ∧ y' = 5) ∨
      (sA = 5 ∧ s = 2 ∧ y' = 3) ∨ (sA = 5 ∧ s = 3 ∧ y' = 4)) := by
    unfold ConnectorOneRow at hrow
    omega
  obtain ⟨hCA, hBs, hrow'⟩ := hcase
  subst sC
  subst sB
  have hQ : (0 : ℤ) < 7 ^ a := by positivity
  have hqA := mat_q_of_den hA
  have hqB := mat_q_of_den hB
  have hqC := mat_q_of_den hC
  have hqD : (mat D).q = 7 ^ a := by
    rw [mat_q_of_den hD]
    push_cast
    ring
  have hsA0 : (0 : ℤ) < sA := by omega
  have hs0 : (0 : ℤ) < s := by omega
  have b4 : (7 : ℤ) ^ 5 ≤ 7 ^ (a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have b5 : (7 : ℤ) ^ 5 = 16807 := by norm_num
  have hm : (sA : ℤ) * s ≤ 5 * 3 :=
    mul_le_mul (by omega) (by omega) hs0.le (by norm_num)
  obtain ⟨hI1, -⟩ := (translate_of_folds a sA s sA 1 s (1 : ℤ) (y' : ℤ) ε hA hB hC hD
    (by omega) (by norm_num) hP hR (by push_cast; linarith only [hm, b4, b5])).1 hT
  have hdet : det (mat B) = det (mat D) := by
    push_cast at hI1
    have h0 : (det (mat B) - det (mat D)) * ((sA : ℤ) * s) = 0 := by
      linear_combination (-1 : ℤ) * hI1
    have h1 := (mul_eq_zero.1 h0).resolve_right (mul_pos hsA0 hs0).ne'
    linear_combination h1
  have hpair : (mat B).a = s * (mat D).a - ε * 7 ^ a := by
    push_cast at hI2
    have key : (s : ℤ) * ((mat D).a * s - (mat B).a - ε * 7 ^ a) = 0 := by
      linear_combination hI2
    have h0 := (mul_eq_zero.1 key).resolve_left hs0.ne'
    linear_combination (-1 : ℤ) * h0
  have h1 : (sA : ℤ) * s * 7 ^ a + (mat A).b * s - sA * (mat B).b = 7 * 7 ^ a := by
    have hP' := hP
    rw [junctionMat_q, hqA, hqB] at hP'
    have key : (7 : ℤ) ^ a *
        ((sA : ℤ) * s * 7 ^ a + (mat A).b * s - sA * (mat B).b - 7 * 7 ^ a) = 0 := by
      linear_combination hP'
    have h0 := (mul_eq_zero.1 key).resolve_left hQ.ne'
    linear_combination h0
  have h2 : (y' : ℤ) * sA * 7 ^ a + (mat C).b - sA * (mat D).b = 7 * s * 7 ^ a := by
    have hR' := hR
    rw [junctionMat_q, hqC, hqD] at hR'
    have key : (7 : ℤ) ^ a *
        ((y' : ℤ) * sA * 7 ^ a + (mat C).b - sA * (mat D).b - 7 * s * 7 ^ a) = 0 := by
      linear_combination hR'
    have h0 := (mul_eq_zero.1 key).resolve_left hQ.ne'
    linear_combination h0
  have hdvd : (7 : ℤ) ^ a ∣ (s * (mat B).b - (mat D).b) * (mat D).a := by
    refine ⟨s * (mat B).s + ε * (mat B).b - (mat D).s, ?_⟩
    have hd := hdet
    simp only [det] at hd
    rw [hqB, hqD] at hd
    linear_combination (-1 : ℤ) * hd - (mat B).b * hpair
  have hcop : IsCoprime ((7 : ℤ) ^ a) (mat D).a := by
    have h := a_coprime_q D
    rw [hqD] at h
    exact h.symm
  obtain ⟨j, hj⟩ := hcop.dvd_of_dvd_mul_right hdvd
  obtain ⟨wA1, wA2⟩ := shaped_reverse_window hAl
  obtain ⟨wB1, wB2⟩ := shaped_reverse_window hBl
  obtain ⟨wC1, wC2⟩ := shaped_reverse_window hCl
  obtain ⟨wD1, wD2⟩ := shaped_reverse_window hDl
  rw [hqA] at wA1 wA2
  rw [hqB] at wB1 wB2
  rw [hqC] at wC1 wC2
  rw [hqD] at wD1 wD2
  have h5 : ¬ (5 : ℤ) ∣ 7 ^ a :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) a
  have hcore := connector_one_lift_row_core (7 ^ a) (mat A).b (mat B).b (mat C).b (mat D).b j
    sA s y' hQ h5 wA1 wA2 wB1 wB2 wC1 wC2 wD1 wD2 (by omega) h1 h2 hj
  refine ⟨rfl, rfl, hpair, hdet, ?_⟩
  rcases hcore with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · refine Or.inl ⟨by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3, ?_, ?_, ?_⟩
    · rw [e1, e2] at h1
      linear_combination h1
    · rw [e1, e2, e3] at h2
      linear_combination h2
    · rw [e2, e4] at hj
      linear_combination hj
  · have h1' : 3 * (mat A).b = 4 * (mat B).b - 5 * 7 ^ a := by
      rw [e1, e2] at h1
      linear_combination h1
    refine Or.inr (Or.inl ⟨by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3, h1',
      ?_, ?_, ?_⟩)
    · rw [e1, e2, e3] at h2
      linear_combination h2
    · rw [e2, e4] at hj
      linear_combination hj
    · exact connector_one_lift_sign (7 ^ a) (mat B) (mat D) (mat A).b ε hε
        (seven_pow_eq_one_add_three_mul a) (det_mat_unit B) (by rw [hqB, e2])
        (by rw [hpair, e2]) h1'
  · refine Or.inr (Or.inr ⟨by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3, ?_, ?_,
      ?_⟩)
    · rw [e1, e2] at h1
      linear_combination h1
    · rw [e1, e2, e3] at h2
      linear_combination h2
    · rw [e2, e4] at hj
      linear_combination hj

/-- The rows of the lift at the level `18`: a translate pair of folds of `7 ^ 37` and `s 7 ^ 37`
whose pure member has the connector one, in a row with `s_D = 1`, has the pair `(B, D)` at the
level `18` with `det B = det D`, the halves `A`, `C` fixed by `B` and `D`, and one of the
three rows that are not empty. -/
theorem connector_one_unit_lift_thirty_seven {A B C D : List ℕ} (sA sB sC sD s y' : ℕ) (ε : ℤ)
    (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B) (hCl : oddOrb_shapedList C)
    (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ 18) (hB : den B = sB * 7 ^ 18) (hC : den C = sC * 7 ^ 18)
    (hD : den D = sD * 7 ^ 18) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) 1 (-1) (mat B)).q = 7 ^ 37)
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ 37)
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) 1 (-1) (mat B)).b + ε * 7 ^ 37) (hD1 : sD = 1) :
    sC = sA ∧ sB = s ∧ (mat B).a = s * (mat D).a - ε * 7 ^ 18 ∧ det (mat B) = det (mat D) ∧
      ((sA = 3 ∧ s = 2 ∧ y' = 5 ∧ 2 * (mat A).b = 3 * (mat B).b + 7 ^ 18 ∧
          (mat C).b = 3 * (mat D).b - 7 ^ 18 ∧ 2 * (mat B).b - (mat D).b = 7 ^ 18) ∨
        (sA = 4 ∧ s = 3 ∧ y' = 5 ∧ 3 * (mat A).b = 4 * (mat B).b - 5 * 7 ^ 18 ∧
          (mat C).b = 4 * (mat D).b + 7 ^ 18 ∧ 3 * (mat B).b - (mat D).b = 6 * 7 ^ 18 ∧
          det (mat B) = -ε) ∨
        (sA = 5 ∧ s = 2 ∧ y' = 3 ∧ 2 * (mat A).b = 5 * (mat B).b - 3 * 7 ^ 18 ∧
          (mat C).b = 5 * (mat D).b - 7 ^ 18 ∧ 2 * (mat B).b - (mat D).b = 2 * 7 ^ 18)) := by
  have e2 : 2 * 18 + 1 = 37 := by norm_num
  exact connector_one_unit_lift_rows 18 (by norm_num) sA sB sC sD s y' ε hAl hBl hCl hDl hA hB hC
    hD hy'1 hy'5 hs2 hs4 hε (by rw [e2]; exact hP) (by rw [e2]; exact hR) (by rw [e2]; exact hT)
    hD1

end ZarembaSeven
