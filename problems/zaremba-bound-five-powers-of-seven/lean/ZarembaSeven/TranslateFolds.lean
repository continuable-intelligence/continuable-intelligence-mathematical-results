import ZarembaSeven.TranslateReduced

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Translate pairs of folds at one level.

For a fold `F = X [[x, -1], [1, 0]] Yᵀ` the entries satisfy `b_F q_Y - q_F a_Y = - q_X det Y`
(`fold_cross`). For two folds `p = (A, y, B)` with `q_p = 7 Q ^ 2` and `r = (C, y', D)` with
`q_r = s 7 Q ^ 2` and `q_X = s_X Q` this gives
`(b_r - s b_p - ε 7 Q ^ 2) s_B s_D = 7 Q (s (a_D s_B - a_B s_D) - ε s_B s_D Q) - R₀` with
`R₀ = det D s_C s_B - det B s s_A s_D` (`translate_cross`); when `s_C s_B + s s_A s_D < 7 Q` the
translate `b_r = s b_p + ε 7 Q ^ 2` holds exactly when both brackets vanish (`translate_rows_iff`,
`translate_of_folds`). For shaped halves, a connector from two to five in `p` and a connector from
one to five in `r` the two rows leave nine cofactor rows (`DescentRow`, `descent_rows`); in the
four rows with `s_B = 1` the reversed lists of `B` and `D` form a translate pair with `s = 2`
one level down (`descent_reverse_translate`). -/

/-- The cross entry of a fold: `b_F q_Y - q_F a_Y = - q_X det Y`. -/
theorem fold_cross (X Y : Mat) (x : ℤ) :
    (junctionMat X x (-1) Y).b * Y.q - (junctionMat X x (-1) Y).q * Y.a = -(X.q * det Y) := by
  simp only [junctionMat, junction, mul, tr, det]
  ring

/-- The integer identity of two folds at one level whose denominators are `7 Q ^ 2` and
`s 7 Q ^ 2`. -/
theorem translate_cross (Q s ε sA sB sC sD x x' : ℤ) (A B C D : Mat)
    (hA : A.q = sA * Q) (hB : B.q = sB * Q) (hC : C.q = sC * Q) (hD : D.q = sD * Q)
    (hP : (junctionMat A x (-1) B).q = 7 * Q ^ 2)
    (hR : (junctionMat C x' (-1) D).q = s * (7 * Q ^ 2)) :
    Q ^ 2 * (((junctionMat C x' (-1) D).b - s * (junctionMat A x (-1) B).b -
        ε * (7 * Q ^ 2)) * (sB * sD)) =
      Q ^ 2 * (7 * Q * (s * (D.a * sB - B.a * sD) - ε * sB * sD * Q) -
        (det D * sC * sB - det B * s * sA * sD)) := by
  have h1 := fold_cross A B x
  have h2 := fold_cross C D x'
  rw [hP, hB, hA] at h1
  rw [hR, hD, hC] at h2
  linear_combination (sB * Q) * h2 - (s * sD * Q) * h1

/-- The translate of two folds at one level is the pair of cofactor rows once the cofactors are
small: `s_C s_B + s s_A s_D < 7 Q`. -/
theorem translate_rows_iff (Q s ε sA sB sC sD x x' : ℤ) (A B C D : Mat) (hQ : 0 < Q)
    (hA : A.q = sA * Q) (hB : B.q = sB * Q) (hC : C.q = sC * Q) (hD : D.q = sD * Q)
    (hP : (junctionMat A x (-1) B).q = 7 * Q ^ 2)
    (hR : (junctionMat C x' (-1) D).q = s * (7 * Q ^ 2))
    (hdB : det B = 1 ∨ det B = -1) (hdD : det D = 1 ∨ det D = -1)
    (hsA : 0 ≤ sA) (hsB : 0 < sB) (hsC : 0 ≤ sC) (hsD : 0 < sD) (hs : 0 ≤ s)
    (hsmall : sC * sB + s * sA * sD < 7 * Q) :
    (junctionMat C x' (-1) D).b = s * (junctionMat A x (-1) B).b + ε * (7 * Q ^ 2) ↔
      det D * sC * sB = det B * s * sA * sD ∧
        s * (D.a * sB - B.a * sD) = ε * sB * sD * Q := by
  have key := translate_cross Q s ε sA sB sC sD x x' A B C D hA hB hC hD hP hR
  have hQ2 : Q ^ 2 ≠ 0 := by positivity
  have key' := mul_left_cancel₀ hQ2 key
  have hX : 0 ≤ sC * sB := mul_nonneg hsC hsB.le
  have hY : 0 ≤ s * sA * sD := mul_nonneg (mul_nonneg hs hsA) hsD.le
  have hbound : -(sC * sB + s * sA * sD) ≤ det D * sC * sB - det B * s * sA * sD ∧
      det D * sC * sB - det B * s * sA * sD ≤ sC * sB + s * sA * sD := by
    rcases hdB with h | h <;> rcases hdD with h' | h' <;> rw [h, h'] <;> constructor <;>
      linarith
  constructor
  · intro hT
    have hz : (junctionMat C x' (-1) D).b - s * (junctionMat A x (-1) B).b -
        ε * (7 * Q ^ 2) = 0 := by
      rw [hT]
      ring
    rw [hz, zero_mul] at key'
    have h0 : 7 * Q * (s * (D.a * sB - B.a * sD) - ε * sB * sD * Q) =
        det D * sC * sB - det B * s * sA * sD := by linarith
    have hL0 : s * (D.a * sB - B.a * sD) - ε * sB * sD * Q = 0 := by
      rcases lt_trichotomy (s * (D.a * sB - B.a * sD) - ε * sB * sD * Q) 0 with h | h | h
      · have h1 : s * (D.a * sB - B.a * sD) - ε * sB * sD * Q ≤ -1 := by omega
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ 7 * Q)
        linarith [hbound.1]
      · exact h
      · have h1 : 1 ≤ s * (D.a * sB - B.a * sD) - ε * sB * sD * Q := by omega
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ 7 * Q)
        linarith [hbound.2]
    rw [hL0, mul_zero] at h0
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hL0 : s * (D.a * sB - B.a * sD) - ε * sB * sD * Q = 0 := by linarith
    have hR0 : det D * sC * sB - det B * s * sA * sD = 0 := by linarith
    rw [hL0, hR0, mul_zero, sub_zero] at key'
    have hne : sB * sD ≠ 0 := (mul_pos hsB hsD).ne'
    have hz := (mul_eq_zero.1 key').resolve_right hne
    linarith

/-- The determinant of the matrix of a word is `1` or `-1`. -/
theorem det_mat_unit (w : List ℕ) : det (mat w) = 1 ∨ det (mat w) = -1 := by
  have h := det_mat_sq w
  rw [sq] at h
  exact mul_self_eq_one_iff.1 h

/-- The lower left entry of the matrix of a word is prime to its upper left entry. -/
theorem a_coprime_q (w : List ℕ) : IsCoprime (mat w).a (mat w).q := by
  have hd := det_mat_sq w
  refine ⟨-(det (mat w) * (mat w).b), det (mat w) * (mat w).s, ?_⟩
  simp only [det] at hd ⊢
  linear_combination hd

/-- The upper left entry of a word with the denominator `k 7 ^ a`. -/
theorem mat_q_of_den {w : List ℕ} {k a : ℕ} (h : den w = k * 7 ^ a) :
    (mat w).q = (k : ℤ) * 7 ^ a := by
  rw [(mat_den w).1, h]
  push_cast
  ring

/-- The translate condition of two folds at the level `a` is the pair of cofactor rows when the
cofactors are small: `b_r = s b_p + ε 7 ^ (2 a + 1)` holds exactly when
`det D s_C s_B = det B s s_A s_D` and `s (a_D s_B - a_B s_D) = ε s_B s_D 7 ^ a`. -/
theorem translate_of_folds (a : ℕ) {A B C D : List ℕ} (sA sB sC sD s : ℕ) (x x' ε : ℤ)
    (hA : den A = sA * 7 ^ a) (hB : den B = sB * 7 ^ a) (hC : den C = sC * 7 ^ a)
    (hD : den D = sD * 7 ^ a) (hsB : 0 < sB) (hsD : 0 < sD)
    (hP : (junctionMat (mat A) x (-1) (mat B)).q = 7 ^ (2 * a + 1))
    (hR : (junctionMat (mat C) x' (-1) (mat D)).q = s * 7 ^ (2 * a + 1))
    (hsmall : (sC : ℤ) * sB + s * sA * sD < 7 ^ (a + 1)) :
    (junctionMat (mat C) x' (-1) (mat D)).b =
        s * (junctionMat (mat A) x (-1) (mat B)).b + ε * 7 ^ (2 * a + 1) ↔
      det (mat D) * sC * sB = det (mat B) * s * sA * sD ∧
        s * ((mat D).a * sB - (mat B).a * sD) = ε * sB * sD * 7 ^ a := by
  have hpow : (7 : ℤ) ^ (2 * a + 1) = 7 * ((7 : ℤ) ^ a) ^ 2 := by ring
  rw [hpow] at hP hR ⊢
  refine translate_rows_iff ((7 : ℤ) ^ a) s ε sA sB sC sD x x' (mat A) (mat B) (mat C) (mat D)
    (by positivity) (mat_q_of_den hA) (mat_q_of_den hB) (mat_q_of_den hC) (mat_q_of_den hD) hP hR
    (det_mat_unit B) (det_mat_unit D) (by positivity) (by exact_mod_cast hsB) (by positivity)
    (by exact_mod_cast hsD) (by positivity) ?_
  rw [pow_succ] at hsmall
  linarith

/-- The nine cofactor rows `(s_A, s_B, s_C, s_D, s, y, y')` of a translate pair of folds at one
level whose pure member has a connector `y` from two to five. -/
def DescentRow (sA sB sC sD s y y' : ℤ) : Prop :=
  (sA = 2 ∧ sB = 1 ∧ sC = 8 ∧ sD = 2 ∧ s = 2 ∧ y = 3 ∧ y' = 1) ∨
  (sA = 2 ∧ sB = 1 ∧ sC = 8 ∧ sD = 2 ∧ s = 2 ∧ y = 4 ∧ y' = 1) ∨
  (sA = 3 ∧ sB = 1 ∧ sC = 12 ∧ sD = 2 ∧ s = 2 ∧ y = 2 ∧ y' = 1) ∨
  (sA = 4 ∧ sB = 1 ∧ sC = 16 ∧ sD = 2 ∧ s = 2 ∧ y = 2 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 2 ∧ sC = 8 ∧ sD = 4 ∧ s = 4 ∧ y = 3 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 2 ∧ sC = 8 ∧ sD = 4 ∧ s = 4 ∧ y = 4 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 3 ∧ sC = 4 ∧ sD = 6 ∧ s = 2 ∧ y = 2 ∧ y' = 1) ∨
  (sA = 1 ∧ sB = 3 ∧ sC = 3 ∧ sD = 3 ∧ s = 3 ∧ y = 2 ∧ y' = 2) ∨
  (sA = 1 ∧ sB = 4 ∧ sC = 2 ∧ sD = 4 ∧ s = 2 ∧ y = 2 ∧ y' = 2)

/-- The integer case split of the two rows. `FoldRow` fixes `(s_A, s_B, y)`; `s_D` divides
`s s_B ≤ 16` and `s_C = s s_A s_D / s_B`; the window of `r`, the row `L = 0` with `E = ± Q`,
`Q` prime to two and three, and the parities of `a_D`, `b_C`, `b_D` decide each of the fixed cases,
which do not depend on `Q`. Here `Z` stands for `y' Q`. -/
theorem descent_row_core (Q s E sA sB sC sD y y' Z bA bB bC bD aB aD : ℤ)
    (hQ2 : ¬ (2 : ℤ) ∣ Q) (hQ3 : ¬ (3 : ℤ) ∣ Q) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hE : E = Q ∨ E = -Q) (hrow : FoldRow Q bA bB sA sB y) (hsC : 0 < sC) (hsD : 0 < sD)
    (hy1 : 1 ≤ y') (hy5 : y' ≤ 5) (hw1 : (5 * y' - 3) * (sC * sD) ≤ 35 * s)
    (hw2 : 35 * s ≤ (5 * y' + 3) * (sC * sD))
    (hEr : sC * sD * Z + bC * sD - sC * bD = 7 * s * Q)
    (hI1 : sC * sB = s * sA * sD) (hI2 : s * (aD * sB - aB * sD) = sB * sD * E)
    (hdD : sD ∣ s * sB) (haD : ¬ (2 : ℤ) ∣ sD ∨ ¬ (2 : ℤ) ∣ aD)
    (hbC : ¬ (2 : ℤ) ∣ sC ∨ ¬ (2 : ℤ) ∣ bC) (hbD : ¬ (2 : ℤ) ∣ sD ∨ ¬ (2 : ℤ) ∣ bD) :
    DescentRow sA sB sC sD s y y' := by
  have hsB0 : 0 < sB := by
    unfold FoldRow at hrow
    omega
  have hC : sC = s * sA * sD / sB := by
    rw [← hI1, Int.mul_ediv_cancel _ hsB0.ne']
  have hDle : sD ≤ s * sB := Int.le_of_dvd (mul_pos (by omega) hsB0) hdD
  unfold FoldRow at hrow
  rcases hrow with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    interval_cases s <;> norm_num at hDle <;> interval_cases sD <;> norm_num at hC <;>
    subst hC <;> norm_num [DescentRow] <;> omega

/-- A shaped list has a positive denominator. -/
theorem shaped_q_pos {w : List ℕ} (h : oddOrb_shapedList w) : 0 < (mat w).q := by
  obtain ⟨h1, h2⟩ := shaped_reverse_window h
  have hd := det_mat_sq w
  by_contra hq
  have hq0 : (mat w).q = 0 := by linarith
  have hb0 : (mat w).b = 0 := by linarith
  simp only [det] at hd
  rw [hq0, hb0] at hd
  norm_num at hd

/-- Two coprime integers are not both even. -/
theorem not_two_dvd_both {x y : ℤ} (h : IsCoprime x y) : ¬ (2 : ℤ) ∣ y ∨ ¬ (2 : ℤ) ∣ x := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  have hu := h.isUnit_of_dvd' hc.2 hc.1
  rcases Int.isUnit_iff.1 hu with h1 | h1 <;> norm_num at h1

/-- An integer at least two and prime to seven does not divide a power of seven. -/
theorem not_dvd_pow_seven {p : ℤ} (hp : IsCoprime p 7) (h2 : 2 ≤ p) (a : ℕ) : ¬ p ∣ 7 ^ a := by
  intro hd
  have hc : IsCoprime p (7 ^ a) := hp.pow_right
  rcases Int.isUnit_iff.1 (hc.isUnit_of_dvd' dvd_rfl hd) with h | h <;> omega
/-- The cofactor rows of a translate pair of folds at the level `a`, `a` at least three: shaped
lists `A, B, C, D` with denominators `s_X 7 ^ a`, a fold `p = (A, y, B)` of the denominator
`7 ^ (2 a + 1)` with a connector `y` from two to five, a fold `r = (C, y', D)` of the denominator
`s 7 ^ (2 a + 1)` with a connector `y'` from one to five, `s ∈ {2, 3, 4}` and
`b_r = s b_p ± 7 ^ (2 a + 1)`. The cofactors form one of the nine rows `DescentRow`, and
`s (a_D s_B - a_B s_D) = ε s_B s_D 7 ^ a`. -/
theorem descent_rows (a : ℕ) (ha : 3 ≤ a) {A B C D : List ℕ} (sA sB sC sD s y y' : ℕ) (ε : ℤ)
    (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B) (hCl : oddOrb_shapedList C)
    (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ a) (hB : den B = sB * 7 ^ a) (hC : den C = sC * 7 ^ a)
    (hD : den D = sD * 7 ^ a) (hy2 : 2 ≤ y) (hy5 : y ≤ 5) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) (y : ℤ) (-1) (mat B)).q = 7 ^ (2 * a + 1))
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ (2 * a + 1))
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) (y : ℤ) (-1) (mat B)).b + ε * 7 ^ (2 * a + 1)) :
    DescentRow sA sB sC sD s y y' ∧
      s * ((mat D).a * sB - (mat B).a * sD) = ε * sB * sD * 7 ^ a := by
  have hrow := fold_row a sA sB y hAl hBl hA hB hy2 hy5 hP
  have hQ : (0 : ℤ) < 7 ^ a := by positivity
  have hqC := mat_q_of_den hC
  have hqD := mat_q_of_den hD
  obtain ⟨wC1, wC2⟩ := shaped_reverse_window hCl
  obtain ⟨wD1, wD2⟩ := shaped_reverse_window hDl
  rw [hqC] at wC1 wC2
  rw [hqD] at wD1 wD2
  have hsC0 : (0 : ℤ) < sC := by
    have h := shaped_q_pos hCl
    rw [hqC] at h
    rcases Nat.eq_zero_or_pos sC with h0 | h0
    · rw [h0] at h
      simp at h
    · exact_mod_cast h0
  have hsD0 : (0 : ℤ) < sD := by
    have h := shaped_q_pos hDl
    rw [hqD] at h
    rcases Nat.eq_zero_or_pos sD with h0 | h0
    · rw [h0] at h
      simp at h
    · exact_mod_cast h0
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
  have hAB : (sA : ℤ) ≤ 4 ∧ (sB : ℤ) ≤ 4 ∧ 1 ≤ (sB : ℤ) := by
    have h := hrow
    unfold FoldRow at h
    omega
  have hP2 : 2 * ((sC : ℤ) * sD) ≤ (5 * (y' : ℤ) - 3) * (sC * sD) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hCD : (sC : ℤ) * sD ≤ 70 := by omega
  have hC70 : (sC : ℤ) ≤ 70 := le_trans (le_mul_of_one_le_right hC0 (by omega)) hCD
  have hD70 : (sD : ℤ) ≤ 70 := le_trans (le_mul_of_one_le_left hD0 (by omega)) hCD
  have hs4' : (s : ℤ) ≤ 4 := by exact_mod_cast hs4
  have b1 : (sC : ℤ) * sB ≤ 70 * 4 := mul_le_mul hC70 hAB.2.1 (by positivity) (by norm_num)
  have b2 : (s : ℤ) * sA ≤ 4 * 4 := mul_le_mul hs4' hAB.1 (by positivity) (by norm_num)
  have b3 : (s : ℤ) * sA * sD ≤ 4 * 4 * 70 := mul_le_mul b2 hD70 (by positivity) (by norm_num)
  have b4 : (7 : ℤ) ^ 4 ≤ 7 ^ (a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have b5 : (7 : ℤ) ^ 4 = 2401 := by norm_num
  have hsmall : (sC : ℤ) * sB + s * sA * sD < 7 ^ (a + 1) := by linarith
  have hsB' : 0 < sB := by exact_mod_cast (show (0 : ℤ) < sB by omega)
  have hsD' : 0 < sD := by exact_mod_cast hsD0
  obtain ⟨hI1, hI2⟩ :=
    (translate_of_folds a sA sB sC sD s (y : ℤ) (y' : ℤ) ε hA hB hC hD hsB' hsD' hP hR
      hsmall).1 hT
  have hpos1 : (0 : ℤ) < sC * sB := mul_pos hsC0 (by omega)
  have hpos2 : (0 : ℤ) ≤ s * sA * sD := by positivity
  have hI1' : (sC : ℤ) * sB = s * sA * sD := by
    rcases det_mat_unit B with h | h <;> rcases det_mat_unit D with h' | h' <;>
      rw [h, h'] at hI1 <;> linarith
  have hcopD : IsCoprime (mat D).a (sD : ℤ) := by
    have h := a_coprime_q D
    rw [hqD] at h
    exact h.of_mul_right_left
  have hcopB : IsCoprime (mat C).b (sC : ℤ) := by
    have h := b_coprime_q C
    rw [hqC] at h
    exact h.of_mul_right_left
  have hcopDb : IsCoprime (mat D).b (sD : ℤ) := by
    have h := b_coprime_q D
    rw [hqD] at h
    exact h.of_mul_right_left
  have hdD : (sD : ℤ) ∣ s * sB :=
    hcopD.symm.dvd_of_dvd_mul_right ⟨s * (mat B).a + ε * sB * 7 ^ a, by linear_combination hI2⟩
  have hQ2 : ¬ (2 : ℤ) ∣ 7 ^ a :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) a
  have hQ3 : ¬ (3 : ℤ) ∣ 7 ^ a :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) a
  refine ⟨descent_row_core (7 ^ a) s (ε * 7 ^ a) sA sB sC sD y y' ((y' : ℤ) * 7 ^ a)
    (mat A).b (mat B).b (mat C).b (mat D).b (mat B).a (mat D).a hQ2 hQ3
    (by exact_mod_cast hs2) hs4' (by rcases hε with rfl | rfl <;> simp) hrow hsC0 hsD0
    (by exact_mod_cast hy'1) (by exact_mod_cast hy'5) hw1 hw2 (by linear_combination hEr0) hI1'
    (by linear_combination hI2) hdD (not_two_dvd_both hcopD) (not_two_dvd_both hcopB)
    (not_two_dvd_both hcopDb), hI2⟩

/-- A translate pair of folds of `7 ^ 37` and `s 7 ^ 37` at the level `18` whose pure member has a
connector from two to five has one of the nine cofactor rows. -/
theorem descent_rows_eighteen {A B C D : List ℕ} (sA sB sC sD s y y' : ℕ) (ε : ℤ)
    (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B) (hCl : oddOrb_shapedList C)
    (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ 18) (hB : den B = sB * 7 ^ 18) (hC : den C = sC * 7 ^ 18)
    (hD : den D = sD * 7 ^ 18) (hy2 : 2 ≤ y) (hy5 : y ≤ 5) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) (y : ℤ) (-1) (mat B)).q = 7 ^ 37)
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ 37)
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) (y : ℤ) (-1) (mat B)).b + ε * 7 ^ 37) :
    DescentRow sA sB sC sD s y y' :=
  (descent_rows 18 (by norm_num) sA sB sC sD s y y' ε hAl hBl hCl hDl hA hB hC hD hy2 hy5 hy'1
    hy'5 hs2 hs4 hε hP hR hT).1

/-- In the four rows with `s_B = 1` the reversed lists of `B` and `D` form a translate pair with
`s = 2` at the level `a`: `den B^rev = 7 ^ a`, `den D^rev = 2 7 ^ a` and
`b (D^rev) = 2 b (B^rev) + ε 7 ^ a`. -/
theorem descent_reverse_translate (a : ℕ) (ha : 3 ≤ a) {A B C D : List ℕ}
    (sA sB sC sD s y y' : ℕ) (ε : ℤ)
    (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B) (hCl : oddOrb_shapedList C)
    (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ a) (hB : den B = sB * 7 ^ a) (hC : den C = sC * 7 ^ a)
    (hD : den D = sD * 7 ^ a) (hy2 : 2 ≤ y) (hy5 : y ≤ 5) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) (y : ℤ) (-1) (mat B)).q = 7 ^ (2 * a + 1))
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ (2 * a + 1))
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) (y : ℤ) (-1) (mat B)).b + ε * 7 ^ (2 * a + 1)) (hB1 : sB = 1) :
    den B.reverse = 7 ^ a ∧ den D.reverse = 2 * 7 ^ a ∧
      (mat D.reverse).b = 2 * (mat B.reverse).b + ε * 7 ^ a := by
  obtain ⟨hrow, hI2⟩ := descent_rows a ha sA sB sC sD s y y' ε hAl hBl hCl hDl hA hB hC hD hy2
    hy5 hy'1 hy'5 hs2 hs4 hε hP hR hT
  subst hB1
  have hsD : sD = 2 ∧ s = 2 := by
    unfold DescentRow at hrow
    omega
  obtain ⟨rfl, rfl⟩ := hsD
  have hden : ∀ w : List ℕ, den w.reverse = den w := by
    intro w
    have h1 := (mat_den w.reverse).1
    rw [mat_reverse] at h1
    simp only [tr] at h1
    rw [(mat_den w).1] at h1
    exact_mod_cast h1.symm
  refine ⟨by rw [hden, hB, one_mul], by rw [hden, hD], ?_⟩
  rw [mat_reverse, mat_reverse]
  simp only [tr]
  push_cast at hI2
  linarith

end ZarembaSeven
