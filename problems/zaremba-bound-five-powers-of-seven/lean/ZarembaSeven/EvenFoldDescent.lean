import ZarembaSeven.TranslateFolds

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Even folds under a translate of their lower left entries.

For a fold `F = L [[x, -1], [1, 0]] Rᵀ` the entries satisfy `a_F q_L - q_F a_L = q_R det L`
(`fold_cross_left`). For two folds `B = (L_B, x_B, R_B)` and `D = (L_D, x_D, R_D)` at an even level,
`q_B = s_B Q ^ 2`, `q_D = s_D Q ^ 2`, with halves of denominators `s Q` and lower left entries with
`s (a_D s_B - a_B s_D) = ε s_B s_D Q ^ 2`, the identity gives the rows
`s_D s_LD s_RB det L_B = s_B s_LB s_RD det L_D` and `s (s_LB a_LD - s_LD a_LB) = ε s_LB s_LD Q` once
the cofactors are small (`even_left_rows`); then `Q` divides `s_LB b_LB - s_LD b_LD`
(`even_left_residue`). With `s_B = 1`, `s_D = 2` and shaped halves these laws leave no pair
(`even_pair_one_two_empty`): in the four rows of `DescentRow` with `s_B = 1` the halves
`B` and `D` are never both folds one level down (`rows_one_not_folds`,
`rows_one_not_folds_nine`). -/

/-- The left cross entry of a fold: `a_F q_L - q_F a_L = q_R det L`. -/
theorem fold_cross_left (X Y : Mat) (x : ℤ) :
    (junctionMat X x (-1) Y).a * X.q - (junctionMat X x (-1) Y).q * X.a = Y.q * det X := by
  simp only [junctionMat, junction, mul, tr, det]
  ring

/-- The integer identity of two folds at an even level with denominators `s_B Q ^ 2` and
`s_D Q ^ 2`, read on the lower left entries. -/
theorem even_left_cross (Q s sB sD sLB sRB sLD sRD xB xD : ℤ) (LB RB LD RD : Mat)
    (hLB : LB.q = sLB * Q) (hRB : RB.q = sRB * Q) (hLD : LD.q = sLD * Q) (hRD : RD.q = sRD * Q)
    (hB : (junctionMat LB xB (-1) RB).q = sB * Q ^ 2)
    (hD : (junctionMat LD xD (-1) RD).q = sD * Q ^ 2) :
    Q * (s * ((junctionMat LD xD (-1) RD).a * sB - (junctionMat LB xB (-1) RB).a * sD) *
        (sLB * sLD)) =
      Q * (Q * (s * sB * sD * (sLB * LD.a - sLD * LB.a)) +
        s * (sB * sLB * sRD * det LD - sD * sLD * sRB * det LB)) := by
  have h1 := fold_cross_left LB RB xB
  have h2 := fold_cross_left LD RD xD
  rw [hB, hLB, hRB] at h1
  rw [hD, hLD, hRD] at h2
  linear_combination (s * sB * sLB) * h2 - (s * sD * sLD) * h1

/-- The two rows of a translate of the lower left entries of two folds at an even level, once
the cofactors are small: `s_D s_LD s_RB det L_B = s_B s_LB s_RD det L_D` and
`s (s_LB a_LD - s_LD a_LB) = ε s_LB s_LD Q`. -/
theorem even_left_rows (Q s ε sB sD sLB sRB sLD sRD xB xD : ℤ) (LB RB LD RD : Mat)
    (hQ : 0 < Q) (hLB : LB.q = sLB * Q) (hRB : RB.q = sRB * Q) (hLD : LD.q = sLD * Q)
    (hRD : RD.q = sRD * Q) (hB : (junctionMat LB xB (-1) RB).q = sB * Q ^ 2)
    (hD : (junctionMat LD xD (-1) RD).q = sD * Q ^ 2)
    (hdB : det LB = 1 ∨ det LB = -1) (hdD : det LD = 1 ∨ det LD = -1)
    (hs : 0 < s) (hsB : 0 < sB) (hsD : 0 < sD) (hsLB : 0 ≤ sLB) (hsRB : 0 ≤ sRB)
    (hsLD : 0 ≤ sLD) (hsRD : 0 ≤ sRD) (hsmall : s * (sD * sLD * sRB + sB * sLB * sRD) < Q)
    (hT : s * ((junctionMat LD xD (-1) RD).a * sB - (junctionMat LB xB (-1) RB).a * sD) =
      ε * sB * sD * Q ^ 2) :
    sD * sLD * sRB * det LB = sB * sLB * sRD * det LD ∧
      s * (sLB * LD.a - sLD * LB.a) = ε * sLB * sLD * Q := by
  have key := even_left_cross Q s sB sD sLB sRB sLD sRD xB xD LB RB LD RD hLB hRB hLD hRD hB hD
  rw [hT] at key
  have key' := mul_left_cancel₀ hQ.ne' key
  have hY : s * (sB * sLB * sRD * det LD - sD * sLD * sRB * det LB) =
      -(Q * (s * sB * sD * (sLB * LD.a - sLD * LB.a) - ε * sB * sD * sLB * sLD * Q)) := by
    linear_combination (-1 : ℤ) * key'
  have hT1 : 0 ≤ sB * sLB * sRD := by positivity
  have hT2 : 0 ≤ sD * sLD * sRB := by positivity
  have hYb : -(sB * sLB * sRD + sD * sLD * sRB) ≤
        sB * sLB * sRD * det LD - sD * sLD * sRB * det LB ∧
      sB * sLB * sRD * det LD - sD * sLD * sRB * det LB ≤ sB * sLB * sRD + sD * sLD * sRB := by
    rcases hdB with h | h <;> rcases hdD with h' | h' <;> rw [h, h'] <;> constructor <;> linarith
  have hb1 := mul_le_mul_of_nonneg_left hYb.1 hs.le
  have hb2 := mul_le_mul_of_nonneg_left hYb.2 hs.le
  have hZ : s * sB * sD * (sLB * LD.a - sLD * LB.a) - ε * sB * sD * sLB * sLD * Q = 0 := by
    rcases lt_trichotomy (s * sB * sD * (sLB * LD.a - sLD * LB.a) -
        ε * sB * sD * sLB * sLD * Q) 0 with h | h | h
    · have h1 : s * sB * sD * (sLB * LD.a - sLD * LB.a) - ε * sB * sD * sLB * sLD * Q ≤ -1 := by
        omega
      have h2 := mul_le_mul_of_nonneg_left h1 hQ.le
      nlinarith
    · exact h
    · have h1 : 1 ≤ s * sB * sD * (sLB * LD.a - sLD * LB.a) - ε * sB * sD * sLB * sLD * Q := by
        omega
      have h2 := mul_le_mul_of_nonneg_left h1 hQ.le
      nlinarith
  rw [hZ, mul_zero, neg_zero] at hY
  have hY0 : sB * sLB * sRD * det LD - sD * sLD * sRB * det LB = 0 :=
    (mul_eq_zero.1 hY).resolve_left hs.ne'
  refine ⟨by linarith, ?_⟩
  have hne : sB * sD ≠ 0 := (mul_pos hsB hsD).ne'
  refine mul_left_cancel₀ hne ?_
  linear_combination hZ

/-- The residue law: under `det L_B = det L_D` and `s (s_LB a_LD - s_LD a_LB) = ε s_LB s_LD Q`,
`Q` divides `s_LB b_LB - s_LD b_LD`. -/
theorem even_left_residue (Q s ε sLB sLD : ℤ) (LB LD : Mat) (hLB : LB.q = sLB * Q)
    (hLD : LD.q = sLD * Q) (hdet : det LB = det LD)
    (hI2 : s * (sLB * LD.a - sLD * LB.a) = ε * sLB * sLD * Q) (hcop : IsCoprime Q (s * LD.a)) :
    Q ∣ sLB * LB.b - sLD * LD.b := by
  apply hcop.dvd_of_dvd_mul_left
  refine ⟨s * sLD * (sLB * LB.s - sLD * LD.s) + ε * sLB * sLD * LB.b, ?_⟩
  simp only [det] at hdet
  rw [hLB, hLD] at hdet
  linear_combination LB.b * hI2 - s * sLD * hdet

/-- The window of an even fold: `(5 x - 3) s_L s_R ≤ 5 s_X ≤ (5 x + 3) s_L s_R`. -/
theorem even_fold_window (Q x sL sR sX bL bR : ℤ) (hQ : 0 < Q) (hsL : 0 ≤ sL) (hsR : 0 ≤ sR)
    (wL1 : sL * Q ≤ 5 * bL) (wL2 : 5 * bL ≤ 4 * (sL * Q))
    (wR1 : sR * Q ≤ 5 * bR) (wR2 : 5 * bR ≤ 4 * (sR * Q))
    (hE : x * sL * sR * Q + bL * sR - sL * bR = sX * Q) :
    (5 * x - 3) * (sL * sR) ≤ 5 * sX ∧ 5 * sX ≤ (5 * x + 3) * (sL * sR) := by
  have a1 := mul_le_mul_of_nonneg_right wL1 hsR
  have a2 := mul_le_mul_of_nonneg_left wR2 hsL
  have a3 := mul_le_mul_of_nonneg_right wL2 hsR
  have a4 := mul_le_mul_of_nonneg_left wR1 hsL
  have hlow : (5 * x - 3) * (sL * sR) * Q ≤ 5 * sX * Q := by linarith
  have hupp : 5 * sX * Q ≤ (5 * x + 3) * (sL * sR) * Q := by linarith
  exact ⟨le_of_mul_le_mul_right hlow hQ, le_of_mul_le_mul_right hupp hQ⟩

/-- The even row of a fold of two words with denominators `s_L 7 ^ k` and `s_R 7 ^ k` into
`s_X 7 ^ (2 k)`: `x s_L s_R 7 ^ k + b_L s_R - s_L b_R = s_X 7 ^ k`. -/
theorem even_fold_row (k : ℕ) {L R : List ℕ} (sL sR sX : ℕ) (x : ℤ)
    (hL : den L = sL * 7 ^ k) (hR : den R = sR * 7 ^ k)
    (hF : (junctionMat (mat L) x (-1) (mat R)).q = sX * 7 ^ (2 * k)) :
    x * sL * sR * 7 ^ k + (mat L).b * sR - sL * (mat R).b = sX * 7 ^ k := by
  rw [junctionMat_q, mat_q_of_den hL, mat_q_of_den hR] at hF
  have hQ : (0 : ℤ) < 7 ^ k := by positivity
  have key : (7 : ℤ) ^ k *
      (x * sL * sR * 7 ^ k + (mat L).b * sR - sL * (mat R).b - sX * 7 ^ k) = 0 := by
    linear_combination hF
  have := (mul_eq_zero.1 key).resolve_left hQ.ne'
  linarith

/-- The integer case split of an even translate pair with `s_B = 1`, `s_D = 2` and `s = 2`: the
windows of the four halves, the two even rows, the first row and the residue law have no common
solution. -/
theorem even_pair_one_two_core (Q xB xD sLB sRB sLD sRD bLB bRB bLD bRD : ℤ) (hQ : 0 < Q)
    (hQ2 : ¬ (2 : ℤ) ∣ Q) (hQ5 : ¬ (5 : ℤ) ∣ Q)
    (hsLB : 1 ≤ sLB) (hsRB : 1 ≤ sRB) (hsLD : 1 ≤ sLD) (hsRD : 1 ≤ sRD)
    (hxB : 1 ≤ xB) (hxD : 1 ≤ xD)
    (wLB1 : sLB * Q ≤ 5 * bLB) (wLB2 : 5 * bLB ≤ 4 * (sLB * Q))
    (wRB1 : sRB * Q ≤ 5 * bRB) (wRB2 : 5 * bRB ≤ 4 * (sRB * Q))
    (wLD1 : sLD * Q ≤ 5 * bLD) (wLD2 : 5 * bLD ≤ 4 * (sLD * Q))
    (wRD1 : sRD * Q ≤ 5 * bRD) (wRD2 : 5 * bRD ≤ 4 * (sRD * Q))
    (hEB : xB * sLB * sRB * Q + bLB * sRB - sLB * bRB = 1 * Q)
    (hED : xD * sLD * sRD * Q + bLD * sRD - sLD * bRD = 2 * Q)
    (hI1 : 2 * sLD * sRB = sLB * sRD)
    (pLD : ¬ (2 : ℤ) ∣ sLD ∨ ¬ (2 : ℤ) ∣ bLD) (pRD : ¬ (2 : ℤ) ∣ sRD ∨ ¬ (2 : ℤ) ∣ bRD)
    (hK : Q ∣ sLB * bLB - sLD * bLD) : False := by
  obtain ⟨m, hm⟩ := hK
  obtain ⟨hB1, -⟩ := even_fold_window Q xB sLB sRB 1 bLB bRB hQ (by omega) (by omega)
    wLB1 wLB2 wRB1 wRB2 hEB
  obtain ⟨hD1, -⟩ := even_fold_window Q xD sLD sRD 2 bLD bRD hQ (by omega) (by omega)
    wLD1 wLD2 wRD1 wRD2 hED
  have hPB1 : 1 ≤ sLB * sRB := by nlinarith
  have hPD1 : 1 ≤ sLD * sRD := by nlinarith
  have hPB : sLB * sRB ≤ 2 := by nlinarith
  have hPD : sLD * sRD ≤ 5 := by nlinarith
  have hxB1 : xB ≤ 1 := by nlinarith
  have hxD2 : xD ≤ 2 := by nlinarith
  have hsLB2 : sLB ≤ 2 := by nlinarith
  have hsRB2 : sRB ≤ 2 := by nlinarith
  have hsLD5 : sLD ≤ 5 := by nlinarith
  have hsRD5 : sRD ≤ 5 := by nlinarith
  clear hB1 hD1 hPB1 hPD1 hPB hPD
  interval_cases xB
  interval_cases xD <;> interval_cases sLB <;> interval_cases sRB <;> interval_cases sLD <;>
    interval_cases sRD <;> (try omega)
  all_goals
    have hm0 : 0 ≤ m := by nlinarith
    have hm1 : m ≤ 1 := by nlinarith
    interval_cases m <;> omega

/-- Two folds at the level `k ≥ 3` of shaped lists, `B` into `7 ^ (2 k)` and `D` into
`2 7 ^ (2 k)`, never satisfy `a_D = 2 a_B + ε 7 ^ (2 k)`. -/
theorem even_pair_one_two_empty (k : ℕ) (hk : 3 ≤ k) {LB RB LD RD : List ℕ}
    (sLB sRB sLD sRD xB xD : ℕ) (ε : ℤ)
    (hLBl : oddOrb_shapedList LB) (hRBl : oddOrb_shapedList RB) (hLDl : oddOrb_shapedList LD)
    (hRDl : oddOrb_shapedList RD)
    (hLB : den LB = sLB * 7 ^ k) (hRB : den RB = sRB * 7 ^ k) (hLD : den LD = sLD * 7 ^ k)
    (hRD : den RD = sRD * 7 ^ k) (hxB : 1 ≤ xB) (hxD : 1 ≤ xD)
    (hB : (junctionMat (mat LB) (xB : ℤ) (-1) (mat RB)).q = 7 ^ (2 * k))
    (hD : (junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)).q = 2 * 7 ^ (2 * k))
    (hT : (junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)).a =
      2 * (junctionMat (mat LB) (xB : ℤ) (-1) (mat RB)).a + ε * 7 ^ (2 * k)) : False := by
  have hQ : (0 : ℤ) < 7 ^ k := by positivity
  have hqLB := mat_q_of_den hLB
  have hqRB := mat_q_of_den hRB
  have hqLD := mat_q_of_den hLD
  have hqRD := mat_q_of_den hRD
  obtain ⟨wLB1, wLB2⟩ := shaped_reverse_window hLBl
  obtain ⟨wRB1, wRB2⟩ := shaped_reverse_window hRBl
  obtain ⟨wLD1, wLD2⟩ := shaped_reverse_window hLDl
  obtain ⟨wRD1, wRD2⟩ := shaped_reverse_window hRDl
  rw [hqLB] at wLB1 wLB2
  rw [hqRB] at wRB1 wRB2
  rw [hqLD] at wLD1 wLD2
  rw [hqRD] at wRD1 wRD2
  have pos : ∀ {w : List ℕ} {c : ℕ}, oddOrb_shapedList w → den w = c * 7 ^ k →
      (1 : ℤ) ≤ c := by
    intro w c hw hc
    have h := shaped_q_pos hw
    rw [mat_q_of_den hc] at h
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at h
      simp at h
    · exact_mod_cast h0
  have hsLB := pos hLBl hLB
  have hsRB := pos hRBl hRB
  have hsLD := pos hLDl hLD
  have hsRD := pos hRDl hRD
  have hEB0 := even_fold_row k sLB sRB 1 (xB : ℤ) hLB hRB (by rw [hB]; push_cast; ring)
  have hED0 := even_fold_row k sLD sRD 2 (xD : ℤ) hLD hRD (by rw [hD]; push_cast; ring)
  have hEB : (xB : ℤ) * sLB * sRB * 7 ^ k + (mat LB).b * sRB - sLB * (mat RB).b = 1 * 7 ^ k := by
    rw [hEB0]
    push_cast
    ring
  have hED : (xD : ℤ) * sLD * sRD * 7 ^ k + (mat LD).b * sRD - sLD * (mat RD).b = 2 * 7 ^ k := by
    rw [hED0]
    push_cast
    ring
  have hxB' : (1 : ℤ) ≤ xB := by exact_mod_cast hxB
  have hxD' : (1 : ℤ) ≤ xD := by exact_mod_cast hxD
  obtain ⟨hB1, -⟩ := even_fold_window (7 ^ k) xB sLB sRB 1 (mat LB).b (mat RB).b hQ
    (by positivity) (by positivity) wLB1 wLB2 wRB1 wRB2 hEB
  obtain ⟨hD1, -⟩ := even_fold_window (7 ^ k) xD sLD sRD 2 (mat LD).b (mat RD).b hQ
    (by positivity) (by positivity) wLD1 wLD2 wRD1 wRD2 hED
  have hPB : (sLB : ℤ) * sRB ≤ 2 := by
    have h2 : (2 : ℤ) * (sLB * sRB) ≤ (5 * xB - 3) * (sLB * sRB) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega
  have hPD : (sLD : ℤ) * sRD ≤ 5 := by
    have h2 : (2 : ℤ) * (sLD * sRD) ≤ (5 * xD - 3) * (sLD * sRD) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega
  have hsLB2 : (sLB : ℤ) ≤ 2 := le_trans (le_mul_of_one_le_right (by positivity) hsRB) hPB
  have hsRB2 : (sRB : ℤ) ≤ 2 := le_trans (le_mul_of_one_le_left (by positivity) hsLB) hPB
  have hsLD5 : (sLD : ℤ) ≤ 5 := le_trans (le_mul_of_one_le_right (by positivity) hsRD) hPD
  have hsRD5 : (sRD : ℤ) ≤ 5 := le_trans (le_mul_of_one_le_left (by positivity) hsLD) hPD
  have h343 : (7 : ℤ) ^ 3 ≤ 7 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have b1 : (sLD : ℤ) * sRB ≤ 5 * 2 := mul_le_mul hsLD5 hsRB2 (by positivity) (by norm_num)
  have b2 : (sLB : ℤ) * sRD ≤ 2 * 5 := mul_le_mul hsLB2 hsRD5 (by positivity) (by norm_num)
  have hsmall : (2 : ℤ) * (2 * sLD * sRB + 1 * sLB * sRD) < 7 ^ k := by linarith
  obtain ⟨hI1, hI2⟩ := even_left_rows (7 ^ k) 2 ε 1 2 sLB sRB sLD sRD xB xD (mat LB) (mat RB)
    (mat LD) (mat RD) hQ hqLB hqRB hqLD hqRD (by rw [hB]; ring) (by rw [hD]; ring)
    (det_mat_unit LB) (det_mat_unit LD) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by positivity) (by positivity) hsmall
    (by rw [hT]; ring)
  have hP1 : (0 : ℤ) < sLD * sRB := mul_pos (by omega) (by omega)
  have hP2 : (0 : ℤ) < sLB * sRD := mul_pos (by omega) (by omega)
  have hdet : det (mat LB) = det (mat LD) := by
    rcases det_mat_unit LB with h | h <;> rcases det_mat_unit LD with h' | h' <;>
      rw [h, h'] at hI1 <;> rw [h, h'] <;> (exfalso; linarith)
  have hI1' : 2 * (sLD : ℤ) * sRB = sLB * sRD := by
    rcases det_mat_unit LD with h | h <;> rw [hdet, h] at hI1 <;> linarith
  have hcop : IsCoprime ((7 : ℤ) ^ k) (2 * (mat LD).a) := by
    have h1 : IsCoprime ((7 : ℤ) ^ k) 2 :=
      IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
    have h2 : IsCoprime ((7 : ℤ) ^ k) (mat LD).a := by
      have h := a_coprime_q LD
      rw [hqLD] at h
      exact h.of_mul_right_right.symm
    exact h1.mul_right h2
  have hK := even_left_residue (7 ^ k) 2 ε sLB sLD (mat LB) (mat LD) hqLB hqLD hdet hI2 hcop
  have pLD : ¬ (2 : ℤ) ∣ sLD ∨ ¬ (2 : ℤ) ∣ (mat LD).b := by
    have h := b_coprime_q LD
    rw [hqLD] at h
    exact not_two_dvd_both h.of_mul_right_left
  have pRD : ¬ (2 : ℤ) ∣ sRD ∨ ¬ (2 : ℤ) ∣ (mat RD).b := by
    have h := b_coprime_q RD
    rw [hqRD] at h
    exact not_two_dvd_both h.of_mul_right_left
  have hQ2 : ¬ (2 : ℤ) ∣ 7 ^ k :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) k
  have hQ5 : ¬ (5 : ℤ) ∣ 7 ^ k :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) k
  exact even_pair_one_two_core (7 ^ k) xB xD sLB sRB sLD sRD (mat LB).b (mat RB).b (mat LD).b
    (mat RD).b hQ hQ2 hQ5 hsLB hsRB hsLD hsRD hxB' hxD' wLB1 wLB2 wRB1 wRB2 wLD1 wLD2 wRD1 wRD2
    hEB hED hI1' pLD pRD hK

/-- In the four rows of `DescentRow` with `s_B = 1`, at the level `2 k`, `k ≥ 3`, the halves `B`
and `D` of a translate pair of folds are never both folds of shaped lists at the level `k`. -/
theorem rows_one_not_folds (k : ℕ) (hk : 3 ≤ k) {A B C D LB RB LD RD : List ℕ}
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
    (hB1 : sB = 1)
    (hLBl : oddOrb_shapedList LB) (hRBl : oddOrb_shapedList RB) (hLDl : oddOrb_shapedList LD)
    (hRDl : oddOrb_shapedList RD)
    (hLB : den LB = sLB * 7 ^ k) (hRB : den RB = sRB * 7 ^ k) (hLD : den LD = sLD * 7 ^ k)
    (hRD : den RD = sRD * 7 ^ k) (hxB : 1 ≤ xB) (hxD : 1 ≤ xD)
    (hmB : mat B = junctionMat (mat LB) (xB : ℤ) (-1) (mat RB))
    (hmD : mat D = junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)) : False := by
  obtain ⟨hrow, hI2⟩ := descent_rows (2 * k) (by omega) sA sB sC sD s y y' ε hAl hBl hCl hDl
    hA hB hC hD hy2 hy5 hy'1 hy'5 hs2 hs4 hε hP hR hT
  subst hB1
  have hsD : sD = 2 ∧ s = 2 := by
    unfold DescentRow at hrow
    omega
  obtain ⟨rfl, rfl⟩ := hsD
  have hqB := mat_q_of_den hB
  have hqD := mat_q_of_den hD
  rw [hmB] at hqB hI2
  rw [hmD] at hqD hI2
  refine even_pair_one_two_empty k hk sLB sRB sLD sRD xB xD ε hLBl hRBl hLDl hRDl hLB hRB hLD
    hRD hxB hxD (by rw [hqB]; push_cast; ring) (by rw [hqD]; push_cast; ring) ?_
  push_cast at hI2
  linarith

/-- The case of the level `18`: in the four rows of `DescentRow` with `s_B = 1` of a
translate pair of folds of `7 ^ 37` and `s 7 ^ 37`, the halves `B` and `D` of denominators
`7 ^ 18` and `2 7 ^ 18` are never both folds of shaped lists at the level `9`. -/
theorem rows_one_not_folds_nine {A B C D LB RB LD RD : List ℕ}
    (sA sB sC sD s y y' sLB sRB sLD sRD xB xD : ℕ) (ε : ℤ)
    (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B) (hCl : oddOrb_shapedList C)
    (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ 18) (hB : den B = sB * 7 ^ 18) (hC : den C = sC * 7 ^ 18)
    (hD : den D = sD * 7 ^ 18) (hy2 : 2 ≤ y) (hy5 : y ≤ 5) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) (y : ℤ) (-1) (mat B)).q = 7 ^ 37)
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ 37)
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) (y : ℤ) (-1) (mat B)).b + ε * 7 ^ 37)
    (hB1 : sB = 1)
    (hLBl : oddOrb_shapedList LB) (hRBl : oddOrb_shapedList RB) (hLDl : oddOrb_shapedList LD)
    (hRDl : oddOrb_shapedList RD)
    (hLB : den LB = sLB * 7 ^ 9) (hRB : den RB = sRB * 7 ^ 9) (hLD : den LD = sLD * 7 ^ 9)
    (hRD : den RD = sRD * 7 ^ 9) (hxB : 1 ≤ xB) (hxD : 1 ≤ xD)
    (hmB : mat B = junctionMat (mat LB) (xB : ℤ) (-1) (mat RB))
    (hmD : mat D = junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)) : False := by
  have e1 : 2 * 9 = 18 := by norm_num
  have e2 : 2 * (2 * 9) + 1 = 37 := by norm_num
  exact rows_one_not_folds 9 (by norm_num) sA sB sC sD s y y' sLB sRB sLD sRD xB xD ε hAl hBl
    hCl hDl (by rw [e1]; exact hA) (by rw [e1]; exact hB) (by rw [e1]; exact hC)
    (by rw [e1]; exact hD) hy2 hy5 hy'1 hy'5 hs2 hs4 hε (by rw [e2]; exact hP)
    (by rw [e2]; exact hR) (by rw [e2]; exact hT) hB1 hLBl hRBl hLDl hRDl hLB hRB hLD hRD hxB
    hxD hmB hmD

end ZarembaSeven
