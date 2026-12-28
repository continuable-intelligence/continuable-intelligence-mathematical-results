import ZarembaSeven.ConnectorOneRows

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The rows of the connector one with `s_D = 1`.

In the four rows of `ConnectorOneRow` with `s_D = 1` the cofactors satisfy `s_B = s ∈ {2, 3}`,
and the law `s (a_D s_B - a_B s_D) = ε s_B s_D 7 ^ a` reads `a_B = s a_D - ε 7 ^ a`: the lower
left entries of `D` (denominator `7 ^ a`) and `B` (denominator `s 7 ^ a`) form a translate.
For two folds of shaped lists at the level `k`, a pure one `F` into `Q ^ 2` and one `G` into
`s Q ^ 2` with `a_G = s a_F ± Q ^ 2`, `Q = 7 ^ k`, the case `s = 2` is
`even_pair_one_two_empty`. In the case `s = 3` the pure fold has the connector one and
`s_LF s_RF ≤ 2`, the fold into `3 Q ^ 2` has `s_LG ∈ {1, 2, 4, 5}` (`EvenTable3`), and the lower
left row asks `3 ∣ s_LF s_LG` (`left_cofactor_dvd`); no pair exists
(`even_pair_one_three_empty`). So in these four rows the halves `B` and `D` are never both folds
of shaped lists one level down (`connector_one_unit_not_folds`,
`connector_one_unit_not_folds_nine`). -/

/-- Two folds at the level `k ≥ 3` of shaped lists, `B` into `7 ^ (2 k)` and `D` into
`3 7 ^ (2 k)`, never satisfy `a_D = 3 a_B + ε 7 ^ (2 k)` with `ε = ± 1`. -/
theorem even_pair_one_three_empty (k : ℕ) (hk : 3 ≤ k) {LB RB LD RD : List ℕ}
    (sLB sRB sLD sRD xB xD : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hLBl : oddOrb_shapedList LB) (hRBl : oddOrb_shapedList RB) (hLDl : oddOrb_shapedList LD)
    (hRDl : oddOrb_shapedList RD)
    (hLB : den LB = sLB * 7 ^ k) (hRB : den RB = sRB * 7 ^ k) (hLD : den LD = sLD * 7 ^ k)
    (hRD : den RD = sRD * 7 ^ k) (hxB : 1 ≤ xB) (hxD : 1 ≤ xD)
    (hB : (junctionMat (mat LB) (xB : ℤ) (-1) (mat RB)).q = 7 ^ (2 * k))
    (hD : (junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)).q = 3 * 7 ^ (2 * k))
    (hT : (junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)).a =
      3 * (junctionMat (mat LB) (xB : ℤ) (-1) (mat RB)).a + ε * 7 ^ (2 * k)) : False := by
  have hQ : (0 : ℤ) < 7 ^ k := by positivity
  have hqLB := mat_q_of_den hLB
  have hqRB := mat_q_of_den hRB
  have hqLD := mat_q_of_den hLD
  have hqRD := mat_q_of_den hRD
  obtain ⟨hsLB, hsRB, wLB1, wLB2, wRB1, wRB2, hEB, -, -, -, -, -, -⟩ :=
    even_fold_facts k (by omega) sLB sRB 1 xB hLBl hRBl hLB hRB (by rw [hB]; push_cast; ring)
  obtain ⟨hsLD, hsRD, wLD1, wLD2, wRD1, wRD2, hED, p2L, p2R, p3L, p3R, p7L, p7R⟩ :=
    even_fold_facts k (by omega) sLD sRD 3 xD hLDl hRDl hLD hRD (by rw [hD]; push_cast; ring)
  have hxB' : (1 : ℤ) ≤ xB := by exact_mod_cast hxB
  have hxD' : (1 : ℤ) ≤ xD := by exact_mod_cast hxD
  obtain ⟨hB1, -⟩ := even_fold_window (7 ^ k) xB sLB sRB ((1 : ℕ) : ℤ) (mat LB).b (mat RB).b hQ
    (by positivity) (by positivity) wLB1 wLB2 wRB1 wRB2 hEB
  obtain ⟨b1, -, b3, b4⟩ := even_row_bounds xB sLB sRB ((1 : ℕ) : ℤ) hsLB hsRB hxB' hB1
  have hsLB2 : (sLB : ℤ) ≤ 2 := by
    push_cast at b1
    omega
  have hsRB2 : (sRB : ℤ) ≤ 2 := by
    push_cast at b1
    omega
  have hQ2 : ¬ (2 : ℤ) ∣ 7 ^ k :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) k
  have hQ3 : ¬ (3 : ℤ) ∣ 7 ^ k :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) k
  have hQ7 : (7 : ℤ) ∣ 7 ^ k := dvd_pow_self 7 (by omega)
  have htab := even_table_three (7 ^ k) xD sLD sRD ((3 : ℕ) : ℤ) (mat LD).b (mat RD).b
    (by norm_num) hQ hQ2 hQ3 hQ7 hsLD hsRD hxD' wLD1 wLD2 wRD1 wRD2 hED p2L p2R p3L p3R p7L p7R
  unfold EvenTable3 at htab
  have hsLD5 : (sLD : ℤ) = 1 ∨ (sLD : ℤ) = 2 ∨ (sLD : ℤ) = 4 ∨ (sLD : ℤ) = 5 := by omega
  have hsRD5 : (sRD : ℤ) ≤ 5 := by omega
  have c1 : (sLD : ℤ) * sRB ≤ 5 * 2 := mul_le_mul (by omega) hsRB2 (by positivity) (by norm_num)
  have c2 : (sLB : ℤ) * sRD ≤ 2 * 5 := mul_le_mul hsLB2 hsRD5 (by positivity) (by norm_num)
  have h343 : (7 : ℤ) ^ 3 ≤ 7 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hsmall : (3 : ℤ) * (3 * sLD * sRB + 1 * sLB * sRD) < 7 ^ k := by linarith
  obtain ⟨-, hI2⟩ := even_left_rows (7 ^ k) 3 ε 1 3 sLB sRB sLD sRD xB xD (mat LB) (mat RB)
    (mat LD) (mat RD) hQ hqLB hqRB hqLD hqRD (by rw [hB]; ring) (by rw [hD]; ring)
    (det_mat_unit LB) (det_mat_unit LD) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by positivity) (by positivity) hsmall
    (by rw [hT]; ring)
  have hcop : IsCoprime (3 : ℤ) (7 ^ k) :=
    IsCoprime.pow_right (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
  have hdiv := left_cofactor_dvd (7 ^ k) 3 ε sLB sLD (mat LB).a (mat LD).a hε hcop hI2
  have hsLB12 : (sLB : ℤ) = 1 ∨ (sLB : ℤ) = 2 := by omega
  rcases hsLB12 with h | h <;> rcases hsLD5 with h' | h' | h' | h' <;> rw [h, h'] at hdiv <;>
    omega

/-- In the four rows of `ConnectorOneRow` with `s_D = 1`, at the level `2 k`, `k ≥ 3`, the halves
`B` and `D` of a translate pair of folds whose pure member has the connector one are never both
folds of shaped lists at the level `k`. -/
theorem connector_one_unit_not_folds (k : ℕ) (hk : 3 ≤ k) {A B C D LB RB LD RD : List ℕ}
    (sA sB sC sD s y' sLB sRB sLD sRD xB xD : ℕ) (ε : ℤ)
    (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B) (hCl : oddOrb_shapedList C)
    (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ (2 * k)) (hB : den B = sB * 7 ^ (2 * k))
    (hC : den C = sC * 7 ^ (2 * k)) (hD : den D = sD * 7 ^ (2 * k))
    (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) 1 (-1) (mat B)).q = 7 ^ (2 * (2 * k) + 1))
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ (2 * (2 * k) + 1))
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) 1 (-1) (mat B)).b + ε * 7 ^ (2 * (2 * k) + 1))
    (hD1 : sD = 1)
    (hLBl : oddOrb_shapedList LB) (hRBl : oddOrb_shapedList RB) (hLDl : oddOrb_shapedList LD)
    (hRDl : oddOrb_shapedList RD)
    (hLB : den LB = sLB * 7 ^ k) (hRB : den RB = sRB * 7 ^ k) (hLD : den LD = sLD * 7 ^ k)
    (hRD : den RD = sRD * 7 ^ k) (hxB : 1 ≤ xB) (hxD : 1 ≤ xD)
    (hmB : mat B = junctionMat (mat LB) (xB : ℤ) (-1) (mat RB))
    (hmD : mat D = junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)) : False := by
  obtain ⟨hrow, hI2⟩ := connector_one_rows (2 * k) (by omega) sA sB sC sD s y' ε hAl hBl hCl
    hDl hA hB hC hD hy'1 hy'5 hs2 hs4 hε hP hR hT
  subst hD1
  have hcase : (sB = 2 ∧ s = 2) ∨ (sB = 3 ∧ s = 3) := by
    unfold ConnectorOneRow at hrow
    omega
  have hqB := mat_q_of_den hB
  have hqD := mat_q_of_den hD
  rw [hmB] at hqB hI2
  rw [hmD] at hqD hI2
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine even_pair_one_two_empty k hk sLD sRD sLB sRB xD xB (-ε) hLDl hRDl hLBl hRBl hLD hRD
      hLB hRB hxD hxB (by rw [hqD]; push_cast; ring) (by rw [hqB]; push_cast; ring) ?_
    push_cast at hI2
    linarith
  · refine even_pair_one_three_empty k hk sLD sRD sLB sRB xD xB (-ε) ?_ hLDl hRDl hLBl hRBl hLD
      hRD hLB hRB hxD hxB (by rw [hqD]; push_cast; ring) (by rw [hqB]; push_cast; ring) ?_
    · rcases hε with rfl | rfl <;> norm_num
    · push_cast at hI2
      linarith

/-- The case of the level `18`: in the four rows of `ConnectorOneRow` with
`s_D = 1` of a translate pair of folds of `7 ^ 37` and `s 7 ^ 37` whose pure member has the
connector one, the halves `B` and `D` are never both folds of shaped lists at the level `9`. -/
theorem connector_one_unit_not_folds_nine {A B C D LB RB LD RD : List ℕ}
    (sA sB sC sD s y' sLB sRB sLD sRD xB xD : ℕ) (ε : ℤ)
    (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B) (hCl : oddOrb_shapedList C)
    (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ 18) (hB : den B = sB * 7 ^ 18) (hC : den C = sC * 7 ^ 18)
    (hD : den D = sD * 7 ^ 18) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) 1 (-1) (mat B)).q = 7 ^ 37)
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ 37)
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) 1 (-1) (mat B)).b + ε * 7 ^ 37)
    (hD1 : sD = 1)
    (hLBl : oddOrb_shapedList LB) (hRBl : oddOrb_shapedList RB) (hLDl : oddOrb_shapedList LD)
    (hRDl : oddOrb_shapedList RD)
    (hLB : den LB = sLB * 7 ^ 9) (hRB : den RB = sRB * 7 ^ 9) (hLD : den LD = sLD * 7 ^ 9)
    (hRD : den RD = sRD * 7 ^ 9) (hxB : 1 ≤ xB) (hxD : 1 ≤ xD)
    (hmB : mat B = junctionMat (mat LB) (xB : ℤ) (-1) (mat RB))
    (hmD : mat D = junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)) : False := by
  have e1 : 2 * 9 = 18 := by norm_num
  have e2 : 2 * (2 * 9) + 1 = 37 := by norm_num
  exact connector_one_unit_not_folds 9 (by norm_num) sA sB sC sD s y' sLB sRB sLD sRD xB xD ε hAl
    hBl hCl hDl (by rw [e1]; exact hA) (by rw [e1]; exact hB) (by rw [e1]; exact hC)
    (by rw [e1]; exact hD) hy'1 hy'5 hs2 hs4 hε (by rw [e2]; exact hP) (by rw [e2]; exact hR)
    (by rw [e2]; exact hT) hD1 hLBl hRBl hLDl hRDl hLB hRB hLD hRD hxB hxD hmB hmD

end ZarembaSeven
