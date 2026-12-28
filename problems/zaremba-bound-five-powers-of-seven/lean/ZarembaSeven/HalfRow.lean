import ZarembaSeven.EvenFoldTables

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The rows seven and nine of the descent with folded halves.

The even rows into `6 Q ^ 2` lie in a fixed table (`even_table_six`); its last entry has the
connector six. In the rows seven and nine of `DescentRow` the tables, the left row
`s_D s_LD s_RB = s_B s_LB s_RD` and the law `2 ∣ s_LB s_LD` leave the configurations of `HalfRow`
and the pair of halves with all four cofactors two (`half_row_core`); that pair dies by the residue
law and the twin law of equal halves (`twin_two_two`). So when the halves `B` and `D` are folds of
shaped lists one level down, their cofactors and connectors form one of the eight configurations of
`HalfRow` (`half_row`, `half_row_nine`); the first six have connectors at most five. -/

/-- The even rows into `6 Q ^ 2`: triples `(x, s_L, s_R)`. -/
def EvenTable6 (x sL sR : ℤ) : Prop :=
  (x = 1 ∧ sL = 1 ∧ sR = 5) ∨ (x = 1 ∧ sL = 5 ∧ sR = 1) ∨ (x = 1 ∧ sL = 2 ∧ sR = 4) ∨
    (x = 1 ∧ sL = 4 ∧ sR = 2) ∨ (x = 1 ∧ sL = 3 ∧ sR = 3) ∨ (x = 1 ∧ sL = 1 ∧ sR = 11) ∨
    (x = 1 ∧ sL = 11 ∧ sR = 1) ∨ (x = 1 ∧ sL = 1 ∧ sR = 13) ∨ (x = 1 ∧ sL = 13 ∧ sR = 1) ∨
    (x = 6 ∧ sL = 1 ∧ sR = 1)

/-- The configurations `(s_B, s_D, s, x_B, s_LB, s_RB, x_D, s_LD, s_RD)` of the rows seven and nine
of `DescentRow` whose halves are folds one level down. -/
def HalfRow (sB sD s xB sLB sRB xD sLD sRD : ℤ) : Prop :=
  (sB = 4 ∧ sD = 4 ∧ s = 2 ∧ xB = 4 ∧ sLB = 1 ∧ sRB = 1 ∧ xD = 1 ∧ sLD = 2 ∧ sRD = 2) ∨
    (sB = 4 ∧ sD = 4 ∧ s = 2 ∧ xB = 1 ∧ sLB = 2 ∧ sRB = 2 ∧ xD = 4 ∧ sLD = 1 ∧ sRD = 1) ∨
    (sB = 3 ∧ sD = 6 ∧ s = 2 ∧ xB = 3 ∧ sLB = 1 ∧ sRB = 1 ∧ xD = 1 ∧ sLD = 2 ∧ sRD = 4) ∨
    (sB = 3 ∧ sD = 6 ∧ s = 2 ∧ xB = 1 ∧ sLB = 2 ∧ sRB = 1 ∧ xD = 1 ∧ sLD = 3 ∧ sRD = 3) ∨
    (sB = 3 ∧ sD = 6 ∧ s = 2 ∧ xB = 2 ∧ sLB = 2 ∧ sRB = 1 ∧ xD = 1 ∧ sLD = 3 ∧ sRD = 3) ∨
    (sB = 3 ∧ sD = 6 ∧ s = 2 ∧ xB = 1 ∧ sLB = 4 ∧ sRB = 1 ∧ xD = 1 ∧ sLD = 4 ∧ sRD = 2) ∨
    (sB = 3 ∧ sD = 6 ∧ s = 2 ∧ xB = 1 ∧ sLB = 2 ∧ sRB = 1 ∧ xD = 6 ∧ sLD = 1 ∧ sRD = 1) ∨
    (sB = 3 ∧ sD = 6 ∧ s = 2 ∧ xB = 2 ∧ sLB = 2 ∧ sRB = 1 ∧ xD = 6 ∧ sLD = 1 ∧ sRD = 1)

/-- The table of the even rows into `6 Q ^ 2`. -/
theorem even_table_six (Q x sL sR sX bL bR : ℤ) (hsX : sX = 6) (hQ : 0 < Q)
    (hQ2 : ¬ (2 : ℤ) ∣ Q) (hQ7 : (7 : ℤ) ∣ Q) (hsL : 1 ≤ sL)
    (hsR : 1 ≤ sR) (hx : 1 ≤ x)
    (wL1 : sL * Q ≤ 5 * bL) (wL2 : 5 * bL ≤ 4 * (sL * Q))
    (wR1 : sR * Q ≤ 5 * bR) (wR2 : 5 * bR ≤ 4 * (sR * Q))
    (hE : x * sL * sR * Q + bL * sR - sL * bR = sX * Q)
    (p2L : ¬ (2 : ℤ) ∣ sL ∨ ¬ (2 : ℤ) ∣ bL) (p2R : ¬ (2 : ℤ) ∣ sR ∨ ¬ (2 : ℤ) ∣ bR)
    (p3L : ¬ (3 : ℤ) ∣ sL ∨ ¬ (3 : ℤ) ∣ bL) (p3R : ¬ (3 : ℤ) ∣ sR ∨ ¬ (3 : ℤ) ∣ bR)
    (p7L : ¬ (7 : ℤ) ∣ bL) (p7R : ¬ (7 : ℤ) ∣ bR) : EvenTable6 x sL sR := by
  subst hsX
  obtain ⟨h1, -⟩ := even_fold_window Q x sL sR 6 bL bR hQ (by omega) (by omega)
    wL1 wL2 wR1 wR2 hE
  obtain ⟨b1, b2, b3, b4⟩ := even_row_bounds x sL sR 6 hsL hsR hx h1
  have hx6 : x ≤ 6 := by omega
  unfold EvenTable6
  rcases (show x = 1 ∨ 2 ≤ x by omega) with rfl | hx2
  · have hsL15 : sL ≤ 15 := by omega
    have hsR15 : sR ≤ 15 := by omega
    interval_cases sL <;> interval_cases sR <;> (try (exfalso; linarith)) <;>
      norm_num at p2L p2R p3L p3R ⊢ <;> (exfalso; omega)
  · have hP4 : 7 * (sL * sR) ≤ 30 := by nlinarith
    have hsL4 : sL ≤ 4 := by omega
    have hsR4 : sR ≤ 4 := by omega
    interval_cases sL <;> interval_cases sR <;> (try (exfalso; linarith)) <;>
      norm_num at p2L p2R p3L p3R ⊢ <;> interval_cases x <;> first | (exfalso; omega) | simp

/-- The integer case split of the rows seven and nine: the tables of both halves, the left row and
`s ∣ s_LB s_LD` leave the configurations of `HalfRow` and the pair with all cofactors two. -/
theorem half_row_core (sB sD s xB sLB sRB xD sLD sRD : ℤ)
    (hrow : (sB = 3 ∧ sD = 6 ∧ s = 2) ∨ (sB = 4 ∧ sD = 4 ∧ s = 2))
    (tB : (sB = 3 → EvenTable3 xB sLB sRB) ∧ (sB = 4 → EvenTable4 xB sLB sRB))
    (tD : (sD = 6 → EvenTable6 xD sLD sRD) ∧ (sD = 4 → EvenTable4 xD sLD sRD))
    (hI1 : sD * sLD * sRB = sB * sLB * sRD) (hdv : s ∣ sLB * sLD)
    (h22 : ¬ (sB = 4 ∧ sLB = 2 ∧ sRB = 2 ∧ sLD = 2 ∧ sRD = 2)) :
    HalfRow sB sD s xB sLB sRB xD sLD sRD := by
  rcases hrow with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have t1 := tB.1 rfl
    have t2 := tD.1 rfl
    unfold EvenTable3 at t1
    unfold EvenTable6 at t2
    rcases t1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ <;>
      rcases t2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first | (exfalso; omega) | simp [HalfRow]
  · have t1 := tB.2 rfl
    have t2 := tD.2 rfl
    unfold EvenTable4 at t1 t2
    rcases t1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases t2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first | (exfalso; omega) | simp [HalfRow]

/-- The pair of left halves with cofactors two: the residue law, the windows and the parity give
equal upper right entries, the equal determinants then give `2 Q ∣ a_LD - a_LB`, against
`a_LD - a_LB = ε Q`. -/
theorem twin_two_two (Q ε δ aLB aLD bLB bLD dLB dLD : ℤ) (hQ : 0 < Q) (hQ2 : ¬ (2 : ℤ) ∣ Q)
    (hε : ε = 1 ∨ ε = -1)
    (wB1 : 2 * Q ≤ 5 * bLB) (wB2 : 5 * bLB ≤ 8 * Q) (wD1 : 2 * Q ≤ 5 * bLD)
    (wD2 : 5 * bLD ≤ 8 * Q) (oB : ¬ (2 : ℤ) ∣ bLB) (oD : ¬ (2 : ℤ) ∣ bLD)
    (hres : Q ∣ 2 * bLB - 2 * bLD)
    (hdB : 2 * Q * dLB - aLB * bLB = δ) (hdD : 2 * Q * dLD - aLD * bLD = δ)
    (hcop : IsCoprime bLD (2 * Q)) (hI2 : aLD - aLB = ε * Q) : False := by
  obtain ⟨m, hm⟩ := hres
  have hm1 : m ≤ 2 := by
    by_contra h
    have h' : 3 ≤ m := by omega
    nlinarith
  have hm2 : -2 ≤ m := by
    by_contra h
    have h' : m ≤ -3 := by omega
    nlinarith
  have hb : bLB = bLD := by
    interval_cases m <;> omega
  have h2 : bLD * (aLD - aLB) = 2 * Q * (dLD - dLB) := by
    linear_combination hdB - hdD + aLB * hb
  obtain ⟨n, hn⟩ := hcop.symm.dvd_of_dvd_mul_left ⟨dLD - dLB, h2⟩
  have h3 : (ε - 2 * n) * Q = 0 := by linear_combination hn - hI2
  rcases mul_eq_zero.1 h3 with h | h
  · rcases hε with rfl | rfl <;> omega
  · exact absurd h hQ.ne'

/-- In the rows of `DescentRow` at the level `2 k`, `k ≥ 4`, whose halves `B` and `D` are folds of
shaped lists at the level `k`, the cofactors and connectors of the halves form one of the eight
configurations of `HalfRow`. -/
theorem half_row (k : ℕ) (hk : 4 ≤ k) {A B C D LB RB LD RD : List ℕ}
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
    HalfRow sB sD s xB sLB sRB xD sLD sRD := by
  obtain ⟨hrow, hdet, hI1, hI2k, hdv⟩ := even_descent_left k hk sA sB sC sD s y y' sLB sRB sLD sRD
    xB xD ε hAl hBl hCl hDl hA hB hC hD hy2 hy5 hy'1 hy'5 hs2 hs4 hε hP hR hT hLBl hRBl hLDl hRDl
    hLB hRB hLD hRD hxB hxD hmB hmD
  have hr : (sB : ℤ) = 1 ∨ ((sB : ℤ) = 2 ∨ (s : ℤ) = 3) ∨
      (((sB : ℤ) = 3 ∧ (sD : ℤ) = 6 ∧ (s : ℤ) = 2) ∨
        ((sB : ℤ) = 4 ∧ (sD : ℤ) = 4 ∧ (s : ℤ) = 2)) := by
    unfold DescentRow at hrow
    rcases hrow with ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ |
      ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ |
      ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ | ⟨-, h2, -, h4, h5, -, -⟩ |
      ⟨-, h2, -, h4, h5, -, -⟩ <;>
      simp [h2, h4, h5]
  rcases hr with hB1 | hsel | hrow'
  · exact (rows_one_not_folds k (by omega) sA sB sC sD s y y' sLB sRB sLD sRD xB xD ε hAl hBl hCl
      hDl hA hB hC hD hy2 hy5 hy'1 hy'5 hs2 hs4 hε hP hR hT (by omega) hLBl hRBl hLDl hRDl hLB hRB
      hLD hRD hxB hxD hmB hmD).elim
  · exact (rows_five_six_eight_not_folds k hk sA sB sC sD s y y' sLB sRB sLD sRD xB xD ε hAl hBl hCl
      hDl hA hB hC hD hy2 hy5 hy'1 hy'5 hs2 hs4 hε hP hR hT (by omega) hLBl hRBl hLDl hRDl hLB hRB
      hLD hRD hxB hxD hmB hmD).elim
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
  refine half_row_core sB sD s xB sLB sRB xD sLD sRD hrow'
    ⟨fun e => even_table_three (7 ^ k) xB sLB sRB sB (mat LB).b (mat RB).b e hQ hQ2 hQ3 hQ7 fB1
      fB2 hxB' fB3 fB4 fB5 fB6 fB7 fB8 fB9 fB10 fB11 fB12 fB13,
     fun e => even_table_four (7 ^ k) xB sLB sRB sB (mat LB).b (mat RB).b e hQ hQ3 hQ7 fB1 fB2
      hxB' fB3 fB4 fB5 fB6 fB7 fB8 fB9 fB10 fB11 fB12 fB13⟩
    ⟨fun e => even_table_six (7 ^ k) xD sLD sRD sD (mat LD).b (mat RD).b e hQ hQ2 hQ7 fD1 fD2
      hxD' fD3 fD4 fD5 fD6 fD7 fD8 fD9 fD10 fD11 fD12 fD13,
     fun e => even_table_four (7 ^ k) xD sLD sRD sD (mat LD).b (mat RD).b e hQ hQ3 hQ7 fD1 fD2
      hxD' fD3 fD4 fD5 fD6 fD7 fD8 fD9 fD10 fD11 fD12 fD13⟩ hI1 hdv ?_
  rintro ⟨e1, e2, -, e4, -⟩
  have hs : (s : ℤ) = 2 := by omega
  have hqLB : (mat LB).q = 2 * 7 ^ k := by rw [mat_q_of_den hLB, e2]
  have hqLD : (mat LD).q = 2 * 7 ^ k := by rw [mat_q_of_den hLD, e4]
  have hcop : IsCoprime ((7 : ℤ) ^ k) (s * (mat LD).a) := by
    rw [hs]
    have h1 : IsCoprime ((7 : ℤ) ^ k) 2 :=
      IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
    have h2 : IsCoprime ((7 : ℤ) ^ k) (mat LD).a := by
      have h := a_coprime_q LD
      rw [mat_q_of_den hLD] at h
      exact h.of_mul_right_right.symm
    exact h1.mul_right h2
  have hK := even_left_residue (7 ^ k) s ε sLB sLD (mat LB) (mat LD) (mat_q_of_den hLB)
    (mat_q_of_den hLD) hdet hI2k hcop
  rw [e2, e4] at hK
  have hdB : 2 * 7 ^ k * (mat LB).s - (mat LB).a * (mat LB).b = det (mat LD) := by
    rw [← hdet]
    simp only [det]
    rw [hqLB]
  have hdD : 2 * 7 ^ k * (mat LD).s - (mat LD).a * (mat LD).b = det (mat LD) := by
    simp only [det]
    rw [hqLD]
  have hcopB : IsCoprime (mat LD).b (2 * 7 ^ k) := by
    have h := b_coprime_q LD
    rw [hqLD] at h
    exact h
  have hI2' : (mat LD).a - (mat LB).a = ε * 7 ^ k := by
    rw [hs, e2, e4] at hI2k
    linarith
  have oB : ¬ (2 : ℤ) ∣ (mat LB).b := by
    rcases fB8 with h | h
    · exact (h (by omega)).elim
    · exact h
  have oD : ¬ (2 : ℤ) ∣ (mat LD).b := by
    rcases fD8 with h | h
    · exact (h (by omega)).elim
    · exact h
  exact twin_two_two (7 ^ k) ε (det (mat LD)) (mat LB).a (mat LD).a (mat LB).b (mat LD).b
    (mat LB).s (mat LD).s hQ hQ2 hε (by rw [e2] at fB3; exact fB3) (by rw [e2] at fB4; linarith)
    (by rw [e4] at fD3; exact fD3) (by rw [e4] at fD4; linarith) oB oD hK hdB hdD hcopB hI2'

/-- The case of the level `18`: in a translate pair of folds of `7 ^ 37` and
`s 7 ^ 37` whose halves `B` and `D` of denominators `s_B 7 ^ 18` and `s_D 7 ^ 18` are folds of
shaped lists at the level `9`, the cofactors and connectors form a configuration of `HalfRow`. -/
theorem half_row_nine {A B C D LB RB LD RD : List ℕ}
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
    (hmD : mat D = junctionMat (mat LD) (xD : ℤ) (-1) (mat RD)) :
    HalfRow sB sD s xB sLB sRB xD sLD sRD := by
  have e1 : 2 * 9 = 18 := by norm_num
  have e2 : 2 * (2 * 9) + 1 = 37 := by norm_num
  exact half_row 9 (by norm_num) sA sB sC sD s y y' sLB sRB sLD sRD xB xD ε hAl hBl hCl hDl
    (by rw [e1]; exact hA) (by rw [e1]; exact hB) (by rw [e1]; exact hC) (by rw [e1]; exact hD) hy2
    hy5 hy'1 hy'5 hs2 hs4 hε (by rw [e2]; exact hP) (by rw [e2]; exact hR) (by rw [e2]; exact hT)
    hLBl hRBl hLDl hRDl hLB hRB hLD hRD hxB hxD hmB hmD


end ZarembaSeven
