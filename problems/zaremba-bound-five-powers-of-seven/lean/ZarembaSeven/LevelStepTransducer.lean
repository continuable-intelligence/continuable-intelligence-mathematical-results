import ZarembaSeven.InsertionPairTwoPlaces
import ZarembaSeven.TranslateTransducer

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Two even levels of the pair `(2, 3)` on one branch, and the top two base-seven digits.

The two square roots of `15` modulo `7 ^ m` are compatible across levels: if
`X ^ 2 ≡ Y ^ 2 ≡ 15` then `X ≡ ± Y` (`fifteen_root_branch`; seven cannot divide both `X - Y`
and `X + Y`). With `pair_two_three_seven_adic` at two even levels `a ≤ a'`, the shifted
numerators `num + 3 det` agree up to sign modulo `7 ^ (a - 1)`
(`pair_two_three_level_branch`). On one branch (same sign, same `det (mat x)`) at levels `a`
and `a + 2`, the upper numerator is the lower one plus `D * 7 ^ (a - 1)` with `D < 49`, the two
next seven-adic digits (`pair_two_three_level_step`): the value moves by `x ↦ (x + D) / 49`,
the matrix `affineMat 49 D = [[49, 0], [D, 1]]` on the column `(den, num)`. Reading the path of
the lower word through this matrix is Raney's transducer (`matrix_run`, the argument of
`translate_run` for any nonnegative matrix of positive determinant): the states are
row-balanced matrices of determinant `49`, and the output is a prefix of the path of the upper
word followed by one run (`pair_two_three_step_run`).

The top two base-seven digits of a numerator: a word with letters at most five has its value
outside `(6/13, 7/13)` (`cut_one_two`), outside `(6/19, 7/20)` (`cut_two_three`) and outside
`(13/20, 13/19)` (`cut_inner_one`), gaps between first cylinders. So for every word with letters
at most five and denominator `7 ^ (m + 2)`, the number `D = num / 7 ^ m` of its two leading digits
lies in `8, ..., 41` and is not `16, 23, 24, 25, 32` (`top_two_digits_law`); on one branch this
is a law on the digit pair `D` of the step (`pair_two_three_step_digit_law`).

Decide sites: none. -/

/-- The two square roots of `15` modulo `7 ^ m` are `± Y`. -/
theorem fifteen_root_branch (m : ℕ) (X Y : ℤ) (hX : (7 : ℤ) ^ m ∣ X ^ 2 - 15)
    (hY : (7 : ℤ) ^ m ∣ Y ^ 2 - 15) : (7 : ℤ) ^ m ∣ X - Y ∨ (7 : ℤ) ^ m ∣ X + Y := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    left
    simp
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hprod : (7 : ℤ) ^ m ∣ (X - Y) * (X + Y) := by
    have e : (X - Y) * (X + Y) = (X ^ 2 - 15) - (Y ^ 2 - 15) := by ring
    rw [e]
    exact dvd_sub hX hY
  have h7X : (7 : ℤ) ∣ X ^ 2 - 15 := (dvd_pow_self 7 hm.ne').trans hX
  have hboth : ¬ ((7 : ℤ) ∣ X - Y ∧ (7 : ℤ) ∣ X + Y) := by
    rintro ⟨hA, hB⟩
    have h2X : (7 : ℤ) ∣ 2 * X := by
      have e : 2 * X = (X - Y) + (X + Y) := by ring
      rw [e]
      exact dvd_add hA hB
    have hXd : (7 : ℤ) ∣ X := by
      rcases hp.dvd_or_dvd h2X with h | h
      · norm_num at h
      · exact h
    have h15 : (7 : ℤ) ∣ 15 := by
      have e : (15 : ℤ) = X ^ 2 - (X ^ 2 - 15) := by ring
      rw [e]
      exact dvd_sub (dvd_pow hXd two_ne_zero) h7X
    norm_num at h15
  by_cases hB : (7 : ℤ) ∣ X + Y
  · right
    have hA : ¬ (7 : ℤ) ∣ X - Y := fun hA => hboth ⟨hA, hB⟩
    have hc : IsCoprime ((7 : ℤ) ^ m) (X - Y) :=
      ((Prime.coprime_iff_not_dvd hp).mpr hA).pow_left
    exact hc.dvd_of_dvd_mul_left hprod
  · left
    have hc : IsCoprime ((7 : ℤ) ^ m) (X + Y) :=
      ((Prime.coprime_iff_not_dvd hp).mpr hB).pow_left
    exact hc.dvd_of_dvd_mul_left (by rw [mul_comm]; exact hprod)

/-- Two members of the class `(2, 3)` at even levels `a ≤ a'` lie on the two branches of one
seven-adic root: their shifted numerators agree up to sign modulo `7 ^ (a - 1)`. -/
theorem pair_two_three_level_branch (a a' : ℕ) (ha : 2 ≤ a) (haa : a ≤ a') (he : Even a)
    (he' : Even a') (x y x' y' : List ℕ) (hx : Letters x) (hy : Letters y) (hx' : Letters x')
    (hy' : Letters y') (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [2, 3] ++ y) = 7 ^ a)
    (hd' : den (x' ++ y') = 7 ^ (a' - 1)) (h' : den (x' ++ [2, 3] ++ y') = 7 ^ a') :
    (7 : ℤ) ^ (a - 1) ∣ ((num (x' ++ y') : ℤ) + 3 * det (mat x')) -
        ((num (x ++ y) : ℤ) + 3 * det (mat x)) ∨
      (7 : ℤ) ^ (a - 1) ∣ ((num (x' ++ y') : ℤ) + 3 * det (mat x')) +
        ((num (x ++ y) : ℤ) + 3 * det (mat x)) := by
  have s1 := pair_two_three_seven_adic a ha he x y hx hy hd h
  have s2 := pair_two_three_seven_adic a' (le_trans ha haa) he' x' y' hx' hy' hd' h'
  have s2' := (pow_dvd_pow (7 : ℤ) (show a - 1 ≤ a' - 1 by omega)).trans s2
  exact fifteen_root_branch (a - 1) _ _ s2' s1

/-- One branch from level `a` to level `a + 2`: the upper numerator is the lower one plus
`D * 7 ^ (a - 1)` with `D < 49`. -/
theorem pair_two_three_level_step (a : ℕ) (ha : 3 ≤ a) (x y x' y' : List ℕ) (hx : Letters x)
    (hy : Letters y) (hx' : Letters x') (hy' : Letters y') (hd : den (x ++ y) = 7 ^ (a - 1))
    (hd' : den (x' ++ y') = 7 ^ (a + 1)) (hε : det (mat x') = det (mat x))
    (hbr : (7 : ℤ) ^ (a - 1) ∣ ((num (x' ++ y') : ℤ) + 3 * det (mat x')) -
        ((num (x ++ y) : ℤ) + 3 * det (mat x))) :
    ∃ D : ℕ, D < 49 ∧ num (x' ++ y') = num (x ++ y) + D * 7 ^ (a - 1) := by
  have t1 := (pair_two_three_top_digit a ha x y hx hy hd).2
  have t2 := (pair_two_three_top_digit (a + 2) (by omega) x' y' hx' hy'
    (by rw [hd', show a + 2 - 1 = a + 1 by omega])).2
  rw [show a + 2 - 2 = a by omega] at t2
  have hP1 : (7 : ℕ) ^ (a - 1) = 7 * 7 ^ (a - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hP2 : (7 : ℕ) ^ a = 7 * 7 ^ (a - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hPpos : 0 < 7 ^ (a - 1) := by positivity
  have hr : num (x ++ y) < 7 ^ (a - 1) := by omega
  have hr' : num (x' ++ y') < 49 * 7 ^ (a - 1) := by omega
  have hdiff : (7 : ℤ) ^ (a - 1) ∣ (num (x' ++ y') : ℤ) - (num (x ++ y) : ℤ) := by
    have e : ((num (x' ++ y') : ℤ) + 3 * det (mat x')) - ((num (x ++ y) : ℤ) + 3 * det (mat x)) =
        (num (x' ++ y') : ℤ) - (num (x ++ y) : ℤ) := by
      rw [hε]
      ring
    rwa [e] at hbr
  have hmod : num (x ++ y) ≡ num (x' ++ y') [MOD 7 ^ (a - 1)] := by
    apply (Nat.modEq_iff_dvd).mpr
    push_cast
    exact hdiff
  have hm' : num (x' ++ y') % 7 ^ (a - 1) = num (x ++ y) := by
    rw [← hmod, Nat.mod_eq_of_lt hr]
  refine ⟨num (x' ++ y') / 7 ^ (a - 1), (Nat.div_lt_iff_lt_mul hPpos).mpr hr', ?_⟩
  have e := Nat.mod_add_div (num (x' ++ y')) (7 ^ (a - 1))
  rw [hm'] at e
  rw [Nat.mul_comm (num (x' ++ y') / 7 ^ (a - 1)) (7 ^ (a - 1))]
  exact e.symm

/-- The matrix `[[n, 0], [D, 1]]` on the column `(den, num)`: the value `x ↦ (x + D) / n`. -/
def affineMat (n D : ℤ) : Mat := ⟨n, 0, D, 1⟩

/-- Raney's transducer of a nonnegative matrix `M` of determinant `d > 0`: if `M` sends the
column of `X` to `lam > 0` times the column of `Y` and `X`, `Y` have the same parity, then reading
any prefix `U` of the path of `X` stops in a row-balanced state of determinant `d` and writes a
prefix of the path of `Y` followed by a run of one symbol. -/
theorem matrix_run (M : Mat) (hM : NonNeg M) (d : ℤ) (hd : det M = d) (hdpos : 0 < d) (lam : ℤ)
    (hlam : 0 < lam) (X Y : List ℕ) (hq : (mul M (mat X)).q = lam * (mat Y).q)
    (ha : (mul M (mat X)).a = lam * (mat Y).a) (hdet : det (mat X) = det (mat Y))
    (U V : List Bool) (hUV : lrWord true X = U ++ V) :
    ∃ O B, Run M U O B ∧ det B = d ∧ B.a < B.q ∧ B.b < B.s ∧ B.q + B.s ≤ d + 1 ∧
      ∃ (c : Bool) (j : ℕ) (Z : List Bool), lrWord true Y ++ List.replicate j c = O ++ Z := by
  obtain ⟨O1, B1, h1, hd1⟩ := run_exists M hM (by rw [hd]; exact hdpos.ne') U
  rw [hd] at hd1
  obtain ⟨O2, B2, h2, hd2⟩ := run_exists B1 h1.2.1 (by rw [hd1]; exact hdpos.ne') V
  rw [hd1] at hd2
  have h12 := run_append h1 h2
  rw [← hUV] at h12
  obtain ⟨hb1, hb2, hb3, hb4⟩ := run_state_bound d hdpos hd h1
  refine ⟨O1, B1, h1, hb1, hb2, hb3, hb4, ?_⟩
  obtain ⟨K, hK, hKq, hKa⟩ := translate_state (mul M (mat X)) (mat Y) lam
    (by rw [det_mat]; exact neg_one_pow_eq_or ℤ _) hq ha
  have hX := (mat_lr X).1
  have hY := (mat_lr Y).1
  have hJ := jPow_eq_of_det hdet
  have hGG := jPow_mul_self X.length
  have key : mul M (lrMat (lrWord true X)) =
      mul (lrMat (lrWord true Y)) (mul (jPow X.length) (mul K (jPow X.length))) := by
    have e : mul M (mul (lrMat (lrWord true X)) (jPow X.length)) =
        mul (mul (lrMat (lrWord true Y)) (jPow X.length)) K := by
      rw [← hX, hK, hY, ← hJ]
    calc mul M (lrMat (lrWord true X))
        = mul (mul M (mul (lrMat (lrWord true X)) (jPow X.length))) (jPow X.length) := by
          rw [Mat.mul_assoc, Mat.mul_assoc, hGG, mul_matI]
      _ = mul (lrMat (lrWord true Y)) (mul (jPow X.length) (mul K (jPow X.length))) := by
          rw [e, Mat.mul_assoc, Mat.mul_assoc]
  have eq : mul (lrMat (O1 ++ O2)) B2 =
      mul (lrMat (lrWord true Y)) (mul (jPow X.length) (mul K (jPow X.length))) :=
    h12.1.symm.trans key
  have hd2' : 0 < det B2 := by rw [hd2]; exact hdpos
  rcases jPow_cases X.length with hG | hG
  · rw [hG, matI_mul, mul_matI] at eq
    rcases lr_prefix _ _ B2 K h12.2.1 h12.2.2 hd2' (by rw [hKq]; exact hlam) hKa eq with
      ⟨Z, hZ, -⟩ | ⟨j, hj, -⟩
    · exact ⟨true, 0, O2 ++ Z, by rw [hZ]; simp⟩
    · exact ⟨true, j, O2, by rw [← hj]⟩
  · rw [hG] at eq
    have eq2 : mul matJ (mul (mul (lrMat (O1 ++ O2)) B2) matJ) =
        mul matJ (mul (mul (lrMat (lrWord true Y)) (mul matJ (mul K matJ))) matJ) := by
      rw [eq]
    rw [conjJ_mul, conjJ_mul, lrMat_swap, lrMat_swap, conjJ_conjJ] at eq2
    obtain ⟨c1, c2, c3⟩ := conjJ_props B2 h12.2.1 h12.2.2
    rcases lr_prefix _ _ _ K c1 c2 (by rw [c3]; exact hd2') (by rw [hKq]; exact hlam) hKa eq2 with
      ⟨Z, hZ, -⟩ | ⟨j, hj, -⟩
    · have e := congrArg (List.map not) hZ
      rw [map_not_not, List.map_append, map_not_not] at e
      exact ⟨false, 0, O2 ++ Z.map not, by rw [e]; simp⟩
    · have e := congrArg (List.map not) hj
      rw [map_not_not, List.map_append, map_not_not, List.map_replicate] at e
      exact ⟨false, j, O2, e.symm⟩

/-- On one branch the word of level `a + 2` is written by Raney's transducer of
`affineMat 49 D` from the word of level `a`: every prefix of the lower path is read into a prefix of
the upper path followed by one run, through row-balanced states of determinant `49`. -/
theorem pair_two_three_step_run (a : ℕ) (ha : 3 ≤ a) (x y x' y' : List ℕ) (hx : Letters x)
    (hy : Letters y) (hx' : Letters x') (hy' : Letters y') (hd : den (x ++ y) = 7 ^ (a - 1))
    (hd' : den (x' ++ y') = 7 ^ (a + 1)) (hε : det (mat x') = det (mat x))
    (hbr : (7 : ℤ) ^ (a - 1) ∣ ((num (x' ++ y') : ℤ) + 3 * det (mat x')) -
        ((num (x ++ y) : ℤ) + 3 * det (mat x)))
    (hpar : det (mat (x ++ y)) = det (mat (x' ++ y'))) :
    ∃ D : ℕ, D < 49 ∧ num (x' ++ y') = num (x ++ y) + D * 7 ^ (a - 1) ∧
      ∀ U V : List Bool, lrWord true (x ++ y) = U ++ V →
        ∃ O B, Run (affineMat 49 D) U O B ∧ det B = 49 ∧ B.a < B.q ∧ B.b < B.s ∧
          B.q + B.s ≤ 50 ∧
          ∃ (c : Bool) (j : ℕ) (Z : List Bool),
            lrWord true (x' ++ y') ++ List.replicate j c = O ++ Z := by
  obtain ⟨D, hD, hnum⟩ := pair_two_three_level_step a ha x y x' y' hx hy hx' hy' hd hd' hε hbr
  refine ⟨D, hD, hnum, fun U V hUV => ?_⟩
  have hM : NonNeg (affineMat 49 D) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [affineMat]
  have hdet : det (affineMat 49 D) = 49 := by simp [det, affineMat]
  have hpow : (7 : ℤ) ^ (a + 1) = 49 * 7 ^ (a - 1) := by
    rw [show a + 1 = (a - 1) + 2 by omega, pow_add]
    ring
  have hq : (mul (affineMat 49 D) (mat (x ++ y))).q = 1 * (mat (x' ++ y')).q := by
    simp only [mul, affineMat]
    rw [(mat_den _).1, (mat_den _).1, hd, hd']
    push_cast
    rw [hpow]
    ring
  have ha' : (mul (affineMat 49 D) (mat (x ++ y))).a = 1 * (mat (x' ++ y')).a := by
    simp only [mul, affineMat]
    rw [(mat_den _).1, (mat_den _).2, (mat_den _).2, hd, hnum]
    push_cast
    ring
  have := matrix_run (affineMat 49 D) hM 49 hdet (by norm_num) 1 one_pos (x ++ y) (x' ++ y') hq ha'
    hpar U V hUV
  obtain ⟨O, B, h1, h2, h3, h4, h5, h6⟩ := this
  exact ⟨O, B, h1, h2, h3, h4, by linarith, h6⟩

/-- A word with letters at most five, neither empty nor `[1]`: `den ≤ 6 num` and `7 num ≤ 6 den`. -/
theorem letters_tail_bounds (l : List ℕ) (hl : Letters l) (h0 : l ≠ []) (h1 : l ≠ [1]) :
    den l ≤ 6 * num l ∧ 7 * num l ≤ 6 * den l := by
  have hA := col_le_six l h0 hl
  rw [(mat_den l).1, (mat_den l).2] at hA
  rcases col_seven_six l h0 hl with hB | hB
  · rw [(mat_den l).1, (mat_den l).2] at hB
    exact ⟨by exact_mod_cast hA, by exact_mod_cast hB⟩
  · exact absurd hB h1

theorem num_head_den (k : ℕ) (l : List ℕ) : num (k :: l) = den l := rfl

theorem letters_cons_split (w : List ℕ) (hw : Letters w) (hlong : 7 ≤ den w) :
    ∃ k l, w = k :: l ∧ 1 ≤ k ∧ k ≤ 5 ∧ Letters l ∧ l ≠ [] ∧ l ≠ [1] := by
  cases w with
  | nil => simp [den] at hlong
  | cons k l =>
    have hk := hw k List.mem_cons_self
    refine ⟨k, l, rfl, hk.1, hk.2, fun t ht => hw t (List.mem_cons_of_mem _ ht), ?_, ?_⟩
    · rintro rfl
      simp only [den] at hlong
      omega
    · rintro rfl
      simp only [den] at hlong
      omega

/-- The gap between the first cylinders `1` and `2`: the value is outside `(6/13, 7/13)`. -/
theorem cut_one_two (w : List ℕ) (hw : Letters w) (hlong : 7 ≤ den w) :
    13 * num w ≤ 6 * den w ∨ 7 * den w ≤ 13 * num w := by
  obtain ⟨k, l, rfl, hk1, -, hl, h0, h1⟩ := letters_cons_split w hw hlong
  obtain ⟨hA, hB⟩ := letters_tail_bounds l hl h0 h1
  rw [den_cons, num_head_den]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · right
    obtain rfl : k = 1 := by omega
    omega
  · left
    have := Nat.mul_le_mul_right (den l) hk2
    nlinarith

/-- The gap between the first cylinders `2` and `3`: the value is outside `(6/19, 7/20)`. -/
theorem cut_two_three (w : List ℕ) (hw : Letters w) (hlong : 7 ≤ den w) :
    19 * num w ≤ 6 * den w ∨ 7 * den w ≤ 20 * num w := by
  obtain ⟨k, l, rfl, -, -, hl, h0, h1⟩ := letters_cons_split w hw hlong
  obtain ⟨hA, hB⟩ := letters_tail_bounds l hl h0 h1
  rw [den_cons, num_head_den]
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · right
    have := Nat.mul_le_mul_right (den l) (show k ≤ 2 by omega)
    nlinarith
  · left
    have := Nat.mul_le_mul_right (den l) hk3
    nlinarith

/-- Inside the first cylinder `1`, the gap between `[1, 1]` and `[1, 2]`: outside
`(13/20, 13/19)`. -/
theorem cut_inner_one (w : List ℕ) (hw : Letters w) (hlong : 32 ≤ den w) :
    13 * num w ≤ 6 * den w ∨ 20 * num w ≤ 13 * den w ∨ 13 * den w ≤ 19 * num w := by
  obtain ⟨k, v, rfl, hk1, -, hv, hv0, hv1⟩ := letters_cons_split w hw (by omega)
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    right
    have hv7 : 7 ≤ den v := by
      rw [den_cons] at hlong
      have hnv : num v ≤ den v := by
        obtain ⟨hA, hB⟩ := letters_tail_bounds v hv hv0 hv1
        omega
      omega
    obtain ⟨k2, l, rfl, hk21, -, hl, h0, h1⟩ := letters_cons_split v hv hv7
    obtain ⟨hA, hB⟩ := letters_tail_bounds l hl h0 h1
    have e1 : num (1 :: k2 :: l) = k2 * den l + num l := by rw [num_head_den, den_cons]
    have e2 : den (1 :: k2 :: l) = k2 * den l + num l + den l := by
      rw [den_cons, num_head_den, den_cons]
      ring
    rw [e1, e2]
    rcases Nat.lt_or_ge k2 2 with hk22 | hk22
    · left
      obtain rfl : k2 = 1 := by omega
      omega
    · right
      have := Nat.mul_le_mul_right (den l) hk22
      nlinarith
  · left
    obtain ⟨hA, hB⟩ := letters_tail_bounds v hv hv0 hv1
    rw [den_cons, num_head_den]
    have := Nat.mul_le_mul_right (den v) hk2
    nlinarith

/-- The top two base-seven digits of a numerator: for a word with letters at most five and
denominator `7 ^ (m + 2)`, the number `num / 7 ^ m` lies in `8, ..., 41` and is not
`16, 23, 24, 25, 32`. -/
theorem top_two_digits_law (m : ℕ) (w : List ℕ) (hw : Letters w) (hd : den w = 7 ^ (m + 2)) :
    8 * 7 ^ m < num w ∧ num w < 42 * 7 ^ m ∧ ¬ (16 * 7 ^ m ≤ num w ∧ num w < 17 * 7 ^ m) ∧
      ¬ (23 * 7 ^ m ≤ num w ∧ num w < 26 * 7 ^ m) ∧
      ¬ (32 * 7 ^ m ≤ num w ∧ num w < 33 * 7 ^ m) := by
  have hP : (7 : ℕ) ^ (m + 2) = 49 * 7 ^ m := by
    rw [pow_add]
    ring
  have hPpos : 0 < 7 ^ m := by positivity
  rw [hP] at hd
  have h0 : w ≠ [] := by
    rintro rfl
    simp only [den] at hd
    omega
  have hA := col_le_six w h0 hw
  rw [(mat_den w).1, (mat_den w).2] at hA
  have hA' : den w ≤ 6 * num w := by exact_mod_cast hA
  have hB' : 7 * num w ≤ 6 * den w := by
    rcases col_seven_six w h0 hw with hB | hB
    · rw [(mat_den w).1, (mat_den w).2] at hB
      exact_mod_cast hB
    · rw [hB] at hd
      simp only [den] at hd
      omega
  have hne : num w ≠ 42 * 7 ^ m := by
    intro he
    have hc := coprime_word w
    rw [he, hd] at hc
    have h7 : 7 ∣ 42 * 7 ^ m := dvd_mul_of_dvd_left (by norm_num) _
    have := Nat.Coprime.coprime_dvd_left h7 hc
    have h77 : 7 ∣ 49 * 7 ^ m := dvd_mul_of_dvd_left (by norm_num) _
    have := Nat.Coprime.eq_one_of_dvd this h77
    norm_num at this
  have c1 := cut_one_two w hw (by omega)
  have c2 := cut_two_three w hw (by omega)
  have c3 := cut_inner_one w hw (by omega)
  rw [hd] at hA' hB' c1 c2 c3
  generalize 7 ^ m = P at *
  omega

/-- On one branch the two seven-adic digits `D` of the step from level `a` to level `a + 2` obey
the top two digits law of the upper word: `8 ≤ D ≤ 41` and `D ∉ {16, 23, 24, 25, 32}`. -/
theorem pair_two_three_step_digit_law (a : ℕ) (ha : 3 ≤ a) (x y x' y' : List ℕ)
    (hx : Letters x) (hy : Letters y) (hx' : Letters x') (hy' : Letters y')
    (hd : den (x ++ y) = 7 ^ (a - 1)) (D : ℕ)
    (hd' : den (x' ++ y') = 7 ^ (a + 1))
    (hnum : num (x' ++ y') = num (x ++ y) + D * 7 ^ (a - 1)) :
    8 ≤ D ∧ D ≤ 41 ∧ D ≠ 16 ∧ D ≠ 23 ∧ D ≠ 24 ∧ D ≠ 25 ∧ D ≠ 32 := by
  have hL' : Letters (x' ++ y') := fun t ht => (List.mem_append.mp ht).elim (hx' t) (hy' t)
  have law := top_two_digits_law (a - 1) (x' ++ y') hL'
    (by rw [hd', show a - 1 + 2 = a + 1 by omega])
  have t1 := (pair_two_three_top_digit a ha x y hx hy hd).2
  have hP1 : (7 : ℕ) ^ (a - 1) = 7 * 7 ^ (a - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hr : num (x ++ y) < 7 ^ (a - 1) := by omega
  rw [hnum] at law
  obtain ⟨l1, l2, l3, l4, l5⟩ := law
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hc
    have := Nat.mul_le_mul_right (7 ^ (a - 1)) (show D ≤ 7 by omega)
    omega
  · by_contra hc
    have := Nat.mul_le_mul_right (7 ^ (a - 1)) (show 42 ≤ D by omega)
    omega
  · rintro rfl
    omega
  · rintro rfl
    omega
  · rintro rfl
    omega
  · rintro rfl
    omega
  · rintro rfl
    omega

end ZarembaSeven
