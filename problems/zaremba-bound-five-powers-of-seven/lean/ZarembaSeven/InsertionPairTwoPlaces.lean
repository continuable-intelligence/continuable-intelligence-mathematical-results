import ZarembaSeven.InsertionPairFirstLetters
import ZarembaSeven.ReverseState

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The two places of the pair `(2, 3)` at an even level.

At an even level `a ≥ 2`, a member `x ++ [2, 3] ++ y` of the class `(2, 3)` has the suffix
column `(q_y, a_y) = (6 b - 2 q, 3 b)`, read from the row `(q, b)` of `x`
(`pair_two_three_even_column`), so `7 ^ (a - 1) = den (x ++ y) = 6 q b - 2 q ^ 2 + 3 b ^ 2`.

The norm fixes the size of the row and no approximation:
`7 ^ (a - 1) - 7 b ^ 2 = 2 (q - b) (2 b - q)` and `15 b ^ 2 - 2 * 7 ^ (a - 1) = (2 q - 3 b) ^ 2`,
so `7 b ^ 2 ≤ 7 ^ (a - 1) < (15 / 2) b ^ 2` (`pair_two_three_size`);
the row `q / b` stays in `[1, 3 / 2)`, at distance more than one from
both roots `(3 ± √15) / 2` of `2 t ^ 2 - 6 t - 3`.

The numerator `r = num (x ++ y)` of the word of the lower level sits at a seven-adic root:
`r q = a_x 7 ^ (a - 1) + 3 ε b` with `ε = det (mat x)`, and
`q ^ 2 ((r + 3 ε) ^ 2 - 15) = 7 ^ (a - 1) (a_x ^ 2 7 ^ (a - 1) + 6 ε a_x (b + q) + 3)`; since seven
does not divide `q`, `(r + 3 ε) ^ 2 ≡ 15` modulo `7 ^ (a - 1)` (`pair_two_three_seven_adic`). With
letters at most five, `7 ^ (a - 2) < r < 6 * 7 ^ (a - 2)` at `a ≥ 3` (`pair_two_three_top_digit`):
the leading base-seven digit of `r` lies in `1, ..., 5`. The letters of `x` next to the pair read
the real place `q / b`, the outer letters of `x ++ y` read the leading seven-adic digits of the
root `r ≡ -3 ε ± √15`.

Decide sites: none. -/

/-- The suffix column of a member of the class `(2, 3)` at an even level. -/
theorem pair_two_three_even_column (a : ℕ) (ha : 2 ≤ a) (he : Even a) (x y : List ℕ)
    (hx : Letters x) (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1))
    (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    (mat y).q = 6 * (mat x).b - 2 * (mat x).q ∧ (mat y).a = 3 * (mat x).b := by
  obtain ⟨μ, hμ, hq, ha', -⟩ := pair_two_three_level_mu a ha x y hx hy hd h
  have hμ6 : μ = -6 := by
    rcases hμ with ⟨h6, -⟩ | ⟨-, ho⟩
    · exact h6
    · exact absurd he (Nat.not_even_iff_odd.mpr ho)
  subst hμ6
  constructor <;> linarith

/-- The denominator of the word of the lower level in the row of `x`. -/
theorem pair_two_three_even_den (a : ℕ) (ha : 2 ≤ a) (he : Even a) (x y : List ℕ)
    (hx : Letters x) (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1))
    (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    (7 : ℤ) ^ (a - 1) = 6 * (mat x).q * (mat x).b - 2 * (mat x).q ^ 2 + 3 * (mat x).b ^ 2 := by
  obtain ⟨hq, ha'⟩ := pair_two_three_even_column a ha he x y hx hy hd h
  have e : ((den (x ++ y) : ℕ) : ℤ) = (mat (x ++ y)).q := (mat_den _).1.symm
  rw [hd, mat_append] at e
  push_cast at e
  rw [e]
  simp only [mul, hq, ha']
  ring

/-- The norm fixes the size of the row: `7 b ^ 2 ≤ 7 ^ (a - 1)` and `2 * 7 ^ (a - 1) < 15 b ^ 2`. -/
theorem pair_two_three_size (a : ℕ) (ha : 2 ≤ a) (he : Even a) (x y : List ℕ)
    (hx : Letters x) (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1))
    (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    7 * (mat x).b ^ 2 ≤ 7 ^ (a - 1) ∧ 2 * 7 ^ (a - 1) < 15 * (mat x).b ^ 2 := by
  have hN := pair_two_three_even_den a ha he x y hx hy hd h
  obtain ⟨μ, -, -, -, hBQ, -, -, -, -⟩ := pair_two_three_window a ha x y hx hy hd h
  have hs := two_three_strict a ha x y hx hy hd h
  rw [hN]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hBQ)
      (show (0 : ℤ) ≤ 2 * (mat x).b - (mat x).q by linarith)]
  · have hne : 2 * (mat x).q - 3 * (mat x).b ≠ 0 := by linarith
    have hsq : 0 < (2 * (mat x).q - 3 * (mat x).b) ^ 2 := by positivity
    nlinarith

/-- The seven-adic place: `(num (x ++ y) + 3 det (mat x)) ^ 2 ≡ 15` modulo `7 ^ (a - 1)`. -/
theorem pair_two_three_seven_adic (a : ℕ) (ha : 2 ≤ a) (he : Even a) (x y : List ℕ)
    (hx : Letters x) (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1))
    (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    (7 : ℤ) ^ (a - 1) ∣ ((num (x ++ y) : ℤ) + 3 * det (mat x)) ^ 2 - 15 := by
  obtain ⟨hqy, hay⟩ := pair_two_three_even_column a ha he x y hx hy hd h
  have hN := pair_two_three_even_den a ha he x y hx hy hd h
  have hr : ((num (x ++ y) : ℕ) : ℤ) = (mat (x ++ y)).a := (mat_den _).2.symm
  rw [mat_append] at hr
  simp only [mul, hqy, hay] at hr
  have hε := det_mat_sq x
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  set q := (mat x).q with hqdef
  set b := (mat x).b with hbdef
  set ax := (mat x).a with haxdef
  set sx := (mat x).s with hsxdef
  have hdet : det (mat x) = q * sx - ax * b := rfl
  rw [hdet] at hε ⊢
  rw [hr]
  have key : q ^ 2 * ((ax * (6 * b - 2 * q) + sx * (3 * b) + 3 * (q * sx - ax * b)) ^ 2 - 15) =
      (7 : ℤ) ^ (a - 1) * (ax ^ 2 * 7 ^ (a - 1) + 6 * (q * sx - ax * b) * ax * (b + q) + 3) := by
    rw [hN]
    linear_combination 9 * (b + q) ^ 2 * hε
  have h7q : ¬ (7 : ℤ) ∣ q := by
    intro h7
    have h7N : (7 : ℤ) ∣ 7 ^ (a - 1) := dvd_pow_self 7 (by omega)
    rw [hN] at h7N
    have h3 : (7 : ℤ) ∣ 3 * b ^ 2 := by
      have e : 3 * b ^ 2 = (6 * q * b - 2 * q ^ 2 + 3 * b ^ 2) - q * (6 * b - 2 * q) := by ring
      rw [e]
      exact dvd_sub h7N (dvd_mul_of_dvd_left h7 _)
    have h7b : (7 : ℤ) ∣ b := by
      rcases hp.dvd_or_dvd h3 with h' | h'
      · norm_num at h'
      · exact hp.dvd_of_dvd_pow h'
    have h1 : (7 : ℤ) ∣ (q * sx - ax * b) ^ 2 := by
      have e : (q * sx - ax * b) = q * sx - ax * b := rfl
      exact dvd_pow (dvd_sub (dvd_mul_of_dvd_left h7 _) (dvd_mul_of_dvd_right h7b _)) two_ne_zero
    rw [hε] at h1
    norm_num at h1
  have hcop : IsCoprime ((7 : ℤ) ^ (a - 1)) (q ^ 2) :=
    (((Prime.coprime_iff_not_dvd hp).mpr h7q).pow_left).pow_right
  exact hcop.dvd_of_dvd_mul_left
    (Dvd.intro (ax ^ 2 * 7 ^ (a - 1) + 6 * (q * sx - ax * b) * ax * (b + q) + 3)
      (by linear_combination -key))

/-- The leading base-seven digit of `num (x ++ y)` lies in `1, ..., 5` at `a ≥ 3`. -/
theorem pair_two_three_top_digit (a : ℕ) (ha : 3 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) :
    7 ^ (a - 2) < num (x ++ y) ∧ num (x ++ y) < 6 * 7 ^ (a - 2) := by
  have hL : Letters (x ++ y) := fun t ht => (List.mem_append.mp ht).elim (hx t) (hy t)
  have hP : (7 : ℕ) ^ (a - 1) = 7 * 7 ^ (a - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hPpos : 0 < 7 ^ (a - 2) := by positivity
  have h0 : x ++ y ≠ [] := by
    intro h0
    rw [h0] at hd
    have : (7 : ℕ) ^ (a - 1) ≠ 1 := by
      rw [hP]
      omega
    exact this (by simpa [den] using hd.symm)
  have h1 := col_le_six (x ++ y) h0 hL
  rw [(mat_den _).1, (mat_den _).2] at h1
  have h1' : den (x ++ y) ≤ 6 * num (x ++ y) := by exact_mod_cast h1
  have h2 : 7 * num (x ++ y) ≤ 6 * den (x ++ y) := by
    rcases col_seven_six (x ++ y) h0 hL with h2 | h2
    · rw [(mat_den _).1, (mat_den _).2] at h2
      exact_mod_cast h2
    · rw [h2] at hd
      have : (7 : ℕ) ^ (a - 1) ≠ 1 := by
        rw [hP]
        omega
      exact absurd (by simpa [den] using hd.symm) this
  rw [hd, hP] at h1' h2
  have hne : num (x ++ y) ≠ 6 * 7 ^ (a - 2) := by
    intro he
    have hc := coprime_word (x ++ y)
    rw [he, hd, hP] at hc
    have h7 : 7 ∣ 6 * 7 ^ (a - 2) := dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) 6
    have := Nat.Coprime.coprime_dvd_left h7 hc
    have h77 : 7 ∣ 7 * 7 ^ (a - 2) := dvd_mul_right 7 _
    have := Nat.Coprime.eq_one_of_dvd this h77
    norm_num at this
  constructor
  · nlinarith
  · omega

end ZarembaSeven
