import ZarembaSeven.InsertionPairLetterFifteen
import ZarembaSeven.TwistedLayer

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The first letters on both sides of an inserted pair, and their windows on the orbit.

The row of a word reads its letters from the end, `q / b = [x_k; x_(k-1), ..., x_1]`, and the column
reads them from the start, `q_y / a_y = [y_1; y_2, ...]`. With letters at most five, `7 b ≤ 6 q`
unless the word is `[1]` (`row_seven_six`), and by reversal `7 a ≤ 6 q` unless the word is `[1]`
(`col_seven_six`) and `q ≤ 6 a` (`col_le_six`).

For a member at a level `a ≥ 3` these bounds cut the windows of the two pairs: the class `(2, 3)`
has `7 b ≤ 6 q` and `4 q ≤ 5 b` (`pair_two_three_first_letters`, with the strict window
`two_three_strict`), the class `(1, 4)` has `7 b ≤ 6 q` and `11 q ≤ 18 b`
(`pair_one_four_first_letters`). On the orbit of the letter laws this reads
`1 / 2 ≤ √15 tanh (log (4 + √15) t) ≤ 2 / 3` for `(2, 3)` at even levels
(`pair_two_three_orbit_first_letters`) and `2 / 11 ≤ √2 tanh (log (3 + 2 √2) t / 2) ≤ 5 / 12` for
`(1, 4)` (`pair_one_four_orbit_first_letters`). -/

/-- A nonempty word with letters at most five has `7 b ≤ 6 q` for its row, unless it is `[1]`. -/
theorem row_seven_six (w : List ℕ) (hw0 : w ≠ []) (hw : Letters w) :
    7 * (mat w).b ≤ 6 * (mat w).q ∨ w = [1] := by
  obtain ⟨w0, k, rfl⟩ : ∃ w0 k, w = w0 ++ [k] :=
    ⟨w.dropLast, w.getLast hw0, (List.dropLast_append_getLast hw0).symm⟩
  have hk : 1 ≤ k ∧ k ≤ 5 := hw k (by simp)
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk.1
  by_cases h0 : w0 = []
  · subst h0
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · right
      have hk' : k = 1 := by omega
      simp [hk']
    · left
      have h2' : (2 : ℤ) ≤ k := by exact_mod_cast h2
      simp only [List.nil_append, mat]
      linarith
  · left
    have hL : Letters w0 := fun t ht => hw t (List.mem_append_left _ ht)
    have h6 := den_le_six w0 h0 hL
    have hq0 : (0 : ℤ) ≤ (mat w0).q := by rw [(mat_den _).1]; positivity
    rw [mat_append]
    simp only [mat, mul]
    nlinarith

/-- A nonempty word with letters at most five has `7 a ≤ 6 q` for its column, unless it is `[1]`. -/
theorem col_seven_six (w : List ℕ) (hw0 : w ≠ []) (hw : Letters w) :
    7 * (mat w).a ≤ 6 * (mat w).q ∨ w = [1] := by
  have hr0 : w.reverse ≠ [] := by simpa using hw0
  have hr : Letters w.reverse := fun t ht => hw t (List.mem_reverse.mp ht)
  rcases row_seven_six w.reverse hr0 hr with h | h
  · left
    rw [mat_reverse] at h
    exact h
  · right
    have h' := congrArg List.reverse h
    simpa using h'

/-- A nonempty word with letters at most five has `q ≤ 6 a` for its column. -/
theorem col_le_six (w : List ℕ) (hw0 : w ≠ []) (hw : Letters w) : (mat w).q ≤ 6 * (mat w).a := by
  have h := den_le_six w.reverse (by simpa using hw0) (fun t ht => hw t (List.mem_reverse.mp ht))
  rw [mat_reverse] at h
  exact h

/-- The window of the pair `(2, 3)` is strict at every level `a ≥ 2`: `2 q = 3 b` would give
`12 * 7 ^ (a - 1) = 5 (-3 μ b ^ 2)`. -/
theorem two_three_strict (a : ℕ) (ha : 2 ≤ a) (x y : List ℕ) (hx : Letters x) (hy : Letters y)
    (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    2 * (mat x).q < 3 * (mat x).b := by
  obtain ⟨μ, -, -, -, -, hQ2, -, -, hn⟩ := pair_two_three_window a ha x y hx hy hd h
  rcases lt_or_eq_of_le hQ2 with hlt | heq
  · exact hlt
  · exfalso
    have h12 : 12 * (7 : ℤ) ^ (a - 1) = 5 * (-3 * μ * (mat x).b ^ 2) := by
      linear_combination (-2) * hn + (μ * (2 * (mat x).q - 3 * (mat x).b)) * heq
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    rcases hp5.dvd_or_dvd ⟨_, h12⟩ with h5 | h5
    · norm_num at h5
    · have h57 := hp5.dvd_of_dvd_pow h5
      norm_num at h57

/-- At a level `a ≥ 3` seven to the power `a - 1` is at least forty-nine. -/
theorem forty_nine_le_seven_pow (a : ℕ) (ha : 3 ≤ a) : (49 : ℤ) ≤ 7 ^ (a - 1) := by
  have e : (7 : ℤ) ^ (a - 1) = 7 ^ (a - 3) * 49 := by
    rw [show a - 1 = (a - 3) + 2 by omega, pow_add]
    norm_num
  have hp : (0 : ℤ) < 7 ^ (a - 3) := by positivity
  rw [e]
  generalize (7 : ℤ) ^ (a - 3) = P at hp ⊢
  omega

/-- The first letters around the pair `(2, 3)` at a level `a ≥ 3`: `7 b ≤ 6 q` (the letter of `x`
next to the pair) and `4 q ≤ 5 b` (the second letter of `y`, through the column law). -/
theorem pair_two_three_first_letters (a : ℕ) (ha : 3 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    7 * (mat x).b ≤ 6 * (mat x).q ∧ 4 * (mat x).q ≤ 5 * (mat x).b := by
  obtain ⟨μ, hμ, hd6, hB1, -, -, hq, ha', hn⟩ :=
    pair_two_three_window a (by omega) x y hx hy hd h
  have hs := two_three_strict a (by omega) x y hx hy hd h
  have hμ6 : -6 ≤ μ := by
    have := Int.le_of_dvd (by norm_num) ((neg_dvd).mpr hd6)
    linarith
  have h49 := forty_nine_le_seven_pow a ha
  have hx0 : x ≠ [] := by
    rintro rfl
    simp [mat] at hB1
  have hy0 : y ≠ [] := by
    rintro rfl
    simp only [mat] at ha'
    nlinarith
  constructor
  · rcases row_seven_six x hx0 hx with h7 | rfl
    · exact h7
    · exfalso
      simp only [mat] at hn
      push_cast at hn
      nlinarith
  · rcases col_seven_six y hy0 hy with h7 | rfl
    · nlinarith
    · exfalso
      simp only [mat] at hq ha'
      push_cast at hq ha'
      nlinarith

/-- The first letters around the pair `(1, 4)` at a level `a ≥ 3`: `7 b ≤ 6 q` (the letter of `x`
next to the pair) and `11 q ≤ 18 b` (the first letter of `y`, through the column law). -/
theorem pair_one_four_first_letters (a : ℕ) (ha : 3 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [1, 4] ++ y) = 7 ^ a) :
    7 * (mat x).b ≤ 6 * (mat x).q ∧ 11 * (mat x).q ≤ 18 * (mat x).b := by
  obtain ⟨μ, hμ, hB1, -, hQ2, hq, ha', hn⟩ := pair_one_four_window a (by omega) x y hx hy hd h
  have hμ8 : 1 ≤ μ ∧ μ ≤ 8 := by
    rcases hμ with rfl | rfl | rfl | rfl <;> norm_num
  have h49 := forty_nine_le_seven_pow a ha
  have hx0 : x ≠ [] := by
    rintro rfl
    simp [mat] at hB1
  have hy0 : y ≠ [] := by
    rintro rfl
    simp only [mat] at ha'
    nlinarith
  constructor
  · rcases row_seven_six x hx0 hx with h7 | rfl
    · exact h7
    · exfalso
      simp only [mat] at hn
      push_cast at hn
      nlinarith
  · have h6 := col_le_six y hy0 hy
    nlinarith

/-- The first-letter window of the class `(2, 3)` on the orbit, at an even level `a ≥ 4`:
`1 / 2 ≤ √15 tanh (log (4 + √15) t) ≤ 2 / 3` with `t` as in `pair_two_three_letter_law`. -/
theorem pair_two_three_orbit_first_letters (a : ℕ) (ha : 3 ≤ a) (he : Even a) (x y : List ℕ)
    (hx : Letters x) (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1))
    (h : den (x ++ [2, 3] ++ y) = 7 ^ a) :
    ((7 : ℤ) ∣ (mat x).q - 2 * (mat x).b ∧
        1 - fifteenAngle ≤ Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle) ∧
        1 / 2 ≤ Real.sqrt 15 * Real.tanh (Real.log (4 + Real.sqrt 15) *
          (1 - Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle))) ∧
        Real.sqrt 15 * Real.tanh (Real.log (4 + Real.sqrt 15) *
          (1 - Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle))) ≤ 2 / 3) ∨
      ((7 : ℤ) ∣ (mat x).q - (mat x).b ∧
        Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle) ≤ fifteenAngle ∧
        1 / 2 ≤ Real.sqrt 15 * Real.tanh (Real.log (4 + Real.sqrt 15) *
          Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle)) ∧
        Real.sqrt 15 * Real.tanh (Real.log (4 + Real.sqrt 15) *
          Int.fract (((a - 1 : ℕ) : ℝ) * fifteenAngle)) ≤ 2 / 3) := by
  obtain ⟨h1, h2⟩ := pair_two_three_first_letters a ha x y hx hy hd h
  obtain ⟨μ, -, -, hB1, -⟩ := pair_two_three_window a (by omega) x y hx hy hd h
  have hB : (0 : ℝ) < (mat x).b := by exact_mod_cast (show (0 : ℤ) < (mat x).b by omega)
  have hlo : (7 : ℝ) / 6 ≤ ((mat x).q : ℝ) / (mat x).b := by
    rw [div_le_div_iff₀ (by norm_num) hB]
    exact_mod_cast (show 7 * (mat x).b ≤ (mat x).q * 6 by linarith)
  have hhi : ((mat x).q : ℝ) / (mat x).b ≤ 5 / 4 := by
    rw [div_le_div_iff₀ hB (by norm_num)]
    exact_mod_cast (show (mat x).q * 4 ≤ 5 * (mat x).b by linarith)
  obtain ⟨m, u, -, ⟨hb, -, -, hf, hQB⟩ | ⟨hb, -, -, hf, hQB⟩⟩ :=
    pair_two_three_letter_law a (by omega) he x y hx hy hd h
  · exact Or.inl ⟨hb, hf, by linarith, by linarith⟩
  · exact Or.inr ⟨hb, hf, by linarith, by linarith⟩

/-- The first-letter window of the class `(1, 4)` on the orbit, at a level `a ≥ 3`:
`2 / 11 ≤ √2 tanh (log (3 + 2 √2) t / 2) ≤ 5 / 12` with `t` as in `pair_one_four_letter_law`. -/
theorem pair_one_four_orbit_first_letters (a : ℕ) (ha : 3 ≤ a) (x y : List ℕ) (hx : Letters x)
    (hy : Letters y) (hd : den (x ++ y) = 7 ^ (a - 1)) (h : den (x ++ [1, 4] ++ y) = 7 ^ a) :
    ((7 : ℤ) ∣ (mat x).q - (mat x).b ∧ sevenAngle ≤ Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle) ∧
        2 / 11 ≤ Real.sqrt 2 * Real.tanh (Real.log (3 + 2 * Real.sqrt 2) *
          (1 - Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle)) / 2) ∧
        Real.sqrt 2 * Real.tanh (Real.log (3 + 2 * Real.sqrt 2) *
          (1 - Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle)) / 2) ≤ 5 / 12) ∨
      ((7 : ℤ) ∣ (mat x).q - 3 * (mat x).b ∧
        Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle) ≤ 1 - sevenAngle ∧
        2 / 11 ≤ Real.sqrt 2 * Real.tanh (Real.log (3 + 2 * Real.sqrt 2) *
          Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle) / 2) ∧
        Real.sqrt 2 * Real.tanh (Real.log (3 + 2 * Real.sqrt 2) *
          Int.fract (((a - 1 : ℕ) : ℝ) * sevenAngle) / 2) ≤ 5 / 12) := by
  obtain ⟨h1, h2⟩ := pair_one_four_first_letters a ha x y hx hy hd h
  obtain ⟨μ, -, hB1, -⟩ := pair_one_four_window a (by omega) x y hx hy hd h
  have hB : (0 : ℝ) < (mat x).b := by exact_mod_cast (show (0 : ℤ) < (mat x).b by omega)
  have hlo : (7 : ℝ) / 6 ≤ ((mat x).q : ℝ) / (mat x).b := by
    rw [div_le_div_iff₀ (by norm_num) hB]
    exact_mod_cast (show 7 * (mat x).b ≤ (mat x).q * 6 by linarith)
  have hhi : ((mat x).q : ℝ) / (mat x).b ≤ 18 / 11 := by
    rw [div_le_div_iff₀ hB (by norm_num)]
    exact_mod_cast (show (mat x).q * 11 ≤ 18 * (mat x).b by linarith)
  rcases pair_one_four_letter_law a (by omega) x y hx hy hd h with ⟨hb, hf, hQB⟩ | ⟨hb, hf, hQB⟩
  · exact Or.inl ⟨hb, hf, by linarith, by linarith⟩
  · exact Or.inr ⟨hb, hf, by linarith, by linarith⟩

end ZarembaSeven
