import ZarembaTwoSeven.Words

set_option autoImplicit false

namespace ZarembaTwoSeven

/-! Satisfiability of the hypothesis of `Statement`, the first members of the family, degenerate
objects and a negative instance of the predicate. -/

/-- The side condition `n < 2 ^ k` of the statement is satisfiable with `n ≥ 1`. -/
theorem witness_main : ∃ k n : ℕ, ∃ _ : n < 2 ^ k, True := ⟨1, 1, by norm_num, trivial⟩

/-- Every exponent `n ≥ 1` of seven occurs in the family, with `k` the least exponent such that
`n < 2 ^ k`; the exponent of two is then more than `4 n` and at most `9 n`. -/
theorem exponent_bounds (n : ℕ) (hn : 1 ≤ n) :
    n < 2 ^ (Nat.log 2 n + 1) ∧ 4 * n < 5 * 2 ^ (Nat.log 2 n + 1) - n ∧
      5 * 2 ^ (Nat.log 2 n + 1) - n ≤ 9 * n := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h3 : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := by rw [pow_succ]; ring
  omega

/-- The members of the family are at least `32`; the degenerate denominators `1` and `2` do not
occur. -/
theorem thirty_two_le (k n : ℕ) (h : n < 2 ^ k) : 32 ≤ 2 ^ (5 * 2 ^ k - n) * 7 ^ n := by
  have e : 5 ≤ 5 * 2 ^ k - n := by omega
  have a : 2 ^ 5 ≤ 2 ^ (5 * 2 ^ k - n) := Nat.pow_le_pow_right (by norm_num) e
  have b : 1 ≤ 7 ^ n := Nat.one_le_pow _ _ (by norm_num)
  calc 32 = 2 ^ 5 * 1 := by norm_num
    _ ≤ 2 ^ (5 * 2 ^ k - n) * 7 ^ n := Nat.mul_le_mul a b

/-- The member `k = 0`, `n = 0` is `32`; one of its fractions is `7 / 32 = [0; 4, 1, 1, 3]`. -/
theorem quotients_seven_thirty_two : quotients 7 32 = [4, 1, 1, 3] := by
  simpa [num, den] using (quotients_word [4, 1, 1] 3 (by omega) (by simp)).2.2

/-- The member `k = 1`, `n = 1` is `2 ^ 9 * 7 = 3584`; one of its fractions is
`785 / 3584 = [0; 4, 1, 1, 3, 3, 4, 1, 1, 3]` (a fixed word). -/
theorem quotients_first_seven :
    quotients 785 (2 ^ (5 * 2 ^ 1 - 1) * 7 ^ 1) = [4, 1, 1, 3, 3, 4, 1, 1, 3] := by
  have := (quotients_word [4, 1, 1, 3, 3, 4, 1, 1] 3 (by omega) (by simp)).2.2
  simpa [num, den] using this

/-- The member `k = 1`, `n = 1` satisfies the conjecture with the constant five. -/
theorem isZaremba_first_seven : IsZaremba 5 (2 ^ (5 * 2 ^ 1 - 1) * 7 ^ 1) :=
  isZaremba_word [4, 1, 1, 3, 3, 4, 1, 1] 3 _ (by omega) (by simp [Letters]) (by simp [den])

/-- Degenerate denominator: for `q = 1` the predicate holds with `a = 0` and no partial quotient
at all; this is why the family is kept away from `1` (see `thirty_two_le`). -/
theorem isZaremba_zero_one : IsZaremba 0 1 := ⟨0, by norm_num, by norm_num, by simp [quotients]⟩

/-- The predicate is not vacuous at the constant four: the denominator `6` has no reduced fraction
with partial quotients at most four (`1 / 6 = [0; 6]`, `5 / 6 = [0; 1, 5]`). A fixed object. -/
theorem not_isZaremba_four_six : ¬ IsZaremba 4 6 := by
  rintro ⟨a, h, hc, hx⟩
  interval_cases a
  · simp at hc
  · have := hx 6 (by simp [quotients])
    omega
  · norm_num at hc
  · norm_num at hc
  · norm_num at hc
  · have := hx 5 (by simp [quotients])
    omega

end ZarembaTwoSeven
