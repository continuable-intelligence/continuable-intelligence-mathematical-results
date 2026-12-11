import ZarembaTwoSeven.Base

set_option autoImplicit false

namespace ZarembaTwoSeven

/-! The recursion on the binary digits of the exponent of seven and the main theorem. -/

/-- Pairs exist for all `2 ^ (5 * 2 ^ k - n) * 7 ^ n` with `n < 2 ^ k`: a zero digit is the fold
with the connector one, a one digit is the fold with the connector seven halves. -/
theorem pairs (k : ℕ) : ∀ n : ℕ, n < 2 ^ k → Pair ((2 : ℤ) ^ (5 * 2 ^ k - n) * 7 ^ n) := by
  induction k with
  | zero =>
    intro n h
    obtain rfl : n = 0 := by simpa using h
    norm_num
    exact pair_32
  | succ k ih =>
    intro n h
    have hk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hm : m < 2 ^ k := by omega
      have he : 5 * 2 ^ (k + 1) - 2 * m = 2 * (5 * 2 ^ k - m) := by omega
      have := (ih m hm).one
      rw [he]
      convert this using 1
      generalize 5 * 2 ^ k - m = e
      rw [pow_mul', pow_mul' (7 : ℤ)]
      ring
    · have hm : m < 2 ^ k := by omega
      have he : 5 * 2 ^ (k + 1) - (2 * m + 1) + 1 = 2 * (5 * 2 ^ k - m) := by omega
      refine (ih m hm).seven ?_
      calc (2 : ℤ) * (2 ^ (5 * 2 ^ (k + 1) - (2 * m + 1)) * 7 ^ (2 * m + 1))
          = 2 ^ (5 * 2 ^ (k + 1) - (2 * m + 1) + 1) * 7 ^ (2 * m + 1) := by ring
        _ = 2 ^ (2 * (5 * 2 ^ k - m)) * 7 ^ (2 * m + 1) := by rw [he]
        _ = 7 * (2 ^ (5 * 2 ^ k - m) * 7 ^ m) ^ 2 := by
          generalize 5 * 2 ^ k - m = e
          rw [pow_mul', pow_succ (7 : ℤ), pow_mul' (7 : ℤ)]
          ring

/-- Zaremba's conjecture with the constant five holds for `2 ^ (5 * 2 ^ k - n) * 7 ^ n`,
`n < 2 ^ k`. -/
theorem main : Statement := by
  intro k n h
  exact (pairs k n h).isZaremba _ (by push_cast; ring)

end ZarembaTwoSeven
