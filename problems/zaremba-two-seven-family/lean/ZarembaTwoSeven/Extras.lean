import ZarembaTwoSeven.Main
import ZarembaTwoSeven.Sanity

set_option autoImplicit false

namespace ZarembaTwoSeven

/-! The corollary of the note on multiples of the powers of seven, stated as a declaration. -/

/-- Every power `7 ^ n`, `n ≥ 1`, has a multiple `2 ^ m * 7 ^ n` with `4 n < m ≤ 9 n` that
satisfies the conjecture with the constant five: `main` at `k = Nat.log 2 n + 1`
(`exponent_bounds`). -/
theorem multiple_seven_pow (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 4 * n < m ∧ m ≤ 9 * n ∧ IsZaremba 5 (2 ^ m * 7 ^ n) := by
  obtain ⟨h1, h2, h3⟩ := exponent_bounds n hn
  exact ⟨_, h2, h3, main _ n h1⟩

/-- The continuant matrices of the two words of `pair_32`: `M(4, 1, 1, 3) = [[32, 9], [7, 2]]`
and `M(1, 2, 1, 1, 3, 1) = [[32, 25], [23, 18]]`. One fixed computation, by `norm_num`. -/
theorem mat_base_32 :
    mat [4, 1, 1, 3] = ⟨32, 9, 7, 2⟩ ∧ mat [1, 2, 1, 1, 3, 1] = ⟨32, 25, 23, 18⟩ := by
  constructor <;> ext <;> norm_num [mat]

/-- The member `k = 0`, `n = 0` of the family is `2 ^ 5 * 7 ^ 0 = 32`. One fixed computation. -/
theorem member_zero_zero : 2 ^ (5 * 2 ^ 0 - 0) * 7 ^ 0 = 32 := by norm_num

end ZarembaTwoSeven
