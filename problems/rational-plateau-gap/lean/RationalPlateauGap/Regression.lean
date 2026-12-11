import RationalPlateauGap.Statement

/-!
# Exact regression: the left endpoint of the plateau of `2/5` is less than `3/4`

For the slope `2/5` the standard pair is `(u, v) = (010, 10)`, `B₁ = A₀ A₁ A₀ = [[2,3],[1,2]]`,
`B₂ = A₀ A₁ = [[2,1],[1,1]]`, `A = B₁ B₂ = [[7,5],[4,3]]`, `q = 5`, `q₁ = 3`. The left endpoint is
`(2 + 17 √6 / 24)^5 / (5 + 2 √6)^3 = 18577/18432 - (23339/221184) √6 = 0.7494…`
(`Sanity.leftEndpoint_two_fifths`), which is less than `3/4`. All arithmetic is exact in `ℚ(√6)`.
-/

set_option autoImplicit false

namespace RationalPlateauGap

/-- The left endpoint of the plateau of `2/5` is less than `3/4`. -/
theorem plateau_two_fifths_left_lt :
    (18577 / 18432 : ℝ) - (23339 / 221184) * Real.sqrt 6 < 3 / 4 := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  nlinarith [mul_nonneg h0 h0]

end RationalPlateauGap
