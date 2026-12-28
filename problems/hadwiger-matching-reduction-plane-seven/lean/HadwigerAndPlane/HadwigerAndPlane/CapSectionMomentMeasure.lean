import HadwigerAndPlane.CapSectionPencil

set_option autoImplicit false

/-!
# Section certificates of degree four do not exclude a cap of 42 points in PG(4, 4)

The cubic section law (`exists_sectionCount_lt_of_cubic`) excludes a size `x` when a
polynomial `p k = c₀ + c₁ k + c₂ (k)₂ + c₃ (k)₃ + c₄ (k)₄`, nonnegative at every possible section
size, has a negative value on the section moments. In `PG(4, 4)` the hyperplane sections of a
cap of `x` points satisfy `∑ 1 = 341`, `∑ k = 85 x`, `∑ (k)₂ = 21 (x)₂`, `∑ (k)₃ = 5 (x)₃` and
`∑ (k)₄ ≥ (x)₄` (four points spanning a solid lie on one hyperplane, four points of a plane on
five), so with `c₄ ≤ 0` the value is `341 c₀ + 85 x c₁ + 21 (x)₂ c₂ + 5 (x)₃ c₃ + (x)₄ c₄`.

* `zero_le_section_value_forty_two`: at `x = 42` and sections of at most `17` points the value
  is nonnegative for every such `p`; the weights `2384/187, 165, 1568/11, 352/17` at the sizes
  `0, 10, 11, 17` give the first four moments exactly and the fourth above `(42)₄`.
* `zero_le_plane_value_eighteen`: in `PG(3, 4)` the plane sections of a cap of `x` points
  satisfy `∑ 1 = 85`, `∑ s = 21 x`, `∑ (s)₂ = 5 (x)₂`, `∑ (s)₃ = (x)₃` and `∑ (s)₄ ≥ 0`; at
  `x = 18` and sections of at most `6` points the value is nonnegative for every such `p`, with
  the weights `14/5, 54/5, 306/5, 51/5` at the sizes `0, 1, 5, 6`.

So no such certificate bounds a cap of `PG(4, 4)` by `41` from the bound `17` on its sections,
and none bounds a cap of `PG(3, 4)` by `17` from the bound `6` on its plane sections.

A nonnegative combination of four values of `p` and of `-c₄`, found by `linarith`.
-/

namespace HadwigerAndPlane

/-- At `x = 42` in `PG(4, 4)`, every polynomial `p` of degree at most four with `c₄ ≤ 0`,
nonnegative at the section sizes `0, …, 17`, has a nonnegative value on the section moments. -/
theorem zero_le_section_value_forty_two (c₀ c₁ c₂ c₃ c₄ : ℚ) (h₄ : c₄ ≤ 0)
    (hp : ∀ k : ℕ, k ≤ 17 → 0 ≤ c₀ + c₁ * (k : ℚ) + c₂ * ((k : ℚ) * ((k : ℚ) - 1)) +
      c₃ * ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2)) +
      c₄ * ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * ((k : ℚ) - 3))) :
    0 ≤ 341 * c₀ + 85 * 42 * c₁ + 21 * (42 * 41) * c₂ + 5 * (42 * 41 * 40) * c₃ +
      42 * 41 * 40 * 39 * c₄ := by
  have h0 := hp 0 (by norm_num)
  have h10 := hp 10 (by norm_num)
  have h11 := hp 11 (by norm_num)
  have h17 := hp 17 (by norm_num)
  norm_num at h0 h10 h11 h17
  linarith

/-- At `x = 18` in `PG(3, 4)`, every polynomial `p` of degree at most four with `c₄ ≤ 0`,
nonnegative at the plane section sizes `0, …, 6`, has a nonnegative value on the plane section
moments. -/
theorem zero_le_plane_value_eighteen (c₀ c₁ c₂ c₃ c₄ : ℚ) (h₄ : c₄ ≤ 0)
    (hp : ∀ k : ℕ, k ≤ 6 → 0 ≤ c₀ + c₁ * (k : ℚ) + c₂ * ((k : ℚ) * ((k : ℚ) - 1)) +
      c₃ * ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2)) +
      c₄ * ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * ((k : ℚ) - 3))) :
    0 ≤ 85 * c₀ + 21 * 18 * c₁ + 5 * (18 * 17) * c₂ + 18 * 17 * 16 * c₃ := by
  have h0 := hp 0 (by norm_num)
  have h1 := hp 1 (by norm_num)
  have h5 := hp 5 (by norm_num)
  have h6 := hp 6 (by norm_num)
  norm_num at h0 h1 h5 h6
  linarith

end HadwigerAndPlane
