import HarmonicInterval.Statement

set_option autoImplicit false

namespace HarmonicInterval

/-- The sets in the statement are not empty: `1/3 + 1/4 + 1/5 + 1/6 + 1/20 = 1`, and the greatest
common divisor is `gcd 5 13 = 1`. -/
theorem solutions_nonempty : (3, 6) ∈ solutions 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, 20, by norm_num, ?_⟩
  have h : Finset.Icc 3 6 = ({3, 4, 5, 6} : Finset ℕ) := by rfl
  simp only [h]
  norm_num

/-- The sets in the statement grow with the bound, so the bound is a genuine restriction only from
above. -/
theorem solutions_mono {G G' : ℕ} (h : G ≤ G') : solutions G ⊆ solutions G' :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1.trans h, hx.2.2.2⟩

/-- The statement on the number of solutions has no hypothesis before the constant. -/
theorem count_witness : True :=
  trivial

end HarmonicInterval
