import ExactGapFamilyTwo.Family

/-!
# The function of the gap `4` without the gap argument

`Four.IsUnb` is `IsUnb` at the gap `4`, written without the gap argument; the base objects of
`BaseFour.lean` (namespace `ExactGapFamilyTwo.Four`) are stated with it. `isUnb_four_iff` is the
adapter from `IsUnb χ f 4`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo.Four

variable {X ι : Type}

/-- The function to be computed: the sum of all signs is `4` or `-4`. -/
def IsUnb [Fintype ι] (χ : X → ι → ℝ) (f : X → Bool) : Prop :=
  ∀ x, f x = true ↔ (sA χ Finset.univ x) ^ 2 = 16

/-- **The adapter**: `IsUnb χ f 4` is `Four.IsUnb χ f`. -/
theorem isUnb_four_iff [Fintype ι] {χ : X → ι → ℝ} {f : X → Bool} :
    ExactGapFamilyTwo.IsUnb χ f 4 ↔ IsUnb χ f := by
  unfold ExactGapFamilyTwo.IsUnb IsUnb
  norm_num

end ExactGapFamilyTwo.Four
