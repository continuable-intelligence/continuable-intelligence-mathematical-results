import Kippenhahn7.Statement

/-!
# The witness pair `W7`

`wA₁, wA₂ ∈ M₇(ℂ)` (indices `0, …, 6`): Waterhouse's `6 × 6` pattern of `[SY]` Example 9.2 (with
`r = 2`, `S = diag(1, 2)`, `T = [[3/2, 1/2], [1/2, 3/2]]`) on the indices `0, …, 5`, bordered by the
seventh basis vector: `wA₁[4,6] = wA₁[6,4] = 1` and `wA₂[6,6] = 1`. Both are real symmetric, hence
Hermitian.
-/

set_option autoImplicit false

open Matrix

namespace Kippenhahn7

/-- The first matrix of the witness `W7`. -/
def wA₁ : Matrix (Fin 7) (Fin 7) ℂ :=
  !![0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 2, 0;
     0, 0, 1, 0, 0, 0, 1;
     0, 0, 0, 2, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0]

/-- The second matrix of the witness `W7`. -/
noncomputable def wA₂ : Matrix (Fin 7) (Fin 7) ℂ :=
  !![0, 0, 0, 0, 3 / 2, 1 / 2, 0;
     0, 0, 0, 0, 1 / 2, 3 / 2, 0;
     0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0;
     3 / 2, 1 / 2, 0, 0, 0, 0, 0;
     1 / 2, 3 / 2, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1]

/-- `wA₁` is symmetric. -/
theorem wA₁_transpose : wA₁ᵀ = wA₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wA₁]

/-- `wA₂` is symmetric. -/
theorem wA₂_transpose : wA₂ᵀ = wA₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wA₂]

/-- `wA₁` is Hermitian. -/
theorem wA₁_isHermitian : wA₁.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wA₁]

/-- `wA₂` is Hermitian. -/
theorem wA₂_isHermitian : wA₂.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wA₂]

end Kippenhahn7
