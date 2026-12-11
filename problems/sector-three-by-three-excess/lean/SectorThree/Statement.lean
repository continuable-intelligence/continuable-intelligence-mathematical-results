import Mathlib

/-!
# A `3 × 3` matrix exceeds the `2 × 2` formula of the sector

For the sector `{z = 0 or |arg z| ≤ α}` with `α = π/16` there are a `3 × 3` complex matrix `A`
whose numerical range lies in the sector and a rational function `f = p / q` with `|f| ≤ 1` on the
sector such that `‖f(A)‖` is larger than the supremum over `y > 0` of the function printed in
Remark 5.16 of arXiv:2611.01503v2 (quoted there as the constant of the sector for `2 × 2`
matrices).
-/

set_option autoImplicit false

namespace SectorThree

open Real Matrix

/-- The closed sector `{z = 0} ∪ {|arg z| ≤ α}`. -/
def sector (α : ℝ) : Set ℂ := {z | z = 0 ∨ |Complex.arg z| ≤ α}

/-- The numerical range: the values `⟨A x, x⟩` for unit vectors `x`. -/
def numRange {n : Type} [Fintype n] (A : Matrix n n ℂ) : Set ℂ :=
  {z | ∃ x : n → ℂ, star x ⬝ᵥ x = 1 ∧ z = star x ⬝ᵥ (A *ᵥ x)}

/-- The Euclidean norm of a vector. -/
noncomputable def l2 {n : Type} [Fintype n] (x : n → ℂ) : ℝ := √(∑ i, ‖x i‖ ^ 2)

/-- The function printed in Remark 5.16 of arXiv:2611.01503v2; its supremum over `y > 0` is quoted
there as the constant of the sector for `2 × 2` matrices. -/
noncomputable def phi (α y : ℝ) : ℝ :=
  tanh (π * y / 4) * ((sin α + √(sin α ^ 2 + sinh (α * y) ^ 2)) / sinh (α * y))

/-- At `α = π/16` the function `phi α` is bounded on `y > 0`, and some `3 × 3` matrix `A` with
numerical range in the sector and some rational function `p / q` with `|p| ≤ |q|` and `q ≠ 0` on
the sector have `‖(p/q)(A) x‖ > (sup_{y > 0} phi α y) ‖x‖` for some vector `x ≠ 0`. -/
def Statement : Prop :=
  BddAbove (phi (π / 16) '' Set.Ioi 0) ∧
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (p q : Polynomial ℂ),
      numRange A ⊆ sector (π / 16) ∧
      (∀ z ∈ sector (π / 16), q.eval z ≠ 0 ∧ ‖p.eval z‖ ≤ ‖q.eval z‖) ∧
      IsUnit (Polynomial.aeval A q) ∧
      ∃ x : Fin 3 → ℂ, x ≠ 0 ∧
        sSup (phi (π / 16) '' Set.Ioi 0) * l2 x <
          l2 ((Polynomial.aeval A p * (Polynomial.aeval A q)⁻¹) *ᵥ x)

end SectorThree
