import Mathlib

set_option autoImplicit false

namespace QuadraticLine

variable {a b : ℤ}

/-- The elements `α_k = α₀ + δ k` of a line in the ring `ℤ[ω]`, `ω ^ 2 = a + b ω`. -/
def pt (α₀ δ : QuadraticAlgebra ℤ a b) (k : ℤ) : QuadraticAlgebra ℤ a b :=
  α₀ + δ * (k : QuadraticAlgebra ℤ a b)

/-- The contiguous interval `[α_k, α_{k+n-1}]` of `n` elements of a line. -/
def segment (α₀ δ : QuadraticAlgebra ℤ a b) (k : ℤ) (n : ℕ) : Set (QuadraticAlgebra ℤ a b) :=
  pt α₀ δ '' Set.Ico k (k + n)

/-- The determinant of the line. -/
def lineDet (α₀ δ : QuadraticAlgebra ℤ a b) : ℤ := α₀.re * δ.im - α₀.im * δ.re

/-- Let the discriminant `b ^ 2 + 4 a` of the ring `ℤ[ω]`, `ω ^ 2 = a + b ω`, not be a square. For
every primitive line of nonzero determinant there is a bound `B` such that for every `n > B` a
coprime mapping exists between any two contiguous intervals of length `n` on the line. -/
def Statement : Prop :=
  ∀ a b : ℤ, ¬ IsSquare (b ^ 2 + 4 * a) → ∀ α₀ δ : QuadraticAlgebra ℤ a b,
    IsCoprime δ.re δ.im → IsCoprime α₀ δ → lineDet α₀ δ ≠ 0 →
      ∃ B : ℕ, ∀ n : ℕ, B < n → ∀ k : ℤ,
        ∃ f : QuadraticAlgebra ℤ a b → QuadraticAlgebra ℤ a b,
          Set.BijOn f (segment α₀ δ k n) (segment α₀ δ (k + n) n) ∧
            ∀ α ∈ segment α₀ δ k n, IsCoprime α (f α)

end QuadraticLine
