import Mathlib

set_option autoImplicit false

/-!
# The smallest Chebyshev ratio of a harmonic cubic form

For a nonzero harmonic cubic form `p` on `ℝⁿ` the Chebyshev ratio is the square of the maximum of
`|p|` on the unit sphere divided by the mean of `p²` over the sphere. `IsSmallestRatio n κ q` says
that `κ` is the smallest value of the ratio and that it is attained exactly by the multiples of the
forms obtained from `q` by orthogonal changes of variables. The statement is the case `n = 3`.
-/

namespace HarmonicCubic

open MeasureTheory MvPolynomial

/-- The Euclidean space of dimension `n`. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The value of a polynomial at a point. -/
noncomputable def val {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Space n) : ℝ :=
  eval (fun i => x i) p

/-- The Laplace operator. -/
noncomputable def laplacian {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, pderiv i (pderiv i p)

/-- The harmonic cubic forms: homogeneous of degree three with zero Laplacian. -/
def IsHarmonicCubic {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  p.IsHomogeneous 3 ∧ laplacian p = 0

/-- The supremum of `|p|` on the unit sphere. -/
noncomputable def supNorm {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  ⨆ x : Metric.sphere (0 : Space n) 1, |val p x|

/-- The mean of `p²` over the unit sphere, with respect to the surface measure. -/
noncomputable def meanSq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  ⨍ x : Metric.sphere (0 : Space n) 1, val p x ^ 2 ∂(volume : Measure (Space n)).toSphere

/-- The Chebyshev ratio. -/
noncomputable def ratio {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ℝ := supNorm p ^ 2 / meanSq p

/-- `κ` is the smallest Chebyshev ratio of a nonzero harmonic cubic form on `ℝⁿ`, and it is attained
exactly on the orbit of `q` under orthogonal changes of variables, up to scale. -/
def IsSmallestRatio (n : ℕ) (κ : ℝ) (q : MvPolynomial (Fin n) ℝ) : Prop :=
  IsLeast {R | ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ IsHarmonicCubic p ∧ ratio p = R} κ ∧
    ∀ p : MvPolynomial (Fin n) ℝ, p ≠ 0 → IsHarmonicCubic p →
      (ratio p = κ ↔ ∃ c : ℝ, c ≠ 0 ∧ ∃ A : Space n ≃ₗᵢ[ℝ] Space n, ∀ x, val p x = c * val q (A x))

/-- In dimension three the smallest Chebyshev ratio of a harmonic cubic form is `35 / 9`, attained
exactly on the orbit of `x₁ x₂ x₃`. -/
def Statement : Prop := IsSmallestRatio 3 (35 / 9) (X 0 * X 1 * X 2)

end HarmonicCubic
