import Mathlib

set_option autoImplicit false

/-!
# Depth two and depth three on a ball of polynomial radius

A ReLU network of depth `k` is `A_k ∘ relu ∘ A_{k-1} ∘ ⋯ ∘ relu ∘ A_1` with affine maps `A_j`
(weights and biases are arbitrary real numbers); the depth is the number of hidden layers plus
one, and the width is the largest dimension of a hidden layer. The error of `N` as an
approximation of `f` under a probability law `μ` is `∫ (N - f)² ∂μ`.

`Statement` is an exponential separation of depth two from depth three, without any restriction
on the weights, for the uniform law on a ball whose radius is polynomial in the dimension.
`RidgeStatement` is the inequality behind it: a lower bound for the error of a sum of ridge
functions as an approximation of a radial function on the unit ball.
-/

namespace RidgeDepthSeparation

open MeasureTheory

/-- The Euclidean space `ℝ^d`. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The uniform probability law on the closed ball of radius `R` about the origin of `ℝ^d`. -/
noncomputable def uniformBall (d : ℕ) (R : ℝ) : Measure (Space d) :=
  ProbabilityTheory.cond volume (Metric.closedBall 0 R)

/-- The rectified linear unit `t ↦ max 0 t`, coordinatewise. -/
def relu {n : ℕ} (z : Fin n → ℝ) : Fin n → ℝ := fun i => max 0 (z i)

/-- `N` is computed on all of `ℝ^d` by a ReLU network of depth two (one hidden layer) of width
at most `n`. -/
def IsDepthTwo {d : ℕ} (n : ℕ) (N : Space d → ℝ) : Prop :=
  ∃ n₁ ≤ n, ∃ (A₁ : Space d →ᵃ[ℝ] (Fin n₁ → ℝ)) (A₂ : (Fin n₁ → ℝ) →ᵃ[ℝ] ℝ),
    ∀ x, N x = A₂ (relu (A₁ x))

/-- `N` is computed on all of `ℝ^d` by a ReLU network of depth three (two hidden layers) of
width at most `n`. -/
def IsDepthThree {d : ℕ} (n : ℕ) (N : Space d → ℝ) : Prop :=
  ∃ n₁ ≤ n, ∃ n₂ ≤ n, ∃ (A₁ : Space d →ᵃ[ℝ] (Fin n₁ → ℝ))
    (A₂ : (Fin n₁ → ℝ) →ᵃ[ℝ] (Fin n₂ → ℝ)) (A₃ : (Fin n₂ → ℝ) →ᵃ[ℝ] ℝ),
    ∀ x, N x = A₃ (relu (A₂ (relu (A₁ x))))

/-- For every `A` there is a `C` such that in every dimension `d ≥ 2` some function `f : ℝ^d →
[0, 1]` is `1`-Lipschitz on `ℝ^d` and computed on `ℝ^d` by a ReLU network of depth three of
width at most `C d³`, while under the uniform law on the ball of radius `C d³` the following
have squared error at least `1 / 24`: every ReLU network of depth two of width at most `A ^ d`,
and more generally every sum of at most `A ^ d` ridge functions `x ↦ g_j ⟨w_j, x⟩`, each square
integrable. -/
def Statement : Prop :=
  ∀ A : ℕ, ∃ C : ℕ, ∀ d : ℕ, 2 ≤ d → ∃ f : Space d → ℝ,
    (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
    LipschitzWith 1 f ∧
    IsDepthThree (C * d ^ 3) f ∧
    (∀ N : Space d → ℝ, IsDepthTwo (A ^ d) N →
      1 / 24 ≤ ∫ x, (N x - f x) ^ 2 ∂uniformBall d (C * d ^ 3)) ∧
    ∀ r : ℕ, r ≤ A ^ d → ∀ (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (uniformBall d (C * d ^ 3))) →
      1 / 24 ≤ ∫ x, (∑ j, g j (inner ℝ (w j) x) - f x) ^ 2 ∂uniformBall d (C * d ^ 3)

/-- Let `x ↦ φ ‖x‖` be a square integrable radial function on the unit ball of `ℝ^d`, `d ≥ 1`.
The squared distance from it to any sum of `r` square integrable ridge functions `x ↦ g_j ⟨w_j,
x⟩` is at least `1 - r / binom (m + d - 1) m` times its squared distance to the radial
polynomials `q (‖x‖²)` with `deg q < m`. (The binomial coefficient is the dimension of the space
of homogeneous polynomials of degree `m` in `d` variables.) -/
def RidgeStatement : Prop :=
  ∀ d m r : ℕ, 1 ≤ d → ∀ φ : ℝ → ℝ,
    MemLp (fun x : Space d => φ ‖x‖) 2 (uniformBall d 1) →
    ∀ (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (uniformBall d 1)) →
      (1 - r / (m + d - 1).choose m : ℝ) *
          (⨅ q : Polynomial.degreeLT ℝ m,
            ∫ x, (φ ‖x‖ - (q : Polynomial ℝ).eval (‖x‖ ^ 2)) ^ 2 ∂uniformBall d 1) ≤
        ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂uniformBall d 1

end RidgeDepthSeparation
