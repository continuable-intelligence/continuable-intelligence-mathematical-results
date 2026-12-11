import Mathlib

set_option autoImplicit false

/-!
# Sums of ridge functions under the Gaussian measure, without a bound on the weights

`gauss d` is the standard Gaussian measure on `ℝ^d`. A ridge function is a function `x ↦ g ⟨w, x⟩`
with `w ∈ ℝ^d` and `g : ℝ → ℝ`. `polyDist F n` is the squared distance in `L²(gauss d)` from `F`
to the polynomials of degree `< n`, that is, the squared norm of the projection of `F` on the
Hermite chaoses of order `≥ n`. `sphereMoment d m` is the moment `E[u₁^(2m)]` of the uniform law
on the unit sphere of `ℝ^d`.

The statements bound from below the error of a sum of `r` ridge functions, with arbitrary profiles
and arbitrary directions, as an approximation of a radial function.
-/

namespace GaussianRidge

open MeasureTheory

/-- The Euclidean space `ℝ^d`. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The standard Gaussian measure on `ℝ^d`. -/
noncomputable def gauss (d : ℕ) : Measure (Space d) := ProbabilityTheory.stdGaussian (Space d)

/-- The moment `E[u₁^(2m)] = ∏_{i < m} (2i+1)/(d+2i)` of a uniform unit vector `u` of `ℝ^d`. -/
noncomputable def sphereMoment (d m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, (2 * i + 1 : ℝ) / (d + 2 * i)

/-- The polynomials in `d` variables of degree `< n` (only `0` for `n = 0`). -/
noncomputable def polyLT (d n : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.restrictSupport ℝ {s | s.degree < n}

/-- The squared distance in `L²(gauss d)` from `F` to the polynomials of degree `< n`. -/
noncomputable def polyDist {d : ℕ} (F : Space d → ℝ) (n : ℕ) : ℝ :=
  ⨅ P : polyLT d n, ∫ x, (F x - MvPolynomial.eval (fun i => x i) (P : MvPolynomial (Fin d) ℝ)) ^ 2
    ∂gauss d

/-- Let `F = φ ‖·‖` be a square integrable radial function on `ℝ^d`, `d ≥ 1`. The squared distance
from `F` to any sum of `r` square integrable ridge functions is at least `1 - r E[u₁^(2m)]` times
the squared distance from `F` to the polynomials of degree `< 2m`. -/
def Statement : Prop :=
  ∀ d m r : ℕ, 1 ≤ d → ∀ φ : ℝ → ℝ, MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d) →
    ∀ (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)) →
      (1 - r * sphereMoment d m) * polyDist (fun x : Space d => φ ‖x‖) (2 * m) ≤
        ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d

/-- The form with the energy of `F` in each chaos: the energy in the chaoses of order `2m` and
`2m + 1` (the odd one carries nothing, since `F` is even) counts with the factor
`max 0 (1 - r E[u₁^(2m)])`. -/
def ChaosStatement : Prop :=
  ∀ d r : ℕ, 1 ≤ d → ∀ φ : ℝ → ℝ, MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d) →
    ∀ (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)) →
      (Summable fun m : ℕ => max 0 (1 - r * sphereMoment d m) *
          (polyDist (fun x : Space d => φ ‖x‖) (2 * m) -
            polyDist (fun x : Space d => φ ‖x‖) (2 * m + 2))) ∧
        ∑' m : ℕ, max 0 (1 - r * sphereMoment d m) *
            (polyDist (fun x : Space d => φ ‖x‖) (2 * m) -
              polyDist (fun x : Space d => φ ‖x‖) (2 * m + 2)) ≤
          ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d

/-- If a sum of `r` ridge functions approximates the radial function `F` with a squared error at
most one half of the squared distance from `F` to the polynomials of degree `< 2m`, and this
distance is not zero, then `r ≥ 1 / (2 E[u₁^(2m)])`; for the polynomials of degree `< d` the bound
is `r ≥ 2^(d-2)`. -/
def WidthStatement : Prop :=
  ∀ d r : ℕ, 1 ≤ d → ∀ φ : ℝ → ℝ, MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d) →
    ∀ (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)) →
      (∀ m : ℕ, 0 < polyDist (fun x : Space d => φ ‖x‖) (2 * m) →
        ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d ≤
          polyDist (fun x : Space d => φ ‖x‖) (2 * m) / 2 →
        1 / (2 * sphereMoment d m) ≤ r) ∧
      (0 < polyDist (fun x : Space d => φ ‖x‖) d →
        ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d ≤
          polyDist (fun x : Space d => φ ‖x‖) d / 2 →
        (2 : ℝ) ^ d / 4 ≤ r)

/-- For the target `x ↦ sin (4π √d ‖x‖²)` of arXiv:2610.28800, Theorem 1.3: in every large
dimension every sum of at most `2^(d-3)` square integrable ridge functions has squared error at
least a universal constant. -/
def SineStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ r : ℕ, 8 * r ≤ 2 ^ d →
    ∀ (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)) →
      c ≤ ∫ x, (Real.sin (4 * Real.pi * √d * ‖x‖ ^ 2) - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d

end GaussianRidge
