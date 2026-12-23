import Mathlib

set_option autoImplicit false

/-!
# The Legendre duality of the exponent pair (2, 2): the case `N = 1` in two dimensions

In two dimensions at `γ = 1` the spectral exponent is `γ + d/2 = 2` and the kinetic exponent
is `1 + 2/d = 2`. For a density `ρ ≥ 0` in `L²`, a kinetic energy `T` and `J > 0`
(`legendre_two_two`): `J ∫ ρ² ≤ T` if and only if `∫ V ρ - T ≤ ∫ V² / (4J)` for every
`V ≥ 0` in `L²`. The forward direction is the pointwise step `V ρ ≤ V² / (4J) + J ρ²`
(`young_two_two`, `(V - 2Jρ)² ≥ 0`); the backward direction tests the matched potential
`V = 2Jρ`. With `ρ = |u|²`, `‖u‖₂ = 1`, `T = ‖∇u‖²` on `ℝ²`, the left side says that the
Weinstein functional is bounded below by `J`, and the right side is the one-bound-state
spectral bound with constant `1 / (4J)`; with `ρ = Σ_j |u_j|²` it is the same law for `N`
orthonormal functions.
-/

open MeasureTheory

namespace LiebThirringSum

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The pointwise Legendre step of the exponent pair `(2, 2)`. -/
theorem young_two_two {J v r : ℝ} (hJ : 0 < J) : v * r ≤ v ^ 2 / (4 * J) + J * r ^ 2 := by
  have hJ0 : J ≠ 0 := hJ.ne'
  have key : v ^ 2 / (4 * J) + J * r ^ 2 - v * r = (v - 2 * J * r) ^ 2 / (4 * J) := by
    field_simp
    ring
  have : 0 ≤ (v - 2 * J * r) ^ 2 / (4 * J) := by positivity
  linarith

/-- The Legendre duality of the pair `(2, 2)`: the kinetic bound `J ∫ ρ² ≤ T` is equivalent to the
spectral bound `∫ V ρ - T ≤ ∫ V² / (4J)` for every `V ≥ 0` in `L²`. -/
theorem legendre_two_two {ρ : α → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρ : MemLp ρ 2 μ) {T J : ℝ}
    (hJ : 0 < J) :
    J * ∫ x, ρ x ^ 2 ∂μ ≤ T ↔
      ∀ V : α → ℝ, (∀ x, 0 ≤ V x) → MemLp V 2 μ →
        ∫ x, V x * ρ x ∂μ - T ≤ (∫ x, V x ^ 2 ∂μ) / (4 * J) := by
  have hρ2 : Integrable (fun x ↦ ρ x ^ 2) μ := hρ.integrable_sq
  set I := ∫ x, ρ x ^ 2 ∂μ with hI
  constructor
  · intro h V _ hV
    have hV2 : Integrable (fun x ↦ V x ^ 2) μ := hV.integrable_sq
    have hVρ : Integrable (fun x ↦ V x * ρ x) μ := hV.integrable_mul (q := 2) hρ
    have hmono : ∫ x, V x * ρ x ∂μ ≤ ∫ x, (V x ^ 2 / (4 * J) + J * ρ x ^ 2) ∂μ :=
      integral_mono hVρ ((hV2.div_const _).add (hρ2.const_mul _)) fun x ↦ young_two_two hJ
    rw [integral_add (hV2.div_const _) (hρ2.const_mul _), integral_div, integral_const_mul,
      ← hI] at hmono
    linarith
  · intro h
    have h2 := h (fun x ↦ 2 * J * ρ x) (fun x ↦ by have := hρ0 x; positivity) (hρ.const_mul _)
    beta_reduce at h2
    have e1 : ∫ x, 2 * J * ρ x * ρ x ∂μ = 2 * J * I := by
      rw [hI, ← integral_const_mul]
      congr 1
      ext x
      ring
    have e2 : ∫ x, (2 * J * ρ x) ^ 2 ∂μ = 4 * J ^ 2 * I := by
      rw [hI, ← integral_const_mul]
      congr 1
      ext x
      ring
    rw [e1, e2] at h2
    have e3 : 4 * J ^ 2 * I / (4 * J) = J * I := by
      field_simp
    linarith

end LiebThirringSum
