import LiebThirringSum.PauliCurrent

/-!
# The speed law of a self-consistent family with levels bounded below

For eigenfunctions `u_j'' = -(U + E_j) u_j` with `U = a ρ^{2/3} - b`, `a = 5T/X` on one period,
occupations `ν_j ≥ 0` and currents `J = ∑ ν_j |Im(ū_j u_j')|`:

* `local_kinetic_density`: `τ = b ρ - (3T/X) ρ^{5/3} - ∑ ν_j E_j |u_j|²` at every point;
* `band_speed_law`: if every level is at least `e₀`, then
  `ρ'² + 4 J² + (12T/X) ρ^{5/3} ρ ≤ 4 (b - e₀) ρ²`, i.e.
  `((log ρ)')² ≤ 4 (b - e₀) - 3 (4T/X) ρ^{2/3} - 4 J²/ρ²`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The local kinetic density of a self-consistent family:
`τ = b ρ - (3T/X) ρ^{5/3} - ∑ ν_j E_j |u_j|²`. -/
theorem local_kinetic_density {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (U ρ τ : ℝ → ℝ) (a b T X : ℝ)
    (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2) (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2)
    (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in (0 : ℝ)..1, τ x)
    (hX : X = ∫ x in (0 : ℝ)..1, ρ x ^ (5 / 3 : ℝ)) (hX0 : X ≠ 0) (ha : a = 5 * T / X)
    (hper : deriv ρ 1 = deriv ρ 0) (x : ℝ) :
    τ x = b * ρ x - 3 * T / X * ρ x ^ (5 / 3 : ℝ) - ∑ j, ν j * (E j * ‖u j x‖ ^ 2) := by
  have hE := local_energy_density u u' ν E U ρ τ a b T X hρ hτ hu hu' hpos hU hT hX hX0 ha
    hper x
  have hp := local_pressure_power u u' ν E U ρ τ a b T X hρ hτ hu hu' hpos hU hT hX hX0 ha
    hper x
  linear_combination hE + (1 / 2 : ℝ) * hp

/-- The speed law: if every level is at least `e₀`, then
`ρ'² + 4 J² + (12T/X) ρ^{5/3} ρ ≤ 4 (b - e₀) ρ²` with `J = ∑ ν_j |Im(ū_j u_j')|`. -/
theorem band_speed_law {N : ℕ} (u u' : Fin N → ℝ → ℂ) (ν E : Fin N → ℝ)
    (hν : ∀ j, 0 ≤ ν j) (U ρ τ : ℝ → ℝ) (a b T X e₀ : ℝ)
    (hρ : ∀ y, ρ y = ∑ j, ν j * ‖u j y‖ ^ 2) (hτ : ∀ y, τ y = ∑ j, ν j * ‖u' j y‖ ^ 2)
    (hu : ∀ j y, HasDerivAt (u j) (u' j y) y)
    (hu' : ∀ j y, HasDerivAt (u' j) ((-(U y + E j)) • u j y) y) (hpos : ∀ y, 0 < ρ y)
    (hU : ∀ y, U y = a * ρ y ^ (2 / 3 : ℝ) - b) (hT : T = ∫ x in (0 : ℝ)..1, τ x)
    (hX : X = ∫ x in (0 : ℝ)..1, ρ x ^ (5 / 3 : ℝ)) (hX0 : X ≠ 0) (ha : a = 5 * T / X)
    (hper : deriv ρ 1 = deriv ρ 0) (he : ∀ j, e₀ ≤ E j) (x : ℝ) :
    deriv ρ x ^ 2 + 4 * (∑ j, ν j * |(starRingEnd ℂ (u j x) * u' j x).im|) ^ 2
      + 12 * T / X * (ρ x ^ (5 / 3 : ℝ) * ρ x) ≤ 4 * (b - e₀) * ρ x ^ 2 := by
  have hk := local_kinetic_density u u' ν E U ρ τ a b T X hρ hτ hu hu' hpos hU hT hX hX0 ha
    hper x
  have hpc := pauli_current_density u u' ν hν ρ τ hρ hτ fun j ↦ hu j x
  have hS : e₀ * ρ x ≤ ∑ j, ν j * (E j * ‖u j x‖ ^ 2) := by
    rw [hρ x, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      have h := mul_le_mul_of_nonneg_right (he j) (mul_nonneg (hν j) (sq_nonneg ‖u j x‖))
      nlinarith [h]
  have h1 := mul_le_mul_of_nonneg_left hS (hpos x).le
  rw [hk] at hpc
  have e : 4 * (b - e₀) * ρ x ^ 2 - (deriv ρ x ^ 2
      + 4 * (∑ j, ν j * |(starRingEnd ℂ (u j x) * u' j x).im|) ^ 2
      + 12 * T / X * (ρ x ^ (5 / 3 : ℝ) * ρ x))
      = (4 * ρ x * (b * ρ x - 3 * T / X * ρ x ^ (5 / 3 : ℝ) - ∑ j, ν j * (E j * ‖u j x‖ ^ 2))
        - (deriv ρ x ^ 2 + 4 * (∑ j, ν j * |(starRingEnd ℂ (u j x) * u' j x).im|) ^ 2))
        + 4 * (ρ x * ∑ j, ν j * (E j * ‖u j x‖ ^ 2) - ρ x * (e₀ * ρ x)) := by
    ring
  linarith [hpc, h1, e]

end LiebThirringSum
