import Mathlib
import LiebThirringSum.ZoneTransferLaw

/-!
# The norm of a zone level

For a solution `y` of the two-period law `y(x + 2p) = t y(x + p) - y(x)` the integral of `y²`
over `N` cells is a quadratic form in three cell integrals, with the sums of `C_{m+1}²`,
`C_{m+1} C_m` and `C_m²` as coefficients, `C_m = cellChebyshev t m`. At `t = 2 cos θ` these sums
close by telescoping, and at the band edge `t = -2` they are sums of squares of integers.

* `four_sin_mul_sum_sin_succ_sq`: `4 sin θ ∑_{m<N} sin²((m+1)θ) = (2N+1) sin θ - sin((2N+1)θ)`;
* `four_sin_mul_sum_sin_succ_mul_sin`:
  `4 sin θ ∑_{m<N} sin((m+1)θ) sin(mθ) = 2N sin θ cos θ - sin(2Nθ)`;
* `four_sin_mul_sum_sin_sq`: `4 sin θ ∑_{m<N} sin²(mθ) = (2N-1) sin θ - sin((2N-1)θ)`;
* `zone_integral_sq`: `∫_{x₀+p}^{x₀+p+Np} y² = A ∑ C_{m+1}² - 2B ∑ C_{m+1} C_m + D ∑ C_m²`
  with `A = ∫_{x₀}^{x₀+p} y(x+p)²`, `B = ∫_{x₀}^{x₀+p} y(x+p) y(x)`, `D = ∫_{x₀}^{x₀+p} y²`;
* `zone_norm_closed`: at `t = 2 cos θ`, `4 sin³ θ` times the zone integral in closed form;
* `zone_norm_band_edge`: at `t = -2`, six times the zone integral as a cubic in `N`.
-/

open Real Finset MeasureTheory

namespace LiebThirringSum

/-- `4 sin θ ∑_{m<N} sin²((m+1)θ) = (2N+1) sin θ - sin((2N+1)θ)`. -/
theorem four_sin_mul_sum_sin_succ_sq (θ : ℝ) (N : ℕ) :
    4 * sin θ * ∑ m ∈ range N, sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2
      = (2 * (N : ℝ) + 1) * sin θ - sin ((2 * (N : ℝ) + 1) * θ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have hA : sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * θ)
        = sin (2 * (((n + 1 : ℕ) : ℝ) * θ)) * cos θ
          + cos (2 * (((n + 1 : ℕ) : ℝ) * θ)) * sin θ := by
      rw [← sin_add]
      congr 1
      ring
    have hB : sin ((2 * (n : ℝ) + 1) * θ)
        = sin (2 * (((n + 1 : ℕ) : ℝ) * θ)) * cos θ
          - cos (2 * (((n + 1 : ℕ) : ℝ) * θ)) * sin θ := by
      rw [← sin_sub]
      congr 1
      push_cast
      ring
    have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    linear_combination hA - hB + (-2 * sin θ) * hn
      + (2 * sin θ) * cos_two_mul (((n + 1 : ℕ) : ℝ) * θ)
      + (4 * sin θ) * sin_sq_add_cos_sq (((n + 1 : ℕ) : ℝ) * θ)

/-- `4 sin θ ∑_{m<N} sin((m+1)θ) sin(mθ) = 2N sin θ cos θ - sin(2Nθ)`. -/
theorem four_sin_mul_sum_sin_succ_mul_sin (θ : ℝ) (N : ℕ) :
    4 * sin θ * ∑ m ∈ range N, sin (((m + 1 : ℕ) : ℝ) * θ) * sin ((m : ℝ) * θ)
      = 2 * (N : ℝ) * sin θ * cos θ - sin (2 * (N : ℝ) * θ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have hs1 : sin (2 * (n : ℝ) * θ)
        = sin ((2 * (n : ℝ) + 1) * θ) * cos θ - cos ((2 * (n : ℝ) + 1) * θ) * sin θ := by
      rw [← sin_sub]
      congr 1
      ring
    have hs2 : sin (2 * ((n + 1 : ℕ) : ℝ) * θ)
        = sin ((2 * (n : ℝ) + 1) * θ) * cos θ + cos ((2 * (n : ℝ) + 1) * θ) * sin θ := by
      rw [← sin_add]
      congr 1
      push_cast
      ring
    have hc1 : cos θ = cos (((n + 1 : ℕ) : ℝ) * θ) * cos ((n : ℝ) * θ)
        + sin (((n + 1 : ℕ) : ℝ) * θ) * sin ((n : ℝ) * θ) := by
      rw [← cos_sub]
      congr 1
      push_cast
      ring
    have hc2 : cos ((2 * (n : ℝ) + 1) * θ) = cos (((n + 1 : ℕ) : ℝ) * θ) * cos ((n : ℝ) * θ)
        - sin (((n + 1 : ℕ) : ℝ) * θ) * sin ((n : ℝ) * θ) := by
      rw [← cos_add]
      congr 1
      push_cast
      ring
    have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    linear_combination -hs1 + hs2 + (-2 * sin θ) * hc1 + (2 * sin θ) * hc2
      + (-2 * sin θ * cos θ) * hn

/-- `4 sin θ ∑_{m<N} sin²(mθ) = (2N-1) sin θ - sin((2N-1)θ)`. -/
theorem four_sin_mul_sum_sin_sq (θ : ℝ) (N : ℕ) :
    4 * sin θ * ∑ m ∈ range N, sin ((m : ℝ) * θ) ^ 2
      = (2 * (N : ℝ) - 1) * sin θ - sin ((2 * (N : ℝ) - 1) * θ) := by
  induction N with
  | zero => simp [sin_neg]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have hA : sin ((2 * ((n + 1 : ℕ) : ℝ) - 1) * θ)
        = sin (2 * ((n : ℝ) * θ)) * cos θ + cos (2 * ((n : ℝ) * θ)) * sin θ := by
      rw [← sin_add]
      congr 1
      push_cast
      ring
    have hB : sin ((2 * (n : ℝ) - 1) * θ)
        = sin (2 * ((n : ℝ) * θ)) * cos θ - cos (2 * ((n : ℝ) * θ)) * sin θ := by
      rw [← sin_sub]
      congr 1
      ring
    have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
    linear_combination hA - hB + (-2 * sin θ) * hn
      + (2 * sin θ) * cos_two_mul ((n : ℝ) * θ) + (4 * sin θ) * sin_sq_add_cos_sq ((n : ℝ) * θ)

/-- Under `y(x + 2p) = t y(x + p) - y(x)` the integral of `y²` over the `N` cells after `x₀ + p`
is the quadratic form of the cell integrals `A`, `B`, `D` with the sums of `C_{m+1}²`,
`C_{m+1} C_m` and `C_m²`. -/
theorem zone_integral_sq (y : ℝ → ℝ) (p t x₀ : ℝ) (hy : Continuous y)
    (h2 : ∀ x, y (x + p + p) = t * y (x + p) - y x) (N : ℕ) :
    ∫ x in (x₀ + p)..(x₀ + p + N * p), y x ^ 2
      = (∫ x in x₀..x₀ + p, y (x + p) ^ 2) * ∑ m ∈ range N, cellChebyshev t (m + 1) ^ 2
        - 2 * (∫ x in x₀..x₀ + p, y (x + p) * y x)
          * ∑ m ∈ range N, cellChebyshev t (m + 1) * cellChebyshev t m
        + (∫ x in x₀..x₀ + p, y x ^ 2) * ∑ m ∈ range N, cellChebyshev t m ^ 2 := by
  have hcell : ∀ m : ℕ,
      ∫ x in (x₀ + p + (m : ℝ) * p)..(x₀ + p + ((m + 1 : ℕ) : ℝ) * p), y x ^ 2
        = cellChebyshev t (m + 1) ^ 2 * (∫ x in x₀..x₀ + p, y (x + p) ^ 2)
          - 2 * (cellChebyshev t (m + 1) * cellChebyshev t m)
            * (∫ x in x₀..x₀ + p, y (x + p) * y x)
          + cellChebyshev t m ^ 2 * (∫ x in x₀..x₀ + p, y x ^ 2) := by
    intro m
    have hshift := intervalIntegral.integral_comp_add_right (fun x ↦ y x ^ 2)
      ((m : ℝ) * p + p) (a := x₀) (b := x₀ + p)
    have e1 : x₀ + ((m : ℝ) * p + p) = x₀ + p + (m : ℝ) * p := by ring
    have e2 : x₀ + p + ((m : ℝ) * p + p) = x₀ + p + ((m + 1 : ℕ) : ℝ) * p := by
      push_cast
      ring
    rw [e1, e2] at hshift
    rw [← hshift]
    have hpt : ∀ x, y (x + ((m : ℝ) * p + p)) ^ 2
        = cellChebyshev t (m + 1) ^ 2 * y (x + p) ^ 2
          - 2 * (cellChebyshev t (m + 1) * cellChebyshev t m) * (y (x + p) * y x)
          + cellChebyshev t m ^ 2 * y x ^ 2 := by
      intro x
      rw [← add_assoc, shift_iterate_cellChebyshev y p t h2 m x]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun x ↦ y x ^ 2) (a := fun k : ℕ ↦ x₀ + p + (k : ℝ) * p) (n := N)
    (fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Nat.cast_zero, zero_mul, add_zero] at hsplit
  rw [← hsplit, sum_congr rfl fun m _ ↦ hcell m, mul_sum, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun m _ ↦ by ring

/-- At `t = 2 cos θ` the zone integral is exact in `N`:
`4 sin³ θ ∫ y² = A ((2N+1) sin θ - sin((2N+1)θ)) - 2B (2N sin θ cos θ - sin(2Nθ))
+ D ((2N-1) sin θ - sin((2N-1)θ))`. -/
theorem zone_norm_closed (y : ℝ → ℝ) (p θ x₀ : ℝ) (hy : Continuous y)
    (h2 : ∀ x, y (x + p + p) = 2 * cos θ * y (x + p) - y x) (N : ℕ) :
    4 * sin θ ^ 3 * ∫ x in (x₀ + p)..(x₀ + p + N * p), y x ^ 2
      = (∫ x in x₀..x₀ + p, y (x + p) ^ 2)
          * ((2 * (N : ℝ) + 1) * sin θ - sin ((2 * (N : ℝ) + 1) * θ))
        - 2 * (∫ x in x₀..x₀ + p, y (x + p) * y x)
          * (2 * (N : ℝ) * sin θ * cos θ - sin (2 * (N : ℝ) * θ))
        + (∫ x in x₀..x₀ + p, y x ^ 2)
          * ((2 * (N : ℝ) - 1) * sin θ - sin ((2 * (N : ℝ) - 1) * θ)) := by
  rw [zone_integral_sq y p (2 * cos θ) x₀ hy h2 N]
  set A := ∫ x in x₀..x₀ + p, y (x + p) ^ 2
  set B := ∫ x in x₀..x₀ + p, y (x + p) * y x
  set D := ∫ x in x₀..x₀ + p, y x ^ 2
  have hs1 : sin θ ^ 2 * ∑ m ∈ range N, cellChebyshev (2 * cos θ) (m + 1) ^ 2
      = ∑ m ∈ range N, sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← cellChebyshev_mul_sin θ (m + 1)]
    ring
  have hs2 : sin θ ^ 2
        * ∑ m ∈ range N, cellChebyshev (2 * cos θ) (m + 1) * cellChebyshev (2 * cos θ) m
      = ∑ m ∈ range N, sin (((m + 1 : ℕ) : ℝ) * θ) * sin ((m : ℝ) * θ) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← cellChebyshev_mul_sin θ (m + 1), ← cellChebyshev_mul_sin θ m]
    ring
  have hs3 : sin θ ^ 2 * ∑ m ∈ range N, cellChebyshev (2 * cos θ) m ^ 2
      = ∑ m ∈ range N, sin ((m : ℝ) * θ) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← cellChebyshev_mul_sin θ m]
    ring
  linear_combination (4 * sin θ * A) * hs1 + A * four_sin_mul_sum_sin_succ_sq θ N
    - (8 * sin θ * B) * hs2 - 2 * B * four_sin_mul_sum_sin_succ_mul_sin θ N
    + (4 * sin θ * D) * hs3 + D * four_sin_mul_sum_sin_sq θ N

/-- At the band edge `t = -2` (`C_m = (-1)^(m+1) m`):
`6 ∫ y² = A N(N+1)(2N+1) + 4B (N-1)N(N+1) + D (N-1)N(2N-1)`. -/
theorem zone_norm_band_edge (y : ℝ → ℝ) (p x₀ : ℝ) (hy : Continuous y)
    (h2 : ∀ x, y (x + p + p) = -2 * y (x + p) - y x) (N : ℕ) :
    6 * ∫ x in (x₀ + p)..(x₀ + p + N * p), y x ^ 2
      = (∫ x in x₀..x₀ + p, y (x + p) ^ 2) * ((N : ℝ) * (N + 1) * (2 * N + 1))
        + 4 * (∫ x in x₀..x₀ + p, y (x + p) * y x) * (((N : ℝ) - 1) * N * (N + 1))
        + (∫ x in x₀..x₀ + p, y x ^ 2) * (((N : ℝ) - 1) * N * (2 * N - 1)) := by
  have hsq : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k ↦ by
    rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  have e1 : ∀ n : ℕ, 6 * ∑ m ∈ range n, cellChebyshev (-2) (m + 1) ^ 2
      = (n : ℝ) * (n + 1) * (2 * n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih, cellChebyshev_neg_two]
      push_cast
      linear_combination (6 * ((k : ℝ) + 1) ^ 2) * hsq k
  have e2 : ∀ n : ℕ, 3 * ∑ m ∈ range n, cellChebyshev (-2) (m + 1) * cellChebyshev (-2) m
      = -(((n : ℝ) - 1) * n * (n + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih, cellChebyshev_neg_two, cellChebyshev_neg_two]
      push_cast
      linear_combination (-3 * (k : ℝ) * ((k : ℝ) + 1)) * hsq k
  have e3 : ∀ n : ℕ, 6 * ∑ m ∈ range n, cellChebyshev (-2) m ^ 2
      = ((n : ℝ) - 1) * n * (2 * n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih, cellChebyshev_neg_two]
      push_cast
      linear_combination (6 * (k : ℝ) ^ 2) * hsq k
  rw [zone_integral_sq y p (-2) x₀ hy h2 N]
  linear_combination (∫ x in x₀..x₀ + p, y (x + p) ^ 2) * e1 N
    - 4 * (∫ x in x₀..x₀ + p, y (x + p) * y x) * e2 N + (∫ x in x₀..x₀ + p, y x ^ 2) * e3 N

end LiebThirringSum
