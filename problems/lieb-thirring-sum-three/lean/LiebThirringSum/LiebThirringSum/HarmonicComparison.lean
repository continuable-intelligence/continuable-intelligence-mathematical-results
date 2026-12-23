import Mathlib

set_option autoImplicit false

/-!
# The harmonic comparison at `γ = 1`, `d = 3`

For `V = (μ - |x|²)_+` one has `-Δ - V ≤ -Δ + |x|² - μ`, whose eigenvalues are `2n + 3 - μ` with
multiplicity `(n + 1)(n + 2)/2`; by min-max `Σ|λ_j(-Δ - V)| ≥ Σ_n (μ - 2n - 3)_+ (n + 1)(n + 2)/2`,
and `L^cl_{1,3} ∫ (μ - |x|²)_+^{5/2} = μ⁴ / 192`. With `μ = 2K + 1 + 2θ`, `0 ≤ θ < 1`, the levels
below `μ` are `n < K` and the comparison sum is `Σ_{n<K} (K - 1 - n + θ)(n + 1)(n + 2)`.
`harmonic_sum_lt`: `192 · Σ_{n<K} (K - 1 - n + θ)(n + 1)(n + 2) < (2K + 1 + 2θ)⁴` for every `K`
and every `θ ≥ 0`, with the exact deficit `harmonic_deficit`
`K² (96 (θ - 1/2)² + 16) + K (96 (θ - 5/12)² + 70/3 + 64 θ³) + (1 + 8θ + 24θ² + 32θ³ + 16θ⁴)`.
-/

namespace LiebThirringSum

theorem sum_range_succ_mul_succ (K : ℕ) :
    ∑ n ∈ Finset.range K, ((n : ℝ) + 1) * (n + 2) = K * (K + 1) * (K + 2) / 3 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_range_mul_succ_mul_succ (K : ℕ) :
    ∑ n ∈ Finset.range K, (n : ℝ) * (n + 1) * (n + 2) = (K - 1) * K * (K + 1) * (K + 2) / 4 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The comparison sum in closed form. -/
theorem harmonic_sum_eq (K : ℕ) (θ : ℝ) :
    ∑ n ∈ Finset.range K, ((K : ℝ) - 1 - n + θ) * (n + 1) * (n + 2) =
      (K - 1) * K * (K + 1) * (K + 2) / 12 + θ * K * (K + 1) * (K + 2) / 3 := by
  have e : ∀ n ∈ Finset.range K, ((K : ℝ) - 1 - n + θ) * (n + 1) * (n + 2) =
      ((K : ℝ) - 1 + θ) * (((n : ℝ) + 1) * (n + 2)) - (n : ℝ) * (n + 1) * (n + 2) :=
    fun n _ ↦ by ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_range_succ_mul_succ,
    sum_range_mul_succ_mul_succ]
  ring

/-- The exact deficit of the harmonic comparison against the semiclassical term. -/
theorem harmonic_deficit (K : ℕ) (θ : ℝ) :
    (2 * (K : ℝ) + 1 + 2 * θ) ^ 4 -
        192 * ∑ n ∈ Finset.range K, ((K : ℝ) - 1 - n + θ) * (n + 1) * (n + 2) =
      (K : ℝ) ^ 2 * (96 * (θ - 1 / 2) ^ 2 + 16) +
        K * (96 * (θ - 5 / 12) ^ 2 + 70 / 3 + 64 * θ ^ 3) +
        (1 + 8 * θ + 24 * θ ^ 2 + 32 * θ ^ 3 + 16 * θ ^ 4) := by
  rw [harmonic_sum_eq]
  ring

/-- The harmonic comparison never reaches the semiclassical term at `γ = 1`, `d = 3`. -/
theorem harmonic_sum_lt (K : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    192 * ∑ n ∈ Finset.range K, ((K : ℝ) - 1 - n + θ) * (n + 1) * (n + 2) <
      (2 * (K : ℝ) + 1 + 2 * θ) ^ 4 := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h3 : 0 ≤ θ ^ 3 := pow_nonneg hθ 3
  have h4 : 0 ≤ θ ^ 4 := pow_nonneg hθ 4
  have t1 : 0 ≤ (K : ℝ) ^ 2 * (96 * (θ - 1 / 2) ^ 2 + 16) := by positivity
  have t2 : 0 ≤ (K : ℝ) * (96 * (θ - 5 / 12) ^ 2 + 70 / 3 + 64 * θ ^ 3) :=
    mul_nonneg hK (by nlinarith [sq_nonneg (θ - 5 / 12)])
  have t3 : 0 < 1 + 8 * θ + 24 * θ ^ 2 + 32 * θ ^ 3 + 16 * θ ^ 4 := by
    nlinarith [sq_nonneg θ]
  have := harmonic_deficit K θ
  linarith

end LiebThirringSum
