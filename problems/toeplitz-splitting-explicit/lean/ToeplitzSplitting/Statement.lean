import Mathlib

set_option autoImplicit false

/-!
# Splitting of the singular values of banded Toeplitz matrices, with explicit constants

A Laurent polynomial `c(z) = ∑ c_m z^m` is a finitely supported function `c : ℤ →₀ ℂ`; its Toeplitz
matrix of order `n` is `T_n(c) = (c_{i-j})`. The matrices considered are `T_n(b)` with
`b(z) = z^κ c(z)`. Of interest is the case when `0` is not in the convex hull of the curve `c(𝕋)`;
then `b` has no zero on the unit circle and winding number `κ` about `0`.

Singular values are those of the matrix as a map of Euclidean spaces, in decreasing order and
numbered from `0` (`LinearMap.singularValues`).
-/

namespace ToeplitzSplitting

open scoped Matrix.Norms.L2Operator

/-- The value `c(z) = ∑ c_m z^m` of a Laurent polynomial. -/
noncomputable def symbol (c : ℤ →₀ ℂ) (z : ℂ) : ℂ := c.sum fun m a => a * z ^ m

/-- The Toeplitz matrix `T_n(c) = (c_{i-j})` of order `n`. -/
def toeplitz (n : ℕ) (c : ℤ →₀ ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => c ((i : ℤ) - (j : ℤ))

/-- The Laurent polynomial `z^κ c(z)`: its coefficient at `m` is `c_{m-κ}`. -/
def shift (κ : ℤ) (c : ℤ →₀ ℂ) : ℤ →₀ ℂ := c.equivMapDomain (Equiv.addRight κ)

/-- The distance from `0` to the convex hull of the values of `c` on the circle `|z| = r`. -/
noncomputable def gap (c : ℤ →₀ ℂ) (r : ℝ) : ℝ :=
  Metric.infDist 0 (convexHull ℝ (symbol c '' Metric.sphere 0 r))

/-- The maximum of `|c|` on the circle `|z| = r`. -/
noncomputable def supNorm (c : ℤ →₀ ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z => ‖symbol c z‖) '' Metric.sphere 0 r)

/-- The sum of the moduli of all coefficients except the one at `0`. -/
noncomputable def offSum (c : ℤ →₀ ℂ) : ℝ := ∑ m ∈ c.support.erase 0, ‖c m‖

/-- The singular values of a square matrix, in decreasing order, numbered from `0`. -/
noncomputable def sv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues i

/-- The factor `e^{-|γ| (n + 1 - |κ|)}`. -/
noncomputable def decay (κ : ℤ) (n : ℕ) (γ : ℝ) : ℝ :=
  Real.exp (-(|γ| * ((n : ℝ) + 1 - (κ.natAbs : ℝ))))

/-- For every Laurent polynomial `c`, every integer `κ` and every order `n`, with `b = z^κ c`:

1. all singular values of `T_n(b)` except the last `|κ|` are at least `gap c 1`;
2. the last `|κ|` singular values are at most `(‖c‖_∞² / gap c e^γ) e^{-|γ|(n+1-|κ|)}` for every
   real `γ` with `κ γ ≤ 0` and `gap c e^γ > 0`;
3. an admissible exponent in terms of the coefficients: if `c` is supported in `[-s, s]` and
   `d = gap c 1 > 0`, the last `|κ|` singular values are at most
   `(2 ‖c‖_∞² / d) e^{-γ(n+1-|κ|)}` with `γ = log (1 + d / (2 ∑_{m ≠ 0} |c_m|)) / s`
   (with `x / 0 = 0`);
4. for an arbitrary matrix `E` both bounds hold for `T_n(b) + E` up to `‖E‖` (operator norm);
5. for a Toeplitz perturbation `T_n(e)` the first bound holds up to `‖e‖_∞`, and the last `|κ|`
   singular values are exponentially small for `γ ≠ 0` as long as
   `e^{-κγ} max_{|z| = e^γ} |e| < gap c e^γ`. -/
def Statement : Prop :=
  ∀ (c : ℤ →₀ ℂ) (κ : ℤ) (n : ℕ),
    (∀ i : ℕ, i + κ.natAbs < n → gap c 1 ≤ sv (toeplitz n (shift κ c)) i) ∧
    (∀ γ : ℝ, (κ : ℝ) * γ ≤ 0 → 0 < gap c (Real.exp γ) → ∀ i : ℕ, n ≤ i + κ.natAbs →
      sv (toeplitz n (shift κ c)) i ≤
        supNorm c 1 ^ 2 / gap c (Real.exp γ) * decay κ n γ) ∧
    (0 < gap c 1 → ∀ s : ℕ, (∀ m : ℤ, c m ≠ 0 → m.natAbs ≤ s) → ∀ i : ℕ, n ≤ i + κ.natAbs →
      sv (toeplitz n (shift κ c)) i ≤
        2 * supNorm c 1 ^ 2 / gap c 1 *
          decay κ n (Real.log (1 + gap c 1 / (2 * offSum c)) / s)) ∧
    (∀ E : Matrix (Fin n) (Fin n) ℂ,
      (∀ i : ℕ, i + κ.natAbs < n → gap c 1 - ‖E‖ ≤ sv (toeplitz n (shift κ c) + E) i) ∧
      (∀ γ : ℝ, (κ : ℝ) * γ ≤ 0 → 0 < gap c (Real.exp γ) → ∀ i : ℕ, n ≤ i + κ.natAbs →
        sv (toeplitz n (shift κ c) + E) i ≤
          supNorm c 1 ^ 2 / gap c (Real.exp γ) * decay κ n γ + ‖E‖)) ∧
    (∀ e : ℤ →₀ ℂ,
      (∀ i : ℕ, i + κ.natAbs < n →
        gap c 1 - supNorm e 1 ≤ sv (toeplitz n (shift κ c) + toeplitz n e) i) ∧
      (∀ γ : ℝ, (κ : ℝ) * γ ≤ 0 →
        Real.exp (-((κ : ℝ) * γ)) * supNorm e (Real.exp γ) < gap c (Real.exp γ) →
        ∀ i : ℕ, n ≤ i + κ.natAbs →
          sv (toeplitz n (shift κ c) + toeplitz n e) i ≤
            (supNorm c 1 + supNorm e 1) ^ 2 /
              (gap c (Real.exp γ) - Real.exp (-((κ : ℝ) * γ)) * supNorm e (Real.exp γ)) *
              decay κ n γ))

end ToeplitzSplitting
