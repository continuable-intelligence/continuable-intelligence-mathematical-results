import Mathlib

set_option autoImplicit false

/-!
# The sharp local contraction of Sinkhorn's algorithm for uniform marginals

A positive kernel can be scaled to a matrix with row and column sums one without changing its cross
ratios. For such a matrix `P` the potentials `0` are the fixed point of Sinkhorn's algorithm with
uniform marginals, and `halfStep P` is one half of a cycle in logarithmic variables.
-/

namespace SinkhornUniform

open Filter Topology

/-- A positive matrix with row and column sums one whose cross ratios are at most `κ`. -/
structure Kernel (n : ℕ) (κ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop where
  pos : ∀ i j, 0 < P i j
  row : ∀ i, ∑ j, P i j = 1
  col : ∀ j, ∑ i, P i j = 1
  cross : ∀ i j k l, P i k * P j l ≤ κ * (P i l * P j k)

/-- The oscillation; in logarithmic variables, Hilbert's projective metric. -/
noncomputable def osc {n : ℕ} (v : Fin n → ℝ) : ℝ := (⨆ i, v i) - ⨅ i, v i

/-- A half-step of Sinkhorn's algorithm with the kernel `P` and uniform marginals in logarithmic
variables. -/
noncomputable def halfStep {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -Real.log (∑ j, P i j * Real.exp (f j))

/-- The local contraction factor of the half-step at the fixed point, in Hilbert's metric. -/
noncomputable def localFactor {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ᶠ f in 𝓝 (0 : Fin n → ℝ), osc (halfStep P f) ≤ c * osc f}

/-- The second singular value: the norm of `P` on the vectors with sum zero. -/
noncomputable def secondValue {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ v : EuclideanSpace ℝ (Fin n), ∑ i, v i = 0 →
    ‖(WithLp.toLp 2 (P.mulVec v) : EuclideanSpace ℝ (Fin n))‖ ≤ c * ‖v‖}

/-- The value of the sharp factor: Birkhoff's constant `(√κ - 1) / (√κ + 1)` if `n` is even or
`(n - 1) ^ 2 ≤ κ * (n - 3) ^ 2`, and otherwise the root of a quadratic equation. -/
def IsFactor (n : ℕ) (κ t : ℝ) : Prop :=
  if Even n ∨ (n - 1 : ℝ) ^ 2 ≤ κ * (n - 3) ^ 2 then t = (√κ - 1) / (√κ + 1)
  else 0 ≤ t ∧ t * (n - 2) < 1 ∧
    κ * ((n - 1 - 2 * t) * (n + 1 - 2 * (n - 1) * t)) = (n - 1) * (1 + 2 * t) * (n + 1 + 2 * t)

/-- For all `n ≥ 2` and `κ ≥ 1` there is exactly one factor `t`; it is the largest local contraction
factor of the half-step over all kernels with cross ratios at most `κ`, and for even `n` and for
`n = 3` it is the largest second singular value. -/
def Statement : Prop :=
  ∀ (n : ℕ) (κ : ℝ), 2 ≤ n → 1 ≤ κ → ∃ t, IsFactor n κ t ∧ (∀ t', IsFactor n κ t' → t' = t) ∧
    IsGreatest {c | ∃ P : Matrix (Fin n) (Fin n) ℝ, Kernel n κ P ∧ localFactor P = c} t ∧
      (Even n ∨ n = 3 →
        IsGreatest {c | ∃ P : Matrix (Fin n) (Fin n) ℝ, Kernel n κ P ∧ secondValue P = c} t)

end SinkhornUniform
