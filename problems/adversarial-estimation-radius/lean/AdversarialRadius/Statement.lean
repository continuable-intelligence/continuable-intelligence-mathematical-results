import Mathlib

set_option autoImplicit false

/-!
# The worst-case error of state estimation with bounded noise and corrupted sensors

The output is `y = H x + G w + a` with `‖w‖ ≤ δ` and at most `l` nonzero entries of `a`. The
best worst-case error of an estimator of `x` is the largest Chebyshev radius of the set of states
compatible with an output. The statement says that it equals half the largest diameter of these
sets.
-/

namespace AdversarialRadius

open scoped ENNReal

/-- The Euclidean space of dimension `k`. -/
abbrev V (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The states compatible with the output `y`: `y = H x + G w + a` with `‖w‖ ≤ δ` and at most `l`
nonzero entries of `a`. -/
def compatible {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (δ : ℝ)
    (l : ℕ) (y : V m) : Set (V n) :=
  {x | ∃ w a : V m, ‖w‖ ≤ δ ∧ (Finset.univ.filter fun i => a i ≠ 0).card ≤ l ∧
    (y : Fin m → ℝ) = H.mulVec x + G.mulVec w + a}

/-- The Chebyshev radius of a set: the least radius of a closed ball containing it. -/
noncomputable def chebRadius {n : ℕ} (S : Set (V n)) : ℝ≥0∞ :=
  ⨅ c : V n, ⨆ x ∈ S, edist x c

/-- The largest Chebyshev radius of a compatible set equals half the largest diameter. -/
def Statement : Prop :=
  ∀ (m n l : ℕ) (H : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ) (δ : ℝ), 0 ≤ δ →
    ⨆ y : V m, chebRadius (compatible H G δ l y) =
      (⨆ y : V m, Metric.ediam (compatible H G δ l y)) / 2

end AdversarialRadius
