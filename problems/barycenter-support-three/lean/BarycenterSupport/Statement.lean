import Mathlib

set_option autoImplicit false

/-!
# The largest minimal support of a Wasserstein barycenter of three uniform three-point measures

`s(N, n)` is the largest, over `N` uniform `n`-point measures on a Euclidean space of any
dimension, of the smallest number of atoms of a `W₂`-barycenter with equal weights. The statement
is `s(3, 3) = 7`: for all three uniform three-point measures some barycenter is carried by at most
seven points, and for some configuration no barycenter is carried by six points.
-/

namespace BarycenterSupport

open MeasureTheory ENNReal

/-- The Euclidean space of dimension `d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The uniform measure on the points `x 0, …, x (n - 1)`, counted with multiplicity. -/
noncomputable def uniform {d n : ℕ} (x : Fin n → E d) : Measure (E d) :=
  ∑ a, (n : ℝ≥0∞)⁻¹ • Measure.dirac (x a)

/-- A coupling of `μ` and `ν`. -/
def IsCoupling {d : ℕ} (μ ν : Measure (E d)) (π : Measure (E d × E d)) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- The squared Wasserstein distance of order two. -/
noncomputable def w2sq {d : ℕ} (μ ν : Measure (E d)) : ℝ≥0∞ :=
  ⨅ (π : Measure (E d × E d)) (_ : IsCoupling μ ν π), ∫⁻ p, edist p.1 p.2 ^ 2 ∂π

/-- A barycenter with equal weights: a probability measure minimizing the sum of the squared
distances. -/
def IsBarycenter {d N : ℕ} (μ : Fin N → Measure (E d)) (ν : Measure (E d)) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ ν' : Measure (E d), IsProbabilityMeasure ν' → ∑ i, w2sq (μ i) ν ≤ ∑ i, w2sq (μ i) ν'

/-- The measure `ν` is carried by at most `k` points. -/
def CarriedBy {d : ℕ} (ν : Measure (E d)) (k : ℕ) : Prop :=
  ∃ s : Finset (E d), s.card ≤ k ∧ ν (↑s)ᶜ = 0

/-- `s(3, 3) = 7`. -/
def Statement : Prop :=
  (∀ (d : ℕ) (x y z : Fin 3 → E d),
      ∃ ν, IsBarycenter ![uniform x, uniform y, uniform z] ν ∧ CarriedBy ν 7) ∧
    ∃ (d : ℕ) (x y z : Fin 3 → E d),
      ∀ ν, IsBarycenter ![uniform x, uniform y, uniform z] ν → ¬ CarriedBy ν 6

end BarycenterSupport
