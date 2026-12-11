import Mathlib

/-!
# An upper bound for the measure of Kochen-Specker colourable subsets of the sphere

Definition 3 of arXiv:2403.05230v2 in dimension three: a *non-KS set* is a measurable subset `A`
of the unit sphere with a valuation `v : A → {0, 1}` such that opposite points of `A` have equal
values, the values of mutually orthogonal points of `A` sum up to at most `1`, and the values of
three mutually orthogonal points of `A` sum up to exactly `1`. The valuation need not be
measurable.
-/

set_option autoImplicit false

namespace KSMeasure

open MeasureTheory Metric

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere. -/
abbrev S2 := sphere (0 : E3) 1

/-- Non-KS sets. -/
def IsNonKS (A : Set S2) : Prop :=
  MeasurableSet A ∧ ∃ v : S2 → ℕ,
    (∀ n ∈ A, v n = 0 ∨ v n = 1) ∧
    (∀ n ∈ A, -n ∈ A → v (-n) = v n) ∧
    (∀ s : Finset S2, (∀ n ∈ s, n ∈ A) →
      (∀ m ∈ s, ∀ n ∈ s, m ≠ n → inner ℝ (m : E3) (n : E3) = 0) → ∑ n ∈ s, v n ≤ 1) ∧
    ∀ s : Finset S2, (∀ n ∈ s, n ∈ A) →
      (∀ m ∈ s, ∀ n ∈ s, m ≠ n → inner ℝ (m : E3) (n : E3) = 0) → s.card = 3 →
        ∑ n ∈ s, v n = 1

/-- The surface measure of the unit sphere. -/
noncomputable def surface : Measure S2 := (volume : Measure E3).toSphere

/-- Every non-KS set covers at most the fraction `24/25` of the sphere. -/
def Statement : Prop :=
  ∀ A : Set S2, IsNonKS A → surface A ≤ ENNReal.ofReal (24 / 25) * surface Set.univ

end KSMeasure
