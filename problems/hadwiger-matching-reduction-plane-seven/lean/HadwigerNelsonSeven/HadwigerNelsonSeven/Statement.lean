import Mathlib

set_option autoImplicit false

/-!
# The Hadwiger–Nelson problem, the pole seven

Erdős Problem 508, in the open copy of formal-conjectures (`ErdosProblems/508.lean`):

> How many colors are required to color the plane such that no two points at distance 1 from each
> other have the same color?

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Theorem 1.1 and the
sentence after it:

> Consequently, 6 ≤ χ(R²) ≤ 7. The remaining alternatives six and seven are unresolved.

A proper `k`-colouring of the plane is a map `c : Plane → Fin k` with `c x ≠ c y` whenever
`dist x y = 1`; no regularity is imposed on the colour classes. `Statement` is the answer seven:
the plane has no proper six-colouring, and it has a proper seven-colouring. Together the two
conjuncts say that the chromatic number of the unit-distance graph of the plane is exactly seven
(`HadwigerNelsonSeven.statement_iff_chromaticNumber` in `Sanity`). The opposite answer is a proper
six-colouring of the plane.
-/

namespace HadwigerNelsonSeven

/-- The Euclidean plane `ℝ²`, with its Euclidean distance. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A map `c` from the plane to `k` colours is a proper colouring when no two points at distance
one have the same colour. -/
def IsProperColouring {k : ℕ} (c : Plane → Fin k) : Prop :=
  ∀ x y : Plane, dist x y = 1 → c x ≠ c y

/-- The chromatic number of the plane is seven: there is no proper six-colouring of the plane, and
there is a proper seven-colouring. -/
def Statement : Prop :=
  (¬ ∃ c : Plane → Fin 6, IsProperColouring c) ∧ ∃ c : Plane → Fin 7, IsProperColouring c

end HadwigerNelsonSeven
