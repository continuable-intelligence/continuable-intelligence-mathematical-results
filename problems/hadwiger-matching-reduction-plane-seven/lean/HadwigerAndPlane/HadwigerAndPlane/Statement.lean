import Mathlib

/-!
# Hadwiger's conjecture for `t ≥ 7` and the chromatic number of the plane

(A) Hadwiger's conjecture (H. Hadwiger, Vierteljschr. Naturforsch. Ges. Zürich 88 (1943)): every
finite graph with no `K_t` minor is `(t - 1)`-colourable. The case `t = 5` is equivalent to the
Four Colour Theorem and the case `t = 6` is due to Robertson, Seymour and Thomas (Combinatorica 13
(1993)). `HadwigerFromSeven` is the conjecture for every `t ≥ 7` and every finite graph.

(B) The Hadwiger–Nelson problem (Erdős Problem 508): "How many colors are required to color the
plane such that no two points at distance 1 from each other have the same color?" The refereed
bounds are `5 ≤ χ(ℝ²) ≤ 7` (A. D. N. J. de Grey, Geombinatorics 28 (2018), and the hexagonal
seven-colouring of Hadwiger and Isbell). `PlaneChromaticSeven` is the value seven: the plane has
no proper six-colouring and has a proper seven-colouring.

`Statement` is `¬ HadwigerFromSeven ∧ PlaneChromaticSeven`. On (A), OpenAI claims that Hadwiger's
conjecture is false ("A counterexample to Hadwiger's conjecture", 23 September 2026, openai/math,
with a Lean comparator statement `exists_counterexamples`, openai/math commit 231fff3d8); in our
reading of its text, that statement implies `¬ HadwigerFromSeven`. On (B), OpenAI claims
`6 ≤ χ(ℝ²)` ("The Euclidean plane is not five-colorable", 23 September 2026). The claims are
credited; their code is not built, imported or run here.

The formal reading of the two questions:
* "every graph": every finite simple graph, `∀ (V : Type) [Fintype V] (G : SimpleGraph V)`.
* "with no K_t minor": `¬ HasCliqueMinor G t` (branch-set definition of a `K_t` minor).
* "is (t−1)-colorable": `G.Colorable (t - 1)` (mathlib).
* "for all t ≥ 7": `∀ t : ℕ, 7 ≤ t → …`.
* the chromatic number of the plane: `PlaneChromaticSeven`, that is,
  `(¬ ∃ c : Plane → Fin 6, IsProperColouring c) ∧ ∃ c : Plane → Fin 7, IsProperColouring c`
  (equivalent to `χ = 7` for mathlib's chromatic number of the unit-distance graph, `Sanity`).

A proper `k`-colouring of the plane is any map `c : Plane → Fin k` with `c x ≠ c y` whenever
`dist x y = 1`; no regularity is imposed on the colour classes.
-/

set_option autoImplicit false

namespace HadwigerAndPlane

/-- `G` has a `K_t` minor: there are `t` pairwise disjoint branch sets, each inducing a connected
subgraph of `G`, with an edge of `G` between any two distinct branch sets. -/
def HasCliqueMinor {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V, (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → ∃ v ∈ B i, ∃ w ∈ B j, G.Adj v w)

/-- The Euclidean plane `ℝ²`, with its Euclidean distance. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A map `c` from the plane to `k` colours is a proper colouring when no two points at distance
one have the same colour. -/
def IsProperColouring {k : ℕ} (c : Plane → Fin k) : Prop :=
  ∀ x y : Plane, dist x y = 1 → c x ≠ c y

/-- (A) Hadwiger's conjecture for every `t ≥ 7`: every finite graph with no `K_t` minor is
`(t - 1)`-colourable. -/
def HadwigerFromSeven : Prop :=
  ∀ t : ℕ, 7 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ HasCliqueMinor G t → G.Colorable (t - 1)

/-- (B) The chromatic number of the plane is seven: there is no proper six-colouring of the plane,
and there is a proper seven-colouring. -/
def PlaneChromaticSeven : Prop :=
  (¬ ∃ c : Plane → Fin 6, IsProperColouring c) ∧ ∃ c : Plane → Fin 7, IsProperColouring c

/-- Hadwiger's conjecture fails for some `t ≥ 7`, and the chromatic number of the unit-distance
plane is seven. -/
def Statement : Prop :=
  ¬ HadwigerFromSeven ∧ PlaneChromaticSeven

end HadwigerAndPlane
