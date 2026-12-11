import Mathlib

set_option autoImplicit false

/-!
# The Polyak subgradient step with an underestimated target value

For a convex function `f` with minimal value `f⋆` the Polyak step with target `c` is
`x' = x - ((f x - c) / ‖g‖ ^ 2) • g`, `g ∈ ∂f(x)`. The target is taken too low: `c = f⋆ - δ`.
For convex `G`-Lipschitz functions with an `s`-sharp minimum the statement asserts that the radius
of the neighbourhood of the minimizers reached by the method is exactly `δ / s`, gives a geometric
rate towards that radius, and asserts that the one-step factor of the rate is exact.
-/

namespace PolyakMisspecified

open Filter
open scoped RealInnerProductSpace

universe u

section Definitions

variable {E : Type u}

/-- The set `X⋆` of global minimizers of `f`. -/
def minimizers (f : E → ℝ) : Set E := {x | IsMinOn f Set.univ x}

/-- The minimal value `f⋆` of `f`. It is used only for functions that have a minimizer. -/
noncomputable def minValue (f : E → ℝ) : ℝ := ⨅ x, f x

variable [NormedAddCommGroup E]

/-- The distance from `x` to the set of minimizers. -/
noncomputable def distMin (f : E → ℝ) (x : E) : ℝ := Metric.infDist x (minimizers f)

/-- `f` grows at least linearly, with slope `s`, away from its minimizers. -/
def IsSharp (s : ℝ) (f : E → ℝ) : Prop :=
  ∀ x, s * distMin f x ≤ f x - minValue f

variable [InnerProductSpace ℝ E]

/-- The class of functions: convex, `G`-Lipschitz, with a nonempty set of minimizers which is
`s`-sharp. -/
structure SharpLipschitz (s G : ℝ) (f : E → ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ f
  lipschitz : LipschitzWith G.toNNReal f
  nonempty : (minimizers f).Nonempty
  sharp : IsSharp s f

/-- `g` is a subgradient of `f` at `x`. -/
def IsSubgradientAt (f : E → ℝ) (x g : E) : Prop :=
  ∀ y, f x + ⟪g, y - x⟫ ≤ f y

/-- One step of the Polyak subgradient method with target value `c`: stop at a minimizer; at any
other point use some subgradient, which is then nonzero. -/
def PolyakStep (f : E → ℝ) (c : ℝ) (x x' : E) : Prop :=
  (x ∈ minimizers f ∧ x' = x) ∨
    (x ∉ minimizers f ∧ ∃ g, IsSubgradientAt f x g ∧ x' = x - ((f x - c) / ‖g‖ ^ 2) • g)

/-- An orbit of the Polyak subgradient method with target value `f⋆ - δ`. -/
def IsPolyakOrbit (f : E → ℝ) (δ : ℝ) (x : ℕ → E) : Prop :=
  ∀ k, PolyakStep f (minValue f - δ) (x k) (x (k + 1))

end Definitions

/-- Upper bound: in every real inner product space, for every function of the class and every
orbit, the excess of the squared distance over `(δ / s) ^ 2` decays geometrically with factor
`1 - s ^ 2 / G ^ 2`; hence the upper limit of the distance is at most `δ / s`. -/
def Upper : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s G δ : ℝ),
    0 < s → s ≤ G → 0 ≤ δ →
    ∀ (f : E → ℝ) (x : ℕ → E), SharpLipschitz s G f → IsPolyakOrbit f δ x →
      (∀ k, distMin f (x k) ^ 2 ≤
        (δ / s) ^ 2 + (1 - s ^ 2 / G ^ 2) ^ k * max (distMin f (x 0) ^ 2 - (δ / s) ^ 2) 0) ∧
      limsup (fun k => distMin f (x k)) atTop ≤ δ / s

/-- The radius is attained: in every nontrivial space, for all `0 < s ≤ G` and `δ > 0`, there is
one function of the class with the single minimizer `0`, with `G` its least Lipschitz constant and
`s` its largest sharpness constant, for which orbits outside the minimizer start at every other
point, and every such orbit stays at distance exactly `δ / s` from its second iterate on. -/
def Attained : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] (s G δ : ℝ),
    0 < s → s ≤ G → 0 < δ →
    ∃ f : E → ℝ, SharpLipschitz s G f ∧ minimizers f = {0} ∧
      (∀ G' : ℝ, LipschitzWith G'.toNNReal f → G ≤ G') ∧
      (∀ s' : ℝ, IsSharp s' f → s' ≤ s) ∧
      (∀ x₀, x₀ ∉ minimizers f →
        ∃ x : ℕ → E, x 0 = x₀ ∧ IsPolyakOrbit f δ x ∧ ∀ k, x k ∉ minimizers f) ∧
      ∀ x : ℕ → E, IsPolyakOrbit f δ x → (∀ k, x k ∉ minimizers f) →
        (∀ k, 2 ≤ k → distMin f (x k) = δ / s) ∧
        limsup (fun k => distMin f (x k)) atTop = δ / s

/-- The one-step factor is attained: in every space of dimension at least two, for all `0 < s ≤ G`,
`0 ≤ δ` and every distance `d > δ / s`, some function of the class has a step from distance `d`
that contracts the excess by exactly the factor `1 - s ^ 2 / G ^ 2`. -/
def FactorAttained : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E], 1 < Module.rank ℝ E →
    ∀ s G δ d : ℝ, 0 < s → s ≤ G → 0 ≤ δ → δ / s < d →
      ∃ (f : E → ℝ) (x x' : E), SharpLipschitz s G f ∧ distMin f x = d ∧
        PolyakStep f (minValue f - δ) x x' ∧
        distMin f x' ^ 2 - (δ / s) ^ 2 = (1 - s ^ 2 / G ^ 2) * (d ^ 2 - (δ / s) ^ 2)

/-- The radius of the Polyak subgradient method with target `f⋆ - δ` on convex `G`-Lipschitz
functions with an `s`-sharp minimum is exactly `δ / s`, with an exact one-step factor. -/
def Statement : Prop := Upper.{u} ∧ Attained.{u} ∧ FactorAttained.{u}

end PolyakMisspecified
