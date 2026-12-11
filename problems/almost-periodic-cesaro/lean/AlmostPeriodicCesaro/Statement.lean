import Mathlib

set_option autoImplicit false

/-!
# Cesàro means of bounded evolution families: periodic and almost periodic

An evolution family on a Banach space `X` is a family `U t s`, `s ≤ t`, of bounded operators with
`U s s = 1`, `U t r ∘ U r s = U t s` and strongly continuous orbits. Its Cesàro mean at the time `s`
and the vector `x` is the forward mean `(1 / T) ∫ h in 0..T, U (s + h) s x`.

* Periodic families. If `X` is reflexive, `U` is `τ`-periodic and the monodromy operator
  `U (s + τ) s` is power bounded, then the means converge, and the limit is identified.
* Almost periodic families. There is a Bohr almost periodic real function `a` with mean value zero
  such that the isometric family `U t s = exp (i ∫ s..t a)` on `ℂ` is almost periodic and no mean of
  a nonzero vector converges.
-/

namespace AlmostPeriodicCesaro

open Set Filter Topology MeasureTheory

/-- Bohr almost periodic functions: continuous, and for every `ε > 0` the `ε`-periods meet every
interval of some length `L`. -/
def IsBohrAlmostPeriodic {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) : Prop :=
  Continuous f ∧ ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ c : ℝ, ∃ p ∈ Icc c (c + L),
    ∀ t : ℝ, ‖f (t + p) - f t‖ ≤ ε

section Family

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Evolution families; `U t s` is used for `s ≤ t` only. -/
def IsEvolutionFamily (U : ℝ → ℝ → X →L[𝕜] X) : Prop :=
  (∀ s : ℝ, U s s = 1) ∧
    (∀ s r t : ℝ, s ≤ r → r ≤ t → (U t r).comp (U r s) = U t s) ∧
    ∀ (s : ℝ) (x : X), ContinuousOn (fun t => U t s x) (Ici s)

/-- `τ`-periodic evolution families. -/
def IsPeriodicFamily (τ : ℝ) (U : ℝ → ℝ → X →L[𝕜] X) : Prop :=
  ∀ s t : ℝ, s ≤ t → U (t + τ) (s + τ) = U t s

/-- Almost periodic evolution families: for every duration `h` and vector `x` the function
`s ↦ U (s + h) s x` is Bohr almost periodic. -/
def IsAlmostPeriodicFamily (U : ℝ → ℝ → X →L[𝕜] X) : Prop :=
  ∀ h : ℝ, 0 ≤ h → ∀ x : X, IsBohrAlmostPeriodic fun s => U (s + h) s x

/-- The forward Cesàro mean. -/
noncomputable def cesaro [NormedSpace ℝ X] (U : ℝ → ℝ → X →L[𝕜] X) (s : ℝ) (x : X) (T : ℝ) : X :=
  T⁻¹ • ∫ h in (0 : ℝ)..T, U (s + h) s x

end Family

/-- Reflexive spaces: the inclusion in the double dual is onto. -/
def IsReflexive (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)

/-- The family `U t s = exp (i ∫ s..t a)` on `ℂ`, that is `x' = i a(t) x`. -/
noncomputable def phaseFamily (a : ℝ → ℝ) (t s : ℝ) : ℂ →L[ℂ] ℂ :=
  Complex.exp (Complex.I * ((∫ r in s..t, a r : ℝ) : ℂ)) • (1 : ℂ →L[ℂ] ℂ)

universe u

/-- Periodic families with power bounded monodromy on a reflexive space. The limit is the mean over
one period of the orbit of `z`, where `z` is the fixed point of the monodromy operator `U (s + τ) s`
with `x - z` in the closure of the range of `U (s + τ) s - 1`. -/
def Statement : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
    [CompleteSpace X], IsReflexive 𝕜 X →
    ∀ (U : ℝ → ℝ → X →L[𝕜] X) (τ : ℝ), 0 < τ → IsEvolutionFamily U → IsPeriodicFamily τ U →
      ∀ s : ℝ, (∃ K : ℝ, ∀ n : ℕ, ‖(U (s + τ) s) ^ n‖ ≤ K) → ∀ x : X,
        ∃ z : X, U (s + τ) s z = z ∧
          x - z ∈ closure (range fun y => U (s + τ) s y - y) ∧
          Tendsto (cesaro U s x) atTop (𝓝 (cesaro U s z τ))

/-- Almost periodic families. A scalar isometric family with an almost periodic generator of mean
zero, none of whose nonzero orbits has a Cesàro mean. -/
def StatementAlmostPeriodic : Prop :=
  ∃ a : ℝ → ℝ, IsBohrAlmostPeriodic a ∧
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, a t) atTop (𝓝 0) ∧
    IsEvolutionFamily (phaseFamily a) ∧ IsAlmostPeriodicFamily (phaseFamily a) ∧
    (∀ (t s : ℝ) (x : ℂ), ‖phaseFamily a t s x‖ = ‖x‖) ∧
    ∀ (s : ℝ) (x : ℂ), x ≠ 0 → ¬ ∃ l : ℂ, Tendsto (cesaro (phaseFamily a) s x) atTop (𝓝 l)

end AlmostPeriodicCesaro
