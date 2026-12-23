import Mathlib

set_option autoImplicit false

/-!
# Kinetic energy inequality for two orthonormal functions in `ℝ³`, semiclassical constant

The kinetic energy inequality for orthonormal functions (the dual form of the Lieb–Thirring
inequality with exponent `γ = 1`) reads, for `N` orthonormal `ψ₁, …, ψ_N ∈ L²(ℝ^d)` with
`∇ψ_j ∈ L²(ℝ^d)`,

  `∑_j ∫ |∇ψ_j|² ≥ K_d ∫ (∑_j |ψ_j|²)^{1 + 2/d}`,

and the Lieb–Thirring conjecture in its dual version for `γ = 1` says that for `d = 3` the optimal
constant is the semiclassical constant `K₃^cl`, which is related to `L^cl_{1,3} = 1/(15 π²)` by
`((1 + d/2) L)^{1 + 2/d} ((1 + 2/d) K)^{1 + d/2} = 1`, so that `K₃^cl = (3/5) (6 π²)^{2/3}`.

This file states the inequality for `N` orthonormal functions in dimension `d = 3`
(`KineticInequality N`) and takes as `Statement` the case of exactly two functions (`N = 2`),
over complex-valued functions of the Sobolev space `H¹(ℝ³)`: a function in `L²(ℝ³)` whose three
weak partial derivatives lie in `L²(ℝ³)`. The weak partial derivatives are given explicitly and
characterised against smooth compactly supported test functions.
-/

open MeasureTheory
open scoped ContDiff

namespace LiebThirringPair

/-- The space `ℝ³` with its Euclidean structure and Lebesgue measure. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `g` is the weak partial derivative of `u` in the direction of the `i`-th coordinate:
`∫ u ∂_i φ = - ∫ g φ` for every smooth compactly supported test function `φ`. -/
def IsWeakPartialDeriv (u g : E3 → ℂ) (i : Fin 3) : Prop :=
  ∀ φ : E3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, g x * φ x

/-- `u ∈ H¹(ℝ³)` with weak gradient `G = (∂₁ u, ∂₂ u, ∂₃ u)`: `u ∈ L²(ℝ³)` and each `G i` is an
`L²(ℝ³)` function that is the weak partial derivative of `u` in the `i`-th coordinate. -/
def IsH1WithGradient (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ) : Prop :=
  MemLp u 2 ∧ ∀ i : Fin 3, MemLp (G i) 2 ∧ IsWeakPartialDeriv u (G i) i

/-- The `L²(ℝ³)` inner product `⟨u, v⟩ = ∫ conj(u) v`. -/
noncomputable def l2Inner (u v : E3 → ℂ) : ℂ :=
  ∫ x, starRingEnd ℂ (u x) * v x

/-- `u₁, …, u_N` are orthonormal in `L²(ℝ³)`: `⟨u_j, u_k⟩ = δ_{jk}`. -/
def IsOrthonormalFamily {N : ℕ} (u : Fin N → E3 → ℂ) : Prop :=
  ∀ j k : Fin N, l2Inner (u j) (u k) = if j = k then 1 else 0

/-- The kinetic energy `∫ |∇u|² = ∑_i ∫ |∂_i u|²` of a function with weak gradient `G`. -/
noncomputable def kinetic (G : Fin 3 → E3 → ℂ) : ENNReal :=
  ∑ i : Fin 3, ∫⁻ x, ENNReal.ofReal (‖G i x‖ ^ 2)

/-- The one-body density `ρ = ∑_j |u_j|²` of the family. -/
noncomputable def density {N : ℕ} (u : Fin N → E3 → ℂ) (x : E3) : ℝ :=
  ∑ j : Fin N, ‖u j x‖ ^ 2

/-- The semiclassical constant `K₃^cl = (3/5) (6 π²)^{2/3}`. -/
noncomputable def Kcl3 : ℝ :=
  3 / 5 * (6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)

/-- The kinetic energy inequality with the semiclassical constant for `N` orthonormal functions:
for every orthonormal `u₁, …, u_N ∈ H¹(ℝ³)` with weak gradients `G₁, …, G_N`,
`∑_j ∫ |∇u_j|² ≥ K₃^cl ∫ (∑_j |u_j|²)^{5/3}`. The conjecture in its dual version for `γ = 1`,
`d = 3` is this inequality for every `N`. -/
def KineticInequality (N : ℕ) : Prop :=
  ∀ (u : Fin N → E3 → ℂ) (G : Fin N → Fin 3 → E3 → ℂ),
    (∀ j : Fin N, IsH1WithGradient (u j) (G j)) → IsOrthonormalFamily u →
      ENNReal.ofReal Kcl3 * ∫⁻ x, ENNReal.ofReal (density u x ^ ((5 : ℝ) / 3))
        ≤ ∑ j : Fin N, kinetic (G j)

/-- The case `N = 2`: for every two orthonormal `u₁, u₂ ∈ H¹(ℝ³)`,
`∫ |∇u₁|² + ∫ |∇u₂|² ≥ K₃^cl ∫ (|u₁|² + |u₂|²)^{5/3}`. -/
def Statement : Prop :=
  KineticInequality 2

end LiebThirringPair
