import Mathlib

set_option autoImplicit false

/-!
# The sum of the negative eigenvalues of `-Δ - V` on `L²(ℝ³)`, semiclassical constant

The Lieb–Thirring conjecture of Lieb and Thirring (1976) at `γ = 1`, `d = 3`: for `-Δ - V` on
`L²(ℝ³)` with `V ≥ 0`, the sum of the negative eigenvalues satisfies
`Σ|λ_j| ≤ L^cl_{1,3} ∫_{ℝ³} V(x)^{5/2} dx`, `L^cl_{1,3} = 1/(15π²)`: the Lieb–Thirring
inequality for `γ = 1`, `d = 3` with the semiclassical constant.

This file states it in its spectral form.

* The space is `ℝ³ = EuclideanSpace ℝ (Fin 3)` with Lebesgue measure `volume`; functions are
  complex valued.
* `H¹(ℝ³)`: a function in `L²(ℝ³)` whose three weak partial derivatives, tested against smooth
  compactly supported functions, lie in `L²(ℝ³)`.
* The operator `-Δ - V` is the operator of the quadratic form `q(u) = ∫ |∇u|² - ∫ V |u|²` on its
  form domain `{u ∈ H¹ : ∫ V |u|² < ∞}` (for `V ∈ L^{5/2}(ℝ³)` this domain is all of `H¹(ℝ³)`).
  A real number `E` is an eigenvalue with eigenfunction `u` when `u` lies in the form domain and
  `∫ ∇φ̄ · ∇u - ∫ V φ̄ u = E ∫ φ̄ u` for every `φ` of the form domain: the weak form of
  `-Δu - Vu = Eu`.
* The eigenspace of `E` is the subspace of `L²(ℝ³)` spanned by its eigenfunctions, and the
  multiplicity of `E` is its dimension, a cardinal read in `ℕ∞` (an infinite dimension is `⊤`).
* `Σ|λ_j|`, each eigenvalue counted with multiplicity, is the unordered sum in `[0, ∞]` over the
  negative reals `E` of `|E|` times the multiplicity of `E`.
-/

open MeasureTheory
open scoped ContDiff

namespace LiebThirringSum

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

/-- `u` lies in the form domain of `q(u) = ∫ |∇u|² - ∫ V |u|²` with weak gradient `G`:
`u ∈ H¹(ℝ³)` and `∫ V |u|² < ∞`. -/
def IsInFormDomain (V : E3 → ℝ) (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ) : Prop :=
  IsH1WithGradient u G ∧ Integrable (fun x ↦ V x * ‖u x‖ ^ 2)

/-- `u` is a weak eigenfunction of `-Δ - V` with eigenvalue `E`: `u` lies in the form domain,
with weak gradient `G`, and for every `φ` of the form domain, with weak gradient `H`,
`∫ ∇φ̄ · ∇u - ∫ V φ̄ u = E ∫ φ̄ u`. The zero function satisfies this for every `E`. -/
def IsWeakEigenfunction (V : E3 → ℝ) (E : ℝ) (u : E3 → ℂ) : Prop :=
  ∃ G : Fin 3 → E3 → ℂ, IsInFormDomain V u G ∧
    ∀ (φ : E3 → ℂ) (H : Fin 3 → E3 → ℂ), IsInFormDomain V φ H →
      (∑ i : Fin 3, ∫ x, starRingEnd ℂ (H i x) * G i x) -
          ∫ x, (V x : ℂ) * (starRingEnd ℂ (φ x) * u x) =
        (E : ℂ) * ∫ x, starRingEnd ℂ (φ x) * u x

/-- The eigenspace of `E`: the subspace of `L²(ℝ³)` spanned by the weak eigenfunctions of
`-Δ - V` with eigenvalue `E`. -/
noncomputable def eigenspace (V : E3 → ℝ) (E : ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure E3)) :=
  Submodule.span ℂ {f : Lp ℂ 2 (volume : Measure E3) | IsWeakEigenfunction V E f}

/-- The multiplicity of `E`: the dimension of its eigenspace, in `[0, ∞]` (`⊤` when the
eigenspace is infinite dimensional; `0` when `E` is not an eigenvalue). -/
noncomputable def eigenMultiplicity (V : E3 → ℝ) (E : ℝ) : ENNReal :=
  ((Cardinal.toENat (Module.rank ℂ (eigenspace V E)) : ℕ∞) : ENNReal)

/-- `Σ|λ_j|`: the sum of the absolute values of the negative eigenvalues of `-Δ - V`, each counted
with its multiplicity, as the unordered sum in `[0, ∞]` of `|E| · mult(E)` over the negative reals
`E`. -/
noncomputable def negEigenvalueSum (V : E3 → ℝ) : ENNReal :=
  ∑' E : Set.Iio (0 : ℝ), ENNReal.ofReal |(E : ℝ)| * eigenMultiplicity V E

/-- The semiclassical constant `L^cl_{1,3} = 1/(15 π²)`. -/
noncomputable def Lcl13 : ℝ :=
  1 / (15 * Real.pi ^ 2)

/-- The Lieb–Thirring inequality for `γ = 1`, `d = 3` with the semiclassical constant: for every
`V ≥ 0` in `L^{5/2}(ℝ³)`, the sum of the negative eigenvalues of `-Δ - V` on `L²(ℝ³)`, counted with
multiplicity, satisfies `Σ|λ_j| ≤ L^cl_{1,3} ∫_{ℝ³} V(x)^{5/2} dx`. -/
def Statement : Prop :=
  ∀ V : E3 → ℝ, (∀ x, 0 ≤ V x) → MemLp V (5 / 2) →
    negEigenvalueSum V ≤ ENNReal.ofReal Lcl13 * ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2))

end LiebThirringSum
