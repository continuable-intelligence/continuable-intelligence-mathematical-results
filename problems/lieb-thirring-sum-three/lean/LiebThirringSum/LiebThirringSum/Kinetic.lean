import LiebThirringSum.Statement

set_option autoImplicit false

/-!
# The kinetic energy inequality for `N` orthonormal functions (dual form)

The definitions `l2Inner`, `IsOrthonormalFamily`, `kinetic`, `density`, `Kcl3` and
`KineticInequality` are copies (namespace renamed) of those of the companion project
`LiebThirringPair` of this package; `E3` and `IsH1WithGradient` are those of `Statement`.

`KineticInequality N`: for every orthonormal `u₁, …, u_N ∈ H¹(ℝ³)` with weak gradients `G_j`,
`Σ_j ∫ |∇u_j|² ≥ K₃^cl ∫ (Σ_j |u_j|²)^{5/3}`, `K₃^cl = (3/5)(6π²)^{2/3}`. The conjecture in its
dual form is `∀ N, KineticInequality N`; here it is a hypothesis of the bridge
`statement_of_kinetic`, not a premise of any other theorem.
-/

open MeasureTheory
open scoped ContDiff

namespace LiebThirringSum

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

end LiebThirringSum
