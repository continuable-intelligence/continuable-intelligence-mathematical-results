import Mathlib

/-!
# Intrinsic time of a divisible family of geometric growth, and the GKSL cone

Two first steps toward a strongly continuous unitary dilation of a divisible family of CPTP maps
of geometric growth (the continuous counterpart asked for in Remark 6.4 of R. Dahya,
arXiv:2508.07511v3).

* `IntrinsicTime`. Index set: a linear order `Ω` with its order topology (the edges `u ≤ v` form a
  reflexive linear ordering). `Φ u v` (`u ≤ v`) are contractions of a normed space with the
  divisibility law `Φ u w = Φ u v * Φ v w`, and the geometric growth `‖Φ u v - 1‖ ≤ ℓ u v` holds
  for a superadditive length `ℓ`, continuous on the edges. Then some monotone continuous
  `τ : Ω → ℝ` lies between the two: `‖Φ u v - 1‖ ≤ τ v - τ u ≤ ℓ u v`. The increments of `τ` are
  additive, so `τ` is an additive length that still controls the growth (the "intrinsic time").
* `GKSLCone`. On `d × d` complex matrices, `IsGKSL L` is conditional complete positivity:
  `L` kills the trace, commutes with the adjoint, and its Choi matrix is positive on the
  orthogonal complement of the unnormalised maximally entangled vector `∑ eᵢ ⊗ eᵢ`. The
  statement: `T - 1` is GKSL for every CPTP map `T`; the GKSL maps form a convex cone; the cone is
  closed under pointwise limits along any nontrivial filter.
-/

set_option autoImplicit false

open Filter Topology Matrix
open scoped ComplexOrder

namespace DivisibleIntrinsicTime

/-! ### Part A: intrinsic time -/

/-- For every linear order `Ω` with its order topology, every normed space `X` and every family
`Φ u v` of contractions with `Φ u w = Φ u v * Φ v w` (`u ≤ v ≤ w`) and
`‖Φ u v - 1‖ ≤ ℓ u v` for a superadditive `ℓ` continuous on `{u ≤ v}`, there is a monotone
continuous `τ : Ω → ℝ` with `‖Φ u v - 1‖ ≤ τ v - τ u ≤ ℓ u v` for all `u ≤ v`. -/
def IntrinsicTime : Prop :=
  ∀ (Ω X : Type) [LinearOrder Ω] [TopologicalSpace Ω] [OrderTopology Ω]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (Φ : Ω → Ω → (X →L[ℂ] X)) (ℓ : Ω → Ω → ℝ)
    (_hdiv : ∀ u v w, u ≤ v → v ≤ w → Φ u w = Φ u v * Φ v w)
    (_hcon : ∀ u v, u ≤ v → ‖Φ u v‖ ≤ 1)
    (_hsup : ∀ u v w, u ≤ v → v ≤ w → ℓ u v + ℓ v w ≤ ℓ u w)
    (_hcont : ContinuousOn (fun p : Ω × Ω => ℓ p.1 p.2) {p | p.1 ≤ p.2})
    (_hgrowth : ∀ u v, u ≤ v → ‖Φ u v - 1‖ ≤ ℓ u v),
    ∃ τ : Ω → ℝ, Monotone τ ∧ Continuous τ ∧
      (∀ u v, u ≤ v → τ v - τ u ≤ ℓ u v) ∧
      (∀ u v, u ≤ v → ‖Φ u v - 1‖ ≤ τ v - τ u)

/-! ### Part B: the GKSL cone on `M_d(ℂ)` -/

/-- Complex `d × d` matrices. -/
abbrev Mat (d : ℕ) : Type := Matrix (Fin d) (Fin d) ℂ

/-- Superoperators: linear maps of `M_d(ℂ)`. -/
abbrev Superop (d : ℕ) : Type := Mat d →ₗ[ℂ] Mat d

/-- The Choi matrix `C(L)_{(i,k),(j,l)} = L(E_{ij})_{kl}`, where `E_{ij}` is the matrix unit. -/
def choi {d : ℕ} (L : Superop d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => L (Matrix.single p.1 q.1 1) p.2 q.2

/-- A completely positive trace-preserving map: positive semidefinite Choi matrix (Choi's
criterion of complete positivity) and `tr (T ρ) = tr ρ`. -/
def IsCPTP {d : ℕ} (T : Superop d) : Prop :=
  (choi T).PosSemidef ∧ ∀ ρ : Mat d, (T ρ).trace = ρ.trace

/-- A GKSL generator in the conditional complete positivity form: `tr (L ρ) = 0`,
`L ρᴴ = (L ρ)ᴴ`, and `x* C(L) x ≥ 0` for every `x` orthogonal to `∑ᵢ eᵢ ⊗ eᵢ`
(that is, `∑ᵢ x (i, i) = 0`). -/
def IsGKSL {d : ℕ} (L : Superop d) : Prop :=
  (∀ ρ : Mat d, (L ρ).trace = 0) ∧ (∀ ρ : Mat d, L ρᴴ = (L ρ)ᴴ) ∧
    ∀ x : Fin d × Fin d → ℂ, ∑ i, x (i, i) = 0 → 0 ≤ star x ⬝ᵥ (choi L *ᵥ x)

/-- For every `d`: `T - 1` is GKSL for CPTP `T`; sums and nonnegative multiples of GKSL maps are
GKSL; a pointwise limit of GKSL maps along a nontrivial filter is GKSL. -/
def GKSLCone : Prop :=
  ∀ d : ℕ,
    (∀ T : Superop d, IsCPTP T → IsGKSL (T - 1)) ∧
    (∀ L M : Superop d, IsGKSL L → IsGKSL M → IsGKSL (L + M)) ∧
    (∀ (c : ℝ) (L : Superop d), 0 ≤ c → IsGKSL L → IsGKSL ((c : ℂ) • L)) ∧
    (∀ (ι : Type) (F : Filter ι) [F.NeBot] (Ls : ι → Superop d) (L : Superop d),
      (∀ i, IsGKSL (Ls i)) → (∀ ρ, Tendsto (fun i => Ls i ρ) F (𝓝 (L ρ))) → IsGKSL L)

/-- The two parts. -/
def Statement : Prop := IntrinsicTime ∧ GKSLCone

end DivisibleIntrinsicTime
