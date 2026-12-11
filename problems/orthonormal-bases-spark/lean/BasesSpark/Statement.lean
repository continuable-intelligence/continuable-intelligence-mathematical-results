import Mathlib

set_option autoImplicit false

/-!
# Unions of orthonormal bases with extremal spark

For a union of `L` orthonormal bases with coherence `M` and spark `Z` one has
`M Z ≥ 1 + 1 / (L - 1)` (R. Gribonval and M. Nielsen). The statement gives unions of `L` bases with
equality for every `L ≥ 3`, over the real and over the complex numbers; in dimension `(L - 1)²`, the
smallest in which the coherence can be `1 / (L - 1)`, for every `L` such that `L - 1` is a prime
power over the complex numbers, and a power of two over the real numbers.
-/

namespace BasesSpark

open scoped InnerProductSpace

section Definitions

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {κ : Type*}

/-- `z` is the spark of the dictionary `D`: the smallest number of linearly dependent columns. -/
def IsSpark (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (D : κ → E) (z : ℕ) : Prop :=
  IsLeast {k | ∃ s : Finset κ, s.card = k ∧ ¬ LinearIndependent 𝕜 fun c : s => D c} z

/-- `μ` is the coherence of the dictionary `D`: the largest modulus of the inner product of two
different columns. -/
def IsCoherence (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (D : κ → E) (μ : ℝ) : Prop :=
  IsGreatest {r | ∃ c c', c ≠ c' ∧ r = ‖⟪D c, D c'⟫_𝕜‖} μ

/-- The dictionary that is the union of the bases `B l`. -/
noncomputable def union {L : ℕ} {ι : Type*} [Fintype ι] (B : Fin L → OrthonormalBasis ι 𝕜 E) :
    Fin L × ι → E :=
  fun c => B c.1 c.2

end Definitions

/-- In dimension `N` over `𝕜` there is a union of `L` orthonormal bases whose spark `z` and
coherence `μ` satisfy `μ z = 1 + 1 / (L - 1)`; in fact `z = L` and `μ = 1 / (L - 1)`. -/
def Extremal (𝕜 : Type) [RCLike 𝕜] (L N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (B : Fin L → OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι))
    (z : ℕ) (μ : ℝ), Fintype.card ι = N ∧ IsSpark 𝕜 (union B) z ∧ IsCoherence 𝕜 (union B) μ ∧
      z = L ∧ μ = 1 / ((L : ℝ) - 1) ∧ μ * z = 1 + 1 / ((L : ℝ) - 1)

/-- Equality in the bound for unions of `L` orthonormal bases: for every `L ≥ 3` over the real and
over the complex numbers; in dimension `(L - 1)²` for every `L ≥ 3` such that `L - 1` is a prime
power over the complex numbers, and for every `L ≥ 3` such that `L - 1` is a power of two over the
real numbers. -/
def Statement : Prop :=
  (∀ L : ℕ, 3 ≤ L → (∃ N, Extremal ℝ L N) ∧ ∃ N, Extremal ℂ L N) ∧
    (∀ L : ℕ, 3 ≤ L → IsPrimePow (L - 1) → Extremal ℂ L ((L - 1) ^ 2)) ∧
    ∀ L : ℕ, 3 ≤ L → (∃ r : ℕ, L - 1 = 2 ^ r) → Extremal ℝ L ((L - 1) ^ 2)

end BasesSpark
