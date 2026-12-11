import Mathlib

set_option autoImplicit false

/-!
# Dimensions of unions of orthonormal bases with extremal spark

For a dictionary in `ℝⁿ` that is a union of `d` orthonormal bases, with coherence `μ` and spark `z`,
one has `μ z ≥ 1 + 1 / (d - 1)` (R. Gribonval and M. Nielsen). The statement says that for every
`d ≥ 2` equality occurs in all sufficiently large dimensions `n`, with each of the values
`μ = 1 / ((d - 1) m)`, and that it implies `μ = 1 / ((d - 1) m)` and `n ≥ ((d - 1) m) ^ 2` for some
`m ≥ 1`.
-/

namespace BasesDim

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

/-- Some union of `d` orthonormal bases of `ℝⁿ` has coherence `μ` and spark `z` such that
`μ z = 1 + 1 / (d - 1)`. -/
def Attains (n d : ℕ) (μ : ℝ) : Prop :=
  ∃ (B : Fin d → OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (z : ℕ),
    IsSpark ℝ (union B) z ∧ IsCoherence ℝ (union B) μ ∧ μ * z = 1 + 1 / ((d : ℝ) - 1)

/-- For `d ≥ 2` and `m ≥ 1` equality occurs with the coherence `1 / ((d - 1) m)` in all sufficiently
large dimensions, and equality in dimension `n` with the coherence `μ` implies
`μ = 1 / ((d - 1) m)` and `((d - 1) m) ^ 2 ≤ n` for some `m ≥ 1`. -/
def Statement : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (∀ m : ℕ, 0 < m → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Attains n d (1 / (((d : ℝ) - 1) * m))) ∧
    ∀ (n : ℕ) (μ : ℝ), Attains n d μ →
      ∃ m : ℕ, 0 < m ∧ μ = 1 / (((d : ℝ) - 1) * m) ∧ ((d - 1) * m) ^ 2 ≤ n

end BasesDim
